import Reference.AlphabetCircuits.FanRequest
import Reference.AlphabetCircuits.RankScan
import Reference.SchurTransform.RefinementCircuit
import Reference.Interactions.NextPrintGrid
import Reference.AlphabetCircuits.GridSurround

-- Original Alphabet Clock Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Connect the actual selected fan output, with the two matrix planes in physical order,
to the digitally extended clock for the row. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

def bundle (b : Fin g → Bits r) := (read (rows g r)).symm b

theorem received (z : Bits (n*span c)) (b : Fin g → Bits r) (i : Fin n)
    (v : Header c) (h : read (rows n (span c)) z i = code v) :
    Fan.output z (bundle b) i = data v b := by sorry

abbrev pre (m n g c r : ℕ) := Fan.body m n g (span c) r

def board (c r : ℕ) (hg : 1 ≤ g) (i : Fin n) (V : Circuit (m+n*span c)) :=
  launch (m:=pre m n g c r) c r hg
    (Fan.launch (m:=m) r hg (show 1 ≤ span c by unfold span; omega) i V)

def inlet (g c r : ℕ) (b : Fin g → Bits r) (v : Space (m+n*span c)) :=
  start (m:=pre m n g c r) g c r (Fan.start g (span c) r (bundle b) v)

theorem display (hg : 1 ≤ g) (i : Fin n) (V : Circuit (m+n*span c))
    (z : Bits (n*span c)) (b : Fin g → Bits r) (v : Header c) (h : read (rows n (span c)) z i = code v)
    (x : Space (m+n*span c)) (y : Space m) (hv : run V x = slot (flat m (n*span c)) z y) :
    run (board c r hg i V) (inlet (m:=m) (n:=n) g c r b x) =
      sent v b (Fan.held z (bundle b) y) := by sorry

theorem long_clock {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : Select.Controls A C a dual x s)
    (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    let τ := Tape.depth A a x
    let y := Select.chosenTime A C a dual x t h u
    let q := PulseGrid.traceLabels (All.L (Tape.request x)) dual y i.val
    let z := Select.take A C a dual x t s (All.address h u i)
    lift (Fan.command A C a dual x s t h u i) =
      header dual q (clockWord (ticks τ) z) := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 with explicit local controlled exchanges and a single adjoint copy per tensor step, including reference systems in both directions. -/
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
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem local_marks (T : Circuit N) :
    Trace (dagger T) (Echo.Local.trigger T) 1 ∧ Trace (Echo.Local.selected T) (Echo.Local.trigger T) 1 := by sorry

theorem local_multiplied {A : ℝ} {T : Circuit N} {F : Circuit (N+N+1)}
    (ht : (T.length:ℝ) ≤ A) (hf : F.length ≤ 30*T.length) (g q : ℕ) :
    g*q*F.length ≤ 30*g*q*⌈A⌉₊ := by sorry

theorem controlled_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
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
      let P := directCharge F B s E b σ (A+1) c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N,
        let X := ordered (tensor b d) hw T
        let R := Echo.Local.trigger X
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+1+c+2)*L)) ∧
        PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*T.length ∧
      let pre := loader Z (index r b q d)
      let U := device K b (inletCount r d) q pre R
      pre.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Trace U C g ∧ Trace (dagger U) (dagger C) g ∧
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        Trace (dagger X) C (g*q) ∧ Trace X (dagger C) (g*q) ∧
        Trace (Echo.Local.selected X) C (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (30*g*q)*⌈P⌉₊ ∧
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

-- Original Alphabet Clock Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical row-major grid data, in the precise order subsequently read by the
integer evaluator. The selected short clock is exact at the evaluator width. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open PulseCoordinate (Axis)
open DigitalPulse.Arithmetic (axesOf)
open RowMove (Hold.label)

def arrays (b : Fin g → Planes r κ) (j : Fin g) : Bits (bytes r κ) :=
  code (b j) ∘ axes r κ

def samples (z : Axis g r → ZMod (2^κ)) (j : Fin g) : Planes r κ :=
  (axesOf j z false,axesOf j z true)

theorem signal {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : Select.Controls A C a dual x s)
    (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x))))
    (b : Fin g → Planes r κ) (j : Fin g) :
    let τ := Tape.depth A a x
    let y := Select.chosenTime A C a dual x t h u
    let q := PulseGrid.traceLabels (All.L (Tape.request x)) dual y i.val
    let z := Select.take A C a dual x t s (All.address h u i)
    let D := data (lift (Fan.command A C a dual x s t h u i)) (arrays b)
    read (rows g (span (ticks τ)+bytes r κ)) D j =
      join (bits (header dual q (clockWord (ticks τ) z))) (arrays b j) := by sorry

theorem label {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : Select.Controls A C a dual x s)
    (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x))))
    (b : Axis g r → ZMod (2^κ)) (j : Fin g) (n : ℕ) :
    let τ := Tape.depth A a x
    let y := Select.chosenTime A C a dual x t h u
    let q := PulseGrid.traceLabels (All.L (Tape.request x)) dual y i.val
    let z := Select.take A C a dual x t s (All.address h u i)
    let D := data (lift (Fan.command A C a dual x s t h u i)) (arrays (samples b))
    let R := DigitalPulse.Arithmetic.register j dual q n (clockWord (ticks τ) z) b
    read (rows g (span (ticks τ)+bytes r κ)) D j = RowMove.Hold.label (axes r κ) R := by sorry

theorem decoded {hL : 240 ≤ L} {hj : j ≤ d}
    {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hv : Fan.delivers A C a dual flip k l hL hj s V)
    (hr : Commands.Records A C a dual (k,l,L,d,j) s) (hg : 1 ≤ g)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j))))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request (k,l,L,d,j))))
    (i : Fin (PulseAddress.total (All.L (Tape.request (k,l,L,d,j)))))
    (b : Fin g → Planes r κ) :
    let x := (k,l,L,d,j)
    let m := Commands.size A C a dual x
    let n := Tape.index A C a dual x
    let c := Tape.depth A a x
    let D := arrays b
    let J := All.address h u i
    let f := Fan.command A C a dual x s t h u i
    let X := inlet (m:=m) (n:=n) g c (bytes r κ) D (Fan.raw A C a dual hj t v)
    let Y := sent f D (Fan.held (h:=span c) (g:=g) (r:=bytes r κ)
        (Port.snapshot A C a dual x t s) (bundle D) (Fan.base A C a dual flip hL hj s t v))
    run (board (m:=m) c (bytes r κ) hg J V) X = Y := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Families
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Definition 2.1 closes under compiling the complete loader, comparison, q-fold controlled tensor list and the two uncomputations. Only the plain physical tensor list is supplied to this compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

variable {K' B R D Q G W : ℕ → ℕ} {C : ∀ t, Circuit (W t)}
variable {Z : Arithmetic.Request → ℤ}

theorem key_fast (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D) :
    Fast (fun i => index (R i) (B i) (Q i) (D i)) := by sorry

theorem inlet_fast (hr : Fast R) (hd : Fast D) :
    Fast (fun i => inletCount (R i) (D i)) := by sorry

theorem loader_fast (hZ : Fast Z) (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let H := fun t => (shape (i t)).total
    Fast H ∧ Uniform parameters H (fun t => loader Z (i t)) := by sorry

theorem print_cells (hZ : Fast Z) (hk : Fast K') (hr : Fast R) (hb : Fast B)
    (hq : Fast Q) (hd : Fast D) (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W)
    (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let a := fun t => inletCount (R t) (D t)
    let H := fun t => (shape (i t)).total
    let m := fun t => Guard.room (K' t+B t^2) (Guard.span (a t) (H t) (W t+W t))
    let U := fun t => Guard.device (K' t) (B t) (a t) (Q t) (loader Z (i t)) (trigger (C t))
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by sorry

theorem print_grouped (hZ : Fast Z) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D)
    (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W) (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let a := fun t => inletCount (R t) (D t)
    let H := fun t => (shape (i t)).total
    let m := fun t => G t * Guard.room (K' t+B t^2) (Guard.span (a t) (H t) (W t+W t))
    let U := fun t => Guard.grouped (G t) (K' t) (B t) 1
      (Guard.selected (a t) (Q t) (loader Z (i t)) (trigger (C t)))
    Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary-query printer computes the enlarged pulse registers. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

def lead (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  pre (prefixSize A C a dual z) (count A C a dual z) (slots z) (depth A a z) (planesPerRow A a z)

def total (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  size (lead A C a dual z) (slots z) (depth A a z) (planesPerRow A a z)

theorem lead_fast (A C a : ℝ) (dual : Bool) : Fast (lead A C a dual) := by sorry

theorem total_fast (A C a : ℝ) (dual : Bool) : Fast (total A C a dual) := by sorry

def drive (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z : ℕ) : Circuit (total A C a dual z) :=
  board (m:=prefixSize A C a dual z) (depth A a z) (planesPerRow A a z) (slots_pos z)
    (Fan.Request.address A C a dual z) (V (Fan.Request.input z))

theorem printer {V : ∀ x, Circuit (Port.size A C a dual x)}
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (drive A C a dual V) := by sorry

theorem length_eq (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (drive A C a dual V z).length = (V (Fan.Request.input z)).length +
      slots z*(bitsPerRow A a z+planesPerRow A a z) +
      slots z*(span (ticks (depth A a z))+planesPerRow A a z) := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Generation.Uniform GridPrinter.Request.parameters _ V ∧
      Generation.Uniform parameters _ (drive A C a dual V) ∧
      Generation.Uniform parameters _ (fun z => dagger (drive A C a dual V z)) ∧
      ∀ (x : Input) (K : ℕ), x.1 ≤ K → x.2.1 ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1, Fan.Loaded A C a dual flip x hL hj (V x) ∧
          (V x).length + (dagger (V x)).length ≤ K * P.eval x.2.2.1 := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the physical row including its length and word moving network, and count all controlled copies in that very same list. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

variable {K' B R D Q G W : ℕ → ℕ} {C : ∀ t, Circuit (W t)}
variable {Z : Arithmetic.Request → ℤ}

open OriginalAlphabet.RowMove
variable {D' U' : ℕ → ℕ}

theorem row_printer (hZ : Fast Z) (hk : Fast K') (hr : Fast R) (hb : Fast B)
    (hq : Fast Q) (hd : Fast D) (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W)
    (hd' : Fast (fun z => Nat.clog 2 (D' z))) (hu' : Fast (fun z => Nat.clog 2 (U' z)))
    (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let a := fun t => inletCount (R t) (D t)
    let H := fun t => (Binary.Requests.shape (i t)).total
    let P := fun t => loader Z (i t)
    let F := fun t => trigger (C t)
    let m := fun t => Guarded.rowsize (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t))
      (a t) (H t) (W t+W t)
    let V := fun t => Guarded.circuit (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t))
      (a t) (Q t) (P t) (F t)
    Fast m ∧ Uniform parameters m V ∧ Uniform parameters m (fun t => dagger (V t)) ∧
    ∀ t, Trace (F t) (V t) (Q t) ∧ Trace (dagger (F t)) (dagger (V t)) (Q t) ∧
      Trace (dagger (C t)) (V t) (Q t) ∧ Trace (C t) (dagger (V t)) (Q t) ∧
      Trace (Local.selected (C t)) (V t) (Q t) ∧
      (V t).length ≤ PulseSlot.fullPrice (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t)) +
        2*SmallCycleControl.price (K' t+B t^2) + 2*(P t).length + Q t*(30*(C t).length) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The larger time field costs at most twice the first fan-out.
In particular a sparse table is still charged by allocated slots only. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

theorem extra (c g r : ℕ) : g*(span (ticks c)+r) ≤ 2*(g*(span c+r)) := by sorry

theorem account {m v w b K p t : ℕ}
    (h : m+m ≤ K*p) (hv : v ≤ K*t) (hw : w ≤ 2*v) (he : b = m+v+w) :
    b+b ≤ K*(p+6*t) := by sorry

def polynomial (A a : ℝ) (P : Polynomial ℕ) := P + 6*costPoly A a

theorem budget {P : Polynomial ℕ} (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (h : (V (Fan.Request.input z)).length + (dagger (V (Fan.Request.input z))).length ≤
      limit z*P.eval (Fan.Request.input z).2.2.1) :
    let W := drive A C a dual V z
    W.length + (dagger W).length ≤ limit z * (polynomial A a P).eval (Fan.Request.input z).2.2.1 := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Secure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform protected batches. Count separately the gq literal adjoint copies and the gq records rebuilt on conditional active-wire exchanges. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

variable {K' B R D Q G W : ℕ → ℕ} {C : ∀ t, Circuit (W t)}
variable {Z : Arithmetic.Request → ℤ}

open OriginalAlphabet.RowMove
open OriginalAlphabet.RowMove.Matrix (rowSize)
variable {D' U' : ℕ → ℕ}

theorem batch_printer (hZ : Fast Z) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D)
    (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W)
    (hd' : Fast (fun z => Nat.clog 2 (D' z))) (hu' : Fast (fun z => Nat.clog 2 (U' z)))
    (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let P := fun t => loader Z (i t)
    let F := fun t => trigger (C t)
    let m := fun t => rowSize (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (W t+W t)
    let V := fun t => Matrix.batch Z (G t) (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)
    let M := fun t => G t * m t
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun t => dagger (V t)) ∧
    ∀ t, Trace (F t) (V t) (G t*Q t) ∧ Trace (dagger (F t)) (dagger (V t)) (G t*Q t) ∧
      Trace (dagger (C t)) (V t) (G t*Q t) ∧ Trace (C t) (dagger (V t)) (G t*Q t) ∧
      Trace (Local.selected (C t)) (V t) (G t*Q t) ∧
      (F t).length ≤ 30*(C t).length ∧
      (V t).length = G t * (2*(Loader.circuit (K' t) (D' t) (U' t) (R t) (B t)
          (2*D t) (ticks (D t))).length +
        2*(SmallUniform.compareDigit (K' t+B t^2) (B t^2+1)).length + 2*(P t).length +
        2*OriginalAlphabet.Empty.front (R t) (2*D t) (ticks (D t))) + (G t*Q t)*(F t).length ∧
      ∀ x : Fin (G t) → Space (m t),
        run (V t) (GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _) x) =
          GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _)
            (fun j => run (OriginalAlphabet.RowMove.Matrix.row Z (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)) (x j)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Rewire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Moving the same gates onto a contiguous signal bank and a separate data bank
is only a change of wire numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}
namespace Stripe

def layout (e : Fin m ≃ Fin n) : Layout n m 0 :=
  (Equiv.sumEmpty _ _).trans e

theorem place_eq (e : Fin m ≃ Fin n) (C : Circuit m) :
    place (layout e) C = relabel e C := by sorry

theorem uniform {C : ∀ i, Circuit (M i)}
    (e : ∀ i, Fin (M i) ≃ Fin (W i)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2)) (he : ∀ z i, f z i.val = (e z i).val)
    (hw : Fast W) (h : Generation.Uniform parameters M C) :
    Generation.Uniform parameters W (fun i => relabel (e i) (C i)) := by sorry

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Installed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact same protected row as in batch_printer is faithful and has no interference across the retained classical controls. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

variable {K' B R D Q G W : ℕ → ℕ} {C : ∀ t, Circuit (W t)}
variable {Z : Arithmetic.Request → ℤ}

open OriginalAlphabet.RowMove
open OriginalAlphabet.RowMove.Matrix (rowSize)
variable {D' U' : ℕ → ℕ}

open PulseRoute (widthN)
open PulseSlot (noCross)
open OriginalAlphabet.RowMove.Matrix (inside extent good cover through token batch fee)
open Guard (inverted)
variable {cost ε : ℝ}

def deployed (Z : Arithmetic.Request → ℤ) (K g q d : ℕ)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (cost δ ε : ℝ) : Prop :=
  ∃ N, ∃ hw : Guard.packetBits b d ≤ N, ∃ C : Circuit N,
    let T := ordered (tensor b d) hw C
    let F := trigger T
    ∃ h : inside K (2^w) b d ≤ extent K (2^w) b q d (N+N),
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧
    good Z F g hr hb h ε ∧ F.length ≤ 30*C.length ∧
    ∀ k m : ℕ,
    let l := 2^widthN (k+m)
    let u := 2^(w+1)
    let S := cover K l u (2^w) b q d (N+N)
    let V := through Z K l u (2^w) b q d F
    let U := logical (cellOrder K (2^w) b d) h (token Z K (2^w) b q d F)
    let X := batch Z g K l u (2^w) b q d F
    PulseSlot.faithful (k:=k) (m:=m) (w:=w) hr hb
        (physical_room (cellOrder K (2^w) b d).symm h) U S V ∧
      noCross S V ∧ V.length ≤ fee K l u (2^w) b q d (2*cost) ∧
      Trace F V q ∧ Trace (dagger F) (dagger V) q ∧
      Trace F X (g*q) ∧ Trace (dagger F) (dagger X) (g*q) ∧
      Trace (dagger T) X (g*q) ∧ Trace T (dagger X) (g*q) ∧
      Trace (Local.selected T) X (g*q)

theorem install {hr : 2*(2^w) ≤ b} {hb : 2 ≤ b}
    (hp : realized Z K g q d hr hb cost δ ε) : deployed Z K g q d hr hb cost δ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit address permutation grouping all command bits in front. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}
namespace Stripe

def merge (g m n : ℕ) : Fin (g*(m+n)) ≃ Fin (g*m + g*n) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)))

theorem first (n : ℕ) (j : Fin g) (i : Fin m) :
    merge g m n (rows g (m+n) ⟨j,left m n i⟩) = left _ _ (rows g m ⟨j,i⟩) := by sorry

theorem last (m : ℕ) (j : Fin g) (i : Fin n) :
    merge g m n (rows g (m+n) ⟨j,right m n i⟩) = right _ _ (rows g n ⟨j,i⟩) := by sorry

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Whole row and inverse, including the protected controls. The proof instantiates all real-time parameters in the exponential precision regime. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

variable {K' B R D Q G W : ℕ → ℕ} {C : ∀ t, Circuit (W t)}
variable {Z : Arithmetic.Request → ℤ}

open OriginalAlphabet.RowMove
open OriginalAlphabet.RowMove.Matrix (rowSize)
variable {D' U' : ℕ → ℕ}

theorem install_all {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (Binary.Requests.shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (Binary.Requests.shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g w b q : ℕ) (L : ℝ) (hrb : 2*(2^w) ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      deployed Z K g q d hrb hb (directCharge F B s E b σ (A+1) c L)
        (Real.exp (-(A+1+c+2)*L)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Merge TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Computing the address change on binary input widths, also when data width is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}
namespace Stripe

def addr (g m n i : ℕ) :=
  let u := i % (m+n)
  let j := i / (m+n)
  if u < m then u+m*j else g*m+((u-m)+n*j)

theorem addr_eq (g m n : ℕ) (i : Fin (g*(m+n))) :
    addr g m n i.val = (merge g m n i).val := by sorry

theorem addr_fast (hg : Fast G) (hm : Fast M) (hn : Fast W) :
    Fast (fun z : ℕ × ℕ => addr (G z.1) (M z.1) (W z.1) z.2) := by sorry

def split (g m n : ℕ) (h : p = m+n) : Fin (g*p) ≃ Fin (g*m+g*n) :=
  (finCongr (congrArg (g*·) h)).trans (merge g m n)

theorem split_val (g m n : ℕ) (h : p = m+n) (i : Fin (g*p)) :
    addr g m n i.val = (split g m n h i).val := by sorry

theorem generated (hg : Fast G) (hm : Fast M) (hn : Fast W) (h : ∀ i, S i = M i + W i)
    {V : ∀ i, Circuit (G i * S i)} (hc : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun i => G i*M i+G i*W i)
      (fun i => relabel (split (G i) (M i) (W i) (h i)) (V i)) := by sorry

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed dyadic entries as an exact mean of phases and rejections. A single unsigned comparison and the stored sign bit suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

def threshold (k r : ℕ) : ℂ := if r < k then 1 else 0

theorem sum_threshold {m : ℕ} (hk : k ≤ m) :
    (∑ r : Fin m, threshold k r.val) = k := by sorry

def passed (x : BitVec p) (r : Fin (2^p)) := decide (r.val < x.toNat) ^^ x.msb

def sign (s : Bool) : ℂ := if s then -1 else 1

def take (x : BitVec p) (r : Fin (2^p)) : ℂ :=
  if passed x r then sign x.msb else 0

theorem take_eq (x : BitVec p) (r : Fin (2^p)) :
    take x r = threshold x.toNat r.val - if x.msb then 1 else 0 := by sorry

theorem sum_take (x : BitVec p) : (∑ r, take x r) = (x.toInt:ℂ) := by sorry

def part (H : Block b p) (i j : Fin b) (z : Bool) :=
  if z then H.2 i j else H.1 i j

def phase (z : Bool) : ℂ := if z then -1 else Complex.I

def scalar (H : Block b p) (i j : Fin b) (z : Bool) (r : Fin (2^p)) :=
  phase z * take (part H i j z) r

theorem sum_complex (H : Block b p) (i j : Fin b) :
    (∑ z : Bool, ∑ r, scalar H i j z r) =
      Complex.I * ShearGatesDigits.complexInteger (H.1 i j).toInt (H.2 i j).toInt := by sorry

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The change of layout preserves the whole tensor and every data amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}
namespace Stripe

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

theorem tag_at (z x : Bits m) (v : Space n) (y : Bits n) :
    tagged z v (join x y) = if x = z then v y else 0 := by sorry

theorem joined (x : Bits (g*m)) (y : Bits (g*n)) (j : Fin g) :
    read (rows g (m+n)) (join x y ∘ merge g m n) j =
      join (read (rows g m) x j) (read (rows g n) y j) := by sorry

theorem tensor (x : Bits (g*m)) (y : Fin g → Space n) :
    PulseRoutePlace.transport (merge g m n)
      (state (rows g (m+n)) (fun j => tagged (read (rows g m) x j) (y j))) =
    tagged x (state (rows g n) y) := by sorry

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical layout of the two-pass reversible transfer. The first block
holds immutable masks and requests. The next two blocks hold source and
destination, interchanged for the second pass. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

abbrev width (s n t : ℕ) := flatWidth (s+n) n t
def get (n : ℕ) (x : ℕ → Bool) (i : ℕ) := if i < n then x i else false
def front (s n : ℕ) (e x : ℕ → Bool) (i : ℕ) :=
  if i < s then e i else get n x (i-s)
def cell (s n : ℕ) (e x y : ℕ → Bool) (i : ℕ) :=
  if i < s+n+1 then front s n e x i else get n y (i-(s+n+1))
def state (s n t : ℕ) (e x y : ℕ → Bool) : Bits (width s n t) := fun i => cell s n e x y i.val

theorem at_front (s n t : ℕ) (e x y : ℕ → Bool) (i : Fin (s+n)) :
    state s n t e x y ((straightBank (s+n) n t).input i) = front s n e x i.val := by sorry

theorem at_end (s n t : ℕ) (e x y : ℕ → Bool) (i : Fin (n+1)) :
    state s n t e x y (flatOut (s+n) n t i) = get n y i.val := by sorry

theorem clean (s n t : ℕ) (e x y : ℕ → Bool) :
    NandCompiler.ZeroOn (flatTemp (s+n) n t) (state s n t e x y) := by sorry

theorem agree (s n t : ℕ) (e x y z : ℕ → Bool) (i : Fin (width s n t))
    (h : ∀ j, flatOut (s+n) n t j ≠ i) :
    state s n t e x y i = state s n t e x z i := by sorry

theorem emit {r : ℕ → Step} {o : ℕ → ℕ} (hl : Live (s+n) t r) (ho : Results (s+n) n t o)
    (e x y z : ℕ → Bool)
    (he : ∀ v, (∀ i < s+n, v i = front s n e x i) → Runs (s+n) t r v →
      ∀ j ≤ n, (get n y j ^^ v (o j)) = get n z j) :
    run (emitFlat hl ho) (ket (state s n t e x y)) = ket (state s n t e x z) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A swap between the data and a uniform address suffices. Sandwiched between two Walsh transforms, its entry cost is one reciprocal address count. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

def addresses (b : ℕ) := 2^Nat.clog 2 b
def chunks (b : ℕ) := 32 * addresses b

theorem positive (b : ℕ) : 0 < addresses b := by sorry

theorem chunks_pos (b : ℕ) : 0 < chunks b := by sorry

theorem address_bound (b : ℕ) : b ≤ addresses b := by sorry

def address (i : Fin b) : Fin (addresses b) := ⟨i.val,i.isLt.trans_le (address_bound b)⟩

theorem address_injective (b : ℕ) : Function.Injective (address (b:=b)) := by sorry

def generator (j : ℕ) (H : Block b (j+3)) :=
  ((chunks b:ℂ)⁻¹ * Complex.I) • decode j H

def localMean (H : Block b p) (i k : Fin b) : ℂ :=
  ((addresses b:ℂ) * 2 * 2^p)⁻¹ * ∑ z : Bool, ∑ r, scalar H i k z r

theorem mean_entry (H : Block b (j+3)) (i k : Fin b) :
    localMean H i k = 2 * generator j H i k := by sorry

theorem generator_norm [NeZero b] {H : Block b (j+3)} (hH : ‖decode j H‖ ≤ 1) :
    ‖generator j H‖ ≤ 1 := by sorry

theorem generator_full [NeZero b] (H : Block b (j+3)) :
    exp (generator j H) ^ chunks b = target j H := by sorry

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the data and every scratch bit in the tail of its own row. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}
namespace Stripe

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

theorem pad_join (h : n ≤ N) (x : Bits m) (y : Bits n) :
    PulseSlot.padInput (Nat.add_le_add_left h m) (join x y) =
      join x (PulseSlot.padInput h y) := by sorry

theorem pad (h : n ≤ N) (x : Bits m) (y : Space n) :
    ReachPad (Nat.add_le_add_left h m) (tagged x y) = tagged x (ReachPad h y) := by sorry

theorem extended (e : p = m+N) (h : m+n ≤ p) (k : n ≤ N)
    (x : Bits (g*m)) (y : Fin g → Space n) :
    PulseRoutePlace.transport (split g m N e)
      (state (rows g p) (fun j => ReachPad h (tagged (read (rows g m) x j) (y j)))) =
      tagged x (state (rows g N) (fun j => ReachPad k (y j))) := by sorry

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Interchanging the two physical blocks is implemented by printing
the corresponding physical addresses in the scatter list. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

def flip (s n i : ℕ) :=
  if i < s then i else if i < s+n+1 then i+(n+1)
  else if i < s+n+1+(n+1) then i-(n+1) else i

theorem twice (s n i : ℕ) : flip s n (flip s n i) = i := by sorry

def position (s n t : ℕ) (i : Fin (width s n t)) : Fin (width s n t) :=
  ⟨flip s n i.val,by
    have hi := i.isLt
    unfold width flatWidth scratchSize at hi ⊢
    unfold flip
    split_ifs <;> omega⟩

def swap (s n t : ℕ) : Equiv.Perm (Fin (width s n t)) where
  toFun := position s n t
  invFun := position s n t
  left_inv i := Fin.ext (twice s n i.val)
  right_inv i := Fin.ext (twice s n i.val)

theorem swap_cell (s n : ℕ) (e x y : ℕ → Bool) (i : ℕ) :
    cell s n e x y (flip s n i) = cell s n e y x i := by sorry

theorem move (s n t : ℕ) (e x y : ℕ → Bool) :
    PulseRoutePlace.transport (swap s n t) (ket (state s n t e x y)) =
      ket (state s n t e y x) := by sorry

theorem swapped {D : Circuit (width s n t)} {e x y z : ℕ → Bool}
    (h : run D (ket (state s n t e x y)) = ket (state s n t e x z)) :
    run (relabel (swap s n t) D) (ket (state s n t e y x)) = ket (state s n t e z x) := by sorry

theorem swap_fast (hs : Fast S) (hn : Fast N) :
    Fast (fun z : ℕ × ℕ => flip (S z.1) (N z.1) z.2) := by sorry

theorem swapped_uniform (hs : Fast S) (hn : Fast N) (ht : Fast T)
    {D : ∀ i, Circuit (width (S i) (N i) (T i))} (h : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun i => relabel (swap (S i) (N i) (T i)) (D i)) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Turn the actual rounded Taylor numerators into computable rejection thresholds, including the endpoint equal to the full address count. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

def stop (κ i : ℕ) := (coeff κ i).toNat

theorem coefficient_range (κ i : ℕ) : 0 ≤ coeff κ i ∧ coeff κ i ≤ (2:ℤ)^fraction κ := by sorry

theorem stop_le (κ i : ℕ) : stop κ i ≤ 2^fraction κ := by sorry

theorem stop_mean (κ i : ℕ) :
    ((2:ℂ)^fraction κ)⁻¹ * (∑ r : Fin (2^fraction κ), threshold (stop κ i) r.val) =
      factor κ i := by sorry

theorem stop_fast {α : Type} [EffectiveLibraryBits.Data α] {κ i : α → ℕ}
    (hk : Small κ) (hi : Small i) : Fast (fun x => stop (κ x) (i x)) := by sorry

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Attach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both commands and data may be coherent when the evolution row is entered. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Bridge

theorem value (x : Space m) (y : Space n) (b : Bits m) (c : Bits n) :
    attach x y (join b c) = x b * y c := by sorry

theorem back (x : Space m) (y : Space n) (c : Bits n) :
    split (flat m n) (attach x y) c = y c • x := by sorry

theorem first (V : Circuit m) (x : Space m) (y : Space n) :
    run (place (flat m n) V) (attach x y) = attach (run V x) y := by sorry

theorem last (V : Circuit n) (x : Space m) (y : Space n) :
    run (PulseCompact.beside m V) (attach x y) = attach x (run V y) := by sorry

theorem diff (x : Space m) (y z : Space n) :
    attach x y - attach x z = attach x (y-z) := by sorry

theorem norm (x : Space m) (y : Space n) :
    ‖attach x y‖ = ‖x‖ * ‖y‖ := by sorry

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common scratch extent for the two directions, with the extra
output line and all unused output positions controlled by a zero wire. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

variable {u : ℕ} {r : ℕ → Step} {o : ℕ → ℕ}
variable {U : ℕ → ℕ} {R : ℕ → ℕ → Step} {O : ℕ → ℕ → ℕ}

def pad (t : ℕ) (r : ℕ → Step) := concatAt t r (fun _ => fixedStep false)

theorem pad_safe (h : Live m t r) (ht : t ≤ u) : Live m u (pad t r) := by sorry

theorem pad_results (h : Results m n t o) (ht : t ≤ u) : Results m n u o := by sorry

theorem pad_runs {v : ℕ → Bool} (h : Runs m u (pad t r) v) (ht : t ≤ u) : Runs m t r v := by sorry

def device (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u) :
    Circuit (width s n u) := emitFlat (pad_safe hl ht) (pad_results ho ht)

theorem output (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u)
    (e x y z : ℕ → Bool)
    (he : ∀ v, (∀ i < s+n, v i = front s n e x i) → Runs (s+n) t r v →
      ∀ j ≤ n, (get n y j ^^ v (o j)) = get n z j) :
    run (device hl ho ht) (ket (state s n u e x y)) = ket (state s n u e x z) := by sorry

theorem cost (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u) :
    (device hl ho ht).length ≤ 12*u+(n+1) := by sorry

theorem uniform (hs : Fast S) (hn : Fast N) (ht : Fast T) (hu : Fast U)
    (hr : TableRows (fun z : ℕ => R z.unpair.1)) (ho : TableBits (fun z : ℕ => O z.unpair.1))
    (hl : ∀ z, Live (S z+N z) (T z) (R z))
    (h₀ : ∀ z, Results (S z+N z) (N z) (T z) (O z))
    (he : ∀ z, T z ≤ U z) :
    Generation.Uniform parameters (fun z => width (S z) (N z) (U z))
      (fun z => device (hl z) (h₀ z) (he z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two branches of a fair qubit either stop at a dyadic threshold or continue with a fresh signed matrix sample. Their recurrence gives half the requested exponential. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

abbrev Mat (b : ℕ) := ShearGatesNumbers.Mat b

def layer (H : Block b p) : Mat b := Matrix.of (localMean H)

theorem layer_eq (H : Block b (j+3)) : layer H = (2:ℂ) • generator j H := by sorry

def halt (κ i : ℕ) :=
  ((2:ℂ)^fraction κ)⁻¹ * ∑ r : Fin (2^fraction κ), threshold (stop κ i) r.val

noncomputable def kernel (κ : ℕ) (H : Block b p) : ℕ → ℕ → Mat b
  | 0, _ => 0
  | m+1, i => (2:ℂ)⁻¹ • ((halt κ i) • (1 : Mat b) + layer H * kernel κ H m (i+1))

theorem horner (κ : ℕ) (H : Block b (j+3)) (m i : ℕ) :
    kernel κ H m i = (2:ℂ)⁻¹ • series κ i m (generator j H) := by sorry

theorem kernel_error [NeZero b] (κ : ℕ) {H : Block b (j+3)} (hH : ‖decode j H‖ ≤ 1) :
    ‖kernel κ H (ShearGatesTaylor.depth κ) 0 - (2:ℂ)⁻¹ • exp (generator j H)‖ ≤
      ((2:ℝ)⁻¹ ^ κ)^2 := by sorry

theorem generator_unitary [NeZero b] {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H)) :
    exp (generator j H) ∈ unitary (Mat b) := by sorry

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Reshape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spectator holding the endpoint and command tape precedes the active signal. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Bridge

def reshape (p m n : ℕ) : Fin (p+(m+n)) ≃ Fin (p+m+n) :=
  finCongr (Nat.add_assoc p m n).symm

theorem reshaped (u : Bits p) (v : Bits m) (w : Bits n) :
    join (join u v) w ∘ reshape p m n = join u (join v w) := by sorry

theorem back_at (b : Bits m) (x : Space p) (u : Bits p) (v : Bits m) :
    slot (flat p m) b x (join u v) = if v = b then x u else 0 := by sorry

theorem rearrange (x : Space p) (b : Bits m) (y : Space n) :
    PulseRoutePlace.transport (reshape p m n) (attach x (tagged b y)) =
      attach (slot (flat p m) b x) y := by sorry

def center (p m n : ℕ) (U : Circuit (m+n)) :=
  relabel (reshape p m n) (PulseCompact.beside p U)

theorem center_run (x : Space p) (b : Bits m) (y : Space n) (U : Circuit (m+n)) :
    run (center p m n U) (attach (slot (flat p m) b x) y) =
      PulseRoutePlace.transport (reshape p m n) (attach x (run U (tagged b y))) := by sorry

theorem center_error (x : Space p) (b : Bits m) (y z : Space n) (U : Circuit (m+n)) :
    ‖run (center p m n U) (attach (slot (flat p m) b x) y) -
      attach (slot (flat p m) b x) z‖ =
      ‖x‖ * ‖run U (tagged b y) - tagged b z‖ := by sorry

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contiguous little-endian registers for all lengths, spare words and
local letters. Out-of-range fields are zero, even at zero dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {j k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

theorem positive (h : i < m*w) : 0 < w := by sorry

def words (x : Fin m → Word w) := fun i : ℕ =>
  if h : i < m*w then
    (x ⟨i/w,(Nat.div_lt_iff_lt_mul (positive h)).mpr h⟩).val.testBit (i%w) else false

theorem offset (i : Fin m) (hj : j < w) : w*i.val+j < m*w := by sorry

theorem value (x : Fin m → Word w) (i : Fin m) (hj : j < w) :
    words x (w*i.val+j) = (x i).val.testBit j := by sorry

def Has (v : ℕ → Bool) (o : ℕ → ℕ) (w : ℕ) (x : ℕ → Bool) :=
  ∀ i < w, v (o i) = x i

theorem values_out {x : Fin m → Word w} (h : values v X x) :
    Has v (interleave w X) (m*w) (words x) := by sorry

theorem values_in {x : Fin m → Word w} (h : ∀ i < m*w, v (b+i) = words x i) :
    values v (wordAt b w) x := by sorry

theorem available (h : b+m*w ≤ n) : Available n m w (wordAt b w) := by sorry

def glue (w : ℕ) (x y : ℕ → Bool) (i : ℕ) := if i < w then x i else y (i-w)

theorem Has.join {o r : ℕ → ℕ} (h : Has v o a x) (k : Has v r b y) :
    Has v (joinAt a o r) (a+b) (glue a x y) := by sorry

def buffer (z w : ℕ) (o : ℕ → ℕ) (i : ℕ) := if i < w then o i else z

theorem buffer_safe {o : ℕ → ℕ} (h : Accepts (s+t) w o) (ht : 0 < t) (n : ℕ) :
    Results s n t (buffer s w o) := by sorry

theorem buffer_read {o : ℕ → ℕ} (h : Has v o w x) (hz : v s = false) (i : ℕ) :
    v (buffer s w o i) = get w x i := by sorry

theorem buffer_fast {O : ℕ → ℕ → ℕ} (hs : Fast S) (hw : Fast W) (ho : TableBits O) :
    TableBits (fun z => buffer (S z) (W z) (O z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Tests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Boolean tests for signed matrix paths, with explicit chronological NAND rows and scratch sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

structure Expr where
  cost : ℕ
  rows : ℕ → ℕ → Step
  test : (ℕ → Bool) → Bool

def out (s t : ℕ) := s+t-1

structure Good (n : ℕ) (E : Expr) : Prop where
  positive : 0 < E.cost
  safe : ∀ s, n ≤ s → Live s E.cost (E.rows s)
  correct : ∀ s, n ≤ s → ∀ v x, (∀ i < n, v i = x i) →
    Runs s E.cost (E.rows s) v → v (out s E.cost) = E.test x

def const (c : Bool) : Expr := ⟨1,fun _ _ => fixedStep c,fun _ => c⟩
def bit (i : ℕ) : Expr :=
  ⟨2,fun s t => if t = 0 then nand i i else nand s s,fun x => x i⟩

theorem constant (c : Bool) : Good n (const c) := by sorry

theorem atom (h : k < n) : Good n (bit k) := by sorry

def neg (E : Expr) : Expr :=
  ⟨E.cost+1,fun s => concatAt E.cost (E.rows s) (fun _ => nand (out s E.cost) (out s E.cost)),
    fun x => !(E.test x)⟩

theorem Good.neg {E : Expr} (h : Good n E) : Good n (neg E) := by sorry

def meetRows (s i j t : ℕ) := if t = 0 then nand i j else nand s s

theorem meet_safe {i j : ℕ} (hi : i < s) (hj : j < s) : Live s 2 (meetRows s i j) := by sorry

theorem meet_run {i j : ℕ} (hv : Runs s 2 (meetRows s i j) v) :
    v (s+1) = (v i && v j) := by sorry

def meet (E F : Expr) : Expr :=
  ⟨E.cost+(F.cost+2),fun s =>
    concatAt E.cost (E.rows s) (concatAt F.cost (F.rows (s+E.cost))
      (meetRows (s+E.cost+F.cost) (out s E.cost) (out (s+E.cost) F.cost))),
    fun x => E.test x && F.test x⟩

theorem Good.meet {E F : Expr} (he : Good n E) (hf : Good n F) : Good n (meet E F) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the printer, execute the data path from its physical outputs, and undo
the same printer. The exact norm defect passes through this construction. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Bridge

def circuit (p m n : ℕ) (V : Circuit (p+m)) (U : Circuit (m+n)) : Circuit (p+m+n) :=
  let P := place (flat (p+m) n) V
  P ++ center p m n U ++ dagger P

theorem length (V : Circuit (p+m)) (U : Circuit (m+n)) :
    (circuit p m n V U).length = 2*V.length+U.length := by sorry

theorem trace {F : Circuit N} {U : Circuit (m+n)} {q : ℕ}
    (V : Circuit (p+m)) (h : Trace F U q) : Trace F (circuit p m n V U) q := by sorry

theorem error (V : Circuit (p+m)) (U : Circuit (m+n)) (b : Bits m)
    (v : Space (p+m)) (x : Space p) (hv : run V v = slot (flat p m) b x)
    (y z : Space n) :
    ‖run (circuit p m n V U) (attach v y) - attach v z‖ =
      ‖v‖ * ‖run U (tagged b y) - tagged b z‖ := by sorry

theorem center_uniform (hp : Fast S) (hm : Fast M) (hn : Fast W)
    {U : ∀ z, Circuit (M z+W z)} (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+M z+W z)
      (fun z => center (S z) (M z) (W z) (U z)) := by sorry

theorem uniform (hp : Fast S) (hm : Fast M) (hn : Fast W)
    {V : ∀ z, Circuit (S z+M z)} {U : ∀ z, Circuit (M z+W z)}
    (hv : Generation.Uniform parameters _ V) (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+M z+W z)
      (fun z => circuit (S z) (M z) (W z) (V z) (U z)) := by sorry

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both halves of the routing operation use the same contiguous common
layout. The request keys are genuine input wires. Slot length and payload
are stored as two banks in the same order as the requested groups. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

def header (k m p : ℕ) := (k+m)*(p+1)
def letters (k w : ℕ) := k*(w+1)
def lens (k m : ℕ) := m*widthN (k+m)
def packed (k m w B : ℕ) := lens k m + m*B*(w+1)
def half (k m w B : ℕ) := letters k w + packed k m w B
def bound (k m p w B : ℕ) := header k m p + half k m w B
def scratch (k m p w B : ℕ) := GroupWire.Read.fee k m p w B + GroupWire.Write.fee k m p w B
def room (k m p w B : ℕ) := width (header k m p) (half k m w B) (scratch k m p w B)

def maskWires (p : ℕ) := wordAt 0 (p+1)
def requests (k p : ℕ) := wordAt (k*(p+1)) (p+1)
def sources (k m p w : ℕ) := wordAt (header k m p) (w+1)
def returned (k m p w : ℕ) := wordAt (header k m p+lens k m) (w+1)

theorem ready (k m p w B : ℕ) :
    let n := bound k m p w B
    Available n k (p+1) (maskWires p) ∧ Available n m (p+1) (requests k p) ∧
    Available n k (w+1) (sources k m p w) ∧ Available n (m*B) (w+1) (returned k m p w) := by sorry

def control (q : Requests p m) (u : Source p w k) := words (PulseRoute.tape q u)
def input (u : Source p w k) := words (fun i => body (u i))
def remain (B : ℕ) (q : Requests p m) (u : Source p w k) := words (spill B q u)
def slots (B : ℕ) (q : Requests p m) (u : Source p w k) :=
  glue (lens k m) (words (PulseRoute.length q u)) (words (PulseRoute.payload B q u))

theorem padding (B : ℕ) (q : Requests p m) (u : Source p w k) (hi : packed k m w B ≤ i) :
    slots B q u i = false := by sorry

theorem controls (B : ℕ)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) (control q u) x i) :
    values v (maskWires p) (fun i => key (mask u i)) ∧ values v (requests k p) (codeQ q) := by sorry

theorem ends (B : ℕ) (e : ℕ → Bool)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) e (input u) i) :
    values v (sources k m p w) (fun i => body (u i)) := by sorry

theorem sends (e : ℕ → Bool)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) e (slots B q u) i) :
    values v (returned k m p w) (PulseRoute.payload B q u) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Constant-stride folds of addressed predicates. The same intermediate flag is threaded through each successive block. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

def foldRow (s c : ℕ) (F : ℕ → Expr) (i : ℕ) :=
  let a := (s+1)+(c+2)*i
  concatAt c ((F i).rows a) (meetRows (a+c) (a-1) (out a c))

def every (m : ℕ) (F : ℕ → Expr) : Expr :=
  let c := (F 0).cost
  ⟨1+(c+2)*m,fun s => concatAt 1 (fun _ => fixedStep true) (tile (c+2) (foldRow s c F)),
    fun x => decide (∀ i < m, (F i).test x = true)⟩

def someOf (m : ℕ) (F : ℕ → Expr) : Expr := neg (every m (fun i => neg (F i)))
def either (E F : Expr) := neg (meet (neg E) (neg F))
def same (E F : Expr) := either (meet E F) (meet (neg E) (neg F))
def xor (E F : Expr) := neg (same E F)

theorem fold_safe {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = t) (hs : n ≤ s) :
    Live (s+1) ((t+2)*m) (tile (t+2) (foldRow s t F)) := by sorry

theorem fold_result {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = t) (hs : n ≤ s) (hx : ∀ i < n, v i = x i)
    (h₀ : v s = true) (hv : Runs (s+1) ((t+2)*m) (tile (t+2) (foldRow s t F)) v)
    (hk : k ≤ m) :
    v (s+(t+2)*k) = true ↔ ∀ i < k, (F i).test x = true := by sorry

theorem Good.every {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = (F 0).cost) : Good n (every m F) := by sorry

theorem Good.someOf {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = (F 0).cost) : Good n (someOf m F) := by sorry

theorem some_test (m : ℕ) (F : ℕ → Expr) (x : ℕ → Bool) :
    (someOf m F).test x = true ↔ ∃ i < m, (F i).test x = true := by sorry

theorem Good.either {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (either E F) := by sorry

theorem Good.same {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (same E F) := by sorry

theorem Good.xor {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (xor E F) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete placement of all row circuits on one device. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Bridge

variable {a d K q u b : ℕ}

def placed (p g m n : ℕ) (e : a = m+n) (V : Circuit (p+g*m)) (U : Circuit (g*a)) :=
  circuit p (g*m) (g*n) V (relabel (Stripe.split g m n e) U)

theorem placed_length (e : a = m+n) (V : Circuit (p+g*m)) (U : Circuit (g*a)) :
    (placed p g m n e V U).length = 2*V.length+U.length := by sorry

theorem placed_trace {F : Circuit N} {U : Circuit (g*a)} (e : a = m+n)
    (V : Circuit (p+g*m)) (h : Trace F U q) : Trace F (placed p g m n e V U) q := by sorry

theorem placed_uniform (hp : Fast S) (hg : Fast G) (hm : Fast M) (hn : Fast W)
    (e : ∀ z, R z = M z+W z)
    {V : ∀ z, Circuit (S z+G z*M z)} {U : ∀ z, Circuit (G z*R z)}
    (hv : Generation.Uniform parameters _ V) (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+G z*M z+G z*W z)
      (fun z => placed (S z) (G z) (M z) (W z) (e z) (V z) (U z)) := by sorry

theorem placed_error (e : a = m+n) (V : Circuit (p+g*m)) (U : Circuit (g*a))
    (f : Bits (g*m)) (v : Space (p+g*m)) (x : Space p)
    (hv : run V v = slot (flat p (g*m)) f x)
    (y z : Space (g*n)) (y' z' : Space (g*a))
    (hy : PulseRoutePlace.transport (Stripe.split g m n e) y' = tagged f y)
    (hz : PulseRoutePlace.transport (Stripe.split g m n e) z' = tagged f z) :
    ‖run (placed p g m n e V U) (attach v y) - attach v z‖ =
      ‖v‖ * ‖run U y' - z'‖ := by sorry

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Xor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unloading uses the recovered local word to erase its source.
Overflow and absent groups keep their symbols bit-for-bit. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

theorem xor_symbol (B : ℕ) (q : Requests p m) (u : Source p w k) (i : Fin k) (j : ℕ) :
    ((body (u i)).val.testBit j ^^ (back B q u i).2.val.testBit j) =
      (spill B q u i).val.testBit j := by sorry

theorem xor_word (B : ℕ) (q : Requests p m) (u : Source p w k) (i : ℕ) :
    (get (half k m w B) (input u) i ^^
      get (letters k w) (words (fun j => (back B q u j).2)) i) =
      get (half k m w B) (remain B q u) i := by sorry

theorem zero_slot (B : ℕ) (q : Requests p m) (u : Source p w k) (i : ℕ) :
    (get (half k m w B) (fun _ => false) i ^^ get (packed k m w B) (slots B q u) i) =
      get (half k m w B) (slots B q u) i := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Test TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary address calculations for compiled Boolean expressions and bounded quantifiers. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {α : Type} [EffectiveLibraryBits.Data α] {e f : α → Expr} {z i : α → ℕ}

structure Printable (e : α → Expr) : Prop where
  cost : Fast (fun a => (e a).cost)
  rows : ∀ {s i : α → ℕ}, Fast s → Fast i → Fast (fun a => (e a).rows (s a) (i a))

theorem print_const {c : α → Bool} (hc : Fast c) : Printable (fun a => const (c a)) := by sorry

theorem print_bit (hi : Fast i) : Printable (fun a => bit (i a)) := by sorry

theorem print_out {s c : α → ℕ} (hs : Fast s) (hc : Fast c) :
    Fast (fun a => out (s a) (c a)) := by sorry

theorem print_meet {s x y : α → ℕ} (hs : Fast s) (hx : Fast x) (hy : Fast y) (hi : Fast i) :
    Fast (fun a => meetRows (s a) (x a) (y a) (i a)) := by sorry

theorem Printable.neg (he : Printable e) : Printable (fun a => neg (e a)) := by sorry

theorem Printable.meet (he : Printable e) (hf : Printable f) :
    Printable (fun a => meet (e a) (f a)) := by sorry

theorem Printable.every {F : α → ℕ → Expr} (hz : Fast z)
    (hf : ∀ {k : α → ℕ}, Fast k → Printable (fun a => F a (k a))) :
    Printable (fun a => every (z a) (F a)) := by sorry

theorem Printable.someOf {F : α → ℕ → Expr} (hz : Fast z)
    (hf : ∀ {k : α → ℕ}, Fast k → Printable (fun a => F a (k a))) :
    Printable (fun a => someOf (z a) (F a)) := by sorry

theorem Printable.either (he : Printable e) (hf : Printable f) :
    Printable (fun a => either (e a) (f a)) := by sorry

theorem Printable.same (he : Printable e) (hf : Printable f) :
    Printable (fun a => same (e a) (f a)) := by sorry

theorem Printable.xor (he : Printable e) (hf : Printable f) :
    Printable (fun a => xor (e a) (f a)) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Removing the matrix and clock from the external input of each row.
Only the data tail is supplied separately, the front is the commanded output. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Cell

open RowMove (Guarded.secure)
open RowMove.Hold (tail label rest)
open RowMove.Matrix (rowSize inputs row batch store)
open DigitalPulse.Edge.Binary.Order (axes inletCount)
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Arithmetic (Request)
open PulseSlot (Slice)
open Fan (Planes bytes)
variable {K q u b d : ℕ} {Z : Request → ℤ}

abbrev head (r c : ℕ) := span (ticks c)+bytes r (2*c)

def restSize (K d u r b q c N : ℕ) := rowSize K d u r b q c N - head r c

theorem has_room (K d u r b q c N : ℕ) :
    head r c + tail d u b ≤ rowSize K d u r b q c N := by sorry

theorem cut (K d u r b q c N : ℕ) :
    rowSize K d u r b q c N = head r c + restSize K d u r b q c N := by sorry

theorem room (K d u r b q c N : ℕ) : tail d u b ≤ restSize K d u r b q c N := by sorry

abbrev Rows (g K d r c : ℕ) := Fin g → Slice K d r (2*c) (ticks c)

def tailState (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) (x : Rows g K d r c) :=
  state (rows g (restSize K d u r b q c N)) (fun j =>
    ReachPad (room K d u r b q c N) (rest (x j) b hu hp))

def rowState (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) (x : Rows g K d r c) :=
  state (rows g (rowSize K d u r b q c N)) (fun j => inputs b q N hu hp (x j))

def obeys (f : Bits (g*head r c)) (x : Rows g K d r c) : Prop :=
  ∀ j, read (rows g (head r c)) f j = RowMove.Hold.label (axes r (2*c)) (x j).control

theorem pad_congr (h k : m ≤ n) {x y : Space m} (he : x = y) :
    ReachPad h x = ReachPad k y := by sorry

theorem joined (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) {f : Bits (g*head r c)}
    (x : Rows g K d r c) (hx : obeys f x) :
    PulseRoutePlace.transport (Stripe.split g (head r c) (restSize K d u r b q c N)
      (cut K d u r b q c N)) (rowState N b q hu hp x) =
        tagged f (tailState N b q hu hp x) := by sorry

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Define
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both actual physical passes, padded to the same workspace and
charged for every emitted gate. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

def loadSteps (k m p w B : ℕ) :=
  GroupWire.Read.rows (bound k m p w B) k m p w B (maskWires p) (requests k p) (sources k m p w)
def storeSteps (k m p w B : ℕ) :=
  GroupWire.Write.rows (bound k m p w B) k m p w B (maskWires p) (requests k p) (returned k m p w)
def loadBits (k m p w B : ℕ) :=
  let n := bound k m p w B
  buffer n (packed k m w B)
    (joinAt (lens k m) (interleave (widthN (k+m)) (GroupWire.lengths n k m p))
      (interleave (w+1) (GroupWire.Read.payload n k m p w B)))
def storeBits (k m p w B : ℕ) :=
  let n := bound k m p w B
  buffer n (letters k w) (interleave (w+1) (GroupWire.Write.payload n k m p w B))

theorem load_live (k m p w B : ℕ) :
    Live (bound k m p w B) (GroupWire.Read.fee k m p w B) (loadSteps k m p w B) := by sorry

theorem load_safe (k m p w B : ℕ) :
    Results (bound k m p w B) (half k m w B) (GroupWire.Read.fee k m p w B) (loadBits k m p w B) := by sorry

theorem store_live (k m p w B : ℕ) :
    Live (bound k m p w B) (GroupWire.Write.fee k m p w B) (storeSteps k m p w B) := by sorry

theorem store_safe (k m p w B : ℕ) :
    Results (bound k m p w B) (half k m w B) (GroupWire.Write.fee k m p w B) (storeBits k m p w B) := by sorry

def gather (k m p w B : ℕ) : Circuit (width (header k m p) (half k m w B) (scratch k m p w B)) :=
  device (s:=header k m p) (n:=half k m w B)
    (load_live k m p w B) (load_safe k m p w B) (Nat.le_add_right _ _)
def scatter (k m p w B : ℕ) : Circuit (width (header k m p) (half k m w B) (scratch k m p w B)) :=
  device (s:=header k m p) (n:=half k m w B)
    (store_live k m p w B) (store_safe k m p w B) (Nat.le_add_left _ _)
def circuit (k m p w B : ℕ) :=
  gather k m p w B ++ relabel (swap (header k m p) (half k m w B) (scratch k m p w B))
    (scatter k m p w B)

theorem gates (k m p w B : ℕ) :
    (circuit k m p w B).length ≤ 2*(12*scratch k m p w B+(half k m w B+1)) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each path predicate has a reversible copy-out gate list with all work bits restored and a uniform forward and reverse generator. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E : Expr}
def targetBit (n t : ℕ) := flatOut n 0 t 0

theorem result (h : Good n E) : Results n 0 E.cost (fun _ => out n E.cost) := by sorry

def gate (h : Good n E) : Circuit (flatWidth n 0 E.cost) :=
  emitFlat (h.safe n le_rfl) (result h)

theorem gate_cost (h : Good n E) : 1 ≤ (gate h).length ∧ (gate h).length ≤ 12*E.cost+1 := by sorry

theorem gate_run (h : Good n E) (x : ℕ → Bool) (s : Bits (flatWidth n 0 E.cost))
    (hs : ∀ i : Fin n, s (left n _ i) = x i.val)
    (hz : NandCompiler.ZeroOn (flatTemp n 0 E.cost) s) :
    run (gate h) (ket s) = ket (Function.update s (targetBit n E.cost)
      (s (targetBit n E.cost) ^^ E.test x)) := by sorry

def tailBit (t : ℕ) : Fin (1+scratchSize 0 t) := ⟨1,by unfold scratchSize; omega⟩
def label (t : ℕ) (v : Bool) := Function.update (zeros (1+scratchSize 0 t)) (tailBit t) v

theorem label_false (t : ℕ) : label t false = zeros (1+scratchSize 0 t) := by sorry

theorem gate_blank (h : Good n E) (x : ℕ → Bool) (b : Bits n)
    (hx : ∀ i : Fin n, b i = x i.val) :
    run (gate h) (ket (join b (zeros _))) = ket (join b (label E.cost (E.test x))) := by sorry

variable {N : ℕ → ℕ} {F : ℕ → Expr}

theorem gate_uniform (hn : Fast N) (hf : Printable F)
    (hp : Printable (fun z : ℕ => F z.unpair.1)) (h : ∀ i, Good (N i) (F i)) :
    let W := fun i => flatWidth (N i) 0 (F i).cost
    Fast W ∧ Uniform parameters W (fun i => gate (h i)) ∧
      Uniform parameters W (fun i => dagger (gate (h i))) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the signed, grid-dependent pulse directly from the physical command bank.
The group comparator, all controlled tensor sublists, and both inverses are literal gates. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Cell

open RowMove (Guarded.secure)
open RowMove.Hold (tail label rest)
open RowMove.Matrix (rowSize inputs row batch store)
open DigitalPulse.Edge.Binary.Order (axes inletCount)
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Arithmetic (Request)
open PulseSlot (Slice)
open Fan (Planes bytes)
variable {K q u b d : ℕ} {Z : Request → ℤ}

abbrev spanAll (p g K d u r b q c N : ℕ) :=
  p+g*head r c+g*restSize K d u r b q c N

def execute (Z : Request → ℤ) (p g K d u r b q c : ℕ)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1)) : Circuit (spanAll p g K d u r b q c N) :=
  Bridge.placed p g (head r c) (restSize K d u r b q c N) (cut K d u r b q c N) V
    (batch Z g K d u r b q c F)

theorem calls (Z : Request → ℤ) (p g K d u r b q c : ℕ)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1)) :
    Trace F (execute Z p g K d u r b q c V F) (g*q) := by sorry

theorem price (Z : Request → ℤ) (p g K d u r b q c : ℕ)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1)) :
    (execute Z p g K d u r b q c V F).length =
      2*V.length + (g*(2*(RowMove.Loader.circuit K d u r b (2*c) (ticks c)).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
      2*(loader Z (index r b q c)).length + 2*head r c) + (g*q)*F.length) := by sorry

theorem exact_error (Z : Request → ℤ) (q b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1))
    (v : Space (p+g*head r c)) (f : Bits (g*head r c)) (x : Space p)
    (hv : run V v = slot (flat p (g*head r c)) f x)
    (y z : Rows g K d r c) (hy : obeys f y) (hz : obeys f z) :
    let C := execute Z p g K d u r b q c V F
    let B : Circuit (g*rowSize K d u r b q c N) := batch Z g K d u r b q c F
    ‖run C (attach v (tailState N b q hu hp y)) - attach v (tailState N b q hu hp z)‖ =
      ‖v‖ * ‖run B (rowState N b q hu hp y) - rowState N b q hu hp z‖ := by sorry

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Act
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual basis simulation and its inverse. The same list handles
dense masks, duplicate unused requests and superpositions. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

def basis (B : ℕ) (q : Requests p m) (u : Source p w k) (x y : ℕ → Bool) :=
  ket (state (header k m p) (half k m w B) (scratch k m p w B) (control q u) x y)
def start (B : ℕ) (q : Requests p m) (u : Source p w k) :=
  basis B q u (input u) (fun _ => false)
def finish (B : ℕ) (q : Requests p m) (u : Source p w k) :=
  basis B q u (remain B q u) (slots B q u)

theorem load (B : ℕ) (q : Requests p m) (u : Source p w k) :
    run (gather k m p w B) (start B q u) = basis B q u (input u) (slots B q u) := by sorry

theorem unload (B : ℕ) (q : Requests p m) (u : Source p w k) :
    run (scatter k m p w B) (basis B q u (slots B q u) (input u)) =
      basis B q u (slots B q u) (remain B q u) := by sorry

theorem action (B : ℕ) (q : Requests p m) (u : Source p w k) :
    run (circuit k m p w B) (start B q u) = finish B q u := by sorry

theorem linear {I : Type*} [Fintype I] (B : ℕ) (q : I → Requests p m)
    (u : I → Source p w k) (c : I → ℂ) :
    let x := ∑ i, c i • start B (q i) (u i)
    let y := ∑ i, c i • finish B (q i) (u i)
    let C := circuit k m p w B
    run C x = y ∧ run (dagger C) y = x := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read little-endian words and test equality with a binary address, using exactly one comparison per bit. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {α : Type} [EffectiveLibraryBits.Data α] {e f : α → Expr} {z i : α → ℕ}

theorem same_eq (E F : Expr) (v : ℕ → Bool) :
    (same E F).test v = decide (E.test v = F.test v) := by sorry

theorem either_eq (E F : Expr) (v : ℕ → Bool) :
    (either E F).test v = (E.test v || F.test v) := by sorry

theorem xor_eq (E F : Expr) (v : ℕ → Bool) :
    (xor E F).test v = (E.test v ^^ F.test v) := by sorry

theorem all_test (m : ℕ) (F : ℕ → Expr) (x : ℕ → Bool) :
    (every m F).test x = true ↔ ∀ i < m, (F i).test x = true := by sorry

def atWord (s m k : ℕ) :=
  every m fun i => same (bit (s+i)) (const (k.testBit i))

theorem word_good (hs : s+m ≤ n) (k : ℕ) : Good n (atWord s m k) := by sorry

theorem word_cost (s m k : ℕ) : (atWord s m k).cost = 1+(17+2)*m := by sorry

theorem word_print {a w : α → ℕ} (ha : Fast a) (hw : Fast w) (hi : Fast i) :
    Printable (fun z => atWord (a z) (w z) (i z)) := by sorry

def Reads (x : ℕ → Bool) (s m k : ℕ) := ∀ i < m, x (s+i) = k.testBit i

theorem word_test {r : ℕ} (h : Reads x s m r) (hr : r < 2^m) (hk : k < 2^m) :
    (atWord s m k).test x = true ↔ r = k := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Execute TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printer for the complete command to row to inverse command gate list. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open PulseRoutePlace (relabel onGate transport_ket transport_apply run_relabel relabel_length)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallCycleControl (tagged)
variable {p N : ℕ} {W S : ℕ → ℕ}

open GridFlagAux (turn pack_turn)
open GridTensorCore (state state_at)
open ShuffleLift (slot slot_block slot_ket slot_run)
open scoped Classical

open Tape (attach attach_at)
open Retained (front)
namespace Cell

open RowMove (Guarded.secure)
open RowMove.Hold (tail label rest)
open RowMove.Matrix (rowSize inputs row batch store)
open DigitalPulse.Edge.Binary.Order (axes inletCount)
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Arithmetic (Request)
open PulseSlot (Slice)
open Fan (Planes bytes)
variable {K q u b d : ℕ} {Z : Request → ℤ}

open RowMove.Matrix (count_fast store_fast loader_uniform)
variable {L D U B Q J : ℕ → ℕ}
variable {F : ∀ z, Circuit (J z+1)}

theorem head_fast (hr : Fast R) (hc : Fast T) :
    Fast (fun z => head (R z) (T z)) := by sorry

theorem width_fast (hZ : Fast Z) (hk : Fast L)
    (hd : Fast (fun z => Nat.clog 2 (D z))) (hu : Fast (fun z => Nat.clog 2 (U z)))
    (hr : Fast R) (hb : Fast B) (hc : Fast T) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hf : Generation.Uniform parameters _ F) :
    Fast (fun z => restSize (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (J z)) := by sorry

theorem generated (hZ : Fast Z) (hs : Fast S) (hg : Fast G) (hg₁ : ∀ z, 1 ≤ G z)
    (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hc : Fast T) (hj : Fast J) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z)
    {V : ∀ z, Circuit (S z+G z*head (R z) (T z))}
    (hv : Generation.Uniform parameters _ V) (hf : Generation.Uniform parameters _ F) :
    let w := fun z => spanAll (S z) (G z) (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (J z)
    let C := fun z => execute Z (S z) (G z) (L z) (D z) (U z) (R z) (B z)
      (Q z) (T z) (V z) (F z)
    Fast w ∧ Generation.Uniform parameters w C ∧
      Generation.Uniform parameters w (fun z => dagger (C z)) := by sorry

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Computing both pass descriptors, total scratch and all input and
output positions directly from the binary sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

variable (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)

include hk hm hp in
theorem header_fast : Fast (fun z => header (K z) (M z) (P z)) := by sorry

include hk hm in
theorem lens_fast : Fast (fun z => lens (K z) (M z)) := by sorry

include hk hw in
theorem letters_fast : Fast (fun z => letters (K z) (W z)) := by sorry

include hk hm hw hr in
theorem packed_fast : Fast (fun z => packed (K z) (M z) (W z) (R z)) := by sorry

include hk hm hw hr in
theorem half_fast : Fast (fun z => half (K z) (M z) (W z) (R z)) := by sorry

include hk hm hp hw hr in
theorem bound_fast : Fast (fun z => bound (K z) (M z) (P z) (W z) (R z)) := by sorry

include hk hm hp hw hr in
theorem scratch_fast : Fast (fun z => scratch (K z) (M z) (P z) (W z) (R z)) := by sorry

include hk hm hp hw hr in
theorem room_fast : Fast (fun z => room (K z) (M z) (P z) (W z) (R z)) := by sorry

include hk hm hp hw hr
theorem load_steps_fast :
    TableRows (fun z => loadSteps (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem store_steps_fast :
    TableRows (fun z => storeSteps (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem load_bits_fast :
    TableBits (fun z => loadBits (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem store_bits_fast :
    TableBits (fun z => storeBits (K z) (M z) (P z) (W z) (R z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unsigned comparison of two buses of computed bits by a ripple comparator. The buses need not be stored in dedicated registers. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

abbrev Bus := ℕ → Expr
structure Bounded (n m : ℕ) (B : Bus) : Prop where
  good : ∀ i < m, Good n (B i)
  fixed : ∀ i < m, (B i).cost = (B 0).cost

def ltRow (s a b : ℕ) (A B : Bus) (i : ℕ) :=
  let r := (s+1)+(a+(b+7))*i
  concatAt a ((A i).rows r) (concatAt b ((B i).rows (r+a))
    (cmpBody (r+a+b) (out r a) (out (r+a) b) (r-1)))

def value (B : Bus) (m : ℕ) (x : ℕ → Bool)  : ℕ :=
  ∑ i ∈ range m, if (B i).test x then 2^i else 0

def less (m : ℕ) (A B : Bus) : Expr :=
  let a := (A 0).cost
  let b := (B 0).cost
  ⟨1+(a+(b+7))*m,fun s => concatAt 1 (fun _ => fixedStep false)
      (tile (a+(b+7)) (ltRow s a b A B)),fun x => decide (value A m x < value B m x)⟩

variable {A B : Bus} {u : ℕ}
theorem lt_safe (ha : Bounded n m A) (hb : Bounded n m B) (hs : n ≤ s) :
    Live (s+1) (((A 0).cost+((B 0).cost+7))*m)
      (tile ((A 0).cost+((B 0).cost+7)) (ltRow s (A 0).cost (B 0).cost A B)) := by sorry

theorem value_lt (B : Bus) (m : ℕ) (x : ℕ → Bool) : value B m x < 2^m := by sorry

theorem value_step (A B : Bus) (k : ℕ) (x : ℕ → Bool) :
    (if (A k).test x = (B k).test x then decide (value A k x < value B k x)
     else (B k).test x) = decide (value A (k+1) x < value B (k+1) x) := by sorry

theorem lt_action (ha : Bounded n m A) (hb : Bounded n m B) (hs : n ≤ s)
    (hx : ∀ i < n, v i = x i) (h₀ : v s = false)
    (hv : Runs (s+1) (((A 0).cost+((B 0).cost+7))*m)
      (tile ((A 0).cost+((B 0).cost+7)) (ltRow s (A 0).cost (B 0).cost A B)) v)
    (hk : k ≤ m) :
    v (s+((A 0).cost+((B 0).cost+7))*k) = decide (value A k x < value B k x) := by sorry

theorem Bounded.less (ha : Bounded n m A) (hb : Bounded n m B) :
    Good n (less m A B) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All non-tensor dimensions of the combined printer are computed from the same request.
This covers both endpoint registers and the two allocation regimes. -/

set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

def population (side : Bool) (z : ℕ) :=
  if side then (Fan.Request.input z).2.1 else (Fan.Request.input z).1

def capacity (z : ℕ) := HaarTail.capacity (rank z) (level z) countPower
def rounds (z : ℕ) := 2*(level z)^HaarFinalParam.degree countPower
def labels (side : Bool) (z : ℕ) := 2 ^ widthN (population side z + slots z)
def alphabet (z : ℕ) := 2 ^ (Nat.clog 2 (rank z)+1)

theorem population_fast (side : Bool) : Fast (population side) := by sorry

theorem rounds_fast : Fast rounds := by sorry

theorem capacity_fast : Fast capacity := by sorry

theorem rounds_eq (z : ℕ) :
    DigitalPulse.repeats (level z) (HaarFinalParam.degree countPower) = rounds z := by sorry

theorem rounds_pos (z : ℕ) : 1 ≤ rounds z := by sorry

theorem labels_fast (side : Bool) : Fast (fun z => Nat.clog 2 (labels side z)) := by sorry

theorem alphabet_fast : Fast (fun z => Nat.clog 2 (alphabet z)) := by sorry

theorem ample (z : ℕ) : 2*rank z ≤ alphabet z := by sorry

theorem nonempty (z : ℕ) : 0 < alphabet z := by sorry

def base (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  carry (lead A C a dual z) (slots z) (bitsPerRow A a z+planesPerRow A a z)

theorem base_fast (A C a : ℝ) (dual : Bool) : Fast (base A C a dual) := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One reversible generator for all sizes and all masks. Neither a
sorting permutation nor a list of occupied groups is advice to the printer. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupFlat
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM SmallUniform
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open NandCompiler (ket)
open PulseRoutePlace (relabel transport_ket transport_apply run_relabel relabel_length)
open scoped Classical
variable {p m n i s t : ℕ} {x y z e : ℕ → Bool}
variable {S N T : ℕ → ℕ}

open RoutingRecord (Word)
open PulseRoute (Source mask position num index cells body back spill widthN)
open PulseSparse (Requests key codeQ stop)
open RankScan (values)
variable {k w B a b : ℕ} {X Y A : DataBank} {q : Requests p m} {u : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank} {v : ℕ → Bool}

variable (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)

include hk hm hp hw hr

theorem gather_uniform :
    Generation.Uniform parameters _ (fun z => gather (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem scatter_uniform :
    Generation.Uniform parameters _ (fun z => scatter (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem generated :
    let W₀ := fun z => room (K z) (M z) (P z) (W z) (R z)
    let U := fun z => circuit (K z) (M z) (P z) (W z) (R z)
    Fast W₀ ∧ Generation.Uniform parameters W₀ U ∧
    Generation.Uniform parameters W₀ (fun z => dagger (U z)) ∧
    ∀ z, let k := K z
    let m := M z
    let p := P z
    let w := W z
    let B := R z
    (U z).length ≤ 2*(12*scratch k m p w B+(half k m w B+1)) ∧
    ∀ (I : Type) [Fintype I] (q : I → Requests p m) (u : I → Source p w k) (c : I → ℂ),
      let x := ∑ i, c i • start B (q i) (u i)
      let y := ∑ i, c i • finish B (q i) (u i)
      run (U z) x = y ∧ run (dagger (U z)) y = x := by sorry

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Fetch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Multiplex signed Hamiltonian bits by both word addresses, in the exact row-major matrix order used by the pulse loader. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {a y z : ℕ}

def entryBit (b p i j : ℕ) (im : Bool) (k : ℕ) :=
  k + p*(j + b*i + (b*b)*im.toNat)

def packed (H : Block b p) (x : ℕ → Bool) :=
  ∀ i : Fin (Binary.result b p), x i.val = Binary.matrix H i

theorem address_val (im : Bool) (i j : Fin b) (k : Fin p) :
    (finProdFinEquiv (Binary.component b im i j,k)).val = entryBit b p i.val j.val im k.val := by sorry

theorem packed.read {H : Block b p} (h : packed H x) (im : Bool) (i j : Fin b) (k : Fin p) :
    x (entryBit b p i.val j.val im k.val) = (part H i j im).getLsbD k.val := by sorry

def componentTest (b p z i j k : ℕ) : Expr :=
  either (meet (bit z) (bit (entryBit b p i j true k)))
    (meet (neg (bit z)) (bit (entryBit b p i j false k)))

def fetch (b p m y a z k : ℕ) :=
  someOf b fun i => meet (atWord y m i) (someOf b fun j =>
    meet (atWord a m j) (componentTest b p z i j k))

theorem component_good (hp : Binary.result b p ≤ n) (hz : z < n)
    (i j : Fin b) (k : Fin p) : Good n (componentTest b p z i.val j.val k.val) := by sorry

theorem component_cost (b p z i j k : ℕ) : (componentTest b p z i j k).cost = 18 := by sorry

theorem meet_cost (E F : Expr) : (meet E F).cost = E.cost+(F.cost+2) := by sorry

theorem some_cost (m : ℕ) (F : ℕ → Expr) :
    (someOf m F).cost = 1+((F 0).cost+1+2)*m+1 := by sorry

theorem fetch_cost (b p m y a z k : ℕ) :
    (fetch b p m y a z k).cost = 1+(1+(17+2)*m+(1+(1+(17+2)*m+(18+2)+1+2)*b+1+2)+1+2)*b+1 := by sorry

theorem fetch_good (hp : Binary.result b p ≤ n) (hz : z < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) (hk : k < p) : Good n (fetch b p m y a z k) := by sorry

theorem component_test {H : Block b p} (h : packed H x) (z : ℕ)
    (i j : Fin b) (k : Fin p) :
    (componentTest b p z i.val j.val k.val).test x = (part H i j (x z)).getLsbD k.val := by sorry

theorem fetch_test {H : Block b p} (h : packed H x) (z : ℕ) {i j : Fin b}
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val) (k : Fin p) :
    (fetch b p (Nat.clog 2 b) y a z k.val).test x = (part H i j (x z)).getLsbD k.val := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward and inverse machine on a single binary index and the supplied tensor stream. -/

set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

variable {N : ℕ}

def countWires (A C a : ℝ) (dual side : Bool) (z N : ℕ) :=
  spanAll (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (rounds z) (depth A a z) N

def circuit (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    Circuit (countWires A C a dual side z N) :=
  Cell.execute Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (rounds z) (depth A a z) (drive A C a dual V z) F

theorem program {V : ∀ x, Circuit (Port.size A C a dual x)} (side : Bool)
    (hZ : Fast Z) (hm : Fast M)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V)
    (hf : Generation.Uniform parameters _ F) :
    let w := fun z => countWires A C a dual side z (M z)
    let U := fun z => circuit Z A C a dual side V z (F z)
    Fast w ∧ Generation.Uniform parameters w U ∧
      Generation.Uniform parameters w (fun z => dagger (U z)) := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Compare TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform arithmetic on addresses for the two-word comparator and both real and imaginary memory lookups. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {α : Type} [EffectiveLibraryBits.Data α] {e f : α → Expr} {z i : α → ℕ}

def Readable (A : α → Bus) := ∀ {k : α → ℕ}, Fast k → Printable (fun z => A z (k z))

theorem Readable.less {A B : α → Bus} (ha : Readable A) (hb : Readable B) (hz : Fast z) :
    Printable (fun t => less (z t) (A t) (B t)) := by sorry

theorem print_entry {B P I J : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hi : Fast I) (hj : Fast J) (im : Bool) (hk : Fast i) :
    Fast (fun z => entryBit (B z) (P z) (I z) (J z) im (i z)) := by sorry

theorem print_component {B P I J : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hz : Fast z) (hi : Fast I) (hj : Fast J) (hk : Fast i) :
    Printable (fun t => componentTest (B t) (P t) (z t) (I t) (J t) (i t)) := by sorry

theorem read_matrix {B P M Y A : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hm : Fast M) (hy : Fast Y) (ha : Fast A) (hz : Fast z) :
    Readable (fun t => fetch (B t) (P t) (M t) (Y t) (A t) (z t)) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Turn a physical pulse address into a data operation, with the real clock crossing
the signed-time boundary and controlling all copies of the tensor algorithm. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank (All.Position All.address)
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Active

def agree (v : Header c) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c) :=
  ∀ j, (x j).control.1.2 = lift v ∧ (x j).control.2 = b j

theorem obeys (v : Header c) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c)
    (h : agree v b x) : Cell.obeys (data (lift v) (arrays b)) x := by sorry

abbrev offset (m n g r c : ℕ) :=
  carry (pre m n g c (bytes r (2*c))) g (span c+bytes r (2*c))

def input (m n g r c : ℕ) (b : Fin g → Planes r (2*c)) (x : Space (m+n*span c)) :=
  inlet (m:=m) (n:=n) g c (bytes r (2*c)) (arrays b) x

def runAt (Z : Request → ℤ) (m n g K D u r B q c : ℕ) (hg : 1 ≤ g) (i : Fin n)
    (V : Circuit (m+n*span c)) (F : Circuit (N+1)) :=
  Cell.execute Z (offset m n g r c) g K D u r B q c
    (board (m:=m) c (bytes r (2*c)) hg i V) F

theorem applied (Z : Request → ℤ) (B q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (hg : 1 ≤ g) (i : Fin n) (V : Circuit (m+n*span c)) (F : Circuit (N+1))
    (z : Bits (n*span c)) (v : Header c) (b : Fin g → Planes r (2*c))
    (h : read (rows n (span c)) z i = code v)
    (X : Space (m+n*span c)) (x : Space m) (hv : run V X = slot (flat m (n*span c)) z x)
    (y w : Rows g K D r c) (hy : agree v b y) (hw : agree v b w) :
    let t := input m n g r c b X
    let C := runAt Z m n g K D u r B q c hg i V F
    let P : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (attach t (tailState N B q hu hp y)) - attach t (tailState N B q hu hp w)‖ =
      ‖t‖ * ‖run P (rowState N B q hu hp y) - rowState N B q hu hp w‖ := by sorry

end Active
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Decision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete signed threshold test on the multiplexed word and the random sample. This includes the two's-complement lower endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {α : Type} [EffectiveLibraryBits.Data α] {e f : α → Expr} {z i : α → ℕ}

theorem value_binary {B : Bus} (h : ∀ i < m, (B i).test x = k.testBit i) :
    value B m x = k % 2^m := by sorry

def bus (s : ℕ) : Bus := fun i => bit (s+i)
def known (k : ℕ) : Bus := fun i => const (k.testBit i)

theorem bus_good (h : s+m ≤ n) : Bounded n m (bus s) := by sorry

theorem known_good (k : ℕ) : Bounded n m (known k) := by sorry

theorem bus_value (h : Reads x s m k) (hk : k < 2^m) : value (bus s) m x = k := by sorry

theorem bus_print (hi : Fast i) : Readable (fun t => bus (i t)) := by sorry

theorem known_print (hi : Fast i) : Readable (fun t => known (i t)) := by sorry

variable {a y r : ℕ}
theorem fetched_good (hp : Binary.result b p ≤ n) (hz : r < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) : Bounded n p (fetch b p m y a r) := by sorry

def check (b p m y a r s : ℕ) :=
  let D := fetch b p m y a r
  xor (less p (bus s) D) (D (p-1))

theorem check_good (hp : Binary.result b p ≤ n) (hz : r < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) (hs : s+p ≤ n) (hp' : 0 < p) :
    Good n (check b p m y a r s) := by sorry

theorem check_print {B P M Y A S : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hm : Fast M) (hy : Fast Y) (ha : Fast A) (hz : Fast z) (hs : Fast S) :
    Printable (fun t => check (B t) (P t) (M t) (Y t) (A t) (z t) (S t)) := by sorry

theorem check_action {H : Block b p} (h : packed H x) (r : ℕ) {i j : Fin b}
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val)
    {u : Fin (2^p)} (hu : Reads x s p u.val) (hp : 0 < p) :
    (check b p (Nat.clog 2 b) y a r s).test x = passed (part H i j (x r)) u := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end
