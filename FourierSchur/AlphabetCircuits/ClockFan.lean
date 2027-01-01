import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.AlphabetCircuits.RankScan
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.AlphabetCircuits.GridSurround

-- Original Alphabet Clock Fan
section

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
    Fan.output z (bundle b) i = data v b := by
  apply (read (rows g (span c+r))).injective
  funext j
  rw [Fan.output_at,data_at,h,bundle,Equiv.apply_symm_apply]
  rfl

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
      sent v b (Fan.held z (bundle b) y) := by
  unfold board inlet
  apply action
  have g' := Fan.launched (m:=m) (n:=n) (g:=g) (h:=span c) (r:=r) hg
    (by unfold span; omega) i V z (bundle b) x y hv
  rw [Fan.sent,received z b i v h] at g'
  exact g'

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
      header dual q (clockWord (ticks τ) z) := by
  unfold Fan.command Port.values
  dsimp only
  rw [header_clock,(hs t h u i).2.1]

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Algorithm
section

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
    Trace (dagger T) (Echo.Local.trigger T) 1 ∧ Trace (Echo.Local.selected T) (Echo.Local.trigger T) 1 := by
  constructor
  · exact .join (.atWires (Control.flat (N+N) 1) (.atWires (GridFlagAux.turn (Control.flat N N)) .call))
      (Guard.primitive _ _)
  · exact .join (Guard.primitive _ _) .call

theorem local_multiplied {A : ℝ} {T : Circuit N} {F : Circuit (N+N+1)}
    (ht : (T.length:ℝ) ≤ A) (hf : F.length ≤ 30*T.length) (g q : ℕ) :
    g*q*F.length ≤ 30*g*q*⌈A⌉₊ := by
  have hs := Nat.cast_le.mp (ht.trans (Nat.le_ceil _))
  exact (Nat.mul_le_mul_left (g*q) (hf.trans (Nat.mul_le_mul_left _ hs))).trans_eq (by ring)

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
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,H⟩ := Echo.cells hσ hA hc
  refine ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨N,hw,T,hpre,hT,hsol,hctrl,hR,hsize,ht₀,_,hpad,_,hcell⟩ :=
    H K g r b q L hrb hb hK hr' hq hL hL' he hq'
  let X := ordered (tensor b d) hw T
  let R := Echo.Local.trigger X
  let pre := loader Z (index r b q d)
  let U := device K b (inletCount r d) q pre R
  let E₀ := cellOrder K r b d
  let logicalU := logical E₀ hpad U
  have hu := physical_room E₀.symm hpad
  have hmark : Trace U logicalU 1 := Trace.permute _ (Trace.call (T:=U))
  obtain ⟨M,e,C,hV,tu,hv⟩ :=
    physical_marks hg hr hk hl hrb hb hu logicalU hcell hmark dual y ht (Real.exp_pos _).le
  rw [Nat.mul_one] at tu
  have tv : Trace R C (g*q) := substitute ht₀ tu
  have hcost : C.length ≤ Edge.overhead K k l p w b q d y + g*q*R.length := by
    have ht' : logicalU.length = U.length := Binary.Order.ordered_length E₀.symm hpad U
    rw [ht'] at hV
    rw [hg]
    exact hV.trans (aux_charge K k l p w b q d y (by rw [← hr]; exact hpre))
  have hlit := local_marks X
  have tl := substitute hlit.1 tv
  have tr := substitute hlit.2 tv
  rw [Nat.mul_one] at tl tr
  have trev := Guard.inverted tl
  rw [TMAdjoint.involutive] at trev
  refine ⟨N,hw,T,hT,hsol,hctrl,hR,hpre,hsize,M,e,C,tu,Guard.inverted tu,
    tv,Guard.inverted tv,tl,trev,tr,Guard.unmarked tv hcost,
    hcost.trans (Nat.add_le_add_left (local_multiplied hT hR g q) _),dagger_cost C,?_⟩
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

-- Original Alphabet Clock Matrix
section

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
      join (bits (header dual q (clockWord (ticks τ) z))) (arrays b j) := by
  intro τ y q z D
  rw [data_at,long_clock hs]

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
    read (rows g (span (ticks τ)+bytes r κ)) D j = RowMove.Hold.label (axes r κ) R :=
  signal hs t h u i (samples b) j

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
    run (board (m:=m) c (bytes r κ) hg J V) X = Y := by
  dsimp only
  exact display (m:=Commands.size A C a dual (k,l,L,d,j))
    (n:=Tape.index A C a dual (k,l,L,d,j)) (c:=Tape.depth A a (k,l,L,d,j))
    hg (All.address h u i) V
    (Port.snapshot A C a dual (k,l,L,d,j) t s) (arrays b)
    (Fan.command A C a dual (k,l,L,d,j) s t h u i) (Port.header_at hr t h u i)
    (Fan.raw A C a dual hj t v) (Fan.base A C a dual flip hL hj s t v) (hv t v)

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Families
section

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
    Fast (fun i => index (R i) (B i) (Q i) (D i)) := by
  have hr' := nat_sub.comp (hr.pair (fast_const 1))
  have hq' := nat_sub.comp (hq.pair (fast_const 1))
  have hj := TMPair.pair.comp ((TMPair.pair.comp (hr'.pair hq')).pair hd)
  exact TMPair.pair.comp (hj.pair (nat_sub.comp (hb.pair (nprod (fast_const 2) hr))))

theorem inlet_fast (hr : Fast R) (hd : Fast D) :
    Fast (fun i => inletCount (R i) (D i)) := by
  have hw := nprod (fast_const 2) hd
  have ht := nplus hw (fast_const 4)
  exact nplus (nplus (fast_const 5) (nplus ht (fast_const 2)))
    (nprod (nprod (fast_const 2) (nprod (fast_const 2) (nprod hr hr))) hw)

theorem loader_fast (hZ : Fast Z) (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let H := fun t => (shape (i t)).total
    Fast H ∧ Uniform parameters H (fun t => loader Z (i t)) :=
  ⟨Binary.Requests.sizes.total.comp (key_fast hr hb hq hd),
    uniform_reindex (Binary.Requests.uniform hZ) (key_fast hr hb hq hd)⟩

theorem print_cells (hZ : Fast Z) (hk : Fast K') (hr : Fast R) (hb : Fast B)
    (hq : Fast Q) (hd : Fast D) (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W)
    (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let a := fun t => inletCount (R t) (D t)
    let H := fun t => (shape (i t)).total
    let m := fun t => Guard.room (K' t+B t^2) (Guard.span (a t) (H t) (W t+W t))
    let U := fun t => Guard.device (K' t) (B t) (a t) (Q t) (loader Z (i t)) (trigger (C t))
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by
  obtain ⟨hs,hp⟩ := loader_fast hZ hr hb hq hd
  exact Guard.device_uniform hk hb (inlet_fast hr hd) hs (nplus hw hw) hq hq₁ hp
    (Local.uniform_trigger hc)

theorem print_grouped (hZ : Fast Z) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hd : Fast D)
    (hq₁ : ∀ t, 1 ≤ Q t) (hw : Fast W) (hc : Uniform parameters W C) :
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let a := fun t => inletCount (R t) (D t)
    let H := fun t => (shape (i t)).total
    let m := fun t => G t * Guard.room (K' t+B t^2) (Guard.span (a t) (H t) (W t+W t))
    let U := fun t => Guard.grouped (G t) (K' t) (B t) 1
      (Guard.selected (a t) (Q t) (loader Z (i t)) (trigger (C t)))
    Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by
  obtain ⟨hs,hp⟩ := loader_fast hZ hr hb hq hd
  exact Guard.full_groups_uniform hg hg₁ hk hb (inlet_fast hr hd) hs (nplus hw hw) hq hq₁ hp
    (Local.uniform_trigger hc)

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Printer
section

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

theorem lead_fast (A C a : ℝ) (dual : Bool) : Fast (lead A C a dual) :=
  fadd (fadd (prefix_fast A C a dual) (fmul (count_fast A C a dual) (bits_fast A a)))
    (fmul slots_fast (planes_fast A a))

theorem total_fast (A C a : ℝ) (dual : Bool) : Fast (total A C a dual) :=
  fadd (fadd (fadd (lead_fast A C a dual) (fmul slots_fast (fadd (bits_fast A a) (planes_fast A a))))
    (fast_const 1)) (fmul slots_fast (fadd (span_long (depth_fast A a)) (planes_fast A a)))

def drive (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z : ℕ) : Circuit (total A C a dual z) :=
  board (m:=prefixSize A C a dual z) (depth A a z) (planesPerRow A a z) (slots_pos z)
    (Fan.Request.address A C a dual z) (V (Fan.Request.input z))

theorem printer {V : ∀ x, Circuit (Port.size A C a dual x)}
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (drive A C a dual V) :=
  launch_uniform (lead_fast A C a dual) slots_fast (depth_fast A a) (planes_fast A a)
    slots_pos (V:=Fan.Request.controller A C a dual V) (controller_uniform hv)

theorem length_eq (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (drive A C a dual V z).length = (V (Fan.Request.input z)).length +
      slots z*(bitsPerRow A a z+planesPerRow A a z) +
      slots z*(span (ticks (depth A a z))+planesPerRow A a z) := by
  have h := length (m:=lead A C a dual z) (c:=depth A a z) (r:=planesPerRow A a z)
    (slots_pos z) (controller A C a dual V z)
  have g := controller_length V z
  exact h.trans (congrArg (· + slots z*(span (ticks (depth A a z))+planesPerRow A a z)) g)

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
          (V x).length + (dagger (V x)).length ≤ K * P.eval x.2.2.1 := by
  obtain ⟨P,V,hV,hv⟩ := at_input A C a dual flip
  exact ⟨P,V,hV,printer hV,TMAdjoint.uniform_dagger (printer hV),hv⟩

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Rows
section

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
        2*SmallCycleControl.price (K' t+B t^2) + 2*(P t).length + Q t*(30*(C t).length) := by
  intro i a H P F m V
  obtain ⟨hs,hp⟩ := loader_fast hZ hr hb hq hd
  have hκ := nprod (fast_const 2) hd
  obtain ⟨hm,hv,hi⟩ := Guarded.uniform hk hd' hu' hr hb hκ (nplus hκ (fast_const 4))
    (inlet_fast hr hd) hs (nplus hw hw) hq hq₁ hp (Local.uniform_trigger hc)
  refine ⟨hm,hv,hi,?_⟩
  intro t
  have ht : Trace (F t) (V t) (Q t) := Guarded.trace _ _ _ _ _ _ _ _ _ _ _
  have hx := Scanned.local_marks (C t)
  have ha := Scanned.substitute hx.1 ht
  have hb' := Scanned.substitute hx.2 ht
  rw [Nat.mul_one] at ha hb'
  have hdg := Guard.inverted ha
  rw [TMAdjoint.involutive] at hdg
  refine ⟨ht,Guard.inverted ht,ha,hdg,hb',?_⟩
  exact (Guarded.cost _ _ _ _ _ _ _ _ _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Local.trigger_bound (C t)).2) _)

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Budget
section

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

theorem extra (c g r : ℕ) : g*(span (ticks c)+r) ≤ 2*(g*(span c+r)) := by
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by unfold DigitalPulse.Edge.ticks span; omega)

theorem account {m v w b K p t : ℕ}
    (h : m+m ≤ K*p) (hv : v ≤ K*t) (hw : w ≤ 2*v) (he : b = m+v+w) :
    b+b ≤ K*(p+6*t) := by
  rw [Nat.mul_add,Nat.mul_left_comm K 6]
  omega

def polynomial (A a : ℝ) (P : Polynomial ℕ) := P + 6*costPoly A a

theorem budget {P : Polynomial ℕ} (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (h : (V (Fan.Request.input z)).length + (dagger (V (Fan.Request.input z))).length ≤
      limit z*P.eval (Fan.Request.input z).2.2.1) :
    let W := drive A C a dual V z
    W.length + (dagger W).length ≤ limit z * (polynomial A a P).eval (Fan.Request.input z).2.2.1 := by
  intro W
  have hl := level_eq z ((by decide : 1 ≤ 240).trans hL)
  have hh := Fan.Request.budget A a z (hl.symm ▸ hL)
  rw [hl] at hh
  rw [dagger_cost] at h ⊢
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact account h hh (extra (depth A a z) (slots z) (planesPerRow A a z)) (length_eq V z)

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Secure
section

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
            (fun j => run (OriginalAlphabet.RowMove.Matrix.row Z (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)) (x j)) := by
  intro i P F m V M
  let a := fun t => inletCount (R t) (D t)
  obtain ⟨hm,hv,hi⟩ :=
    Matrix.generated hZ hg hg₁ hk hd' hu' hr hb hd (nplus hw hw) hq hq₁ (Local.uniform_trigger hc)
  refine ⟨hm,hv,hi,?_⟩
  intro t
  have ht : Trace (F t) (V t) (G t*Q t) :=
    Guarded.calls (G t) (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t)) (a t)
      (Q t) (P t) (F t)
  have hx := Scanned.local_marks (C t)
  have ha := Scanned.substitute hx.1 ht
  have hb' := Scanned.substitute hx.2 ht
  rw [Nat.mul_one] at ha hb'
  have hdg := Guard.inverted ha
  rw [TMAdjoint.involutive] at hdg
  exact ⟨ht,Guard.inverted ht,ha,hdg,hb',(Local.trigger_bound (C t)).2,
    Guarded.total_length (G t) (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t)) (a t)
      (Q t) (P t) (F t),
    Guarded.run_groups (G t) (K' t) (D' t) (U' t) (R t) (B t) (2*D t) (ticks (D t)) (a t)
      (Q t) (P t) (F t)⟩

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Rewire
section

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
    place (layout e) C = relabel e C := by
  unfold place relabel
  refine List.map_congr_left ?_
  intro g _
  have hw : nest (layout e) g.wires = g.wires.trans e := by
    apply Equiv.ext
    intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change nest (layout e) g.wires (.inr (Fin.castAdd 0 i)) = _
      have h : finSumFinEquiv.symm (Fin.castAdd 0 i) = (.inl i : Fin g.inactive ⊕ Fin 0) :=
        finSumFinEquiv.symm_apply_apply (.inl i)
      simp only [nest,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,h]
      rfl
  unfold placeGate onGate
  rw [hw]
  rfl

theorem uniform {C : ∀ i, Circuit (M i)}
    (e : ∀ i, Fin (M i) ≃ Fin (W i)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2)) (he : ∀ z i, f z i.val = (e z i).val)
    (hw : Fast W) (h : Generation.Uniform parameters M C) :
    Generation.Uniform parameters W (fun i => relabel (e i) (C i)) := by
  have hr := Rewire.uniform (M:=W) h (fun i => layout (e i)) id
    (SmallUniform.binary_k _) W hw (fun _ => rfl) f hf he
  simp only [place_eq] at hr
  exact hr

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Installed
section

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
    (hp : realized Z K g q d hr hb cost δ ε) : deployed Z K g q d hr hb cost δ ε := by
  obtain ⟨N,hw,C,hp',hc,hs,_,hf,_,_,_,h,_,he⟩ := hp
  let T := ordered (tensor b d) hw C
  let F := trigger T
  have htwin : ((twin T).length:ℝ) ≤ 2*cost := by
    unfold T
    rw [twin_length,ordered_length,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have ht := Guard.device_cost K b (inletCount (2^w) d) q hp' htwin
    ((Local.trigger_cost T).trans (Nat.mul_le_mul_right _ (by decide : 15 ≤ 22)))
  refine ⟨N,hw,C,h,hc,hs,he,hf,?_⟩
  intro k m l u S V U X
  have hv := OriginalAlphabet.RowMove.Matrix.trace Z K l u (2^w) b q d F
  have hx := Guarded.calls g K l u (2^w) b (2*d) (ticks d) (inletCount (2^w) d) q
    (loader Z (index (2^w) b q d)) F
  have ha := Scanned.substitute (Scanned.local_marks T).1 hx
  have hb' := Scanned.substitute (Scanned.local_marks T).2 hx
  rw [Nat.mul_one] at ha hb'
  have hdg := inverted ha
  rw [TMAdjoint.involutive] at hdg
  exact ⟨Matrix.slot Z F h hr hb k m _ S,Matrix.isolated Z F K l u (2^w) b q d S,
    Matrix.bound Z l u F ht,hv,inverted hv,hx,inverted hx,ha,hdg,hb'⟩

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Merge
section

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
    merge g m n (rows g (m+n) ⟨j,left m n i⟩) = left _ _ (rows g m ⟨j,i⟩) := by
  change merge g m n (finProdFinEquiv (j,left m n i)) = _
  simp only [merge,left,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]
  rfl

theorem last (m : ℕ) (j : Fin g) (i : Fin n) :
    merge g m n (rows g (m+n) ⟨j,right m n i⟩) = right _ _ (rows g n ⟨j,i⟩) := by
  change merge g m n (finProdFinEquiv (j,right m n i)) = _
  simp only [merge,right,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]
  rfl

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Endpoint
section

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
        (Real.exp (-(A+1+c+2)*L)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,h⟩ := cells hσ hA hc
  exact ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,
    fun K g w b q L hrb hb hK hq hL hu he hq' =>
    install (h K g (2^w) b q L hrb hb hK (by positivity) hq hL hu he hq')⟩

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Merge TM
section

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
    addr g m n i.val = (merge g m n i).val := by
  obtain ⟨⟨j,t⟩,rfl⟩ := (rows g (m+n)).surjective i
  have hm : (rows g (m+n) ⟨j,t⟩).val % (m+n) = t.val := by
    change (t.val+(m+n)*j.val) % (m+n) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  rw [addr,Select.rows_div,hm]
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ _).surjective t
  cases i with
  | inl i =>
    change (if i.val < m then i.val+m*j.val else _) =
      (merge g m n (rows g (m+n) ⟨j,left m n i⟩)).val
    rw [first,if_pos i.isLt]
    rfl
  | inr i =>
    change (if m+i.val < m then _ else g*m+((m+i.val-m)+n*j.val)) =
      (merge g m n (rows g (m+n) ⟨j,right m n i⟩)).val
    rw [last,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl

theorem addr_fast (hg : Fast G) (hm : Fast M) (hn : Fast W) :
    Fast (fun z : ℕ × ℕ => addr (G z.1) (M z.1) (W z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have h₁ := hm.comp h.fst
  have h₂ := hn.comp h.fst
  have hu := fmod h.snd (fadd h₁ h₂)
  have hj := fdiv h.snd (fadd h₁ h₂)
  exact A2TM.choose (nat_lt.comp (hu.pair h₁)) (fadd hu (fmul h₁ hj))
    (fadd (fmul (hg.comp h.fst) h₁) (fadd (RawShuffle.difference hu h₁) (fmul h₂ hj)))

def split (g m n : ℕ) (h : p = m+n) : Fin (g*p) ≃ Fin (g*m+g*n) :=
  (finCongr (congrArg (g*·) h)).trans (merge g m n)

theorem split_val (g m n : ℕ) (h : p = m+n) (i : Fin (g*p)) :
    addr g m n i.val = (split g m n h i).val := addr_eq g m n (Fin.cast (congrArg (g*·) h) i)

theorem generated (hg : Fast G) (hm : Fast M) (hn : Fast W) (h : ∀ i, S i = M i + W i)
    {V : ∀ i, Circuit (G i * S i)} (hc : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun i => G i*M i+G i*W i)
      (fun i => relabel (split (G i) (M i) (W i) (h i)) (V i)) :=
  uniform (fun i => split (G i) (M i) (W i) (h i)) (fun i => addr (G i) (M i) (W i))
    (addr_fast hg hm hn) (fun i => split_val _ _ _ (h i)) (fadd (fmul hg hm) (fmul hg hn)) hc

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Signed
section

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
    (∑ r : Fin m, threshold k r.val) = k := by
  rw [Fin.sum_univ_eq_sum_range (threshold k)]
  have h : ∀ i ∈ range m, i ∉ range k → threshold k i = 0 := by
    intro i _ hi
    simp [threshold,show ¬ i < k from fun he => hi (Finset.mem_range.mpr he)]
  rw [← Finset.sum_subset (Finset.range_mono hk) h]
  calc
    _ = ∑ _ ∈ range k, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      exact fun i hi => if_pos (Finset.mem_range.mp hi)
    _ = _ := by simp

def passed (x : BitVec p) (r : Fin (2^p)) := decide (r.val < x.toNat) ^^ x.msb

def sign (s : Bool) : ℂ := if s then -1 else 1

def take (x : BitVec p) (r : Fin (2^p)) : ℂ :=
  if passed x r then sign x.msb else 0

theorem take_eq (x : BitVec p) (r : Fin (2^p)) :
    take x r = threshold x.toNat r.val - if x.msb then 1 else 0 := by
  cases h : x.msb <;> by_cases hr : r.val < x.toNat <;> simp [take,passed,threshold,sign,h,hr]

theorem sum_take (x : BitVec p) : (∑ r, take x r) = (x.toInt:ℂ) := by
  simp only [take_eq,Finset.sum_sub_distrib,sum_threshold x.isLt.le,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,BitVec.toInt_eq_toNat_cond,
    BitVec.msb_eq_true_iff_two_mul_ge]
  split_ifs <;> first | omega | (push_cast; ring)

def part (H : Block b p) (i j : Fin b) (z : Bool) :=
  if z then H.2 i j else H.1 i j

def phase (z : Bool) : ℂ := if z then -1 else Complex.I

def scalar (H : Block b p) (i j : Fin b) (z : Bool) (r : Fin (2^p)) :=
  phase z * take (part H i j z) r

theorem sum_complex (H : Block b p) (i j : Fin b) :
    (∑ z : Bool, ∑ r, scalar H i j z r) =
      Complex.I * ShearGatesDigits.complexInteger (H.1 i j).toInt (H.2 i j).toInt := by
  simp only [scalar,← Finset.mul_sum,sum_take,Fintype.sum_bool,phase,part,
    ShearGatesDigits.complexInteger,if_false,if_true,Bool.false_eq_true]
  linear_combination -((H.2 i j).toInt:ℂ) * Complex.I_sq

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Tensor
section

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
    tagged z v (join x y) = if x = z then v y else 0 := by
  change slot (turn (flat m n)) z v (pack (flat m n) y x) = _
  rw [← pack_turn,← split_pack,slot_block]
  split <;> rfl

theorem joined (x : Bits (g*m)) (y : Bits (g*n)) (j : Fin g) :
    read (rows g (m+n)) (join x y ∘ merge g m n) j =
      join (read (rows g m) x j) (read (rows g n) y j) := by
  apply bits_ext
  · intro i
    rw [read_at,Function.comp_apply,first,join_left,join_left,read_at]
  · intro i
    rw [read_at,Function.comp_apply,last,join_right,join_right,read_at]

theorem tensor (x : Bits (g*m)) (y : Fin g → Space n) :
    PulseRoutePlace.transport (merge g m n)
      (state (rows g (m+n)) (fun j => tagged (read (rows g m) x j) (y j))) =
    tagged x (state (rows g n) y) := by
  apply PiLp.ext
  intro i
  obtain ⟨u,v,rfl⟩ := UniformDigitCoin.join_surj i
  rw [transport_apply,state_at,tag_at,state_at]
  simp only [joined,tag_at]
  by_cases h : u = x
  · subst u
    simp
  rw [if_neg h]
  have hne : ¬ ∀ j, read (rows g m) u j = read (rows g m) x j :=
    fun he => h ((read (rows g m)).injective (funext he))
  obtain ⟨j,hj⟩ := not_forall.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Flat
section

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
    state s n t e x y ((straightBank (s+n) n t).input i) = front s n e x i.val := by
  change cell s n e x y i.val = _
  rw [cell,if_pos (Nat.lt_succ_of_lt i.isLt)]

theorem at_end (s n t : ℕ) (e x y : ℕ → Bool) (i : Fin (n+1)) :
    state s n t e x y (flatOut (s+n) n t i) = get n y i.val := by
  change cell s n e x y (s+n+1+i.val) = _
  rw [cell,if_neg (by omega),Nat.add_sub_cancel_left]

theorem clean (s n t : ℕ) (e x y : ℕ → Bool) :
    NandCompiler.ZeroOn (flatTemp (s+n) n t) (state s n t e x y) := by
  intro i
  change cell s n e x y (s+n+1+(n+1)+i.val) = _
  rw [cell,if_neg (by omega),get,if_neg (by omega)]

theorem agree (s n t : ℕ) (e x y z : ℕ → Bool) (i : Fin (width s n t))
    (h : ∀ j, flatOut (s+n) n t j ≠ i) :
    state s n t e x y i = state s n t e x z i := by
  have hh : ¬ (s+n+1 ≤ i.val ∧ i.val < s+n+1+(n+1)) := by
    intro hi
    apply h ⟨i.val-(s+n+1),by omega⟩
    exact Fin.ext (Nat.add_sub_of_le hi.1)
  unfold state cell get
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega)]

theorem emit {r : ℕ → Step} {o : ℕ → ℕ} (hl : Live (s+n) t r) (ho : Results (s+n) n t o)
    (e x y z : ℕ → Bool)
    (he : ∀ v, (∀ i < s+n, v i = front s n e x i) → Runs (s+n) t r v →
      ∀ j ≤ n, (get n y j ^^ v (o j)) = get n z j) :
    run (emitFlat hl ho) (ket (state s n t e x y)) = ket (state s n t e x z) := by
  obtain ⟨v,hv,hr⟩ := SmallUniform.execute hl (front s n e x)
  obtain ⟨w,hw,hf,hg⟩ := flat_run hl ho (state s n t e x y) v
    (fun i => (at_front _ _ _ _ _ _ i).trans (hv _ i.isLt).symm) (clean _ _ _ _ _ _) hr
  rw [hw]
  apply congrArg ket
  funext i
  by_cases hi : ∃ j, flatOut (s+n) n t j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [hf,at_end,at_end]
    exact he v hv hr _ (Nat.le_of_lt_succ j.isLt)
  have hx : ∀ j, flatOut (s+n) n t j ≠ i := not_exists.mp hi
  exact (hg i hx).trans (agree _ _ _ _ _ _ _ i hx)

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Kernel
section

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

theorem positive (b : ℕ) : 0 < addresses b := by unfold addresses; positivity
theorem chunks_pos (b : ℕ) : 0 < chunks b := Nat.mul_pos (by decide) (positive b)
theorem address_bound (b : ℕ) : b ≤ addresses b := Nat.le_pow_clog (by decide) b

def address (i : Fin b) : Fin (addresses b) := ⟨i.val,i.isLt.trans_le (address_bound b)⟩

theorem address_injective (b : ℕ) : Function.Injective (address (b:=b)) :=
  fun _ _ h => Fin.ext (congrArg (fun t : Fin (addresses b) => t.val) h)

def generator (j : ℕ) (H : Block b (j+3)) :=
  ((chunks b:ℂ)⁻¹ * Complex.I) • decode j H

def localMean (H : Block b p) (i k : Fin b) : ℂ :=
  ((addresses b:ℂ) * 2 * 2^p)⁻¹ * ∑ z : Bool, ∑ r, scalar H i k z r

theorem mean_entry (H : Block b (j+3)) (i k : Fin b) :
    localMean H i k = 2 * generator j H i k := by
  have hD : (addresses b:ℂ) ≠ 0 := by exact_mod_cast (positive b).ne'
  rw [localMean,sum_complex]
  change _ = 2 * (((chunks b:ℂ)⁻¹ * Complex.I) *
    (((2:ℂ)^j)⁻¹ * ShearGatesDigits.complexInteger (H.1 i k).toInt (H.2 i k).toInt))
  rw [chunks,Nat.cast_mul,Nat.cast_ofNat,pow_add]
  field_simp
  ring

theorem generator_norm [NeZero b] {H : Block b (j+3)} (hH : ‖decode j H‖ ≤ 1) :
    ‖generator j H‖ ≤ 1 := by
  rw [generator,norm_smul,norm_mul,Complex.norm_I,mul_one,norm_inv,Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast chunks_pos b))).trans hH

theorem generator_full [NeZero b] (H : Block b (j+3)) :
    exp (generator j H) ^ chunks b = target j H := by
  have hD : (chunks b:ℂ) ≠ 0 := by exact_mod_cast (chunks_pos b).ne'
  let +nondep : NormedAlgebra ℚ (ShearGatesNumbers.Mat b) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul,generator,target,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ hD,one_mul]

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Pad
section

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
      join x (PulseSlot.padInput h y) := by
  apply bits_ext
  · intro i
    erw [PulseSlot.padInput,dif_pos (i.isLt.trans_le (Nat.le_add_right m n) :
      (left m N i).val < m+n)]
    exact (join_left x y i).trans (join_left x _ i).symm
  · intro i
    rw [join_right,PulseSlot.padInput,PulseSlot.padInput]
    have he : (right m N i).val = m+i.val := rfl
    by_cases hi : i.val < n
    · rw [dif_pos hi,dif_pos (by omega)]
      exact join_right x y ⟨i,hi⟩
    rw [dif_neg hi,dif_neg (by omega)]

theorem pad (h : n ≤ N) (x : Bits m) (y : Space n) :
    ReachPad (Nat.add_le_add_left h m) (tagged x y) = tagged x (ReachPad h y) := by
  have hh (v : Bits n) : ReachPad (Nat.add_le_add_left h m) (tagged x (ket v)) =
      tagged x (ReachPad h (ket v)) := by
    rw [RowMove.tagged_ket,ReachPad_ket,ReachPad_ket,RowMove.tagged_ket]
    exact congrArg ket (pad_join h x v)
  rw [← NandCompiler.expand y]
  simp only [tagged,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => y i • z) (hh i)

theorem extended (e : p = m+N) (h : m+n ≤ p) (k : n ≤ N)
    (x : Bits (g*m)) (y : Fin g → Space n) :
    PulseRoutePlace.transport (split g m N e)
      (state (rows g p) (fun j => ReachPad h (tagged (read (rows g m) x j) (y j)))) =
      tagged x (state (rows g N) (fun j => ReachPad k (y j))) := by
  subst p
  have hf : (fun j => ReachPad h (tagged (read (rows g m) x j) (y j))) =
      fun j => tagged (read (rows g m) x j) (ReachPad k (y j)) := funext (fun j => pad k _ _)
  rw [hf]
  exact tensor x _

end Stripe
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Flip
section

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

theorem twice (s n i : ℕ) : flip s n (flip s n i) = i := by
  simp only [flip]
  split_ifs <;> omega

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
    cell s n e x y (flip s n i) = cell s n e y x i := by
  unfold cell flip front get
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem move (s n t : ℕ) (e x y : ℕ → Bool) :
    PulseRoutePlace.transport (swap s n t) (ket (state s n t e x y)) =
      ket (state s n t e y x) := by
  rw [transport_ket]
  exact congrArg ket (funext fun i => swap_cell s n e x y i.val)

theorem swapped {D : Circuit (width s n t)} {e x y z : ℕ → Bool}
    (h : run D (ket (state s n t e x y)) = ket (state s n t e x z)) :
    run (relabel (swap s n t) D) (ket (state s n t e y x)) = ket (state s n t e z x) := by
  rw [← move,run_relabel,h,move]

theorem swap_fast (hs : Fast S) (hn : Fast N) :
    Fast (fun z : ℕ × ℕ => flip (S z.1) (N z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have ha := hs.comp h.fst
  have hb := hn.comp h.fst
  have hc := succ_fast.comp (nplus ha hb)
  have hd := succ_fast.comp hb
  exact A2TM.choose (nat_lt.comp (h.snd.pair ha)) h.snd
    (A2TM.choose (nat_lt.comp (h.snd.pair hc)) (nplus h.snd hd)
      (A2TM.choose (nat_lt.comp (h.snd.pair (nplus hc hd)))
        (nat_sub.comp (h.snd.pair hd)) h.snd))

theorem swapped_uniform (hs : Fast S) (hn : Fast N) (ht : Fast T)
    {D : ∀ i, Circuit (width (S i) (N i) (T i))} (h : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun i => relabel (swap (S i) (N i) (T i)) (D i)) :=
  ClockLift.Stripe.uniform (fun i => swap (S i) (N i) (T i)) (fun i => flip (S i) (N i))
    (swap_fast hs hn) (fun _ _ => rfl) (flatWidth_fast (nplus hs hn) hn ht) h

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Threshold
section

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

theorem coefficient_range (κ i : ℕ) : 0 ≤ coeff κ i ∧ coeff κ i ≤ (2:ℤ)^fraction κ := by
  let x := ((i.factorial:ℝ)⁻¹) * 2^fraction κ
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : x ≤ 2^fraction κ := by
    have hh : 1 ≤ (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hh)
  have hr : |x-(coeff κ i:ℝ)| ≤ 1/2 := abs_sub_round x
  have hm := abs_le.mp hr
  constructor
  · by_contra! h
    have h' : (coeff κ i:ℝ) ≤ -1 := by exact_mod_cast (show coeff κ i ≤ -1 by omega)
    linarith
  · by_contra! h
    have h' : (2:ℝ)^fraction κ + 1 ≤ (coeff κ i:ℝ) := by exact_mod_cast h
    linarith

theorem stop_le (κ i : ℕ) : stop κ i ≤ 2^fraction κ := by
  have h : coeff κ i ≤ (2^fraction κ:ℕ) := by exact_mod_cast (coefficient_range κ i).2
  exact Int.toNat_le.mpr h

theorem stop_mean (κ i : ℕ) :
    ((2:ℂ)^fraction κ)⁻¹ * (∑ r : Fin (2^fraction κ), threshold (stop κ i) r.val) =
      factor κ i := by
  rw [sum_threshold (stop_le κ i),stop,← Int.cast_natCast,Int.toNat_of_nonneg
    (coefficient_range κ i).1,factor,div_eq_mul_inv,mul_comm]

theorem stop_fast {α : Type} [EffectiveLibraryBits.Data α] {κ i : α → ℕ}
    (hk : Small κ) (hi : Small i) : Fast (fun x => stop (κ x) (i x)) := by
  have he (a : ℤ) : a.toNat = EffectiveLibraryBinary.posPart a := by
    unfold EffectiveLibraryBinary.posPart
    split <;> omega
  simp only [stop,he]
  exact EffectiveLibraryBinary.positive.comp (A2TMHorner.coefficients hk hi)

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Attach
section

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
    attach x y (join b c) = x b * y c := by
  change attach x y (pack (flat m n) c b) = _
  rw [← pack_turn,← split_pack]
  change split (front m n) (attach x y) b c = _
  rw [attach_at]
  rfl

theorem back (x : Space m) (y : Space n) (c : Bits n) :
    split (flat m n) (attach x y) c = y c • x := by
  apply PiLp.ext
  intro i
  rw [split_pack]
  exact (value x y i c).trans (mul_comm _ _)

theorem first (V : Circuit m) (x : Space m) (y : Space n) :
    run (place (flat m n) V) (attach x y) = attach (run V x) y := by
  apply (split (flat m n)).injective
  apply PiLp.ext
  intro i
  rw [place_run,back,back,map_smul]

theorem last (V : Circuit n) (x : Space m) (y : Space n) :
    run (PulseCompact.beside m V) (attach x y) = attach x (run V y) := by
  apply (split (front m n)).injective
  apply PiLp.ext
  intro i
  change split (front m n) (run (place (front m n) V) (attach x y)) i = _
  rw [place_run,attach_at,attach_at,map_smul]

theorem diff (x : Space m) (y z : Space n) :
    attach x y - attach x z = attach x (y-z) := by
  apply (split (front m n)).injective
  rw [map_sub]
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply,attach_at,smul_sub]

theorem norm (x : Space m) (y : Space n) :
    ‖attach x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← LinearIsometryEquiv.norm_map (split (front m n)),PiLp.norm_sq_eq_of_L2,
    mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  simp only [attach_at,norm_smul,mul_pow]

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Pad
section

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

theorem pad_safe (h : Live m t r) (ht : t ≤ u) : Live m u (pad t r) := by
  rw [← Nat.add_sub_of_le ht]
  exact concat_safe h (fun _ _ e => Bool.noConfusion e)

theorem pad_results (h : Results m n t o) (ht : t ≤ u) : Results m n u o :=
  fun i hi => (h i hi).trans_le (Nat.add_le_add_left ht _)

theorem pad_runs {v : ℕ → Bool} (h : Runs m u (pad t r) v) (ht : t ≤ u) : Runs m t r v := by
  rw [← Nat.add_sub_of_le ht] at h
  exact (concat_run h).1

def device (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u) :
    Circuit (width s n u) := emitFlat (pad_safe hl ht) (pad_results ho ht)

theorem output (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u)
    (e x y z : ℕ → Bool)
    (he : ∀ v, (∀ i < s+n, v i = front s n e x i) → Runs (s+n) t r v →
      ∀ j ≤ n, (get n y j ^^ v (o j)) = get n z j) :
    run (device hl ho ht) (ket (state s n u e x y)) = ket (state s n u e x z) :=
  emit _ _ _ _ _ _ (fun v hv hr => he v hv (pad_runs hr ht))

theorem cost (hl : Live (s+n) t r) (ho : Results (s+n) n t o) (ht : t ≤ u) :
    (device hl ho ht).length ≤ 12*u+(n+1) := (flat_cost _ _).2

theorem uniform (hs : Fast S) (hn : Fast N) (ht : Fast T) (hu : Fast U)
    (hr : TableRows (fun z : ℕ => R z.unpair.1)) (ho : TableBits (fun z : ℕ => O z.unpair.1))
    (hl : ∀ z, Live (S z+N z) (T z) (R z))
    (h₀ : ∀ z, Results (S z+N z) (N z) (T z) (O z))
    (he : ∀ z, T z ≤ U z) :
    Generation.Uniform parameters (fun z => width (S z) (N z) (U z))
      (fun z => device (hl z) (h₀ z) (he z)) := by
  have h := TMPair.unpair.fst
  have hf : Fast (fun z : ℕ => pad (T z.unpair.1) (R z.unpair.1) z.unpair.2) :=
    concat_fast (ht.comp h) hr (fun {_} _ => fast_fixed (fast_const false)) TMPair.unpair.snd
  exact flat_print (R:=fun z => pad (T z) (R z)) (O:=O) (l:=fun z => S z+N z)
    (e:=N) (h:=U) (nplus hs hn) hn hu hf (ho (min_binary TMPair.unpair.snd (hn.comp h)))
    (fun z => pad_safe (hl z) (he z)) (fun z => pad_results (h₀ z) (he z))

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Horner
section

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

theorem layer_eq (H : Block b (j+3)) : layer H = (2:ℂ) • generator j H := by
  ext i k
  exact mean_entry H i k

def halt (κ i : ℕ) :=
  ((2:ℂ)^fraction κ)⁻¹ * ∑ r : Fin (2^fraction κ), threshold (stop κ i) r.val

noncomputable def kernel (κ : ℕ) (H : Block b p) : ℕ → ℕ → Mat b
  | 0, _ => 0
  | m+1, i => (2:ℂ)⁻¹ • ((halt κ i) • (1 : Mat b) + layer H * kernel κ H m (i+1))

theorem horner (κ : ℕ) (H : Block b (j+3)) (m i : ℕ) :
    kernel κ H m i = (2:ℂ)⁻¹ • series κ i m (generator j H) := by
  induction m generalizing i with
  | zero => simp [kernel,series]
  | succ m ih =>
    rw [kernel,ih,ShearGatesTaylor.step,layer_eq,halt,stop_mean,smul_mul_assoc,
      mul_smul_comm,smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem kernel_error [NeZero b] (κ : ℕ) {H : Block b (j+3)} (hH : ‖decode j H‖ ≤ 1) :
    ‖kernel κ H (ShearGatesTaylor.depth κ) 0 - (2:ℂ)⁻¹ • exp (generator j H)‖ ≤
      ((2:ℝ)⁻¹ ^ κ)^2 := by
  rw [horner,← smul_sub,norm_smul,norm_inv,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    (ShearGatesTaylor.approximation κ _ (generator_norm hH))

theorem generator_unitary [NeZero b] {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H)) :
    exp (generator j H) ∈ unitary (Mat b) := by
  have he : generator j H = Complex.I • ((chunks b:ℝ)⁻¹ • decode j H) := by
    ext u v
    simp only [generator,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_natCast]
    ring
  rw [he]
  exact hamiltonian_unitary (by
    rw [IsSelfAdjoint,star_smul,star_trivial,show star (decode j H) = _ from hs])

end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Reshape
section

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
    join (join u v) w ∘ reshape p m n = join u (join v w) := by
  rw [PulseSlot.Playback.assoc_bits]
  funext i
  rw [Reach.leading,dif_pos (show i.val < p+m+n by omega)]
  rfl

theorem back_at (b : Bits m) (x : Space p) (u : Bits p) (v : Bits m) :
    slot (flat p m) b x (join u v) = if v = b then x u else 0 := by
  change slot (flat p m) b x (pack (flat p m) v u) = _
  rw [← split_pack,slot_block]
  split <;> rfl

theorem rearrange (x : Space p) (b : Bits m) (y : Space n) :
    PulseRoutePlace.transport (reshape p m n) (attach x (tagged b y)) =
      attach (slot (flat p m) b x) y := by
  apply PiLp.ext
  intro i
  obtain ⟨j,w,rfl⟩ := UniformDigitCoin.join_surj i
  obtain ⟨u,v,rfl⟩ := UniformDigitCoin.join_surj j
  rw [transport_apply,reshaped,value,value,Stripe.tag_at,back_at]
  split <;> simp

def center (p m n : ℕ) (U : Circuit (m+n)) :=
  relabel (reshape p m n) (PulseCompact.beside p U)

theorem center_run (x : Space p) (b : Bits m) (y : Space n) (U : Circuit (m+n)) :
    run (center p m n U) (attach (slot (flat p m) b x) y) =
      PulseRoutePlace.transport (reshape p m n) (attach x (run U (tagged b y))) := by
  rw [center,← rearrange,run_relabel,last]

theorem center_error (x : Space p) (b : Bits m) (y z : Space n) (U : Circuit (m+n)) :
    ‖run (center p m n U) (attach (slot (flat p m) b x) y) -
      attach (slot (flat p m) b x) z‖ =
      ‖x‖ * ‖run U (tagged b y) - tagged b z‖ := by
  rw [center_run,← rearrange,← map_sub,LinearIsometryEquiv.norm_map,diff,norm]

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Bits
section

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

theorem positive (h : i < m*w) : 0 < w := by
  by_contra! hh
  simp [Nat.eq_zero_of_le_zero hh] at h

def words (x : Fin m → Word w) := fun i : ℕ =>
  if h : i < m*w then
    (x ⟨i/w,(Nat.div_lt_iff_lt_mul (positive h)).mpr h⟩).val.testBit (i%w) else false

theorem offset (i : Fin m) (hj : j < w) : w*i.val+j < m*w :=
  (rowAddress_lt i.isLt hj).trans_eq (Nat.mul_comm _ _)

theorem value (x : Fin m → Word w) (i : Fin m) (hj : j < w) :
    words x (w*i.val+j) = (x i).val.testBit j := by
  rw [words,dif_pos (offset i hj)]
  have hi : (w*i.val+j)/w = i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),
      Nat.div_eq_of_lt hj,Nat.zero_add]
  have he : ∀ h, (⟨(w*i.val+j)/w,h⟩ : Fin m) = i := fun _ => Fin.ext hi
  rw [he,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

def Has (v : ℕ → Bool) (o : ℕ → ℕ) (w : ℕ) (x : ℕ → Bool) :=
  ∀ i < w, v (o i) = x i

theorem values_out {x : Fin m → Word w} (h : values v X x) :
    Has v (interleave w X) (m*w) (words x) := by
  intro i hi
  have hw : 0 < w := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hi
  rw [words,dif_pos hi]
  exact h ⟨i/w,(Nat.div_lt_iff_lt_mul hw).mpr hi⟩ _ (Nat.mod_lt _ hw)

theorem values_in {x : Fin m → Word w} (h : ∀ i < m*w, v (b+i) = words x i) :
    values v (wordAt b w) x := by
  intro i j hj
  rw [wordAt,Nat.add_assoc,h _ (offset i hj),value x i hj]

theorem available (h : b+m*w ≤ n) : Available n m w (wordAt b w) :=
  fun i hi => (wordAt_before b m w i hi).weaken h

def glue (w : ℕ) (x y : ℕ → Bool) (i : ℕ) := if i < w then x i else y (i-w)

theorem Has.join {o r : ℕ → ℕ} (h : Has v o a x) (k : Has v r b y) :
    Has v (joinAt a o r) (a+b) (glue a x y) := by
  intro i hi
  rw [joinAt,glue]
  split
  · exact h i (by assumption)
  exact k _ (by omega)

def buffer (z w : ℕ) (o : ℕ → ℕ) (i : ℕ) := if i < w then o i else z

theorem buffer_safe {o : ℕ → ℕ} (h : Accepts (s+t) w o) (ht : 0 < t) (n : ℕ) :
    Results s n t (buffer s w o) := by
  intro i _
  rw [buffer]
  split
  · exact h _ (by assumption)
  omega

theorem buffer_read {o : ℕ → ℕ} (h : Has v o w x) (hz : v s = false) (i : ℕ) :
    v (buffer s w o i) = get w x i := by
  rw [buffer,get]
  split
  · exact h _ (by assumption)
  exact hz

theorem buffer_fast {O : ℕ → ℕ → ℕ} (hs : Fast S) (hw : Fast W) (ho : TableBits O) :
    TableBits (fun z => buffer (S z) (W z) (O z)) :=
  fun {_} hi => A2TM.choose (nat_lt.comp (hi.pair hw)) (ho hi) hs

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Tests
section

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

theorem constant (c : Bool) : Good n (const c) := by
  refine ⟨Nat.zero_lt_one,fun _ _ _ _ h => ?_,fun s _ v x _ h => ?_⟩
  · contradiction
  · exact h 0 Nat.zero_lt_one

theorem atom (h : k < n) : Good n (bit k) := by
  refine ⟨(by decide : 0 < 2),?_,?_⟩
  · intro s hs i hi
    change i < 2 at hi
    interval_cases i <;> simp [bit,permitted,nand] <;> omega
  intro s _ v x h₀ hv
  have h₁ : v s = !(v k && v k) := hv 0 (by decide : 0 < 2)
  have h₂ : v (s+1) = !(v s && v s) := hv 1 (by decide : 1 < 2)
  change v (s+1) = x k
  simp [h₂,h₁,h₀ k h]

def neg (E : Expr) : Expr :=
  ⟨E.cost+1,fun s => concatAt E.cost (E.rows s) (fun _ => nand (out s E.cost) (out s E.cost)),
    fun x => !(E.test x)⟩

theorem Good.neg {E : Expr} (h : Good n E) : Good n (neg E) := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · intro s hs
    refine concat_safe (h.safe s hs) ?_
    intro i _ _
    have he : out s E.cost < s+E.cost+i := by unfold out; have := h.positive; omega
    exact ⟨he,he⟩
  intro s hs v x h₀ hv
  obtain ⟨h₁,h₂⟩ := concat_run hv
  have he := h.correct _ hs v x h₀ h₁
  have hx : v (s+E.cost) = !(v (out s E.cost) && v (out s E.cost)) := h₂ 0 (by decide)
  change v (s+(E.cost+1)-1) = !(E.test x)
  rw [show s+(E.cost+1)-1 = s+E.cost by omega]
  simpa [he] using hx

def meetRows (s i j t : ℕ) := if t = 0 then nand i j else nand s s

theorem meet_safe {i j : ℕ} (hi : i < s) (hj : j < s) : Live s 2 (meetRows s i j) := by
  intro t ht
  interval_cases t <;> simp [meetRows,permitted,nand]; omega

theorem meet_run {i j : ℕ} (hv : Runs s 2 (meetRows s i j) v) :
    v (s+1) = (v i && v j) := by
  have h₁ : v s = !(v i && v j) := hv 0 (by decide)
  have h₂ : v (s+1) = !(v s && v s) := hv 1 (by decide)
  simp [h₂,h₁]

def meet (E F : Expr) : Expr :=
  ⟨E.cost+(F.cost+2),fun s =>
    concatAt E.cost (E.rows s) (concatAt F.cost (F.rows (s+E.cost))
      (meetRows (s+E.cost+F.cost) (out s E.cost) (out (s+E.cost) F.cost))),
    fun x => E.test x && F.test x⟩

theorem Good.meet {E F : Expr} (he : Good n E) (hf : Good n F) : Good n (meet E F) := by
  refine ⟨by change 0 < E.cost+(F.cost+2); omega,?_,?_⟩
  · intro s hs
    refine concat_safe (he.safe s hs) (concat_safe (hf.safe _ (by omega)) ?_)
    have := he.positive
    have := hf.positive
    apply meet_safe <;> unfold out <;> omega
  intro s hs v x h₀ hv
  obtain ⟨h₁,h'⟩ := concat_run hv
  obtain ⟨h₂,h₃⟩ := concat_run h'
  have hh := meet_run h₃
  rw [he.correct _ hs _ x h₀ h₁,hf.correct _ (by omega) _ x h₀ h₂] at hh
  change v (s+(E.cost+(F.cost+2))-1) = _
  rw [show s+(E.cost+(F.cost+2))-1 = s+E.cost+F.cost+1 by omega]
  exact hh

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Bridge
section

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
    (circuit p m n V U).length = 2*V.length+U.length := by
  simp only [circuit,center,PulseCompact.beside,List.length_append,dagger_cost,
    relabel_length,place_length]
  omega

theorem trace {F : Circuit N} {U : Circuit (m+n)} {q : ℕ}
    (V : Circuit (p+m)) (h : Trace F U q) : Trace F (circuit p m n V U) q :=
  DigitalPulse.Edge.Guard.both_sides _ (Trace.permute _ (Trace.atWires _ h))

theorem error (V : Circuit (p+m)) (U : Circuit (m+n)) (b : Bits m)
    (v : Space (p+m)) (x : Space p) (hv : run V v = slot (flat p m) b x)
    (y z : Space n) :
    ‖run (circuit p m n V U) (attach v y) - attach v z‖ =
      ‖v‖ * ‖run U (tagged b y) - tagged b z‖ := by
  have he : ‖v‖ = ‖x‖ := by
    rw [← LinearIsometryEquiv.norm_map (run V) v,hv,LinearIsometry.norm_map]
  let P := place (flat (p+m) n) V
  rw [circuit,run_append,run_append,run_dagger,
    ← LinearIsometryEquiv.norm_map (run P) (_-_),map_sub]
  unfold P
  rw [LinearIsometryEquiv.apply_symm_apply,first,first,hv,center_error,he]

theorem center_uniform (hp : Fast S) (hm : Fast M) (hn : Fast W)
    {U : ∀ z, Circuit (M z+W z)} (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+M z+W z)
      (fun z => center (S z) (M z) (W z) (U z)) :=
  Stripe.uniform (fun z => reshape (S z) (M z) (W z)) (fun _ i => i)
    (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl) (fadd (fadd hp hm) hn)
    (RowMove.beside_uniform hp (fadd hm hn) hu)

theorem uniform (hp : Fast S) (hm : Fast M) (hn : Fast W)
    {V : ∀ z, Circuit (S z+M z)} {U : ∀ z, Circuit (M z+W z)}
    (hv : Generation.Uniform parameters _ V) (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+M z+W z)
      (fun z => circuit (S z) (M z) (W z) (V z) (U z)) := by
  have h := SmallEraseTM.uniform_flat hv W (fadd (fadd hp hm) hn)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h (center_uniform hp hm hn hu))
    (TMAdjoint.uniform_dagger h)

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Code
section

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
    Available n k (w+1) (sources k m p w) ∧ Available n (m*B) (w+1) (returned k m p w) := by
  dsimp only [bound,half,letters,packed]
  refine ⟨available ?_,available ?_,available ?_,available ?_⟩ <;>
    unfold header <;> rw [Nat.add_mul] <;> omega

def control (q : Requests p m) (u : Source p w k) := words (PulseRoute.tape q u)
def input (u : Source p w k) := words (fun i => body (u i))
def remain (B : ℕ) (q : Requests p m) (u : Source p w k) := words (spill B q u)
def slots (B : ℕ) (q : Requests p m) (u : Source p w k) :=
  glue (lens k m) (words (PulseRoute.length q u)) (words (PulseRoute.payload B q u))

theorem padding (B : ℕ) (q : Requests p m) (u : Source p w k) (hi : packed k m w B ≤ i) :
    slots B q u i = false := by
  unfold packed at hi
  rw [slots,glue,if_neg (by omega),words,dif_neg (by omega)]

theorem controls (B : ℕ)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) (control q u) x i) :
    values v (maskWires p) (fun i => key (mask u i)) ∧ values v (requests k p) (codeQ q) := by
  have h (i : ℕ) (hi : i < (k+m)*(p+1)) : v (0+i) = control q u i := by
    rw [Nat.zero_add,hv i (hi.trans_le (Nat.le_add_right _ _)),front,header,if_pos hi]
  have ht := values_in (x:=PulseRoute.tape q u) h
  constructor
  · intro i
    have hx := ht (Fin.castAdd m i)
    rw [PulseRoute.tape_left] at hx
    exact hx
  intro i
  have hx := ht (Fin.natAdd k i)
  rw [PulseRoute.tape_right,Fin.val_natAdd] at hx
  have he : wordAt 0 (p+1) (k+i.val) = requests k p i.val := by
    funext j
    rw [wordAt,requests,wordAt,zero_add,Nat.mul_add,Nat.mul_comm (p+1) k]
  rw [he] at hx
  exact hx

theorem ends (B : ℕ) (e : ℕ → Bool)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) e (input u) i) :
    values v (sources k m p w) (fun i => body (u i)) := by
  apply values_in
  intro i hi
  have hi' : i < half k m w B := hi.trans_le (Nat.le_add_right _ _)
  rw [hv _ (Nat.add_lt_add_left hi' _),front,if_neg (by omega),
    Nat.add_sub_cancel_left,get,if_pos hi']
  rfl

theorem sends (e : ℕ → Bool)
    (hv : ∀ i < bound k m p w B, v i = front (header k m p) (half k m w B) e (slots B q u) i) :
    values v (returned k m p w) (PulseRoute.payload B q u) := by
  apply values_in
  intro i hi
  have hi' : lens k m + i < half k m w B := by unfold half packed; omega
  rw [Nat.add_assoc,hv _ (Nat.add_lt_add_left hi' _),front,if_neg (by omega),
    Nat.add_sub_cancel_left,get,if_pos hi',slots,glue,if_neg (by omega),Nat.add_sub_cancel_left]

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Fold
section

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
    Live (s+1) ((t+2)*m) (tile (t+2) (foldRow s t F)) := by
  apply tile_safe
  intro i hi
  have he := h i hi
  have hte := hc i hi
  have h₁ := he.safe (s+1+(t+2)*i) (by omega)
  rw [hte] at h₁
  refine concat_safe h₁ ?_
  have hp := he.positive
  apply meet_safe
  · omega
  · unfold out; omega

theorem fold_result {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = t) (hs : n ≤ s) (hx : ∀ i < n, v i = x i)
    (h₀ : v s = true) (hv : Runs (s+1) ((t+2)*m) (tile (t+2) (foldRow s t F)) v)
    (hk : k ≤ m) :
    v (s+(t+2)*k) = true ↔ ∀ i < k, (F i).test x = true := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    let a := (s+1)+(t+2)*k
    have he := h k hk
    have hte := hc k hk
    obtain ⟨h₁,h₂⟩ := concat_run (tile_run hv k hk)
    have hf := he.correct a (by unfold a; omega) v x hx
    rw [hte] at hf
    have hg := meet_run h₂
    have ha : a-1 = s+(t+2)*k := by unfold a; omega
    have hb : a+t+1 = s+(t+2)*(k+1) := by unfold a; rw [Nat.mul_succ]; omega
    rw [hf h₁,ha,hb] at hg
    rw [hg,Bool.and_eq_true,ih (by omega)]
    exact ⟨fun ⟨hh,hk'⟩ i hi => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
      · exact hh i e
      · exact e.symm ▸ hk',fun hh => ⟨fun i hi => hh i (by omega),hh k (by omega)⟩⟩

theorem Good.every {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = (F 0).cost) : Good n (every m F) := by
  refine ⟨by change 0 < 1+_; omega,?_,?_⟩
  · intro s hs
    exact concat_safe (by intro i _ h; contradiction) (fold_safe h hc hs)
  intro s hs v x hx hv
  obtain ⟨h₀,h₁⟩ := concat_run hv
  apply Bool.eq_iff_iff.mpr
  rw [Tests.every,out,decide_eq_true_eq]
  change v (s+(1+((F 0).cost+2)*m)-1) = true ↔ _
  rw [show s+(1+((F 0).cost+2)*m)-1 = s+((F 0).cost+2)*m by omega]
  exact fold_result h hc hs hx (h₀ 0 Nat.zero_lt_one) h₁ le_rfl

theorem Good.someOf {F : ℕ → Expr} (h : ∀ i < m, Good n (F i))
    (hc : ∀ i < m, (F i).cost = (F 0).cost) : Good n (someOf m F) :=
  (Good.every (fun i hi => (h i hi).neg) (fun i hi => congrArg (·+1) (hc i hi))).neg

theorem some_test (m : ℕ) (F : ℕ → Expr) (x : ℕ → Bool) :
    (someOf m F).test x = true ↔ ∃ i < m, (F i).test x = true := by
  simp [someOf,neg,every]

theorem Good.either {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (either E F) := (he.neg.meet hf.neg).neg

theorem Good.same {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (same E F) := (he.meet hf).either (he.neg.meet hf.neg)

theorem Good.xor {E F : Expr} (he : Good n E) (hf : Good n F) :
    Good n (xor E F) := (he.same hf).neg

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Placed
section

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
    (placed p g m n e V U).length = 2*V.length+U.length := by
  rw [placed,length,relabel_length]

theorem placed_trace {F : Circuit N} {U : Circuit (g*a)} (e : a = m+n)
    (V : Circuit (p+g*m)) (h : Trace F U q) : Trace F (placed p g m n e V U) q :=
  trace V (Trace.permute _ h)

theorem placed_uniform (hp : Fast S) (hg : Fast G) (hm : Fast M) (hn : Fast W)
    (e : ∀ z, R z = M z+W z)
    {V : ∀ z, Circuit (S z+G z*M z)} {U : ∀ z, Circuit (G z*R z)}
    (hv : Generation.Uniform parameters _ V) (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters (fun z => S z+G z*M z+G z*W z)
      (fun z => placed (S z) (G z) (M z) (W z) (e z) (V z) (U z)) :=
  uniform hp (fmul hg hm) (fmul hg hn) hv (Stripe.generated hg hm hn e hu)

theorem placed_error (e : a = m+n) (V : Circuit (p+g*m)) (U : Circuit (g*a))
    (f : Bits (g*m)) (v : Space (p+g*m)) (x : Space p)
    (hv : run V v = slot (flat p (g*m)) f x)
    (y z : Space (g*n)) (y' z' : Space (g*a))
    (hy : PulseRoutePlace.transport (Stripe.split g m n e) y' = tagged f y)
    (hz : PulseRoutePlace.transport (Stripe.split g m n e) z' = tagged f z) :
    ‖run (placed p g m n e V U) (attach v y) - attach v z‖ =
      ‖v‖ * ‖run U y' - z'‖ := by
  rw [placed,error V _ f v x hv,← hy,← hz,run_relabel,← map_sub,LinearIsometryEquiv.norm_map]

end Bridge
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Xor
section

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
      (spill B q u i).val.testBit j := by
  have he := PulseRoute.scatter B q u i
  by_cases h : (back B q u i).1
  · rw [if_pos h] at he
    rw [he,spill,if_pos h,Bool.xor_self]
    exact (Nat.zero_testBit _).symm
  have hz : (back B q u i).2 = 0 := by
    have hh : ¬ (PulseRoute.lookup (PulseRoute.placed B q u) (index q u) i).1 := h
    change ¬ (SortedJoin.answer _ _).1 = true at hh
    exact if_neg hh
  rw [hz,spill,if_neg h]
  change (_ ^^ (0:ℕ).testBit j) = _
  rw [Nat.zero_testBit,Bool.xor_false]

theorem xor_word (B : ℕ) (q : Requests p m) (u : Source p w k) (i : ℕ) :
    (get (half k m w B) (input u) i ^^
      get (letters k w) (words (fun j => (back B q u j).2)) i) =
      get (half k m w B) (remain B q u) i := by
  by_cases hi : i < letters k w
  · have hi' : i < half k m w B := hi.trans_le (Nat.le_add_right _ (packed k m w B))
    rw [get,if_pos hi',get,if_pos hi,get,if_pos hi',input,remain]
    change i < k*(w+1) at hi
    rw [words,dif_pos hi,words,dif_pos hi,words,dif_pos hi]
    exact xor_symbol B q u _ _
  rw [get,get,if_neg hi,Bool.xor_false,get,input,remain]
  change ¬ i < k*(w+1) at hi
  rw [words,dif_neg hi,words,dif_neg hi]

theorem zero_slot (B : ℕ) (q : Requests p m) (u : Source p w k) (i : ℕ) :
    (get (half k m w B) (fun _ => false) i ^^ get (packed k m w B) (slots B q u) i) =
      get (half k m w B) (slots B q u) i := by
  have h : get (half k m w B) (fun _ => false) i = false := by simp [get]
  rw [h,Bool.false_xor]
  unfold get half
  split
  · rw [if_pos (by omega)]
  rename_i h'
  rw [padding B q u (le_of_not_gt h')]
  simp

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Test TM
section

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

theorem print_const {c : α → Bool} (hc : Fast c) : Printable (fun a => const (c a)) :=
  ⟨fast_const 1,fun _ _ => fast_fixed hc⟩

theorem print_bit (hi : Fast i) : Printable (fun a => bit (i a)) := by
  refine ⟨fast_const 2,?_⟩
  intro s t hs ht
  exact fast_if_eq (z:=0) ht (fast_nand hi hi) (fast_nand hs hs)

theorem print_out {s c : α → ℕ} (hs : Fast s) (hc : Fast c) :
    Fast (fun a => out (s a) (c a)) :=
  nat_sub.comp ((nplus hs hc).pair (fast_const 1))

theorem print_meet {s x y : α → ℕ} (hs : Fast s) (hx : Fast x) (hy : Fast y) (hi : Fast i) :
    Fast (fun a => meetRows (s a) (x a) (y a) (i a)) :=
  fast_if_eq (z:=0) hi (fast_nand hx hy) (fast_nand hs hs)

theorem Printable.neg (he : Printable e) : Printable (fun a => neg (e a)) := by
  refine ⟨nplus he.cost (fast_const 1),?_⟩
  intro s j hs hj
  have h := print_out hs he.cost
  exact concat_fast he.cost (he.rows hs) (fun _ => fast_nand h h) hj

theorem Printable.meet (he : Printable e) (hf : Printable f) :
    Printable (fun a => meet (e a) (f a)) := by
  refine ⟨nplus he.cost (nplus hf.cost (fast_const 2)),?_⟩
  intro s j hs hj
  have h := nplus hs he.cost
  exact concat_fast he.cost (he.rows hs) (fun hi => concat_fast hf.cost (hf.rows h)
    (print_meet (nplus h hf.cost) (print_out hs he.cost) (print_out h hf.cost)) hi) hj

theorem Printable.every {F : α → ℕ → Expr} (hz : Fast z)
    (hf : ∀ {k : α → ℕ}, Fast k → Printable (fun a => F a (k a))) :
    Printable (fun a => every (z a) (F a)) := by
  have hc := (hf (fast_const 0)).cost
  have hw := nplus hc (fast_const 2)
  refine ⟨nplus (fast_const 1) (nprod hw hz),?_⟩
  intro s j hs hj
  refine concat_fast (fast_const 1) (fun _ => fast_fixed (fast_const true)) ?_ hj
  intro t ht
  refine tile_fast hw ht ?_
  intro k l hk hl
  have ha := nplus (nplus hs (fast_const 1)) (nprod hw hk)
  exact concat_fast hc ((hf hk).rows ha)
    (print_meet (nplus ha hc) (nat_sub.comp (ha.pair (fast_const 1))) (print_out ha hc)) hl

theorem Printable.someOf {F : α → ℕ → Expr} (hz : Fast z)
    (hf : ∀ {k : α → ℕ}, Fast k → Printable (fun a => F a (k a))) :
    Printable (fun a => someOf (z a) (F a)) :=
  (Printable.every (F:=fun a j => Tests.neg (F a j)) hz (fun hk => (hf hk).neg)).neg

theorem Printable.either (he : Printable e) (hf : Printable f) :
    Printable (fun a => either (e a) (f a)) := (he.neg.meet hf.neg).neg

theorem Printable.same (he : Printable e) (hf : Printable f) :
    Printable (fun a => same (e a) (f a)) := (he.meet hf).either (he.neg.meet hf.neg)

theorem Printable.xor (he : Printable e) (hf : Printable f) :
    Printable (fun a => xor (e a) (f a)) := (he.same hf).neg

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Cell
section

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
    head r c + tail d u b ≤ rowSize K d u r b q c N :=
  RowMove.Matrix.fromPort K d u r b q c N

theorem cut (K d u r b q c N : ℕ) :
    rowSize K d u r b q c N = head r c + restSize K d u r b q c N :=
  (Nat.add_sub_of_le ((Nat.le_add_right _ _).trans (has_room K d u r b q c N))).symm

theorem room (K d u r b q c N : ℕ) : tail d u b ≤ restSize K d u r b q c N := by
  have h := has_room K d u r b q c N
  rw [cut K d u r b q c N] at h
  exact Nat.le_of_add_le_add_left h

abbrev Rows (g K d r c : ℕ) := Fin g → Slice K d r (2*c) (ticks c)

def tailState (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) (x : Rows g K d r c) :=
  state (rows g (restSize K d u r b q c N)) (fun j =>
    ReachPad (room K d u r b q c N) (rest (x j) b hu hp))

def rowState (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) (x : Rows g K d r c) :=
  state (rows g (rowSize K d u r b q c N)) (fun j => inputs b q N hu hp (x j))

def obeys (f : Bits (g*head r c)) (x : Rows g K d r c) : Prop :=
  ∀ j, read (rows g (head r c)) f j = RowMove.Hold.label (axes r (2*c)) (x j).control

theorem pad_congr (h k : m ≤ n) {x y : Space m} (he : x = y) :
    ReachPad h x = ReachPad k y := congrArg _ he

theorem joined (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) {f : Bits (g*head r c)}
    (x : Rows g K d r c) (hx : obeys f x) :
    PulseRoutePlace.transport (Stripe.split g (head r c) (restSize K d u r b q c N)
      (cut K d u r b q c N)) (rowState N b q hu hp x) =
        tagged f (tailState N b q hu hp x) := by
  have he : (fun j => inputs b q N hu hp (x j)) =
      fun j => ReachPad (has_room K d u r b q c N)
        (tagged (read (rows g (head r c)) f j) (rest (x j) b hu hp)) := by
    funext j
    rw [hx j]
    unfold inputs RowMove.Guarded.state rowSize
    exact pad_congr
      (RowMove.Guarded.start K d u r b (2*c) (ticks c) (inletCount r c) (store r b q c) N)
      (has_room K d u r b q c N)
      (RowMove.Hold.start (x j) (axes r (2*c)) b hu hp)
  unfold rowState tailState
  rw [he]
  exact Stripe.extended (cut K d u r b q c N) (has_room K d u r b q c N)
    (room K d u r b q c N) f (fun j => rest (x j) b hu hp)

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Define
section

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
    Live (bound k m p w B) (GroupWire.Read.fee k m p w B) (loadSteps k m p w B) := by
  obtain ⟨hx,ha,hy,_⟩ := ready k m p w B
  exact GroupWire.Read.safe hx ha hy

theorem load_safe (k m p w B : ℕ) :
    Results (bound k m p w B) (half k m w B) (GroupWire.Read.fee k m p w B) (loadBits k m p w B) := by
  obtain ⟨hx,ha,hy,_⟩ := ready k m p w B
  obtain ⟨hd,hl⟩ := GroupWire.Read.output (B:=B) hx ha hy
  exact buffer_safe (join_safe (interleave_safe hl) (interleave_safe hd))
    (by unfold GroupWire.Read.fee GroupWire.cost GroupWire.price; omega) _

theorem store_live (k m p w B : ℕ) :
    Live (bound k m p w B) (GroupWire.Write.fee k m p w B) (storeSteps k m p w B) := by
  obtain ⟨hx,ha,_,hy⟩ := ready k m p w B
  exact GroupWire.Write.safe hx ha hy

theorem store_safe (k m p w B : ℕ) :
    Results (bound k m p w B) (half k m w B) (GroupWire.Write.fee k m p w B) (storeBits k m p w B) := by
  obtain ⟨hx,ha,_,hy⟩ := ready k m p w B
  have hh := (GroupWire.Write.output hx ha hy).1
  exact buffer_safe (interleave_safe hh)
    (by unfold GroupWire.Write.fee GroupWire.cost GroupWire.price; omega) _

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
    (circuit k m p w B).length ≤ 2*(12*scratch k m p w B+(half k m w B+1)) := by
  rw [circuit,List.length_append,relabel_length,two_mul]
  exact Nat.add_le_add (cost (s:=header k m p) (load_live _ _ _ _ _) (load_safe _ _ _ _ _) _)
    (cost (s:=header k m p) (store_live _ _ _ _ _) (store_safe _ _ _ _ _) _)

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Oracle
section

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

theorem result (h : Good n E) : Results n 0 E.cost (fun _ => out n E.cost) := by
  intro _ _
  have := h.positive
  change n+E.cost-1 < n+E.cost
  omega

def gate (h : Good n E) : Circuit (flatWidth n 0 E.cost) :=
  emitFlat (h.safe n le_rfl) (result h)

theorem gate_cost (h : Good n E) : 1 ≤ (gate h).length ∧ (gate h).length ≤ 12*E.cost+1 :=
  flat_cost _ _

theorem gate_run (h : Good n E) (x : ℕ → Bool) (s : Bits (flatWidth n 0 E.cost))
    (hs : ∀ i : Fin n, s (left n _ i) = x i.val)
    (hz : NandCompiler.ZeroOn (flatTemp n 0 E.cost) s) :
    run (gate h) (ket s) = ket (Function.update s (targetBit n E.cost)
      (s (targetBit n E.cost) ^^ E.test x)) := by
  obtain ⟨v,hv,hr⟩ := execute (h.safe n le_rfl) x
  obtain ⟨y,hy,he,hf⟩ := flat_run (h.safe n le_rfl) (result h) s v
    (fun i => (hs i).trans (hv _ i.isLt).symm) hz hr
  refine hy.trans (congrArg ket ?_)
  funext i
  by_cases hi : i = targetBit n E.cost
  · subst i
    rw [Function.update_self,← h.correct _ le_rfl v x hv hr]
    exact he 0
  rw [Function.update_of_ne hi]
  exact hf i (fun j => by rw [Fin.eq_zero j]; exact fun h => hi h.symm)

def tailBit (t : ℕ) : Fin (1+scratchSize 0 t) := ⟨1,by unfold scratchSize; omega⟩
def label (t : ℕ) (v : Bool) := Function.update (zeros (1+scratchSize 0 t)) (tailBit t) v

theorem label_false (t : ℕ) : label t false = zeros (1+scratchSize 0 t) :=
  Function.update_eq_self _ _

theorem gate_blank (h : Good n E) (x : ℕ → Bool) (b : Bits n)
    (hx : ∀ i : Fin n, b i = x i.val) :
    run (gate h) (ket (join b (zeros _))) = ket (join b (label E.cost (E.test x))) := by
  have hz : NandCompiler.ZeroOn (flatTemp n 0 E.cost) (join b (zeros _)) := by
    intro i
    let j : Fin (1+scratchSize 0 E.cost) := ⟨2+i.val,by unfold scratchSize; omega⟩
    have hj : flatTemp n 0 E.cost i = right n _ j := by
      apply Fin.ext
      change n+1+1+i.val = n+(2+i.val)
      omega
    rw [hj,join_right]
    rfl
  have ho : targetBit n E.cost = right n _ (tailBit E.cost) := by
    apply Fin.ext
    rfl
  rw [gate_run h x _ (fun i => (join_left _ _ _).trans (hx i)) hz,ho,join_right]
  congr 1
  apply bits_ext
  · intro i
    rw [Function.update_of_ne (separate _ _ _ _),join_left,join_left]
  intro j
  by_cases he : j = tailBit E.cost
  · subst j
    rw [Function.update_self,join_right,label,Function.update_self]
    exact Bool.false_xor _
  have hne : right n _ j ≠ right n _ (tailBit E.cost) := fun e => he (right_inj _ _ e)
  rw [Function.update_of_ne hne,join_right,join_right,label,Function.update_of_ne he]

variable {N : ℕ → ℕ} {F : ℕ → Expr}

theorem gate_uniform (hn : Fast N) (hf : Printable F)
    (hp : Printable (fun z : ℕ => F z.unpair.1)) (h : ∀ i, Good (N i) (F i)) :
    let W := fun i => flatWidth (N i) 0 (F i).cost
    Fast W ∧ Uniform parameters W (fun i => gate (h i)) ∧
      Uniform parameters W (fun i => dagger (gate (h i))) := by
  intro W
  have he : Uniform parameters W (fun i => gate (h i)) :=
    flat_print (l:=N) (e:=fun _ => 0) (h:=fun i => (F i).cost)
      (R:=fun i => (F i).rows (N i)) (O:=fun i _ => out (N i) (F i).cost) hn (fast_const 0) hf.cost (hp.rows (hn.comp TMPair.unpair.fst) TMPair.unpair.snd)
      (print_out (s:=fun z : ℕ => N z.unpair.1) (c:=fun z : ℕ => (F z.unpair.1).cost) (hn.comp TMPair.unpair.fst) hp.cost) (fun i => (h i).safe _ le_rfl)
      (fun i => result (h i))
  exact ⟨flatWidth_fast hn (fast_const 0) hf.cost,he,TMAdjoint.uniform_dagger he⟩

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Execute
section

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
    Trace F (execute Z p g K d u r b q c V F) (g*q) :=
  Bridge.placed_trace (g:=g) (m:=head r c) (n:=restSize K d u r b q c N)
    (cut K d u r b q c N) V
    (RowMove.Guarded.calls g K d u r b (2*c) (ticks c) (inletCount r c) q
      (loader Z (index r b q c)) F)

theorem price (Z : Request → ℤ) (p g K d u r b q c : ℕ)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1)) :
    (execute Z p g K d u r b q c V F).length =
      2*V.length + (g*(2*(RowMove.Loader.circuit K d u r b (2*c) (ticks c)).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
      2*(loader Z (index r b q c)).length + 2*head r c) + (g*q)*F.length) := by
  refine (Bridge.placed_length (cut K d u r b q c N) V (batch Z g K d u r b q c F)).trans ?_
  exact congrArg (2*V.length + ·)
    (RowMove.Guarded.total_length g K d u r b (2*c) (ticks c) (inletCount r c) q
      (loader Z (index r b q c)) F)

theorem exact_error (Z : Request → ℤ) (q b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (V : Circuit (p+g*head r c)) (F : Circuit (N+1))
    (v : Space (p+g*head r c)) (f : Bits (g*head r c)) (x : Space p)
    (hv : run V v = slot (flat p (g*head r c)) f x)
    (y z : Rows g K d r c) (hy : obeys f y) (hz : obeys f z) :
    let C := execute Z p g K d u r b q c V F
    let B : Circuit (g*rowSize K d u r b q c N) := batch Z g K d u r b q c F
    ‖run C (attach v (tailState N b q hu hp y)) - attach v (tailState N b q hu hp z)‖ =
      ‖v‖ * ‖run B (rowState N b q hu hp y) - rowState N b q hu hp z‖ :=
  Bridge.placed_error (cut K d u r b q c N) V (batch Z g K d u r b q c F)
    f v x hv (tailState N b q hu hp y) (tailState N b q hu hp z)
    (rowState N b q hu hp y) (rowState N b q hu hp z)
    (joined N b q hu hp y hy) (joined N b q hu hp z hz)

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Act
section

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
    run (gather k m p w B) (start B q u) = basis B q u (input u) (slots B q u) := by
  refine output (s:=header k m p) (n:=half k m w B) (load_live k m p w B)
    (load_safe k m p w B) (u:=scratch k m p w B) (Nat.le_add_right _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨hx,ha⟩ := controls B hv
  have hh := ends B (control q u) hv
  obtain ⟨hy,hl⟩ := GroupWire.Read.run (B:=B) ha hx hh h
  have hz : v (bound k m p w B) = false :=
    (GroupWire.rank_zero (concat_run (concat_run (concat_run h).1).1).1).1
  have he := buffer_read ((values_out hl).join (values_out hy)) hz i
  exact (congrArg (fun b => get (half k m w B) (fun _ => false) i ^^ b) he).trans
    (zero_slot B q u i)

theorem unload (B : ℕ) (q : Requests p m) (u : Source p w k) :
    run (scatter k m p w B) (basis B q u (slots B q u) (input u)) =
      basis B q u (slots B q u) (remain B q u) := by
  refine output (s:=header k m p) (n:=half k m w B) (store_live k m p w B)
    (store_safe k m p w B) (u:=scratch k m p w B) (Nat.le_add_left _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨hx,ha⟩ := controls B hv
  have hh := sends (control q u) hv
  have hy := (GroupWire.Write.run (B:=B) ha hx hh h).1
  have hz : v (bound k m p w B) = false :=
    (GroupWire.rank_zero (concat_run (concat_run (concat_run h).1).1).1).1
  have he := buffer_read (values_out hy) hz i
  exact (congrArg (fun b => get (half k m w B) (input u) i ^^ b) he).trans (xor_word B q u i)

theorem action (B : ℕ) (q : Requests p m) (u : Source p w k) :
    run (circuit k m p w B) (start B q u) = finish B q u := by
  rw [circuit,run_append,load]
  exact swapped (e:=control q u) (x:=slots B q u) (y:=input u) (z:=remain B q u)
    (unload B q u)

theorem linear {I : Type*} [Fintype I] (B : ℕ) (q : I → Requests p m)
    (u : I → Source p w k) (c : I → ℂ) :
    let x := ∑ i, c i • start B (q i) (u i)
    let y := ∑ i, c i • finish B (q i) (u i)
    let C := circuit k m p w B
    run C x = y ∧ run (dagger C) y = x := by
  intro x y C
  have h : run C x = y := by simp only [C,x,y,map_sum,map_smul,action]
  exact ⟨h,by rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Word
section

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
    (same E F).test v = decide (E.test v = F.test v) := by
  simp only [same,either,meet,neg]
  cases E.test v <;> cases F.test v <;> rfl

theorem either_eq (E F : Expr) (v : ℕ → Bool) :
    (either E F).test v = (E.test v || F.test v) := by
  simp only [either,meet,neg]
  cases E.test v <;> cases F.test v <;> rfl

theorem xor_eq (E F : Expr) (v : ℕ → Bool) :
    (xor E F).test v = (E.test v ^^ F.test v) := by
  change (!(same E F).test v) = _
  rw [same_eq]
  cases E.test v <;> cases F.test v <;> rfl

theorem all_test (m : ℕ) (F : ℕ → Expr) (x : ℕ → Bool) :
    (every m F).test x = true ↔ ∀ i < m, (F i).test x = true :=
  decide_eq_true_iff

def atWord (s m k : ℕ) :=
  every m fun i => same (bit (s+i)) (const (k.testBit i))

theorem word_good (hs : s+m ≤ n) (k : ℕ) : Good n (atWord s m k) :=
  Good.every (fun _ hi => (atom (by omega)).same (constant _)) (fun _ _ => rfl)

theorem word_cost (s m k : ℕ) : (atWord s m k).cost = 1+(17+2)*m := by
  simp [atWord,every,same,either,neg,meet,bit,const]

theorem word_print {a w : α → ℕ} (ha : Fast a) (hw : Fast w) (hi : Fast i) :
    Printable (fun z => atWord (a z) (w z) (i z)) :=
  Printable.every (F:=fun z j => same (bit (a z+j)) (const ((i z).testBit j))) hw
    (fun hj => (print_bit (nplus ha hj)).same (print_const (bit_fast.comp (hi.pair hj))))

def Reads (x : ℕ → Bool) (s m k : ℕ) := ∀ i < m, x (s+i) = k.testBit i

theorem word_test {r : ℕ} (h : Reads x s m r) (hr : r < 2^m) (hk : k < 2^m) :
    (atWord s m k).test x = true ↔ r = k := by
  rw [atWord,all_test]
  constructor
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have he := hh i hi
      rw [same_eq,decide_eq_true_eq] at he
      exact (h i hi).symm.trans he
    have hj : 2^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (hr.trans_le hj),Nat.div_eq_of_lt (hk.trans_le hj)]
  · rintro rfl i hi
    rw [same_eq,decide_eq_true_eq]
    exact h i hi

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Execute TM
section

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
    Fast (fun z => head (R z) (T z)) := by
  simp only [head,Fan.bytes_eq,sq]
  exact fadd (span_long hc)
    (fmul (fast_const 4) (fmul (fmul hr hr) (fmul (fast_const 2) hc)))

theorem width_fast (hZ : Fast Z) (hk : Fast L)
    (hd : Fast (fun z => Nat.clog 2 (D z))) (hu : Fast (fun z => Nat.clog 2 (U z)))
    (hr : Fast R) (hb : Fast B) (hc : Fast T) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hf : Generation.Uniform parameters _ F) :
    Fast (fun z => restSize (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (J z)) :=
  RawShuffle.difference (RowMove.Guarded.generated hk hd hu hr hb (fmul (fast_const 2) hc)
    (RowMove.Matrix.ticks_fast hc) (count_fast hr hc) (store_fast hr hb hq hc)
    hj hq hq₁ (loader_uniform hZ hr hb hq hc) hf).1 (head_fast hr hc)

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
      Generation.Uniform parameters w (fun z => dagger (C z)) := by
  have h := RowMove.Matrix.generated hZ hg hg₁ hk hd hu hr hb hc hj hq hq₁ hf
  have hn := width_fast hZ hk hd hu hr hb hc hj hq hq₁ hf
  have h₀ := head_fast hr hc
  have hu' := Bridge.placed_uniform hs hg h₀ hn
    (fun z => cut (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (J z)) hv h.2.1
  exact ⟨fadd (fadd hs (fmul hg h₀)) (fmul hg hn),hu',TMAdjoint.uniform_dagger hu'⟩

end Cell
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Fast
section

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
theorem header_fast : Fast (fun z => header (K z) (M z) (P z)) :=
  nprod (nplus hk hm) (succ_fast.comp hp)
include hk hm in
theorem lens_fast : Fast (fun z => lens (K z) (M z)) :=
  nprod hm (RankScan.width_fast (nplus hk hm))
include hk hw in
theorem letters_fast : Fast (fun z => letters (K z) (W z)) :=
  nprod hk (succ_fast.comp hw)
include hk hm hw hr in
theorem packed_fast : Fast (fun z => packed (K z) (M z) (W z) (R z)) :=
  nplus (lens_fast hk hm) (nprod (nprod hm hr) (succ_fast.comp hw))
include hk hm hw hr in
theorem half_fast : Fast (fun z => half (K z) (M z) (W z) (R z)) :=
  nplus (letters_fast hk hw) (packed_fast hk hm hw hr)
include hk hm hp hw hr in
theorem bound_fast : Fast (fun z => bound (K z) (M z) (P z) (W z) (R z)) :=
  nplus (header_fast hk hm hp) (half_fast hk hm hw hr)
include hk hm hp hw hr in
theorem scratch_fast : Fast (fun z => scratch (K z) (M z) (P z) (W z) (R z)) :=
  nplus (GroupWire.Read.fee_fast hk hm hp hw hr) (GroupWire.Write.fee_fast hk hm hp hw hr)
include hk hm hp hw hr in
theorem room_fast : Fast (fun z => room (K z) (M z) (P z) (W z) (R z)) :=
  flatWidth_fast (bound_fast hk hm hp hw hr) (half_fast hk hm hw hr) (scratch_fast hk hm hp hw hr)

include hk hm hp hw hr
theorem load_steps_fast :
    TableRows (fun z => loadSteps (K z) (M z) (P z) (W z) (R z)) :=
  fun {_} hi => GroupWire.Read.rows_fast (bound_fast hk hm hp hw hr) hk hm hp hw hr
    (wordAt_fast (fast_const 0) (succ_fast.comp hp))
    (wordAt_fast (nprod hk (succ_fast.comp hp)) (succ_fast.comp hp))
    (wordAt_fast (header_fast hk hm hp) (succ_fast.comp hw)) hi
theorem store_steps_fast :
    TableRows (fun z => storeSteps (K z) (M z) (P z) (W z) (R z)) :=
  fun {_} hi => GroupWire.Write.rows_fast (bound_fast hk hm hp hw hr) hk hm hp hw hr
    (wordAt_fast (fast_const 0) (succ_fast.comp hp))
    (wordAt_fast (nprod hk (succ_fast.comp hp)) (succ_fast.comp hp))
    (wordAt_fast (nplus (header_fast hk hm hp) (lens_fast hk hm)) (succ_fast.comp hw)) hi

theorem load_bits_fast :
    TableBits (fun z => loadBits (K z) (M z) (P z) (W z) (R z)) := by
  have hl := bound_fast hk hm hp hw hr
  intro i hi
  exact buffer_fast hl (packed_fast hk hm hw hr)
    (joinAt_fast (lens_fast hk hm)
      (interleave_fast (RankScan.width_fast (nplus hk hm)) (GroupWire.lengths_fast hl hk hm hp))
      (interleave_fast (succ_fast.comp hw) (GroupWire.Read.payload_fast hl hk hm hp hw hr))) hi

theorem store_bits_fast :
    TableBits (fun z => storeBits (K z) (M z) (P z) (W z) (R z)) := by
  have hl := bound_fast hk hm hp hw hr
  intro i hi
  exact buffer_fast hl (letters_fast hk hw)
    (interleave_fast (succ_fast.comp hw) (GroupWire.Write.payload_fast hl hk hm hp hw hr)) hi

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Compare
section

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
      (tile ((A 0).cost+((B 0).cost+7)) (ltRow s (A 0).cost (B 0).cost A B)) := by
  apply tile_safe
  intro i hi
  let r := (s+1)+((A 0).cost+((B 0).cost+7))*i
  have h₁ := (ha.good i hi).safe r (by unfold r; omega)
  have h₂ := (hb.good i hi).safe (r+(A 0).cost) (by unfold r; omega)
  rw [ha.fixed i hi] at h₁
  rw [hb.fixed i hi] at h₂
  have hp := (ha.good i hi).positive
  have hq := (hb.good i hi).positive
  rw [ha.fixed i hi] at hp
  rw [hb.fixed i hi] at hq
  refine concat_safe h₁ (concat_safe h₂ ?_)
  apply cmp_safe
  · unfold out; omega
  · unfold out; omega
  · omega

theorem value_lt (B : Bus) (m : ℕ) (x : ℕ → Bool) : value B m x < 2^m := by
  unfold value
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_succ]
    split <;> omega

theorem value_step (A B : Bus) (k : ℕ) (x : ℕ → Bool) :
    (if (A k).test x = (B k).test x then decide (value A k x < value B k x)
     else (B k).test x) = decide (value A (k+1) x < value B (k+1) x) := by
  have ha := value_lt A k x
  have hb := value_lt B k x
  have he (C : Bus) : value C (k+1) x = value C k x + if (C k).test x then 2^k else 0 :=
    Finset.sum_range_succ _ _
  rw [he,he]
  cases (A k).test x <;> cases (B k).test x <;> simp <;> omega

theorem lt_action (ha : Bounded n m A) (hb : Bounded n m B) (hs : n ≤ s)
    (hx : ∀ i < n, v i = x i) (h₀ : v s = false)
    (hv : Runs (s+1) (((A 0).cost+((B 0).cost+7))*m)
      (tile ((A 0).cost+((B 0).cost+7)) (ltRow s (A 0).cost (B 0).cost A B)) v)
    (hk : k ≤ m) :
    v (s+((A 0).cost+((B 0).cost+7))*k) = decide (value A k x < value B k x) := by
  induction k with
  | zero => simp [h₀,value]
  | succ k ih =>
    let r := (s+1)+((A 0).cost+((B 0).cost+7))*k
    obtain ⟨h₁,h'⟩ := concat_run (tile_run hv k hk)
    obtain ⟨h₂,h₃⟩ := concat_run h'
    have he := (ha.good k hk).correct r (by unfold r; omega) v x hx
    have hf := (hb.good k hk).correct (r+(A 0).cost) (by unfold r; omega) v x hx
    rw [ha.fixed k hk] at he
    rw [hb.fixed k hk] at hf
    have hm := cmp_result h₃
    have h₄ : r-1 = s+((A 0).cost+((B 0).cost+7))*k := by unfold r; omega
    have h₅ : r+(A 0).cost+(B 0).cost+6 = s+((A 0).cost+((B 0).cost+7))*(k+1) := by
      unfold r; rw [Nat.mul_succ]; omega
    rw [he h₁,hf h₂,h₄,h₅,ih (by omega),value_step] at hm
    exact hm

theorem Bounded.less (ha : Bounded n m A) (hb : Bounded n m B) :
    Good n (less m A B) := by
  refine ⟨by change 0 < 1+_; omega,?_,?_⟩
  · intro s hs
    exact concat_safe (by intro i _ h; contradiction) (lt_safe ha hb hs)
  intro s hs v x hx hv
  obtain ⟨h₀,h₁⟩ := concat_run hv
  have he := lt_action ha hb hs hx (h₀ 0 Nat.zero_lt_one) h₁ le_rfl
  change v (s+(1+((A 0).cost+((B 0).cost+7))*m)-1) = _
  rw [show s+(1+((A 0).cost+((B 0).cost+7))*m)-1 =
    s+((A 0).cost+((B 0).cost+7))*m by omega]
  exact he

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Sizes
section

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

theorem population_fast (side : Bool) : Fast (population side) := by
  cases side
  · exact input_fast.fst
  · exact input_fast.snd.fst

theorem rounds_fast : Fast rounds :=
  fmul (fast_const 2) (WalkPrinter.power_fast level_fast (A2TM.Small.const (HaarFinalParam.degree countPower)))

theorem capacity_fast : Fast capacity :=
  fmul (fmul (fast_const 2) rank_fast) (WalkPrinter.power_fast level_fast (A2TM.Small.const (HaarFinalParam.degree countPower)))

theorem rounds_eq (z : ℕ) :
    DigitalPulse.repeats (level z) (HaarFinalParam.degree countPower) = rounds z := by
  have h : 2*(level z:ℝ)^HaarFinalParam.degree countPower = (rounds z:ℝ) := by
    unfold rounds
    push_cast
    rfl
  rw [DigitalPulse.repeats,h,Nat.ceil_natCast]

theorem rounds_pos (z : ℕ) : 1 ≤ rounds z :=
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))

theorem labels_fast (side : Bool) : Fast (fun z => Nat.clog 2 (labels side z)) := by
  simp only [labels,Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fast_clog.comp (fadd (fadd (population_fast side) slots_fast) (fast_const 1))

theorem alphabet_fast : Fast (fun z => Nat.clog 2 (alphabet z)) := by
  simp only [alphabet,Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fadd (fast_clog.comp rank_fast) (fast_const 1)

theorem ample (z : ℕ) : 2*rank z ≤ alphabet z := by
  rw [alphabet,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem nonempty (z : ℕ) : 0 < alphabet z := Nat.pow_pos (by decide)

def base (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  carry (lead A C a dual z) (slots z) (bitsPerRow A a z+planesPerRow A a z)

theorem base_fast (A C a : ℝ) (dual : Bool) : Fast (base A C a dual) :=
  fadd (fadd (lead_fast A C a dual) (fmul slots_fast (fadd (bits_fast A a) (planes_fast A a))))
    (fast_const 1)

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Group Uniform
section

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
    Generation.Uniform parameters _ (fun z => gather (K z) (M z) (P z) (W z) (R z)) := by
  have h := TMPair.unpair.fst
  exact uniform (header_fast hk hm hp) (half_fast hk hm hw hr)
    (GroupWire.Read.fee_fast hk hm hp hw hr) (scratch_fast hk hm hp hw hr)
    (R:=fun z => loadSteps (K z) (M z) (P z) (W z) (R z))
    (O:=fun z => loadBits (K z) (M z) (P z) (W z) (R z))
    (load_steps_fast (hk.comp h) (hm.comp h) (hp.comp h) (hw.comp h) (hr.comp h))
    (load_bits_fast (hk.comp h) (hm.comp h) (hp.comp h) (hw.comp h) (hr.comp h))
    (fun z => load_live _ _ _ _ _) (fun z => load_safe _ _ _ _ _) (fun z => Nat.le_add_right _ _)

theorem scatter_uniform :
    Generation.Uniform parameters _ (fun z => scatter (K z) (M z) (P z) (W z) (R z)) := by
  have h := TMPair.unpair.fst
  exact uniform (header_fast hk hm hp) (half_fast hk hm hw hr)
    (GroupWire.Write.fee_fast hk hm hp hw hr) (scratch_fast hk hm hp hw hr)
    (R:=fun z => storeSteps (K z) (M z) (P z) (W z) (R z))
    (O:=fun z => storeBits (K z) (M z) (P z) (W z) (R z))
    (store_steps_fast (hk.comp h) (hm.comp h) (hp.comp h) (hw.comp h) (hr.comp h))
    (store_bits_fast (hk.comp h) (hm.comp h) (hp.comp h) (hw.comp h) (hr.comp h))
    (fun z => store_live _ _ _ _ _) (fun z => store_safe _ _ _ _ _) (fun z => Nat.le_add_left _ _)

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
      run (U z) x = y ∧ run (dagger (U z)) y = x := by
  have ha := gather_uniform hk hm hp hw hr
  have hb := swapped_uniform (header_fast hk hm hp) (half_fast hk hm hw hr)
    (scratch_fast hk hm hp hw hr) (scatter_uniform hk hm hp hw hr)
  have hc := TMAdjoint.uniform_append ha hb
  refine ⟨room_fast hk hm hp hw hr,hc,TMAdjoint.uniform_dagger hc,?_⟩
  intro z k m p w B
  exact ⟨gates k m p w B,fun _ _ q u c => linear B q u c⟩

end FourierSchur.OriginalAlphabet.GroupFlat

end
end

-- Digital Pulse Edge TM Path Fetch
section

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
    (finProdFinEquiv (Binary.component b im i j,k)).val = entryBit b p i.val j.val im k.val := by
  unfold entryBit
  rw [← Binary.component_val im i j]
  rfl

theorem packed.read {H : Block b p} (h : packed H x) (im : Bool) (i j : Fin b) (k : Fin p) :
    x (entryBit b p i.val j.val im k.val) = (part H i j im).getLsbD k.val := by
  rw [← address_val im i j k]
  exact (h _).trans (Binary.matrix_at H (im,i,j) k)

def componentTest (b p z i j k : ℕ) : Expr :=
  either (meet (bit z) (bit (entryBit b p i j true k)))
    (meet (neg (bit z)) (bit (entryBit b p i j false k)))

def fetch (b p m y a z k : ℕ) :=
  someOf b fun i => meet (atWord y m i) (someOf b fun j =>
    meet (atWord a m j) (componentTest b p z i j k))

theorem component_good (hp : Binary.result b p ≤ n) (hz : z < n)
    (i j : Fin b) (k : Fin p) : Good n (componentTest b p z i.val j.val k.val) := by
  have ht (im : Bool) : entryBit b p i.val j.val im k.val < n := by
    rw [← address_val im i j k]
    exact Fin.isLt _ |>.trans_le hp
  exact ((atom hz).meet (atom (ht true))).either ((atom hz).neg.meet (atom (ht false)))

theorem component_cost (b p z i j k : ℕ) : (componentTest b p z i j k).cost = 18 := rfl

theorem meet_cost (E F : Expr) : (meet E F).cost = E.cost+(F.cost+2) := rfl

theorem some_cost (m : ℕ) (F : ℕ → Expr) :
    (someOf m F).cost = 1+((F 0).cost+1+2)*m+1 := rfl

theorem fetch_cost (b p m y a z k : ℕ) :
    (fetch b p m y a z k).cost = 1+(1+(17+2)*m+(1+(1+(17+2)*m+(18+2)+1+2)*b+1+2)+1+2)*b+1 := by
  simp only [fetch,some_cost,meet_cost,word_cost,component_cost]

theorem fetch_good (hp : Binary.result b p ≤ n) (hz : z < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) (hk : k < p) : Good n (fetch b p m y a z k) := by
  refine Good.someOf (m:=b) (F:=fun i => meet (atWord y m i)
    (someOf b fun j => meet (atWord a m j) (componentTest b p z i j k))) ?_ (by intros; simp only [some_cost,meet_cost,word_cost,component_cost])
  intro i hi
  refine (word_good hy i).meet (Good.someOf (m:=b)
    (F:=fun j => meet (atWord a m j) (componentTest b p z i j k)) ?_ (by intros; simp only [some_cost,meet_cost,word_cost,component_cost]))
  intro j hj
  exact (word_good ha j).meet (component_good hp hz ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩)

theorem component_test {H : Block b p} (h : packed H x) (z : ℕ)
    (i j : Fin b) (k : Fin p) :
    (componentTest b p z i.val j.val k.val).test x = (part H i j (x z)).getLsbD k.val := by
  rw [componentTest,either_eq]
  simp only [meet,neg,bit,h.read]
  cases x z <;> simp

theorem fetch_test {H : Block b p} (h : packed H x) (z : ℕ) {i j : Fin b}
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val) (k : Fin p) :
    (fetch b p (Nat.clog 2 b) y a z k.val).test x = (part H i j (x z)).getLsbD k.val := by
  apply Bool.eq_iff_iff.mpr
  rw [fetch,some_test]
  constructor
  · rintro ⟨u,hu,h₁⟩
    obtain ⟨hu',hs⟩ := Bool.and_eq_true _ _ |>.mp h₁
    have hi := (word_test hy (address i).isLt (hu.trans_le (address_bound b))).mp hu'
    subst u
    obtain ⟨w,hw,h₂⟩ := (some_test _ _ _).mp hs
    obtain ⟨hw',he⟩ := Bool.and_eq_true _ _ |>.mp h₂
    have hj := (word_test ha (address j).isLt (hw.trans_le (address_bound b))).mp hw'
    subst w
    exact (component_test h z i j k).symm.trans he
  intro he
  refine ⟨i.val,i.isLt,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
  · exact (word_test hy (address i).isLt (address i).isLt).mpr rfl
  refine (some_test _ _ _).mpr ⟨j.val,j.isLt,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
  · exact (word_test ha (address j).isLt (address j).isLt).mpr rfl
  exact (component_test h z i j k).trans he

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Program
section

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
      Generation.Uniform parameters w (fun z => dagger (U z)) :=
  Cell.generated hZ (base_fast A C a dual) slots_fast slots_pos limit_fast
    (labels_fast side) alphabet_fast rank_fast capacity_fast (depth_fast A a) hm
    rounds_fast rounds_pos (V:=drive A C a dual V) (printer hv) hf

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Compare TM
section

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
    Printable (fun t => less (z t) (A t) (B t)) := by
  have hu := (ha (fast_const 0)).cost
  have hv := (hb (fast_const 0)).cost
  have hw := nplus hu (nplus hv (fast_const 7))
  refine ⟨nplus (fast_const 1) (nprod hw hz),?_⟩
  intro s j hs hj
  refine concat_fast (fast_const 1) (fun _ => fast_fixed (fast_const false)) ?_ hj
  intro t ht
  refine tile_fast hw ht ?_
  intro k l hk hl
  have hr := nplus (nplus hs (fast_const 1)) (nprod hw hk)
  have hx := nplus hr hu
  refine concat_fast hu ((ha hk).rows hr) ?_ hl
  intro q hq
  exact concat_fast hv ((hb hk).rows hx) (fun hi =>
    cmp_fast (nplus hx hv) (print_out hr hu) (print_out hx hv)
      (nat_sub.comp (hr.pair (fast_const 1))) hi) hq

theorem print_entry {B P I J : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hi : Fast I) (hj : Fast J) (im : Bool) (hk : Fast i) :
    Fast (fun z => entryBit (B z) (P z) (I z) (J z) im (i z)) :=
  nplus hk (nprod hp (nplus (nplus hj (nprod hb hi))
    (nprod (nprod hb hb) (fast_const im.toNat))))

theorem print_component {B P I J : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hz : Fast z) (hi : Fast I) (hj : Fast J) (hk : Fast i) :
    Printable (fun t => componentTest (B t) (P t) (z t) (I t) (J t) (i t)) :=
  ((print_bit hz).meet (print_bit (print_entry hb hp hi hj true hk))).either
    ((print_bit hz).neg.meet (print_bit (print_entry hb hp hi hj false hk)))

theorem read_matrix {B P M Y A : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hm : Fast M) (hy : Fast Y) (ha : Fast A) (hz : Fast z) :
    Readable (fun t => fetch (B t) (P t) (M t) (Y t) (A t) (z t)) := by
  intro k hk
  unfold fetch
  refine Printable.someOf hb ?_
  intro i hi
  refine (word_print hy hm hi).meet (Printable.someOf hb ?_)
  intro j hj
  exact (word_print ha hm hj).meet (print_component hb hp hz hi hj hk)

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Active
section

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
    (h : agree v b x) : Cell.obeys (data (lift v) (arrays b)) x := by
  intro j
  change read (rows g (span (ticks c)+bytes r (2*c))) _ j = _
  rw [data_at,RowMove.Hold.label,(h j).1,(h j).2]
  rfl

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
      ‖t‖ * ‖run P (rowState N B q hu hp y) - rowState N B q hu hp w‖ :=
  Cell.exact_error Z q B hu hp (board (m:=m) c (bytes r (2*c)) hg i V) F
    (input m n g r c b X) (data (lift v) (arrays b))
    (retainedData v (arrays b) (Fan.held z (bundle (arrays b)) x))
    (display hg i V z (arrays b) v h X x hv)
    y w (obeys v b y hy) (obeys v b w hw)

end Active
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Decision
section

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
    value B m x = k % 2^m := by
  induction m with
  | zero => simp [value,Nat.mod_one]
  | succ m ih =>
    rw [value,Finset.sum_range_succ,residue_bit,h m (by omega)]
    exact congrArg (· + _) (ih (fun i hi => h i (by omega)))

def bus (s : ℕ) : Bus := fun i => bit (s+i)
def known (k : ℕ) : Bus := fun i => const (k.testBit i)

theorem bus_good (h : s+m ≤ n) : Bounded n m (bus s) :=
  ⟨fun _ hi => atom (by omega),fun _ _ => rfl⟩

theorem known_good (k : ℕ) : Bounded n m (known k) :=
  ⟨fun _ _ => constant _,fun _ _ => rfl⟩

theorem bus_value (h : Reads x s m k) (hk : k < 2^m) : value (bus s) m x = k :=
  (value_binary (B:=bus s) (k:=k) (m:=m) (x:=x) h).trans (Nat.mod_eq_of_lt hk)

theorem bus_print (hi : Fast i) : Readable (fun t => bus (i t)) :=
  fun hj => print_bit (nplus hi hj)

theorem known_print (hi : Fast i) : Readable (fun t => known (i t)) :=
  fun hj => print_const (bit_fast.comp (hi.pair hj))

variable {a y r : ℕ}
theorem fetched_good (hp : Binary.result b p ≤ n) (hz : r < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) : Bounded n p (fetch b p m y a r) :=
  ⟨fun _ hi => fetch_good hp hz hy ha hi,fun _ _ => by simp only [fetch_cost]⟩

def check (b p m y a r s : ℕ) :=
  let D := fetch b p m y a r
  xor (less p (bus s) D) (D (p-1))

theorem check_good (hp : Binary.result b p ≤ n) (hz : r < n)
    (hy : y+m ≤ n) (ha : a+m ≤ n) (hs : s+p ≤ n) (hp' : 0 < p) :
    Good n (check b p m y a r s) :=
  ((bus_good hs).less (fetched_good hp hz hy ha)).xor (fetch_good hp hz hy ha (by omega))

theorem check_print {B P M Y A S : α → ℕ} (hb : Fast B) (hp : Fast P)
    (hm : Fast M) (hy : Fast Y) (ha : Fast A) (hz : Fast z) (hs : Fast S) :
    Printable (fun t => check (B t) (P t) (M t) (Y t) (A t) (z t) (S t)) := by
  have hd : Readable (fun t => fetch (B t) (P t) (M t) (Y t) (A t) (z t)) := read_matrix hb hp hm hy ha hz
  exact (Readable.less (A:=fun t => bus (S t)) (B:=fun t => fetch (B t) (P t) (M t) (Y t) (A t) (z t)) (bus_print hs) hd hp).xor (hd (nat_sub.comp (hp.pair (fast_const 1))))

theorem check_action {H : Block b p} (h : packed H x) (r : ℕ) {i j : Fin b}
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val)
    {u : Fin (2^p)} (hu : Reads x s p u.val) (hp : 0 < p) :
    (check b p (Nat.clog 2 b) y a r s).test x = passed (part H i j (x r)) u := by
  let D := fetch b p (Nat.clog 2 b) y a r
  let w := part H i j (x r)
  have hd (t : ℕ) (ht : t < p) : (D t).test x = w.getLsbD t :=
    fetch_test h r hy ha ⟨t,ht⟩
  have he : value D p x = w.toNat :=
    (value_binary (k:=w.toNat) (fun t ht => hd t ht)).trans (Nat.mod_eq_of_lt w.isLt)
  change (xor (less p (bus s) D) (D (p-1))).test x = passed w u
  rw [xor_eq,hd _ (by omega),← BitVec.msb_eq_getLsbD_last]
  change (decide (value (bus s) p x < value D p x) ^^ w.msb) = _
  rw [bus_value hu u.isLt,he]
  rfl

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end
