import Reference.Interactions.LinkPlan
import Reference.Interactions.NextBandFinish
import Reference.Interactions.PriceChecked
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Interactions.ApproximateDesigns
import Reference.SchurTransform.TrimmingCost
import Reference.HarmonicAnalysis.HaarFinalTraceGroup
import Reference.RowOperations.RowCutBound
import Reference.RowOperations.LastRow
import Reference.QueryCircuits.QueryScanSort
import Reference.Synthesis.UniformSynthesis
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.Gaussian.Sign
import Reference.Interactions.AlphabetTransport
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Interactions.ShareNarrow
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.RowOperations.RowRecursionPathRead

-- Recursion Node Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dimension-dependent charges on the actual gate lists. In particular the
factor 22 for a controlled tensor device is applied to that occurrence only.
No worst-case replacement of all tensor requests by the largest one. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open Model QueryPhysical RowHalvingScale
open InteractionLayerLedger (Guard)
variable {lib : Library} {w : ℕ → ℝ} {k n m : ℕ} {l : List ℕ}
  {X : Type} {x : X → Space n} {y : X → Space m} {B δ : ℝ}

def Weighted (lib : Library) (w : ℕ → ℝ) : Prop :=
  ∀ n b c, lib n b c → (c.length:ℝ) ≤ w b

theorem Weighted.extend (h : Weighted lib w) : Weighted (Extended lib) w := by sorry

theorem Weighted.guard (h : Weighted lib w) : Weighted (Guard lib) (fun b => 22*w b) := by sorry

theorem Weighted.billed (h : Weighted lib w) {c : Circuit n} (hc : Billed lib c k l) :
    (c.length:ℝ) ≤ k + (l.map w).sum := by sorry

theorem Weighted.move (h : Weighted lib w) (hc : TracedMove lib x y B δ l) :
    RectShift.Move x y (B + (l.map w).sum) δ := by sorry

theorem Weighted.charge (h : Weighted lib w) (hc : TracedMove lib x y B δ l) :
    0 ≤ B + (l.map w).sum := by sorry

def devicePrice (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (a : ℕ) :=
  ((liveRows s [a]).map (reserve B p g)).sum

theorem device_sum (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (l : List ℕ) :
    (l.map (devicePrice s B p g)).sum = ((liveRows s l).map (reserve B p g)).sum := by sorry

theorem guarded_sum (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (l : List ℕ) :
    (l.map (fun b => 22 * devicePrice s B p g b)).sum =
      22 * ((liveRows s l).map (reserve B p g)).sum := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Cycle Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact cycle width and flag generation on the full tableau bank -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark tagged wires budget)
open SmallLayer (after)
open SmallCost (tag prep)
variable {k : ℕ} {α : Type} [Data α] {f g : α → ℕ}

theorem nplus (hf : Fast f) (hg : Fast g) : Fast (fun i => f i + g i) := by sorry

theorem nprod (hf : Fast f) (hg : Fast g) : Fast (fun i => f i * g i) := by sorry

theorem npow (hf : Fast f) (s : ℕ) : Fast (fun i => f i ^ s) := by sorry

theorem tag_fast : Fast SmallCost.tag := by sorry

theorem prep_fast : Fast prep := by sorry

theorem price_fast : Fast price := by sorry

theorem fee_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => SmallYoung.fee (f q+1) (g q)) := by sorry

theorem budget_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => budget (f q) (g q)) := by sorry

abbrev cycleWidth (k p : ℕ) := wires k + budget k p

theorem cycleWidth_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => cycleWidth (f q) (g q)) := by sorry

theorem compare_fits (k p : ℕ) : flagWidth k + after k ≤ cycleWidth k p := by sorry

def cycleTag (k p d : ℕ) : Circuit (cycleWidth k p) :=
  widen (compare_fits k p) (placeCompare k d)

theorem cycleTag_cost (k p d : ℕ) :
    1 ≤ (cycleTag k p d).length ∧ (cycleTag k p d).length ≤ price k := by sorry

theorem widen_from_pad {a : ℕ} (hn : n ≤ N) (h : N ≤ n+a)
    {x y : Space n} {C : Circuit N}
    (he : run C (ReachPad hn x) = ReachPad hn y) :
    run (widen h C) (clean n a x) = clean n a y := by sorry

theorem clean_inverse {a : ℕ} {x y : Space n} {C : Circuit (n+a)}
    (h : run C (clean n a x) = clean n a y) :
    run (dagger C) (clean n a y) = clean n a x := by sorry

theorem cycleTag_run (hk : 0 < k) (p : ℕ) (i d : Digit k) (v : Space (after k)) :
    run (cycleTag k p i.val) (clean (wires k) (budget k p) (tagged (off d) v)) =
      clean (wires k) (budget k p) (tagged (mark i d) v) := by sorry

theorem cycleTag_inverse_run (hk : 0 < k) (p : ℕ) (i d : Digit k) (v : Space (after k)) :
    run (dagger (cycleTag k p i.val)) (clean (wires k) (budget k p) (tagged (mark i d) v)) =
      clean (wires k) (budget k p) (tagged (off d) v) := by sorry

theorem uniform_cycleTag {u v d : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hd : Fast d) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => cycleTag (u q) (v q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Account for the physical length tag and the two conversion circuits
of the direct implementation of Lemma 6.1. This path explicitly pays the
extra factor M+1 for the separate controlled sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale (scale power enlarged)
open QueryPulseThreshold (threshold pulseDegree)
open InteractionLayerLength (tagFee adaptFee bill)
open SmallCycleControl (bits registers)
open RectRegisters (A)
open InteractionLayerLedger (fee)
open BitCircuit (width width_function)
variable {M d N B t : ℕ}

def direct (M N B : ℕ) := (M+1)*(150000*M*N^2+22*B)

theorem direct_le (hm : 1 ≤ M) (hn : 1 ≤ N)
    (hM : Nat.clog 2 (M+1) ≤ N^2) (hd : Nat.clog 2 d ≤ N^2) (B : ℕ) :
    fee M d B ≤ direct M N B := by sorry

theorem lengths {A₀ : ℝ} (hN : threshold (power A₀) 1 10 ≤ N)
    (hm : 1 ≤ M) (hM : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N) (B : ℕ) :
    fee M d B ≤ direct M N B := by sorry

def slice (M N t : ℕ) (A₀ : ℝ) :=
  M*N^(pulseDegree (power A₀) 1 10+4*t+21)

theorem slice_le {l : List PhaseLogCalls.Query} (hl : l.length ≤ N^3)
    (M t : ℕ) (A₀ : ℝ) :
    bill M N 10 t (A₀+1+1) l ≤ slice M N t A₀ := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The terminal inverse 5.5 extension in Algorithm 5.3. Both
rectangles use their own actual narrow Fourier circuit; the child
has no additional tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open GateBounds (narrow)
open RowHalving (loss)
open QueryPhysical (Library)

theorem ending (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (forward L M r v T) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single witness supplies the full workspace, both runs and
transcripts, ordinary count, square sum and maximum dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open QueryPhysical Model
open InitSchedule (size)
open InitCapacity (factor)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {M r v L J b Q F : ℕ} {A B H : ℝ} {lib : Library} {T : Call → List ℕ}

def Certificate {X : Type} {n m : ℕ} (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (S : ℕ) (H : ℝ) (w : List ℕ) : Prop :=
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g w ∧ Billed (Extended lib) (dagger c) g w.reverse ∧
      Bounded S H w ∧ Bounded S H w.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+S*R ∧ (dagger c).length ≤ g+S*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ

theorem certify {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    {δ : ℝ} {S : ℕ} {w : List ℕ} (h : Trace lib x y B δ w) (hw : Bounded S H w) :
    Certificate lib x y B δ S H w := by sorry

def budget (M L J Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  (2*(J:ℝ)+4)*Q + 3*(g+g') + extra M L A B K C e c

theorem conclude (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    {g g' K C : ℝ} {e c : ℕ} (hs : Compiled lib L M r v J Q F H (allot A L) T)
    (hx : Trace lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
      (RowHalvingPaid.cost L M r v J b Q A B g g' K C e c) (Real.exp (-A*L))
      (history (upper L M r v T) (lower L M r v T) J ++ (forward L M r v T).reverse)) :
    Certificate lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
      (budget M L J Q A B g g' K C e c) (Real.exp (-A*L)) ((2*J+4)*F) H
      (logbook L M r v J T) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The guarded terminal extension with charged controlled devices. Both
rectangles use their own actual narrow Fourier circuit; the child
has no additional tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open GateBounds (narrow)
open RowHalving (loss)
open QueryPhysical (Library)

open RowRecursionLedger (Under plain_bill)

theorem promote {L M r v J Q F : ℕ} {H δ : ℝ} {lib : Library} {T : Call → List ℕ}
    (hc : Compiled lib L M r v J Q F H δ T) :
    Compiled (Under lib) L M r v J Q F H δ T := by sorry

theorem guarded_end (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Extend (Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingScale.endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (forward L M r v T) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.5 at the actual rounded parameters. Both directions share
one circuit and the same ordinary charge. The ordered list of tensor
calls alternates with the child exactly as in the row-extension script. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionLedger
open RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open QueryPhysical (Library)
open RowHalvingScale (Shift Extend Bounded)
variable {L M u s w : ℕ} {A B : ℝ} {T : Change → List ℕ}
  {lib : Library} {lE : List ℕ} {F E : ℕ} {H : ℝ}

def BilledSupply (lib : Library) (L M u s w : ℕ) (G : Change → ℝ) (δ : ℝ)
    (T : Change → List ℕ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    Shift lib a.cap a.alphabet a.limit ha
      (Real.exp (-Real.pi * deformation L u)) (G a) δ (T a)

def script (L M u s w : ℕ) (T : Change → List ℕ) (lE : List ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  T ⟨M,u,w,false⟩ ++ (T ⟨M,d,v,true⟩).reverse ++ lE ++
    T ⟨M,rows L u s,v,false⟩ ++ (T ⟨M,s,w,true⟩).reverse

theorem script_bound (ht : ∀ a ∈ changes L M u s w, Bounded F H (T a)) (he : Bounded E H lE) :
    Bounded (4*F+E) H (script L M u s w T lE) := by sorry

theorem physical (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {T : Change → List ℕ} {lE : List ℕ}
      {L M u s w : ℕ} {g E : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    BilledSupply lib L M u s w G (tolerance A L) T →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    Extend (Under lib) M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (script L M u s w T lE) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Pulse Sparse Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Reading H.1 sparse requests from the data registers

For r = 1 the low p bits of a routed letter are precisely its group.
Each of the K slots is either the actual group with a zero high bit or
the padding sentinel. The first / second word choice is a coherent bit.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.HaarTail FourierSchur.HaarPulse
namespace FourierSchur.PulseSparse

variable {p b m K k l : ℕ}

abbrev Symbol (p : ℕ) := Fin (2*(2^p*1))
abbrev Routed (p k l : ℕ) := Bool × PairWords k l (2^p) 1

def groupOf (v : Symbol p) : Word p := ((HaarExpand.alphabet (2^p) 1).symm v).2.1

theorem group_value (v : Symbol p) : (groupOf v).val = v.val % 2^p := by sorry

theorem symbol_width (p : ℕ) : width (Symbol p) = p+1 := by sorry

theorem group_cost (p : ℕ) :
    HasCost (fun v : Symbol p => key (groupOf v)) ((p+1)*2) := by sorry

def request (K : ℕ) (v : Fin k → Symbol p) (i : Fin K) : Option (Word p) :=
  if h : i.val < k then some (groupOf (v ⟨i.val,h⟩)) else none

theorem request_mem (hk : k ≤ K) (v : Fin k → Symbol p) (a : Word p) :
    a ∈ occupied (request K v) ↔ 0 < groupCountWord a v := by sorry

def requests (K : ℕ) (v : Routed p k l) : Requests p K :=
  if v.1 then request K v.2.2 else request K v.2.1

theorem actual_addresses (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (x : PairWords k l (2^p) 1) (a : Word p) :
    a ∈ occupied (requests K (d.which,x)) ↔ 0 < routeCount d a x := by sorry

theorem request_cost (p k K : ℕ) :
    From (fun x : Fin k → Symbol p => x) (fun x => codeQ (request K x)) (K*((p+1)*2)) := by sorry

def queryCost (K p : ℕ) := 7*K*(p+1)

theorem requests_cost (p k l K : ℕ) :
    From (fun v : Routed p k l => v) (fun v => codeQ (requests K v)) (queryCost K p) := by sorry

structure Carrier (p b m k l : ℕ) where
  x : Modes p b
  data : Routed p k l
  bound : (support x).card ≤ m

def frame (K : ℕ) (z : Carrier p b m k l) : Frame p b m K :=
  ⟨z.x,requests K z.data,z.bound⟩

abbrev Raw (p b m k l : ℕ) := Table p b m × Routed p k l

def src (z : Carrier p b m k l) : Raw p b m k l :=
  (rows m z.x (support z.x),z.data)

def dst (K : ℕ) (z : Carrier p b m k l) : Bool × Raw p b m k l :=
  ((opened (frame K z)).1,(opened (frame K z)).2.1,z.data)

theorem src_inj : Function.Injective (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) := by sorry

theorem src_forward (p b m k l K : ℕ) :
    From (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (dst K)
      (queryCost K p + forwardCost p b m K) := by sorry

theorem src_backward (p b m k l K : ℕ) :
    From (dst (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K) src (compressCost p b m) := by sorry

def rawWidth (p b m k l : ℕ) := m*(p+1+b) + (1+(k*(p+1)+l*(p+1)))

theorem raw_width (p b m k l : ℕ) : width (Raw p b m k l) = rawWidth p b m k l := by sorry

def accessPrice (p b m k l K : ℕ) :=
  192*(queryCost K p + forwardCost p b m K + compressCost p b m) +
    3*(rawWidth p b m k l+(1+rawWidth p b m k l))

theorem actual_circuit (p b m k l K : ℕ) :
    Reach (fun z : Carrier p b m k l => NandCompiler.ket (code (src z)))
      (fun z => NandCompiler.ket (code (dst K z))) (accessPrice p b m k l K) := by sorry

theorem actual_physical (p b m k l K : ℕ) :
    PhysicalRouting.Reversible (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (dst K)
      (accessPrice p b m k l K) := by sorry

end FourierSchur.PulseSparse

end
end

-- Digital Pulse Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. A uniform binary approximation to the physical scale

Combine the half-cell offset, the oscillator normalization and the
repetition count before rounding. Only the resulting integer is used
by the reversible arithmetic. Its last bit can be chosen on either
side of a dyadic tie.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open SmallEraseTM EffectiveLibraryBits A2TM
open scoped Real Matrix.Norms.L2Operator
variable {r q κ f e : ℕ} {z : ℤ}

/-- The multiplier for the odd integer coordinates 2*j+1. -/
def coeff (r q κ : ℕ) : ℝ :=
  √(Real.pi / (4*(r:ℝ)*2^κ*((q:ℝ)^2)))

theorem coeff_pos (hr : 0 < r) (hq : 0 < q) (κ : ℕ) : 0 < coeff r q κ := by sorry

theorem coeff_grid (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    coeff r q κ = Grid.spacing (2^κ) / 2 / √(2*(r:ℝ)) / q := by sorry

abbrev Request := (ℕ × ℕ) × Ix × Ix

/-- The size parameters r-1 and q-1 are binary. Precision and grid
    bit count are unary. This is a single finite-alphabet TM2 machine. -/
theorem coeff_machine :
    ∃ Z : Request → ℤ, Fast Z ∧ ∀ a,
      Model.Generation.AccurateReal
        (coeff (a.1.1+1) (a.1.2+1) a.2.1.val) (Z a) a.2.2.val := by sorry

def gain (r q κ f : ℕ) (z : ℤ) : ℝ := ((z:ℝ)/2^f) / coeff r q κ

theorem gain_exact (hr : 0 < r) (hq : 0 < q) (κ f : ℕ) (z : ℤ) :
    gain r q κ f z * coeff r q κ = (z:ℝ)/2^f := by sorry

theorem coeff_lower (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    (2*(r:ℝ)*2^κ*q)⁻¹ ≤ coeff r q κ := by sorry

theorem gain_error (hr : 0 < r) (hq : 0 < q)
    (h : Model.Generation.AccurateReal (coeff r q κ) z f) :
    |gain r q κ f z - 1| ≤ (2*(r:ℝ)*2^κ*q) * ((2:ℝ)^f)⁻¹ := by sorry

theorem gain_bits {a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hra : r ≤ 2^a) (hqb : q ≤ 2^b) (hf : 1+a+κ+b+e ≤ f)
    (h : Model.Generation.AccurateReal (coeff r q κ) z f) :
    |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹ := by sorry

open ShearGatesNumbers

theorem gain_matrix {Y Z : Mat r} {α δ η : ℝ} (h : ‖Y-Z‖ ≤ η)
    (hZ : 2*‖Z‖ ≤ q) (ha : |α-1| ≤ δ) :
    ‖α • Y - Z‖ ≤ η + δ * (q/2 + η) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Compact Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A compressed matrix unit acts on precisely the routed subword -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PulseCompact
open Tableaux Collective WordCasimir SiteWidth SiteRestriction Finset Matrix
open DigitalPulse (unitMatrix)
open scoped Classical
variable {k d u : ℕ}

def view (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d) :
    V k d →ₗ[ℂ] (Word s.card u → ℂ) where
  toFun v := fun z => vec k d v (insert e s x z)
  map_add' v w := by funext z; rw [map_add]; rfl
  map_smul' c v := by funext z; rw [map_smul]; rfl

theorem view_unit (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (hx : OutsideOnly e s x) (i j : Fin u) (v : V k d) :
    view e s x (E k (e i) (e j) v) = unitMatrix s.card i j *ᵥ view e s x v := by sorry

theorem view_norm (e : Fin u ↪ Fin d) (v : V k d) :
    ∑ y : Packed k e, ‖view e y.1 y.2.1.val v y.2.2‖^2 =
      ∑ z, ‖vec k d v z‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Small Capacity Leaf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All Fourier subcalls of a terminal rectangle can be removed,
even when its rectangular area exceeds the outer capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds
variable {N : ℕ} {A L : ℝ}

theorem area (hn : 1 ≤ N) (hl : 2 ≤ L) (hs : (N:ℝ) ≤ L^20) :
    Real.log (N:ℝ) ≤ 20*L ∧ (N:ℝ) ≤ Real.exp (20*L) := by sorry

theorem allowance (ha : 0 < A) (hl : 2 ≤ L) :
    Real.exp (-((A+80)*(20*L))) ≤ Real.exp (-(A*L))/80 := by sorry

theorem leaf_fourier (ha : 0 < A) :
    ∃ b : ℕ, ∀ (N v : ℕ) (L : ℝ), 1 ≤ N → 2 ≤ L → (N:ℝ) ≤ L^20 →
      (narrow Main.data N v).has (N*(20*L)^b) (Real.exp (-(A*L))/80) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Row Halving Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. A machine representation of a Hecke request. Its
deformation is a negative rational represented by two binary naturals,
so the printer never needs a real comparison or an exponential. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_le)
open RowRecursionPrice (Change delta width rows deformation)
open RowHalvingScale (Call base high low undo)
variable {α : Type} [Data α]

/-- Capacity, alphabet, width promise, dagger bit. -/
abbrev Code := ℕ × ℕ × ℕ × Bool

/-- The four fields of the change, then D, numerator and denominator. -/
abbrev Token := Code × ℕ × ℕ × ℕ

def pack (a : Change) : Code := (a.cap,a.alphabet,a.limit,a.inverse)

def decode (p : Token) : Call :=
  ⟨⟨p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2⟩,p.2.1,-((p.2.2.1:ℝ)/p.2.2.2)⟩

def rowToken (L u s v : ℕ) (a : Code) : Token :=
  (a,s+v,L^2,delta L u)

def levelToken (L M j v : ℕ) (inv : Bool) : Token :=
  ((M,if inv then j else 2*j,v,inv),3*(2*j),4*L^5*L^2,2*j)

theorem decode_row (L u s v : ℕ) (c : Change) :
    decode (rowToken L u s v (pack c)) = ⟨c,s+v,deformation L u⟩ := by sorry

theorem decode_undo (L r v : ℕ) (c : Change) :
    decode (rowToken L r (base L r) v (pack { c with inverse := !c.inverse })) =
      undo L r v c := by sorry

theorem decode_high (L M j v : ℕ) :
    decode (levelToken L M j v false) = high M v L j := by sorry

theorem decode_low (L M j v : ℕ) :
    decode (levelToken L M j v true) = low M v L j := by sorry

variable {L M r s v u j a b : α → ℕ}

theorem up_fast (ha : Fast a) (hb : Fast b) :
    Fast (fun i => Encoding.up (a i) (b i)) := by sorry

theorem delta_fast (hL : Fast L) (hr : Fast r) :
    Fast (fun i => delta (L i) (r i)) := by sorry

theorem base_fast (hL : Fast L) (hr : Fast r) :
    Fast (fun i => base (L i) (r i)) := by sorry

theorem width_fast (hM : Fast M) (hu : Fast u) (hv : Fast v) :
    Fast (fun i => width (M i) (u i) (v i)) := by sorry

theorem rows_fast (hL : Fast L) (hu : Fast u) (hs : Fast s) :
    Fast (fun i => rows (L i) (u i) (s i)) := by sorry

theorem rowToken_fast {a : α → Code} (hL : Fast L) (hu : Fast u) (hs : Fast s)
    (hv : Fast v) (ha : Fast a) :
    Fast (fun i => rowToken (L i) (u i) (s i) (v i) (a i)) := by sorry

theorem levelToken_fast (hL : Fast L) (hM : Fast M) (hj : Fast j) (hv : Fast v)
    (inv : Bool) :
    Fast (fun i => levelToken (L i) (M i) (j i) (v i) inv) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Cycle Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical control at the comparison flag and inverse uncomputation -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark tagged wires budget Amps
  edited updated joint edit_error)
open SmallLayer (after)
open SmallYoung (w image fee)
open Control GridFlagAux
open Tableaux (FourierLabel)
variable {k : ℕ}

def Core (i : Fin k) (p : ℕ) (U : Circuit (cycleWidth k p)) : Prop :=
  U.length ≤ 22*fee (k+1) p ∧
  ∃ c s : BitVec (w (k+1)) → ℝ,
    (∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    (∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    ∀ (d : Digit k) (x : FourierLabel (k+1) → ℂ),
      run U (clean (wires k) (budget k p) (tagged (mark i.succ d) (SmallYoung.input x))) =
        clean (wires k) (budget k p) (tagged (mark i.succ d)
          (if d < i.succ then image i.castSucc i.succ c s x else SmallYoung.input x))

theorem pad_widen_run {B M : ℕ} (h : B ≤ M) {x y : Space n} (U : Circuit (n+B))
    (he : run U (clean n B x) = clean n B y) :
    run (widen (Nat.add_le_add_left h n) U) (clean n M x) = clean n M y := by sorry

theorem exists_core (i : Fin k) (p : ℕ) : ∃ U, Core i p U := by sorry

def step (k p d : ℕ) (U : Circuit (cycleWidth k p)) :=
  cycleTag k p d ++ U ++ dagger (cycleTag k p d)

theorem step_nonempty (k p d : ℕ) (U : Circuit (cycleWidth k p)) :
    1 ≤ (step k p d U).length := by sorry

theorem step_bounds (i : Fin k) {U : Circuit (cycleWidth k p)} (h : Core i p U) :
    (step k p i.succ.val U).length ≤ budget k p ∧
    ∀ z : Amps k, ‖run (step k p i.succ.val U) (clean _ _ (joint z)) -
      clean _ _ (joint (updated i z))‖ ≤ ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by sorry

theorem uniform_step {u v d : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hd : Fast d)
    {U : ∀ q, Circuit (cycleWidth (u q) (v q))}
    (hU : Uniform parameters (fun q => cycleWidth (u q) (v q)) U) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => step (u q) (v q) (d q) (U q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Probe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cleaning a predicate by copying its output to an inactive qubit

Only the value printed on the predicate's own result wire is prescribed.
All workspace and even the tested data may change in the forward pass.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

theorem controlledNot_run (i j : Fin N) (h : i ≠ j) (v : Bits N) :
    run [controlNot i j h] (ket v) = ket (Function.update v j (v j ^^ v i)) := by sorry

theorem packed_action {T : Circuit n} (L : Layout N n t) (z : Bits t) (x y : Bits n)
    (h : run T (ket x) = ket y) :
    run (place L T) (ket (Control.pack L z x)) = ket (Control.pack L z y) := by sorry

theorem packed_update (L : Layout N n t) (z : Bits t) (x : Bits n) (j : Fin t) (v : Bool) :
    Function.update (Control.pack L z x) (L (.inr j)) v =
      Control.pack L (Function.update z j v) x := by sorry

def copyBack (T : Circuit N) (i j : Fin N) (h : i ≠ j) :=
  T ++ [controlNot i j h] ++ dagger T

theorem copyBack_length (T : Circuit N) (i j : Fin N) (h : i ≠ j) :
    (copyBack T i j h).length = 2*T.length+1 := by sorry

theorem copyBack_action {T : Circuit n} (L : Layout N n t) (z : Bits t) (x y : Bits n)
    (h : run T (ket x) = ket y) (i : Fin n)
    (r : Fin N) (hr : ∀ q, L (.inl q) ≠ r) :
    run (copyBack (place L T) (L (.inl i)) r (hr _)) (ket (Control.pack L z x)) =
      ket (Function.update (Control.pack L z x) r (Control.pack L z x r ^^ y i)) := by sorry

theorem copyBack_test {T : Circuit (n+(1+a))} {f : Bits n → Bool} (hT : Sets f T)
    (L : Layout N (n+(1+a)) t) (r : Fin N) (hr : ∀ q, L (.inl q) ≠ r)
    (v : Bits N) (x : Bits n)
    (hx : ∀ j, v (L (.inl (left n (1+a) j))) = x j)
    (hz : ∀ j, v (L (.inl (right n (1+a) j))) = false) :
    run (copyBack (place L T) (L (.inl (wire n a))) r (hr _)) (ket v) =
      ket (Function.update v r (v r ^^ f x)) := by sorry

theorem uniform_copyBack {w : ℕ → ℕ} {T : ∀ q, Circuit (w q)} (hT : Uniform parameters w T)
    {i j : ∀ q, Fin (w q)} (hw : Fast w)
    (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val))
    (hij : ∀ q, i q ≠ j q) :
    Uniform parameters w (fun q => copyBack (T q) (i q) (j q) (hij q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Schedules
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the charged implementation of Lemma 6.1 at every call site.
The same phase program, slot precision and time scale serve all lengths,
all rounds and both endpoint rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerLedger (fee Guard)
open InteractionLayerLength (Schedule bill)
open InteractionLayerPrice (peak)
open QueryPulseThreshold (callExponent threshold)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open InitSchedule (size)
open InitCapacity (factor)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)

abbrev Schedules (M N : ℕ) (A : ℝ) :=
  (a : Call) → Schedule M a.change.alphabet a.change.limit N 10 (A+1+1)

def Working (L M r v J N n p : ℕ) (A : ℝ) (ys : Schedules M N A) : Prop :=
  ∀ a ∈ calls L M r v J, InteractionLayerLength.Valid a.D (program n p (-1)) (ys a)

def Wired (L M r v J N t n p : ℕ) (A : ℝ) (ys : Schedules M N A) : Prop :=
  ∀ a ∈ calls L M r v J, InteractionLayerLength.Paid a.D t (program n p (-1)) (ys a)

def Devices (lib : Library) (L M r v J G R : ℕ) (A C δ : ℝ) : Prop :=
  ∀ a ∈ calls L M r v J, Bank lib (digits A C L) M a.change.alphabet a.D G R δ

abbrev charge (M N t : ℕ) (A : ℝ) := direct M N (slice M N t A)
abbrev mass (M N t : ℕ) (A : ℝ) := (M+1)*slice M N t A

theorem generate (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L M r v J b : ℕ} {C : ℝ}, Input L M r v →
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) → 4 ≤ L →
      (b:ℝ)+1 ≤ factor A C * L → size (base L r) J + M ≤ 2^b →
      let N := scale A C L
      B ≤ N → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ N^3 ∧
      Inside (-1) (program n p (-1)) ∧ ∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
      Devices lib L M r v J G R A C δ →
      δ ≤ Real.exp (-callExponent (power A) 1 10 * N) →
      2 ≤ t → G ≤ N^t → R ≤ N^t →
      ∃ ys : Schedules M N A, Working L M r v J N n p A ys ∧
        (Wired L M r v J N t n p A ys →
        ∃ T, Compiled (Guard lib) L M r v J (charge M N t A) (mass M N t A)
          (((M:ℝ)/r)*G) (allot A L) T) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An audit of the physical extension and its inverse at the same local
precision. The ordinary charge includes three narrow Fourier invocations.
The external denominator remains s+w on the small alphabets as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical
open RowHalvingScale (TracedMove Sector Bounded)
open RowRecursionPrice
open GateBounds (narrow)
open InteractionLayerPrice (peak)
variable {X : Type} {n m L M u s w Q F G : ℕ} {B δ H : ℝ} {l : List ℕ}
  {lib : Library} {x : X → Space n} {y : X → Space m}

/-- Both length and accuracy refer to the same physical gate list. -/
def Report (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) (F : ℕ) (H : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ B ∧
    Billed (Extended (Under lib)) c j l ∧ Billed (Extended (Under lib)) (dagger c) j l.reverse ∧
    Bounded F H l ∧ Bounded F H l.reverse ∧
    (∀ R, Priced lib R → c.length ≤ j+F*(22*R) ∧ (dagger c).length ≤ j+F*(22*R)) ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      let v := ∑ i, a i • x (f i)
      let z := ∑ i, a i • y (f i)
      ‖run c (ReachPad hn v) - ReachPad hm z‖ ≤ δ*‖v‖ ∧
      ‖run (dagger c) (ReachPad hm z) - ReachPad hn v‖ ≤ δ*‖z‖

theorem audit (h : TracedMove (Under lib) x y B δ l) (hp : Bounded F H l) :
    Report lib x y B δ l F H := by sorry

theorem alphabet (h : Input L M u s w) (a : Change) (ha : a ∈ changes L M u s w) :
    2 ≤ a.alphabet := by sorry

def Units (lib : Library) (L M u s w Q F G : ℕ) (δ : ℝ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    Sector lib a.cap a.alphabet a.limit ha (Real.exp (-Real.pi * deformation L u))
      Q F (peak M (s+w) G) δ

theorem compile_units (h : Input L M u s w) (hp : Units lib L M u s w Q F G δ) :
    ∃ T, BilledSupply lib L M u s w (fun _ => Q) δ T ∧
      ∀ a ∈ changes L M u s w, Bounded F (peak M (s+w) G) (T a) := by sorry

open AppendInsert (Source restrict)
open AppendPort (lower label)
open RectShift (front)

def Checked (lib : Library) (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h))
    (B δ : ℝ) (l : List ℕ) (F : ℕ) (H : ℝ) : Prop :=
  Report lib (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) B δ l F H

theorem lemma_5_5 (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {L M u s w Q F G V : ℕ}
      {g E : ℝ} {lE : List ℕ}, ∀ h : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Units lib L M u s w Q F G (tolerance A L) →
    Bounded V (peak M (s+w) G) lE →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∃ T, (∀ a ∈ changes L M u s w, Bounded F (peak M (s+w) G) (T a)) ∧
      Checked lib M (retained L u) (2*delta L u) (s-u) w
        (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
        (cost L M u s w (fun _ => Q) E g C c) (Real.exp (-A*L))
        (script L M u s w T lE) (4*F+V) (peak M (s+w) G) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Pulse Sparse Modes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Encoding the four auxiliary occupation labels of a sparse group

For r = 1 the two Boolean indices enumerate all four oscillator axes.
A group word is exactly the concatenated code of those four finite labels.
The vacuum convention refers to occupation labels before a basis change.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseCoordinate
namespace FourierSchur.PulseSparse

variable {p w : ℕ}

abbrev Quad (w : ℕ) := (Bool × Bool) → Word w
abbrev Labels (p w : ℕ) := Axis (2^p) 1 → Word w

theorem quad_width (w : ℕ) : width (Quad w) = 4*w := by sorry

def bitsWord {n : ℕ} (x : Fin n → Bool) : Word n :=
  let v := BitVec.ofBoolListLE (List.ofFn x)
  ⟨v.toNat,by simpa only [List.length_ofFn] using v.isLt⟩

theorem bitsWord_code {n : ℕ} (x : Fin n → Bool) (i : Fin (width (Word n))) :
    code (bitsWord x) i = x ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word n)⟩ := by sorry

def fuse (x : Quad w) : Word (4*w) := bitsWord (fun i => code x (Fin.cast (quad_width w).symm i))

theorem fuse_code (x : Quad w) (i : Fin (width (Word (4*w)))) :
    code (fuse x) i = code x (Fin.cast ((SortedJoin.width_word _).trans (quad_width w).symm) i) := by sorry

theorem fuse_cost (w : ℕ) : HasCost (fuse (w:=w)) 0 := by sorry

def unfuse (z : Word (4*w)) : Quad w := fun u =>
  bitsWord fun i => code z (Fin.cast ((quad_width w).trans (SortedJoin.width_word _).symm)
    (loc (Bool × Bool) (width (Word w)) (u,Fin.cast (SortedJoin.width_word w).symm i)))

theorem unfuse_code (z : Word (4*w)) (i : Fin (width (Quad w))) :
    code (unfuse z) i = code z (Fin.cast ((quad_width w).trans (SortedJoin.width_word _).symm) i) := by sorry

theorem unfuse_cost (w : ℕ) : HasCost (unfuse (w:=w)) 0 := by sorry

theorem unfuse_fuse (x : Quad w) : unfuse (fuse x) = x := by sorry

theorem fuse_unfuse (z : Word (4*w)) : fuse (unfuse z) = z := by sorry

theorem fuse_inj : Function.Injective (fuse (w:=w)) := by sorry

theorem fuse_zero : fuse (0 : Quad w) = 0 := by sorry

theorem fuse_zero_iff (x : Quad w) : fuse x = 0 ↔ ∀ a, x a = 0 := by sorry

def axis (a : Word p) (u : Bool × Bool) : Axis (2^p) 1 := ((u.1,a,0,0),u.2)

def labelsAt (x : Labels p w) (a : Word p) : Quad w := fun u => x (axis a u)

def modeWords (x : Labels p w) : Modes p (4*w) := fun a => fuse (labelsAt x a)

theorem mode_support (x : Labels p w) (a : Word p) :
    a ∈ support (modeWords x) ↔ ∃ u, x (axis a u) ≠ 0 := by sorry

theorem axis_cover (v : Axis (2^p) 1) : ∃ a u, axis a u = v := by sorry

theorem modeWords_inj : Function.Injective (modeWords (p:=p) (w:=w)) := by sorry

theorem vacuum_words : modeWords (0 : Labels p w) = 0 := by sorry

end FourierSchur.PulseSparse

end
end

-- Padded Physical Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The orbit hypothesis of G.4 for the sixteen choices in (7.4).
The initial register includes both the seed and the rotated vacuum.
All words, including inverse prefixes in the comparison theorem, act
on that single register. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics HaarFinalParam
open HaarPulse.Pulse FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L c : ℕ} {a C : ℝ} {ι : Type}

def prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    Space k l g r D.n :=
  WithLp.toLp 2 fun z => (family k l g r).incl (OpenProduct.physical dual D ψ z)

theorem prepare_norm (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) : ‖prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ‖ = 1 := by sorry

theorem pull_prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ) :
    Duhamel.pull (E:=Space k l g r D.n) (flow k l D.n p) w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) =
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (labels p j w) (times j w u) w.length := by sorry

theorem evolve_prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ) :
    Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n p) w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) =
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (labels p j (reverseWord w))
        (times j (reverseWord w) u) w.length := by sorry

variable [NeZero g] [NeZero r]

theorem moments (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1) :
    DuhamelRemainder.Moment (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) L (L^c)
      (((L:ℝ)^(degree c))⁻¹) (Real.exp ((4*a)*L)) ((L:ℝ)^(degree c)) u
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) := by sorry

/-- The two even trace estimates needed before each chronological pulse. -/
theorem even_after_word (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (w : Word PulseChoice) (hw : w.length ≤ L^c) (ht : |u| * charge id w ≤ duration L c)
    (q : PulseChoice) :
    let op := chosen r hg dual
    let x := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) w u
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Padded Physical Terms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single list of 128 signed four-leaf commutators for Algorithm 7.1.
The list consists of bits and real coefficients. Its construction is
independent of the alphabet, the number of sites and the input vector.
It is evaluated below in every coefficient algebra, including the
untruncated oscillator representation of Lemma 7.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarDynamics GridSymbol GridSeed FockLie
open FourierSchur.Pulse
abbrev Term := ℝ × FourierSchur.Pulse.Tree PulseChoice
abbrev Terms := List Term

def atom (i : PulseChoice) : Terms := [(1,.letter i)]
def weight (a : ℝ) (v : Terms) : Terms := v.map fun t => (a*t.1,t.2)
def dif (v w : Terms) := v ++ weight (-1) w
def cross (a b : Term) : Term := (a.1*b.1,.fork a.2 b.2)
def comm (v w : Terms) : Terms := v.flatMap fun a => w.map (cross a)

theorem comm_length (v w : Terms) : (comm v w).length = v.length*w.length := by sorry

variable {R : Type*} [Ring R] [Algebra ℂ R] {X : PulseChoice → R} {x y : R}
  {d e n m : ℕ} {v w : Terms}

theorem eval_append (X : PulseChoice → R) (v w : Terms) :
    quarticEval (v ++ w) X = quarticEval v X + quarticEval w X := by sorry

theorem eval_weight (X : PulseChoice → R) (a : ℝ) (w : Terms) :
    quarticEval (weight a w) X = (a:ℂ) • quarticEval w X := by sorry

theorem eval_cross (X : PulseChoice → R) (a : Term) (w : Terms) :
    quarticEval (w.map (cross a)) X =
      Collective.bracket ((a.1:ℂ) • treeEval X a.2) (quarticEval w X) := by sorry

theorem eval_comm (X : PulseChoice → R) (v w : Terms) :
    quarticEval (comm v w) X = Collective.bracket (quarticEval v X) (quarticEval w X) := by sorry

structure Encodes (X : PulseChoice → R) (d n : ℕ) (v : Terms) (x : R) : Prop where
  length : v.length = n
  form : ∀ t ∈ v, leaves t.2 = d ∧ |t.1| = 1
  value : x = (κ^d) • quarticEval v X

theorem Encodes.atom (X : PulseChoice → R) (i : PulseChoice) :
    Encodes X 1 1 (PaddedPhysical.atom i) (κ • X i) := by sorry

theorem Encodes.add (hv : Encodes X d n v x) (hw : Encodes X d m w y) :
    Encodes X d (n+m) (v ++ w) (x+y) := by sorry

theorem Encodes.neg (hv : Encodes X d n v x) : Encodes X d n (weight (-1) v) (-x) := by sorry

theorem Encodes.sub (hv : Encodes X d n v x) (hw : Encodes X d m w y) :
    Encodes X d (n+m) (dif v w) (x-y) := by sorry

theorem Encodes.comm (hv : Encodes X d n v x) (hw : Encodes X e m w y) :
    Encodes X (d+e) (n*m) (PaddedPhysical.comm v w) (Collective.bracket x y) := by sorry

def realTerms (i a : Bool) := atom (i,a,false,true) ++ atom (i,a,true,false)
def imagTerms (i a : Bool) := dif (atom (i,a,false,false)) (atom (i,a,true,true))
def evenTerms (i : Bool) := dif (comm (realTerms i false) (realTerms i true))
    (comm (imagTerms i false) (imagTerms i true))
def oddTerms (i : Bool) := comm (realTerms i false) (imagTerms i true) ++
    comm (imagTerms i false) (realTerms i true)
def rawTerms := dif (comm (oddTerms false) (evenTerms true)) (comm (evenTerms false) (oddTerms true))
def terms (invert : Bool) := weight (if invert then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹) rawTerms

def realValue (X : PulseChoice → R) (i a : Bool) :=
  κ • (X (i,a,false,true) + X (i,a,true,false))
def imagValue (X : PulseChoice → R) (i a : Bool) :=
  κ • (X (i,a,false,false) - X (i,a,true,true))
def evenValue (X : PulseChoice → R) (i : Bool) :=
  Collective.bracket (realValue X i false) (realValue X i true) -
  Collective.bracket (imagValue X i false) (imagValue X i true)
def oddValue (X : PulseChoice → R) (i : Bool) :=
  Collective.bracket (realValue X i false) (imagValue X i true) +
  Collective.bracket (imagValue X i false) (realValue X i true)
def quarticValue (X : PulseChoice → R) :=
  Collective.bracket (oddValue X false) (evenValue X true) -
  Collective.bracket (evenValue X false) (oddValue X true)

theorem encode_raw (X : PulseChoice → R) : Encodes X 4 128 rawTerms (quarticValue X) := by sorry

theorem terms_length (invert : Bool) : (terms invert).length = 128 := by sorry

theorem terms_form (invert : Bool) (t : Term) (ht : t ∈ terms invert) :
    leaves t.2 = 4 ∧ |t.1| = (64:ℝ)⁻¹ := by sorry

theorem terms_eval (invert : Bool) (X : PulseChoice → R) :
    quarticEval (terms invert) X = if invert then -quarticValue X else quarticValue X := by sorry

section Physical
open Fock FockCoupling
variable {S : Type*} {g r : ℕ}

def fockLabels (A B : FockCoupling.Units S g r) (q : PulseChoice) :=
  FockLie.pulse (if q.1 then B else A) q.2.1 q.2.2.1 q.2.2.2

theorem terms_fock (A B : FockCoupling.Units S g r) (invert : Bool) :
    quarticEval (terms invert) (fockLabels A B) =
      if invert then -((-Complex.I) • interaction A B) else (-Complex.I) • interaction A B := by sorry

def fields [DecidableEq S] (g r : ℕ) (s t : Finset S) (dual : Bool) (q : PulseChoice) :=
  (-Complex.I) • FockPhysical.H
    (if q.1 then FockPhysical.representation g r t dual else FockPhysical.representation g r s false)
    q.2.1 q.2.2.1 q.2.2.2

theorem terms_physical [DecidableEq S] (s t : Finset S) (dual invert : Bool) :
    quarticEval (terms invert) (fields g r s t dual) =
      let A := FockPhysical.representation g r s false
      let B := FockPhysical.representation g r t dual
      if invert then -((-Complex.I) • interaction A B) else (-Complex.I) • interaction A B := by sorry

end Physical

end FourierSchur.PaddedPhysical

end
end

-- Small Capacity Rect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1 lines 13–14. The terminal rectangle uses the
coherent direct transform and no oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler RectShift
open RectEncoder (Label)
variable {A L : ℝ} {N d v : ℕ}

theorem terminal_area (he : N = d*v) (hv : v ≤ d) (hd : (d:ℝ) ≤ (L^5)^2) :
    (N:ℝ) ≤ L^20 := by sorry

theorem terminal (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ (N d v : ℕ) (L : ℝ), N = d*v → ∀ hd : 1 ≤ d,
      1 ≤ v → v ≤ d → 2 ≤ L → (d:ℝ) ≤ (L^5)^2 →
      Move (fun q : Label N d v => ket (RectEncoder.input q)) (RectEncoder.output hd)
        (C*N*L^c) (Real.exp (-(A*L))) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Row Halving Print Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The least successful doubling index, initial width and common precision
of Algorithm 5.3 are computed in polynomial time. The accuracy exponent is
a natural number. This lets the machine compute the exact ceiling appearing
in the schedule with no real-valued parameter as input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub)
open RowHalvingScale (base)
open InitSchedule (fits precision)
variable {α : Type} [Data α]

def initBits (L A : ℕ) := 2*(A+2)*L

theorem initBits_eq (L A : ℕ) : precision A L = initBits L A := by sorry

def explicitJ (L M r A : ℕ) :=
  Nat.clog 2 (Encoding.up ((M * 2^initBits L A)^2) (base L r))

def initialWidth (L M r A : ℕ) :=
  InitSchedule.bits M (base L r) (initBits L A)

theorem up_le {a b i : ℕ} (hb : 0 < b) :
    Encoding.up a b ≤ i ↔ a ≤ i*b := by sorry

theorem explicitJ_le {L M r A j : ℕ} (hr : 0 < r) :
    explicitJ L M r A ≤ j ↔ fits M (precision A L) (InitSchedule.size (base L r) j) := by sorry

theorem explicitJ_eq {L M r A J : ℕ} (hr : 0 < r)
    (hmin : ∀ j < J, ¬ fits M (precision A L) (InitSchedule.size (base L r) j))
    (hfit : fits M (precision A L) (InitSchedule.size (base L r) J)) :
    J = explicitJ L M r A := by sorry

theorem schedule (L M r A : ℕ) (hr : 0 < r) :
    let J := explicitJ L M r A
    let d := base L r
    let q := precision A L
    let b := initialWidth L M r A
    (∀ j < J, ¬ fits M q (InitSchedule.size d j)) ∧ fits M q (InitSchedule.size d J) ∧
      J ≤ InitSchedule.cap M q ∧ M ≤ InitSchedule.size d J ∧
      InitSchedule.size d J + M ≤ 2^b := by sorry

theorem small_clog : Small (Nat.clog 2) := by sorry

variable {L M r A : α → ℕ}
theorem initBits_small (hL : Small L) (hA : Small A) :
    Small (fun i => initBits (L i) (A i)) := by sorry

theorem explicitJ_small (hL : Small L) (hM : Fast M) (hr : Fast r) (hA : Small A) :
    Small (fun i => explicitJ (L i) (M i) (r i) (A i)) := by sorry

theorem initialWidth_small (hL : Small L) (hM : Fast M) (hr : Fast r) (hA : Small A) :
    Small (fun i => initialWidth (L i) (M i) (r i) (A i)) := by sorry

theorem scale_small (A C : ℝ) (hL : Small L) :
    Small (fun i => RowHalvingScale.scale A C (L i)) := by sorry

theorem digits_small (A C : ℝ) (hL : Small L) :
    Small (fun i => RowHalvingScale.digits A C (L i)) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Cycle Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. A descending loop of physical comparisons, controlled adjacent
operations, and exact erasures, with one scratch bank and one precision. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark tagged wires budget Amps
  edited updated joint edit_error partialAction start_action finish_action partial_norm
  advance_action cycled)
open SmallLayer (after)
open SmallYoung (w image fee)
open Tableaux (FourierLabel Perm)
variable {k : ℕ}

def cycleRow (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (j : ℕ) :=
  step k p (k-j) (U j)

def cyclePart (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (i : Digit k) :=
  (List.range (k-i.val)).flatMap (cycleRow k p U)

def cycleList (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) :=
  (List.range k).flatMap (cycleRow k p U)

def Cores (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) : Prop :=
  ∀ i : Fin k, Core i p (U (k-i.succ.val))

theorem cores_exist (k p : ℕ) : ∃ U, Cores k p U := by sorry

theorem cyclePart_step (p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (i : Fin k) :
    cyclePart k p U i.castSucc = cyclePart k p U i.succ ++
      step k p i.succ.val (U (k-i.succ.val)) := by sorry

theorem cyclePart_correct {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U)
    (i : Digit k) :
    (cyclePart k p U i).length ≤ (k-i.val)*budget k p ∧
      ∀ z : Amps k, ‖run (cyclePart k p U i) (clean _ _ (joint z)) -
        clean _ _ (joint (partialAction i z))‖ ≤
          ((k-i.val:ℕ):ℝ) * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by sorry

theorem cycleList_correct {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U) :
    (cycleList k p U).length ≤ k*budget k p ∧
      (∀ z : Amps k, ‖run (cycleList k p U) (clean _ _ (joint z)) -
        clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) ∧
      (∀ z : Amps k, ‖run (dagger (cycleList k p U)) (clean _ _ (joint (cycled z))) -
        clean _ _ (joint z)‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) := by sorry

theorem uniform_cycleList {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b)
    {U : ∀ q, ℕ → Circuit (cycleWidth (a q) (b q))}
    (hU : Uniform parameters (fun z => cycleWidth (a z.unpair.1) (b z.unpair.1)) (indexed U)) :
    Uniform parameters (fun q => cycleWidth (a q) (b q))
      (fun q => cycleList (a q) (b q) (U q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Probe Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sharing one contiguous predicate scratch bank between arbitrary data fields -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s W : ℕ}

def probeAddress (z : ℕ × ℕ × ℕ) (j : ℕ) :=
  if j < z.2.1 then z.1+j else z.2.2+3+(j-z.2.1)

theorem probeAddress_fast :
    Fast (fun x : (ℕ × ℕ × ℕ) × ℕ => probeAddress x.1 x.2) := by sorry

theorem probe_layout_exists (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :
    ∃ L : Layout W (n+(1+a)) (W-(n+(1+a))),
      ∀ j, (L (.inl j)).val = probeAddress (s,n,N) j.val := by sorry

def probeLayout (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :=
  (probe_layout_exists hs hw).choose

theorem probe_val (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin (n+(1+a))) :
    (probeLayout hs hw (.inl j)).val = probeAddress (s,n,N) j.val := by sorry

theorem probe_input (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin n) :
    (probeLayout hs hw (.inl (left n (1+a) j))).val = s+j.val := by sorry

theorem probe_work (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin (1+a)) :
    (probeLayout hs hw (.inl (right n (1+a) j))).val = N+3+j.val := by sorry

theorem probe_flag (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :
    (probeLayout hs hw (.inl (wire n a))).val = N+3 := by sorry

theorem probe_fresh (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    {r : Fin W} (hr : N ≤ r.val ∧ r.val < N+3) (j : Fin (n+(1+a))) :
    probeLayout hs hw (.inl j) ≠ r := by sorry

def probe (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3) (T : Circuit (n+(1+a))) : Circuit W :=
  copyBack (place (probeLayout hs hw) T) _ r (probe_fresh hs hw hr (wire n a))

theorem probe_length (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3) (T : Circuit (n+(1+a))) :
    (probe hs hw r hr T).length = 2*T.length+1 := by sorry

theorem probe_run (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3)
    {f : Bits n → Bool} {T : Circuit (n+(1+a))} (hT : Sets f T)
    (v : Bits W) (x : Bits n) (hx : ∀ j : Fin n, ∀ i : Fin W, i.val = s+j.val → v i = x j)
    (hz : ∀ i : Fin W, N+3 ≤ i.val → v i = false) (hr₀ : v r = false) :
    run (probe hs hw r hr T) (ket v) = ket (Function.update v r (f x)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Route Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Parallel routing by a composite group / occurrence key

All requests are answered by one batched join. Misses produce a zero
payload and a false validity bit. The word widths of keys and data may
differ.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.SortedJoin (pack updateBit)
namespace FourierSchur.PulseRoute

variable {a b n m : ℕ}

def zipKey (z : Word a × Word b) : Word (a+b) :=
  PulseSparse.bitsWord fun i => code z (Fin.cast (by
    change a+b = width (Word a × Word b)
    rw [width_product,SortedJoin.width_word,SortedJoin.width_word]) i)

theorem zip_width (a b : ℕ) : width (Word a × Word b) = width (Word (a+b)) := by sorry

theorem zip_code (z : Word a × Word b) (i : Fin (width (Word (a+b)))) :
    code (zipKey z) i = code z (Fin.cast (zip_width a b).symm i) := by sorry

theorem zip_inj : Function.Injective (zipKey (a:=a) (b:=b)) := by sorry

theorem zip_cost (a b : ℕ) : HasCost (zipKey (a:=a) (b:=b)) 0 := by sorry

def merge (d : Data a b n) (q : Fin m → Word a) : SortedJoin.Input a b (n+m) :=
  Fin.append (fun i => (pack (d i).1 false,(d i).2)) (fun j => (pack (q j) true,0))

def tap (z : SortedJoin.Found a b) (ok : Bool) : Bool × Word b := (ok,if ok then z.2.2 else 0)

def lookup (d : Data a b n) (q : Fin m → Word a) (i : Fin m) : Bool × Word b :=
  let z := SortedJoin.answer (merge d q) (Fin.natAdd n i)
  tap z.2 z.1

theorem merge_left (d : Data a b n) (q : Fin m → Word a) (j : Fin n) :
    merge d q (Fin.castAdd m j) = (pack (d j).1 false,(d j).2) := by sorry

theorem merge_right (d : Data a b n) (q : Fin m → Word a) (j : Fin m) :
    merge d q (Fin.natAdd n j) = (pack (q j) true,0) := by sorry

theorem lookup_spec (d : Data a b n) (q : Fin m → Word a) (i : Fin m) :
    (lookup d q i = (false,0) ∧ ∀ j, (d j).1 ≠ q i) ∨
    ∃ j, (d j).1 = q i ∧ lookup d q i = (true,(d j).2) := by sorry

theorem lookup_hit (d : Data a b n) (q : Fin m → Word a) (i : Fin m) (j : Fin n)
    (h : (d j).1 = q i) (hu : ∀ t, (d t).1 = q i → (d t).2 = (d j).2) :
    lookup d q i = (true,(d j).2) := by sorry

theorem lookup_miss (d : Data a b n) (q : Fin m → Word a) (i : Fin m)
    (h : ∀ j, (d j).1 ≠ q i) : lookup d q i = (false,0) := by sorry

variable {X A : Type} [Encoding A] {u : X → A} {d : X → Data a b n} {q : X → Fin m → Word a}

def mergeCost (a n m : ℕ) := (n+m)*((a+1)*2+2)

theorem merge_cost (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => merge (d x) (q x)) (mergeCost a n m) := by sorry

def lookupCost (a b n m : ℕ) := mergeCost a n m + SortedJoin.nodes a b (n+m) + m*(2+b*3)

theorem lookup_cost (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => lookup (d x) (q x)) (lookupCost a b n m) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Coordinate Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Seed and reference estimates between different Hilbert spaces -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarDynamics Finset
open scoped Classical InnerProductSpace
variable {E B I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [Fintype I]

def seed (A : E → B) (x : Multi I E) : Multi I B :=
  WithLp.toLp 2 fun i => A (x i)

theorem seed_apply (A : E → B) (x : Multi I E) (i : I) :
    seed A x i = A (x i) := by sorry

theorem seed_bound (A : E → B) (T : Module.End ℂ E)
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ x, m * ‖A x‖ ≤ ‖T x‖)
    (x : Multi I E) : m * ‖seed A x‖ ≤ ‖diag I T x‖ := by sorry

theorem reference_bound {I E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]
    {x : I → E} {y : I → D}
    {m B : ℝ} (hm : 0 < m) (h : ∀ i, m * ‖x i‖ ≤ ‖y i‖)
    (hs : Summable fun i => ‖y i‖^2) (hb : Real.sqrt (∑' i, ‖y i‖^2) ≤ B) :
    (Summable fun i => ‖x i‖^2) ∧ Real.sqrt (∑' i, ‖x i‖^2) ≤ B/m := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Padded Physical Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.1, lines 1–2. The sign of the real time is placed in
the list of coefficients, including the correction for contractions.
The entire schedule is a function of the precision, sign and branch.
Its fourth-root pulse scale is applied separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarFinalParam FockUnitary HaarLoops
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

def invert (dual : Bool) (y : ℝ) : Bool := if y < 0 then !dual else dual
def polarity (y : ℝ) : ℂ := if y < 0 then -1 else 1

section Vacuum
open Collective Fock FockWords FockCoupling FockInteraction
variable {S : Type*} [DecidableEq S] {g r : ℕ}

def paddedTarget (s t : Finset S) (dual : Bool) (v : WordSpace S (Letters g r)) :
    WordSpace S (Letters g r) :=
  ((g:ℂ)*r)⁻¹ • (if dual then contractSum (units s) (units t) v
    else swapSum (units s) (units t) v)

theorem schedule_vacuum (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (dual : Bool) (y : ℝ) (v : WordSpace S (Letters g r)) :
    Fock.act (quarticEval (terms (invert dual y)) (fields g r s t dual))
      (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((-Complex.I)*polarity y) • paddedTarget s t dual v) := by sorry

end Vacuum

def countPower := pulseExponent 1
def smallPower (A a : ℝ) := DuhamelAllL.exponent countPower (degree countPower)
    (radiusExponent 1) A (4*a)

def schedule (L : ℕ) (dual : Bool) (y : ℝ) : Word PulseChoice :=
  (pulseWord (bracketSeed (GridCutoff.g L) (terms (invert dual y))) L 4 0
    ((L:ℝ)^(gridExponent 1))⁻¹).reverse

variable {k l g r L : ℕ} {a A C σ : ℝ}

theorem terms_budget (hL : 240 ≤ L) (i : Bool) :
    ((terms i).length:ℝ) ≤ (L:ℝ)^1 ∧ (1:ℝ) ≤ (L:ℝ)^1 ∧
    (∀ t ∈ terms i, GridSeed.leaves t.2 = 4) ∧ (∀ t ∈ terms i, |t.1| ≤ 1) := by sorry

theorem schedule_budget (hL : 240 ≤ L) (dual : Bool) (y : ℝ) :
    (schedule L dual y).length ≤ L^countPower ∧
      charge id (schedule L dual y) ≤ (L:ℝ)^countPower := by sorry

theorem scale_bound (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    |σ| * (L:ℝ)^countPower ≤ duration L countPower := by sorry

theorem prefix_budget (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (dual : Bool) (y : ℝ) (i : ℕ) :
    ((schedule L dual y).take i).length ≤ L^countPower ∧
      |σ| * charge id ((schedule L dual y).take i) ≤ duration L countPower := by sorry

/-- Both group tests on the actual retained state before any scheduled
pulse. The index may also equal the full schedule length. -/
theorem schedule_tests [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) (i : ℕ) (q : PulseChoice) :
    let op := chosen r hg dual
    let x := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) ((schedule L dual y).take i) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree countPower))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Leaves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the direct circuits in both terminal cases of the
computed schedule. Only the external width min(W,c) is needed for
Fourier calls, including any original width which exceeds c. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RecursionNode
open Model RectShift GateBounds NandCompiler
variable {L m W s v : ℕ} {A : ℝ}

theorem small_direct (ha : 0 < A) :
    ∃ b : ℕ, ∀ {L m W : ℕ}, 4 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
      Site.small ∈ program L m W →
      (narrow Main.data m W).has (m*(20*(L:ℝ))^b) (Real.exp (-(A*L))/80) := by sorry

theorem rectangle_direct (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ {L m W s v : ℕ}, 4 ≤ L → 1 ≤ W → W ≤ m →
      m ≤ 4^L → Site.leaf s v ∈ program L m W →
      ∃ hs : 1 ≤ s, Move
        (fun q : RectEncoder.Label (min m (s*v)) s v => ket (RectEncoder.input q))
        (RectEncoder.output hs) (C*(min m (s*v):ℕ)*(L:ℝ)^c) (Real.exp (-(A*L))) := by sorry

theorem request_at (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (g : ℕ → ℕ → ℝ) {δ : ℝ}
    (h : ∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (g i.1 i.2) δ) :
    ∀ i ∈ requestList L m W,
      (narrow Main.data i.1 i.2).has (g i.1 (min W i.1)) δ := by sorry

end FourierSchur.RecursionNode

end
end

-- Row Halving Print Requests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. A random-access description and an ordered list of
every call. Each adjacent pair shares D and the same rational argument.
The last four entries reverse the extension schedule and flip each dagger. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open RowHalvingScale (Call base high low undo calls loop)
open RowRecursionPrice (changes delta rows width)

def finishCode (L M r v a : ℕ) : Code :=
  if a = 0 then (M,base L r,v,false)
  else if a = 1 then (M,rows L r (base L r),width M r v,true)
  else if a = 2 then (M,2*delta L r,width M r v,false)
  else (M,r,v,true)

def requestAt (L M r v J i : ℕ) : Token :=
  if i < 2*J then
    let j := InitSchedule.size (base L r) (J - (i/2+1))
    if i%2 = 0 then levelToken L M j v false else levelToken L M j v true
  else rowToken L r (base L r) v (finishCode L M r v (i-2*J))

def callCode (L M r v J : ℕ) : List Token :=
  (List.range (2*J+4)).map (requestAt L M r v J)

theorem request_shift (L M r v J i : ℕ) :
    requestAt L M r v (J+1) (i+2) = requestAt L M r v J i := by sorry

theorem callCode_succ (L M r v J : ℕ) :
    callCode L M r v (J+1) =
      let j := InitSchedule.size (base L r) J
      levelToken L M j v false :: levelToken L M j v true :: callCode L M r v J := by sorry

theorem callCode_zero (L M r v : ℕ) :
    (callCode L M r v 0).map decode =
      (changes L M r (base L r) v).reverse.map (undo L r v) := by sorry

theorem callCode_eq (L M r v J : ℕ) :
    (callCode L M r v J).map decode = calls L M r v J := by sorry

theorem callCode_length (L M r v J : ℕ) :
    (callCode L M r v J).length = 2*J+4 := by sorry

theorem request_eq (L M r v J i : ℕ) (hi : i < 2*J+4) :
    (calls L M r v J)[i]? = some (decode (requestAt L M r v J i)) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Probe TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for reversible, relocatable predicate probes -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s n' N' a' W : ℕ → ℕ} {T : ∀ q, Circuit (n' q+(1+a' q))}

theorem uniform_probed (hT : Uniform parameters (fun q => n' q+(1+a' q)) T)
    (hs : Fast s) (hn : Fast n') (hN : Fast N') (hW : Fast W)
    (h : ∀ q, s q+n' q ≤ N' q) (hw : ∀ q, N' q+3+(1+a' q) ≤ W q) :
    Uniform parameters W (fun q => place (probeLayout (h q) (hw q)) (T q)) := by sorry

theorem uniform_probe (hT : Uniform parameters (fun q => n' q+(1+a' q)) T)
    (hs : Fast s) (hn : Fast n') (hN : Fast N') (hW : Fast W)
    (h : ∀ q, s q+n' q ≤ N' q) (hw : ∀ q, N' q+3+(1+a' q) ≤ W q)
    (r : ∀ q, Fin (W q)) (hr : ∀ q, N' q ≤ (r q).val ∧ (r q).val < N' q+3)
    (hf : Fast (fun q => (r q).val)) :
    Uniform parameters W (fun q => probe (h q) (hw q) (r q) (hr q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end
