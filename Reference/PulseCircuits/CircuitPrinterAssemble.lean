import Reference.PulseCircuits.RetainedRegistersPath
import Reference.CircuitAssembly.PhysicalIdle
import Reference.ExteriorPowers.MomentEstimates
import Reference.Gaussian.CutoffCircuit
import Reference.Uniformity.AssemblyTM
import Reference.PulseCircuits.RegisterBusProgram
import Reference.SchurTransform.Padding
import Mathlib.Data.List.Forall2
import Reference.Interactions.QueryCapacity
import Reference.CircuitPrimitives.CBuildPadding
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Gaussian.Sign
import Reference.ExteriorPowers.WireOperations
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.Interactions.NextTracePlan
import Reference.Interactions.LinkPlan
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.ShareNarrow
import Reference.Interactions.SharePulse
import Reference.SchurTransform.TrimmingCost
set_option Elab.async true

-- Circuit Printer Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addressing of a phase / loaded pulse / return phase call. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical
open RegisterBus (itemPhase itemPhase_trace itemPhase_printed)
open InteractionLayerEvolve (cutWidth)

variable {V A U B : Family} {lib : Library} {N M d w D G R t a b r i j c k : ℕ}
    {n : ℕ → ℕ} {δ H ε : ℝ}

def retain (n M d k : ℕ) :=
  if isTurn M d k then n+2*M else cutWidth (n+2*M) M d

def retainAt (n : ℕ → ℕ) (z : ℕ) :=
  retain (n z) (reqM (requestAt z)) (reqd (requestAt z)) (bandAt z)

theorem retainAt_fast (hn : Fast n) : Fast (retainAt n) := by sorry

theorem retainAt_bound (hi : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    retainAt n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^(t+2) := by sorry

def frame (A U : Family) (z : ℕ) :=
  chain (chain (A z) (U z)) (Slot.undoCall (A z))

theorem frame_printed (ha : Printed A) (hu : Printed U) :
    Printed (frame A U) := by sorry

def unit (V A B : Family) (t : ℕ) (n : ℕ → ℕ) :=
  let F := frame B (itemPulse V (t+2) (retainAt n))
  frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem unit_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (t : ℕ) (hn : Fast n) : Printed (unit V A B t n) := by sorry

def boundedAt (A : Family) (z K : ℕ) := (A z).1 ≤ K ∧ (A z).2.length ≤ K

theorem unit_trace (hi : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k,
      let z := itemKey (request N M d w D a b) i j r c k
      n z ≤ M*N^t ∧ boundedAt A z (M*N^t) ∧ boundedAt B z (M*N^t)) :
    ItemTrace V (unit V A B t n) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the installed pulse uses the larger clock. Both wire layouts,
both phase sweeps and the digit controls are addressed at the original
analytical key. In particular, the cycle count need not fit inside the
nominal degree-ten loop. -/
set_option autoImplicit true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open RegisterBus (itemPhase itemPhase_printed)
open EffectiveLibraryBits (Fast fast_const)
open scoped Classical

variable {V A B : Family} {lib : Library} {n : ℕ → ℕ} {δ : ℝ}
  {t H N M d w D a b i j r c k G R p : ℕ}

def slow (p q : ℕ) :=
  request (multiplier p*reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q)

theorem slow_fast (p : ℕ) : Fast (slow p) := by sorry

def largePulse (V : Family) (p t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  Slot.pulsePrinter V t (Slot.pulseKey (slow p (requestAt z)) (itemDepth z) (n z))

def assembly (V A B : Family) (p t : ℕ) (n : ℕ → ℕ) :=
  let F := frame B (largePulse V p (t+2) (retainAt n))
  frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem assembly_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (p t : ℕ) (hn : Fast n) : Printed (assembly V A B p t n) := by sorry

/-- The same physical cell, with its layout parameters fixed, occurs at
row and cycle zero of the installed device. This identity is pointwise,
including the actual list of gates and all wire numbers. -/
theorem assembly_item (V A B : Family) (p t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) :
    let z := itemKey (request N M d w D a b) i j r c k
    assembly V A B p t n z =
      CircuitPrinter.unit V (fun _ => A z) (fun _ => B z) t (fun _ => n z)
        (itemKey (request (multiplier p*N) M d w D a b) i j 0 0 k) := by sorry

def sizeCost (t : ℕ) := 2*(t+17)

def short (A B : Family) (n : ℕ → ℕ) (z budget : ℕ) :=
  n z ≤ budget ∧ boundedAt A z budget ∧ boundedAt B z budget

theorem assembly_bill (hi : Installed V lib (multiplier p*N) M D G R δ)
    (ht : 2 ≤ t) (hp : multiplier p ≤ N) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hg : G ≤ (multiplier p*N)^t)
    (hn : ∀ i j, ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
      short A B n (itemKey (request N M d w D a b) i j r c k) (M*(multiplier p*N)^t)) :
    Bill V (assembly V A B p t n) lib (multiplier p*N) p N M d w D a b (sizeCost t)
      (M*N^sizeCost t) (cap M D N (sizeCost t)) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Bus Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluation at a finite precision never requires the exact floor of
an analytic coefficient. A rational approximation is clipped, then rounded.
The two signed registers are always computed from the same clipped time. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits EffectiveLibraryBinary SmallUniform A2TM SmallEraseTM
open QueryPrecision (time time_error time_bound)
open ElementaryFixed (quant val)
open NandCompiler (join)
open Model (Bits)
open BitCircuit (code)
variable {α : Type} [Data α] {p : α → ℕ} {t : α → ℝ}

def cap (x : ℝ) := if x ≤ -1 then (-1:ℝ) else if x ≤ 1 then x else 1

theorem cap_bound (x : ℝ) : |cap x| ≤ 1 := by sorry

theorem cap_error {x y e : ℝ} (hx : |x| ≤ 1) (he : |y-x| ≤ e) : |cap y-x| ≤ e := by sorry

theorem cap_exact (ht : Exact t) : Exact (fun z => cap (t z)) := by sorry

theorem time_exact (ht : Exact t) (hp : Small p) :
    Exact (fun z => time (p z) (cap (t z))) := by sorry

theorem approximate (ht : Printable t) (hp : Small p) :
    ∃ u : α → ℝ, Exact u ∧ ∀ z, |u z| ≤ 1 ∧ (|t z| ≤ 1 → |u z-t z| ≤ err (p z)) := by sorry

def span (p : ℕ) := 1+((2*p+4)+(2*p+4))
def pair (p : ℕ) (b : Bool) (x : ℝ) : Bits (span p) :=
  join (code b) (join (code (quant p x)) (code (quant p (-x))))

def read (p : ℕ) (b : Bool) (x : ℝ) (j : ℕ) :=
  if j < 1 then b else if j-1 < 2*p+4 then
    (quant p x).toNat.testBit (j-1) else (quant p (-x)).toNat.testBit (j-1-(2*p+4))

theorem read_pair (p : ℕ) (b : Bool) (x : ℝ) :
    (fun j : Fin (span p) => read p b x j.val) = pair p b x := by sorry

section
variable {P J : ℕ → ℕ} {T : ℕ → ℝ} {B : ℕ → Bool}

theorem quant_fast (hp : Small P) (ht : Exact T) :
    Fast (fun z => (quant (P z) (T z)).toNat) := by sorry

theorem read_fast (hp : Small P) (hb : Fast B) (ht : Exact T) (hj : Fast J) :
    Fast (fun z => read (P z) (B z) (T z) (J z)) := by sorry

end

def table (p : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z : ℕ) : Plan :=
  fun i => read (p z) (b (z,i)) (t (z,i))

theorem table_read (p : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z i : ℕ) :
    row (table p b t z) i (span (p z)) = pair (p z) (b (z,i)) (t (z,i)) := by sorry

theorem indexed {p : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    (hp : Small p) (hb : Fast b) (ht : Exact t) : Indexed (table p b t) := by sorry

theorem program {p : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    {n w : ℕ → ℕ} {X : ℕ → ℕ → ℕ}
    (hp : Small p) (hb : Fast b) (ht : Printable t)
    (hn : Fast n) (hw : Fast w) (hx : TableBits X) :
    ∃ u : ℕ × ℕ → ℝ, Exact u ∧
      TableRows (fun z => rows (n z) (w z) (span (p z)) (X z) (table p b u z)) ∧
      (∀ z i, |u (z,i)| ≤ 1 ∧ (|t (z,i)| ≤ 1 → |u (z,i)-t (z,i)| ≤ err (p z))) := by sorry

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A length tag is copied before the two signed time fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits EffectiveLibraryBinary SmallUniform A2TM
open NandCompiler (join)
open BitCircuit (code)
open Model (Bits)

def header (p M : ℕ) := Nat.clog 2 (M+1) + span p

def headTable (p M : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z : ℕ) : Plan :=
  fun k j => if j < Nat.clog 2 (M z+1) then k.testBit j
    else table p b t z k (j-Nat.clog 2 (M z+1))

theorem headTable_read (p M : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ)
    (z : ℕ) (k : Fin (M z+1)) :
    row (headTable p M b t z) k.val (header (p z) (M z)) =
      join (code k) (pair (p z) (b (z,k.val)) (t (z,k.val))) := by sorry

theorem header_fast {p M : ℕ → ℕ} (hp : Fast p) (hm : Fast M) :
    Fast (fun z => header (p z) (M z)) := by sorry

theorem header_indexed {p M : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    (hp : Small p) (hm : Fast M) (hb : Fast b) (ht : Exact t) :
    Indexed (headTable p M b t) := by sorry

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Nearest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Half a unit for analytic approximation and half for signed rounding.
The output remains in the original register width. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits A2TM SmallEraseTM
open QueryPrecision (time time_bound time_error)
open ElementaryFixed (quant W val)

theorem down {x : ℝ} (hx : |x| ≤ 1) (p : ℕ) : time p x ≤ x := by sorry

theorem endpoint (p : ℕ) : time p 1 = 1 := by sorry

def nearest (p : ℕ) (y : ℝ) := time p (cap (cap y + err (p+1)))

theorem nearest_error (p : ℕ) (y : ℝ) : |nearest p y-cap y| ≤ err (p+1) := by sorry

theorem nearest_exact {α : Type} [Data α] {p : α → ℕ} {y : α → ℝ}
    (hp : Small p) (hy : Exact y) : Exact (fun z => nearest (p z) (y z)) := by sorry

def Fit (p : ℕ) (x u : ℝ) : Prop :=
  (∃ v : W p, val v = u) ∧ |u| ≤ 1 ∧ (|x| ≤ 1 → |u-x| ≤ err p)

theorem fit {α : Type} [Data α] {p : α → ℕ} {t : α → ℝ} (ht : Printable t) (hp : Small p) :
    ∃ u : α → ℝ, Exact u ∧ ∀ z, Fit (p z) (t z) (u z) := by sorry

end FourierSchur.RegisterBus.Clock

end
end

-- Retained Registers Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shift on the public pulse constant uses exact signed integers.
Both orientations are formed after extending the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed RegisterBus
open NandCompiler (join)
open BitCircuit (code)
variable {m a p : ℕ}

def up (p m i : ℕ) (t : ℤ) : W p := BitVec.ofInt _ (t * 2^(p-(m+i)))

theorem exact_up (t : ℤ) (i : ℕ) (hp : m+i ≤ p) :
    quant p (((2:ℝ)^i)⁻¹ * ((t:ℝ) / 2^m)) = up p m i t := by sorry

theorem up_digit (i : Fin a) (x : W m) : up (m+a) m i.val x.toInt = digit x i := by sorry

theorem signed_up (b : Bool) (i : ℕ) (x : W m) (hp : m+i ≤ p) :
    Clock.pair p b (((2:ℝ)^i)⁻¹ * val x) =
      join (code b) (join (code (up p m i x.toInt)) (code (up p m i (-x.toInt)))) := by sorry

theorem up_value (i : ℕ) (x : W m) (hx : |val x| ≤ 1) (hp : m+i ≤ p) :
    val (up p m i x.toInt) = ((2:ℝ)^i)⁻¹ * val x := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Enable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Materializing the high length field, the enable bit and both rounded
times.  One rational time is shared by every active length at this address. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (natural mul neg)
open QueryPrecision (time time_bound time_error)
open ElementaryFixed (val quant W)
open NandCompiler (join)

def limit (z : ℕ) := reqM (requestAt z)
def digits (z : ℕ) := Slot.bits (reqN (requestAt z))
def width (z : ℕ) := Clock.header (digits z) (limit z)
variable [Timing]

def steps (z : ℕ) := max least (reqN (requestAt z))
def enabled (z k : ℕ) := active (steps z) (limit z) (reqd (requestAt z))
  (rowAt z) (cycleAt z) (bandAt z) k
def signal (z : ℕ) := value (steps z) (limit z) (reqd (requestAt z)) (cycleAt z) (bandAt z)
  (-((reqD (requestAt z)):ℝ) * Numeric.bounded z)

def wave (Z : ℕ → ℕ) (u : ℕ → ℝ) (q : ℕ × ℕ) :=
  if enabled (Z q.1) q.2 then u q.1 else 0

def table (Z : ℕ → ℕ) (u : ℕ → ℝ) :=
  Clock.headTable (fun z => digits (Z z)) (fun z => limit (Z z))
    (fun q => enabled (Z q.1) q.2) (wave Z u)

theorem read (Z : ℕ → ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit (Z z)+1)) :
    Clock.row (table Z u z) k.val (width (Z z)) =
      join (BitCircuit.code k) (Clock.pair (digits (Z z)) (enabled (Z z) k.val)
        (wave Z u (z,k.val))) := by sorry

omit [Timing] in
theorem limit_fast : Fast limit := by sorry

omit [Timing] in
theorem digits_fast : Fast digits := by sorry

omit [Timing] in
theorem width_fast : Fast width := by sorry

theorem steps_fast : Fast steps := by sorry

theorem enabled_fast {α : Type} [Data α] {Z k : α → ℕ} (hz : Fast Z) (hk : Fast k) :
    Fast (fun z => enabled (Z z) (k z)) := by sorry

theorem wave_exact {Z : ℕ → ℕ} {u : ℕ → ℝ} (hz : Fast Z) (hu : Exact u) :
    Exact (wave Z u) := by sorry

def Good (Z : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ z, Clock.Fit (prec (steps (Z z))) (signal (Z z)) (u z)

variable {Z : ℕ → ℕ}
omit [Timing] in
theorem digits_small (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Small (fun z => digits (Z z)) := by sorry

theorem signal_print (hz : Fast Z) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Printable (fun z => signal (Z z)) := by sorry

omit [Timing] in
theorem indexed_head_comp {p M : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    {f : ℕ → ℕ} (hp : Small (fun z => p (f z))) (hm : Fast (fun z => M (f z)))
    (hb : Fast (fun q : ℕ × ℕ => b (f q.1,q.2)))
    (ht : Exact (fun q : ℕ × ℕ => t (f q.1,q.2))) :
    Clock.Indexed (fun z => Clock.headTable p M b t (f z)) := by sorry

attribute [local irreducible] enabled digits limit signal steps

set_option maxHeartbeats 250000 in
theorem table_indexed {u : ℕ → ℝ} (hz : Fast Z)
    (hN : Small (fun z => reqN (requestAt (Z z)))) (hu : Exact u) :
    Clock.Indexed (fun z => table Z u z.unpair.1) := by sorry

theorem print (hz : Fast Z) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    ∃ u : ℕ → ℝ, Good Z u ∧ Clock.Indexed (fun z => table Z u z.unpair.1) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual trajectory visits every public address, even idle cycles
and bands. The error is measured once per mathematical row. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open InteractionLayerShare (FullFamily Positive)
variable {X : Type}

def Accurate (N M d : ℕ) (b : ℝ) (u : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ r c s, Clock.Fit (prec N) (value N M d c s b) (u r c s)

abbrev lanes (M d : ℕ) := Fintype.card (Band M d)

def Trace (N M d D w r : ℕ) (u : ℕ → ℕ → ℝ)
    (f : ℕ → FullFamily M d X) : Prop :=
  ∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d), ∀ k : Positive M,
    Fired D w (prec N) ((enumerate M d).symm l) (active N M d r c l.val k.val.val)
      (u c l.val) (f (c*lanes M d+l.val) k) (f (c*lanes M d+l.val+1) k)

def Track (N M d D w : ℕ) (b : ℝ) (u : ℕ → ℕ → ℕ → ℝ)
    (v y : FullFamily M d X) : Prop :=
  Accurate N M d b u ∧ ∃ (z : ℕ → FullFamily M d X) (f : ℕ → ℕ → FullFamily M d X),
    z 0 = v ∧ z (N^6) = y ∧ ∀ r < N^6,
      f r 0 = z r ∧ Trace N M d D w r (u r) (f r) ∧
      (∀ k i, ‖f r (cycles N Timing.power (1+4)*lanes M d) k i-z (r+1) k i‖ ≤
        err N (1+4) * ‖z r k i‖) ∧ (∀ k i, ‖z (r+1) k i‖ = ‖z r k i‖)

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Rounding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error of the emitted register list, including branch-dependent digital
angles. Bounds use the pulse count only, independently of the number of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open QueryPulse GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set
open QueryPrecision ElementaryFixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

def Aligned (w : Pulse.Word (Fin q)) (z : RegisterWord q p) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ Fit p x.2 (val y.2)) w z

theorem Aligned.length {w : Pulse.Word (Fin q)} {z : RegisterWord q p} (h : Aligned w z) :
    w.length = z.length := by sorry

theorem Aligned.bounded {w : Pulse.Word (Fin q)} {z : RegisterWord q p} (h : Aligned w z) :
    ∀ a ∈ decode z, |a.2| ≤ 1 := by sorry

theorem grid_error {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    {w : Pulse.Word (Fin q)} (hw : ∀ a ∈ w, |a.2| ≤ 1)
    {B : ℝ} {z : RegisterWord q (QueryPrecision.bits B L)} (hz : Aligned w z) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (decode z) f v - evolve F w f v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by sorry

theorem common_grid {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    {w : Pulse.Word (Fin q)} (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ)
    {z : RegisterWord q (angleBits L d m A Z)} (hz : Aligned w z) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (decode z) f v - evolve F w f v‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exactly one active lane per occupied cycle on each retained length.
The padded rows and cycles have no active lane. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open InteractionLayerLedger.Comb (Band enumerate)
variable {N M d k c r e i : ℕ}

def turnLane (h : k ≤ M) (a : Bool) (he : e < Nat.clog 2 k)
    (N d c : ℕ) : Fin (lanes M d) :=
  let t := Nat.clog_mono_right 2 h
  let g : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  let u : Fin (Nat.clog 2 M+1) := ⟨e,by omega⟩
  let j := turnLetter N (Nat.clog 2 k) c
  enumerate M d (g,.inl (a,u,⟨j.val,by have := j.isLt; omega⟩))

def cutLane (h : k ≤ M) (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d)
    (N c : ℕ) : Fin (lanes M d) :=
  let t := Nat.clog_mono_right 2 h
  let g : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  let u := hi.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right t 2))
  enumerate M d (g,.inr (⟨i,u⟩,cutLetter N c))

omit [Timing] in
theorem left_right (a : Bool) : (finTwoEquiv.symm a).val ≤ 1 := by sorry

omit [Timing] in
theorem turn_lt {a : Bool} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm a).val * Nat.clog 2 k + e) : r < 2*Nat.clog 2 k := by sorry

omit [Timing] in
theorem turn_unique {x y : Bool} {u v g : ℕ} (hu : u < g) (hv : v < g)
    (h : (finTwoEquiv.symm x).val*g+u = (finTwoEquiv.symm y).val*g+v) :
    x = y ∧ u = v := by sorry

theorem turn_choice (hk : 0 < k) (hm : k ≤ M) (a : Bool) (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm a).val*Nat.clog 2 k+e) (l : Fin (lanes M d)) :
    active N M d r c l.val k = true ↔
      c < turnCount N (Nat.clog 2 k) ∧ l = turnLane hm a he N d c := by sorry

theorem cut_choice (hk : 0 < k) (hm : k ≤ M)
    (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d)
    (hr : r = 2*Nat.clog 2 k+i) (l : Fin (lanes M d)) :
    active N M d r c l.val k = true ↔ c < cutCount N ∧ l = cutLane hm hi N c := by sorry

theorem inactive (hr : QuerySegmentsRows.rounds k d ≤ r) (N c : ℕ)
    (l : Fin (lanes M d)) : active N M d r c l.val k = false := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Band Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A selected pulse occurs at one lane in a public cycle. The state at
a flattened address is the evaluation of exactly the preceding pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel DuhamelTangent
open InteractionLayerLedger.Comb (Band enumerate)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M k d n m q h : ℕ} {X : Type}

def indexBefore (a : ℕ → Fin n) (c l : ℕ) :=
  c + if (a c).val < l then 1 else 0

def progress (a : ℕ → Fin n) (j : ℕ) :=
  indexBefore a (j/n) (j%n)

theorem at_start (a : ℕ → Fin n) (c : ℕ) : progress a (c*n) = c := by sorry

theorem before_succ (a : ℕ → Fin n) (c : ℕ) (l : Fin n) :
    progress a (c*n+l.val) = indexBefore a c l.val ∧
    progress a (c*n+l.val+1) = indexBefore a c (l.val+1) := by sorry

theorem stepped (a : ℕ → Fin n) (c : ℕ) (l : Fin n) :
    (l = a c → progress a (c*n+l.val) = c ∧ progress a (c*n+l.val+1) = c+1) ∧
    (l ≠ a c → progress a (c*n+l.val+1) = progress a (c*n+l.val)) := by sorry

def packet (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m) : RegisterWord q m :=
  (List.range n).map fun c => (i c,t c)

theorem packet_length (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m) :
    (packet n i t).length = n := by sorry

theorem packet_get (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m)
    (c : ℕ) (hc : c < (packet n i t).length) :
    (packet n i t)[c] = (i c,t c) := by sorry

theorem packet_aligned {w : Pulse.Word (Fin q)} {i : ℕ → Fin q} {a τ : ℕ → ℝ}
    (hw : w.length = n) (ha : ∀ c < n, w[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit m (a c) (τ c)) :
    ∃ t : ℕ → W m, (∀ c, val (t c) = τ c) ∧ Clock.Aligned w (packet n i t) := by sorry

variable {s : Stage k d}
  (hi : ∀ i, Preserves (s.T h) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))

def walk (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (x : X) :=
  embed (source k) (s.T h)
    (evolve (pulses s.H hi ha) (decode ((packet n i t).take c)) 1 (u x))

theorem walk_first (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h)) (n : ℕ) :
    walk hi ha i t u n 0 = (fun x => embed (source k) (s.T h) (u x)) := by sorry

theorem walk_last (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (hc : n ≤ c) :
    walk hi ha i t u n c = (fun x => embed (source k) (s.T h)
      (evolve (pulses s.H hi ha) (decode (packet n i t)) 1 (u x))) := by sorry

theorem walk_tick (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (hc : c < n) (hb : |val (t c)| ≤ 1) :
    Action h m s (i c) (val (t c)) (walk hi ha i t u n c) (walk hi ha i t u n (c+1)) := by sorry

end FourierSchur.RegisterBus

end
end

-- Register Bus Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every finite program certificate controls its own compiled pulse list.
The register relation permits the constructive nearest rounding of the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryPulse GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set QuerySegments
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*} [CStarAlgebra R]
  {ρ : R →ₐ[ℂ] (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U} {q L p m d : ℕ} {A C : ℝ}
  {Z : Fin q → R} {Y : Fin q → End E} {W : R} {xs : List (Segment q)}

theorem speed (hr : Realizes ρ e Z Y) (s : Segment q) (t : ℝ) (v : E) :
    ρ (signal Z s t) (e v) = e (s.gain • velocity Y s.g s.amp s.freq t v) := by sorry

variable [CompleteSpace E] [CompleteSpace U]

theorem Run.analog (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes ρ e Z Y) (hu : Run Z (allowance L p m A C) xs W) :
    (compile L p xs).length ≤ xs.length * L^expn p ∧
    (∀ a ∈ compile L p xs, |a.2| ≤ 1) ∧
    ∀ v : E, ‖v‖ = 1 → ‖e (evolve F (compile L p xs) 1 v) - ρ W (e v)‖ ≤
      (xs.length:ℝ) * Real.exp (-A*L) := by sorry

theorem Run.digital (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes ρ e Z Y) (hu : Run Z (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^d) (ht : 2 * Nat.factorial (d+1) ≤ L)
    {z : RegisterWord q (angleBits L (d+expn p) m (A+1) C)}
    (hz : Clock.Aligned (compile L p xs) z) :
    z.length ≤ L^(d+expn p) ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F (decode z) 1 v) - ρ W (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord (decode z)) 1 v) - ρ (star W) (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error of an actual signed printed word for all retained labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
open RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

theorem signed (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^n) (ht : 2 * Nat.factorial (n+1) ≤ L)
    {z : RegisterWord q (angleBits L (n + expn p) m (A+1) C)}
    (hz : Clock.Aligned (Program.compile L p xs) z) :
    z.length ≤ L^(n + expn p) ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ j v, ‖e (evolve F (decode z) (f j) v) - W j (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord (decode z)) (f j) v) - star (W j) (e v)‖ ≤
        Real.exp (-A*L) * ‖v‖ := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact bookkeeping for a complete pulse before expanding it on the
physical bit planes. No rounded product is charged at this step. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed RegisterBus QueryPulse DuhamelTangent
variable {J : Type} {a m q : ℕ} {τ : J → Bits a}

def raw (τ : J → Bits a) (j : J) : ℤ :=
  ∑ i, if τ j i then (2:ℤ)^(a-i.val) else 0

theorem raw_eq (τ : J → Bits a) (j : J) : (raw τ j:ℝ) / 2^a = clock τ j := by sorry

def wholeWord (τ : J → Bits a) (j : J) (z : W m) : W (m+a) :=
  BitVec.ofInt _ (z.toInt * raw τ j)

theorem whole_value (j : J) (hj : |clock τ j| ≤ 1) (z : W m) (hz : |val z| ≤ 1) :
    val (wholeWord τ j z) = clock τ j * val z ∧ |val (wholeWord τ j z)| ≤ 1 := by sorry

theorem scaled_packet (i : ℕ → Fin q) (t : ℕ → W m) (n : ℕ) (j : J)
    (hj : |clock τ j| ≤ 1) (ht : ∀ c, |val (t c)| ≤ 1) :
    decode (packet n i (fun c => wholeWord τ j (t c))) =
      scaled (clock τ j) (decode (packet n i t)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Compiled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recovering the regularized transport with the actual printed durations. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryPulse Duhamel Connection ConnectionCommute Pulse QuerySegments

def finiteTape (q L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (finitePlan q (meshSize L p m r A C) (horizon L A K) b)
def splitTape (L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (splitPlan (meshSize L p m r A C) (horizon L A K) b)

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {q L p m n r : ℕ} {A C K b : ℝ} {W X Y B P Q : U →L[ℂ] U}
  {e : E →ₗᵢ[ℂ] U}

def Guarantee (e : E →ₗᵢ[ℂ] U) {G : Fin q → End E} (F : Flow G) (L p m r : ℕ)
    (A C : ℝ) (W : U →L[ℂ] U) (w : Pulse.Word (Fin q)) : Prop :=
  ∀ z : RegisterWord q (segmentBits L p m r A C), Clock.Aligned w z →
    z.length ≤ L^lengthExponent p m r A C ∧
    (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F (decode z) 1 v) - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖

theorem guarantee {G : Fin q → End E} (F : Flow G) {j : ℕ} (hj : j ≤ 4)
    (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    {V : U →L[ℂ] U} {Z : Fin q → (U →L[ℂ] U)} {xs : List (Segment q)}
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G)
    (hx : xs.length = j * meshSize L p m r A C)
    (hv : Run Z (allowance L p m (A+1) C) xs V)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Guarantee e F L p m r A C W (Program.compile L p xs) := by sorry

theorem finite_accurate {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    Guarantee e F L p m r A C W (finiteTape q L p m r A C K b) := by sorry

theorem split_accurate {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    Guarantee e F L p m r A C W (splitTape L p m r A C K b) := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Register Bus Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preserving the selected pulse list under both sector lifts -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

def PrintedBuilt (T : Submodule ℂ (V k d)) (H : Fin q → Module.End ℂ (V k d))
    (L p r : ℕ) (A C : ℝ) (W : HilbertConnection.Op (Space S (Fin d))) (tape : Pulse.Word (Fin q)) : Prop :=
  ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (embed e T)
      (pulses H hi ha) L p 9 r A (5*C+1) W tape

theorem printed_raw_finite {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Z i.succ)
    (hy : Y = (-D*h) • Z 0)
    (hw : Phi X Y W) :
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r A (5*C+1) W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem printed_finite_sector {T : Submodule ℂ (V k d)}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : PrintedBuilt e T H L p r A C W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem printed_raw_split {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • Z i)
    (hw : Split B P Q W) :
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r A (5*C+1) W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem printed_alphabet_sector {T : Submodule ℂ (V k d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : PrintedBuilt e T H L p r A C W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem printed_rotation {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed s b (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : PrintedBuilt e (pairSpace s d w) H L p r A C W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem printed_alphabet {ι J : Type} [Fintype ι] [Fintype J]
    {T : ι → Finset (Fin k)} {o : ι → Bool} {U : J → Finset ι} {I : J → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U I) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (I j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U I (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : PrintedBuilt e (familySpace T d w) H L p r A C W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.QuerySegmentsFlow

end
end

-- Retained Registers Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed words for the tensor product of all query labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments Pulse Duhamel RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n r : ℕ} {A C K : ℝ} {W V : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}
section
variable {Y : Fin q → End E} {Z : Fin q → (U →L[ℂ] U)} {xs : List (Segment q)}

def Tape (f : J → ℝ) (e : E →ₗᵢ[ℂ] U) {Y : Fin q → End E}
    (F : Flow Y) (L p m r : ℕ) (A C : ℝ) (W : J → (U →L[ℂ] U))
    (w : Pulse.Word (Fin q)) : Prop :=
  ∀ z : RegisterWord q (segmentBits L p m r A C), Clock.Aligned w z →
  z.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
  ∀ j v, ‖e (evolve F (decode z) (f j) v) - W j (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
    ‖e (evolve F (reverseWord (decode z)) (f j) v) - star (W j) (e v)‖ ≤
      2 * Real.exp (-A*L) * ‖v‖

theorem tape (F : Flow Y) (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs V)
    (hn : n ≤ 4) (hd : xs.length = n * meshSize L p m r A C)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Tape f e F L p m r A C W (Program.compile L p xs) := by sorry

end
open Connection ConnectionCommute
variable {X Y B P Q : J → (U →L[ℂ] U)} {b : ℝ}

theorem finite_tape {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, batch f Z i.succ) (hY : Y = b • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Tape f e F L p m r A C W (Program.finiteTape q L p m r A C K b) := by sorry

theorem split_tape {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Tape f e F L p m r A C W (Program.splitTape L p m r A C K b) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A row is expanded into all of its public cycles and lanes. Inside
each cycle the single selected entry executes the next emitted pulse,
while every other lane, and every padding cycle, acts identically. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open QuerySegmentsFlow (PrintedBuilt)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℝ}
  {x y : X → Full k d} {b : ℝ}

def Row (N M D w r : ℕ) (u : ℕ → ℕ → ℝ) (x y : X → Full k d) :=
  (∀ i, ‖y i‖ = ‖x i‖) ∧ ∃ f : ℕ → X → Full k d, f 0 = x ∧
    (∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d),
      Fired D w (prec N) ((enumerate M d).symm l) (active N M d r c l.val k)
        (u c l.val) (f (c*lanes M d+l.val)) (f (c*lanes M d+l.val+1))) ∧
    ∀ i, ‖f (cycles N Timing.power (1+4)*lanes M d) i-y i‖ ≤ err N (1+4) * ‖x i‖

theorem dispatch (s : Stage k d) (i : ℕ → Fin s.q) (a : ℕ → ℝ)
    (τ : ℕ → Fin (lanes M d)) (v : Pulse.Word (Fin s.q)) (W : O k d)
    (hv : v.length = n) (ha : ∀ c < n, v[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit (prec N) (a c) (u c (τ c).val))
    (hb : PrintedBuilt (source k) (s.T w) s.H N 2 Timing.power (A+1) (1+1) W v)
    (hw : W ∈ unitary (O k d))
    (hx : ∀ j, ∃ y, embed (source k) (s.T w) y = x j)
    (he : ∀ c (l : Fin (lanes M d)), active N M d r c l.val k = true ↔ c < n ∧ l = τ c)
    (ht : ∀ c {z z' : X → Full k d}, Action w (prec N) s (i c) (u c (τ c).val) z z' →
      Fired D w (prec N) ((enumerate M d).symm (τ c)) true (u c (τ c).val) z z') :
    Row N M D w r u x (fun j => W (x j)) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both routed generator families carry a certificate for the exact
tape selected by the digital address. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QueryFlow WordCasimir TransportLevel
open QuerySegmentsRotation (source rescale)
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem printedArm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      H = axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl U V ∧
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (QueryCapacity.before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        PrintedBuilt (source k) (TransportLevel.pairSpace s d w) H L p r A C W
          (RegisterBus.Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.QuerySegmentsTemplate
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

open QuerySegmentsFlow QuerySegments TransportBlocks
open QueryCutTemplate (Matches)

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A : ℝ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable {xs : List (Rect S (Fin d) × Finset (Fin d))}

variable (e : Fin k ≃ S) {ys : List (Wire S (Fin d))}

theorem printedAlphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hm : List.Forall₂ (Matches o h) xs ys) (hy : QueryCut.Batch o h E I sizes ys) :
    PrintedBuilt e (sector e xs w) (bank e o xs D) L p r A C (ys.map Prod.snd).prod
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.QuerySegmentsTemplate

end
end

-- Retained Registers Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dispatch of a shared, rounded pulse word on every retained label. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open Model (Bits)
open DuhamelTangent (evolve_scaled)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℝ}
  {x y : X → Full k d} {J : Type} {r₀ : ℕ} {σ : J → Bits r₀}

def Row (N M D w r r₀ : ℕ) (f₀ : ℝ) (u : ℕ → ℕ → ℝ) (x y : X → Full k d) :=
  (∀ i, ‖y i‖ = ‖x i‖) ∧ ∃ f : ℕ → X → Full k d, f 0 = x ∧
    (∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d),
      Fired D w (prec N+r₀) ((enumerate M d).symm l) (active N M d r c l.val k)
        (f₀ * u c l.val) (f (c*lanes M d+l.val)) (f (c*lanes M d+l.val+1))) ∧
    ∀ i, ‖f (cycles N Timing.power (1+4)*lanes M d) i-y i‖ ≤ err N (1+4) * ‖x i‖

theorem dispatch (s : Stage k d) (j : J) (hj : |clock σ j| ≤ 1) (i : ℕ → Fin s.q) (a : ℕ → ℝ)
    (τ : ℕ → Fin (lanes M d)) (v : Pulse.Word (Fin s.q)) (W : J → O k d)
    (hv : v.length = n) (ha : ∀ c < n, v[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit (prec N) (a c) (u c (τ c).val))
    (hb : ∃ (hi : ∀ l, Preserves (s.T w) (s.H l))
        (hs : ∀ l, TransportAdjoint.Adj (s.H l) (s.H l)),
      Tape (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
        (clock σ) (embed (source k) (s.T w)) (pulses s.H hi hs)
        N 2 9 Timing.power (A+1) (5*(1+1)+1) W v)
    (hw : W j ∈ unitary (O k d))
    (hx : ∀ j, ∃ y, embed (source k) (s.T w) y = x j)
    (he : ∀ c (l : Fin (lanes M d)), active N M d r c l.val k = true ↔ c < n ∧ l = τ c)
    (ht : ∀ c {z z' : X → Full k d}, Action w (prec N+r₀) s (i c) (clock σ j * u c (τ c).val) z z' →
      Fired D w (prec N+r₀) ((enumerate M d).symm (τ c)) true (clock σ j * u c (τ c).val) z z') :
    Row N M D w r r₀ (clock σ j) u x (fun l => W j (x l)) := by sorry

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Retained Registers Pulses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the product estimate before instantiating generators. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryFlow QuerySegments QuerySegmentsFlow MixedConnection WordCasimir
open ConnectionCommute Connection RegisterBus
attribute [local instance 2500] InnerProductSpace.toNormedSpace

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq S]
    {k d q w L p r : ℕ} {C D A h : ℝ}
    {f : J → ℝ} {X Y B P Q W : J → HilbertConnection.Op (Space S (Fin d))}

theorem finite_signed {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, batch f Z i.succ)
    (hy : Y = (-D*h) • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Tape (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r A (5*C+1) W (Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem split_signed {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Tape (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r A (5*C+1) W (Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Selected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Translating the alignment choices into exact physical stage actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations turnAt tree printedArm)
open QuerySegmentsFlow (Data)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open InteractionLayerNext.BandTree (Complete)
open Finset
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x : X → Full k d} {h : ℝ}

abbrev Ready (N k d D w : ℕ) (h : ℝ) := Data (2*k) d w N 2 Timing.power (1+1) D (A+1) h

theorem turn_row (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {fs : List (O k d)} {z : QueryCapacity.Row (Sites k)}
    (hz : z ∈ rotations k) (hl : z.n ≤ 2^Nat.clog 2 k) (ha : z.Valid (zone k z.b))

    {e : ℕ} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm z.b).val*Nat.clog 2 k+e) (hy : Dyadic z e)
    (hf : QueryCapacity.Row.matches Prod.fst univ h z fs) :
    Row N M D w r (u r) x (fun j => fs.reverse.prod (x j)) ∧
    ∀ j, Both w (fs.reverse.prod (x j)) := by sorry

theorem cut_row (hk : 0 < k) (hm : k ≤ M)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {xs : QueryCutLevel.Row (Sites k) d} {ys : List (QueryCapacity.Wire (Sites k) (Fin d))}
    {rows : List (QueryCutLevel.Row (Sites k) d)} {sizes : Finset ℕ}
    (hv : ∀ j, Guard (source k) w (xs::rows) (x j))
    (hm' : List.Forall₂ (Matches Prod.fst h) xs ys)
    (hb : QueryCut.Batch Prod.fst h univ univ sizes ys)
    (hy : QueryCutLevelRows.Cuts xs) (hl : QuerySegmentsAncestry.Later (xs::rows))
    {i : ℕ} (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d) (hr : r = 2*Nat.clog 2 k+i)
    (he : Complete (tree k) (Nat.clog 2 d) i xs) :
    Row N M D w r (u r) x (fun j => (ys.map Prod.snd).prod (x j)) ∧
    ∀ j, Guard (source k) w rows ((ys.map Prod.snd).prod (x j)) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Promise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer the synchronized program to the promised word sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation QuerySegmentsFlow
open QueryFlow QuerySegments TransportBlocks TransportLevel TransportAdjoint
open ConnectionCommute Connection TransportRectangles WordCasimir
open QueryCapacity (zone)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {J : Type} [Fintype J] {a k d w L p r : ℕ} {C D A h : ℝ}
    {τ : J → Bits a} {X Y B P Q W : J → Full k d →L[ℂ] Full k d}

open Duhamel RegisterBus

def ActiveTape (τ : J → Bits a) (w L p r : ℕ) (A C : ℝ)
    (s : Stage k d) (T : J → Full k d →L[ℂ] Full k d)
    (z : Pulse.Word (Fin s.q)) : Prop :=
  (∀ j, T j ∈ unitary (Full k d →L[ℂ] Full k d)) ∧
  ∃ (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i)),
    Tape (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
      (clock τ) (embed (source k) (s.T w)) (pulses s.H hi ha)
      L p 9 r A (5*C+1) T z

theorem turn_tape (z : Bool) {H : Fin (Nat.clog 2 k+1) → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed ((zone k z).map (source k).symm.toEmbedding)
      (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin (Nat.clog 2 k),
      batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i.succ)
    (hy : Y = (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    ActiveTape τ w L p r A C (turn z H) W
      (Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem cut_tape {ι I : Type} [Fintype ι] [Fintype I]
    {T : ι → Finset (Fin (2*k))} {o : ι → Bool}
    {U : I → Finset ι} {Z : I → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U Z) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (Z j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U Z (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) =
      (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    ActiveTape τ w L p r A C ⟨3,4,familySpace T d,H⟩ W
      (Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenating the true rows with their original, absolute indices.
Validity of the next row is propagated on the exact comparison state. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule

def Steps {α : Type} (R : ℕ → α → α → Prop) (r n : ℕ) (x y : α) : Prop :=
  ∃ z : ℕ → α, z 0 = x ∧ z n = y ∧ ∀ j < n, R (r+j) (z j) (z (j+1))

namespace Steps
variable {α : Type} {R : ℕ → α → α → Prop} {r n m : ℕ} {x y z : α}

theorem nil (R : ℕ → α → α → Prop) (r : ℕ) (x : α) : Steps R r 0 x x := by sorry

theorem cons (h : R r x y) (t : Steps R (r+1) n y z) : Steps R r (n+1) x z := by sorry

theorem join (h : Steps R r n x y) (t : Steps R (r+n) m y z) :
    Steps R r (n+m) x z := by sorry

end Steps

open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations tree)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open QuerySegmentsAncestry (Later)
open InteractionLayerNext.BandTree (Complete)
open Finset
variable [Timing]
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x y : X → Full k d} {h : ℝ}

def Chain (N M D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ) (r n : ℕ) (x y : X → Full k d) :=
  Steps (fun j => Row N M D w j (u j)) r n x y

theorem turns (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {ls : List (List (O k d))} {rs : List (QueryCapacity.Row (Sites k))}
    (hr : ∀ z ∈ rs, z ∈ rotations k ∧ z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b))
    (hi : ∀ i (h : i < rs.length), ∃ e < Nat.clog 2 k,
      r+i = (finTwoEquiv.symm rs[i].b).val*Nat.clog 2 k+e ∧ Dyadic rs[i] e)
    (hf : List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls) :
    Chain N M D w u r rs.length x (fun j => ls.flatten.reverse.prod (x j)) ∧
    ∀ j, Both w (ls.flatten.reverse.prod (x j)) := by sorry

theorem cuts (hk : 0 < k) (hm : k ≤ M)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {rows : List (QueryCutLevel.Row (Sites k) d)} {zs : List (List (QueryCapacity.Wire (Sites k) (Fin d)))}
    {bs : List (Finset ℕ)}
    (hv : ∀ j, Guard (source k) w rows (x j))
    (hy : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs) (hl : Later rows)
    (he : ∀ i (h : i < rows.length), ∃ j < (Nat.clog 2 k+2)*Nat.clog 2 d,
      r+i = 2*Nat.clog 2 k+j ∧ Complete (tree k) (Nat.clog 2 d) j rows[i])
    (hm' : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs) :
    Chain N M D w u r rows.length x
      (fun j => (zs.map fun z => (z.map Prod.snd).prod).reverse.prod (x j)) := by sorry

theorem postpone (hr : rounds k d ≤ r) (n : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (N M D w : ℕ) (x : X → Full k d) :
    Chain N M D w u r n x x := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Bind Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete balancing rotation for the retained digital parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsRotation (source rescale)
open QuerySegmentsRows QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates
open Finset MixedConnection WordCasimir TwistSites InteractionLayerLedger
open InteractionLayerNext.BandTree (Chosen)
open QuerySegmentsLayer (Full)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
    {C D A h : ℝ} {τ : J → Model.Bits a}

theorem turn_active (hk : 0 < k) (hd' : 0 < d) (hd : Data (2*k) d w L p r C D A h)
    (ht : ∀ j, |clock τ j| ≤ 1) (cap : Capacity k L p)
    (z : QueryCapacity.Row (Sites k)) (hz : z ∈ Comb.rotations k)
    (hl : z.n ≤ 2^Nat.clog 2 k) (hv : z.Valid (zone k z.b))
    {fs : J → List (Full k d →L[ℂ] Full k d)}
    (hfs : ∀ j, z.matches Prod.fst univ (h * clock τ j) (fs j)) :
    Chosen D (Comb.turnAt D d z hl) ∧
    ActiveTape τ w L p r A C (Comb.turnAt D d z hl) (fun j => (fs j).reverse.prod)
      (RegisterBus.Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Bind Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static masks, common grouping and product-norm tails for each
alphabet cut across all coherent values of h. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut QuerySegmentsTemplate
open QuerySegmentsFlow QuerySegments TransportBlocks PrefixCoordinates QuerySegmentsRows
open QuerySegmentsRotation (source)
open QueryCutTemplate (Matches)
open QueryCutLevelRows (Cuts)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
  {C D A h : ℝ} {τ : J → Model.Bits a}

theorem cut_active (hd : Data (2*k) d w L p r C D A h)
    (htime : ∀ j, |clock τ j| ≤ 1) (hcapa : Capacity k L p)
    {xs : List (Tile k d)} (hcuts : Cuts xs)
    {ys : J → List (Wire (Sites k) (Fin d))} {sizes : J → Finset ℕ}
    (hm : ∀ j, List.Forall₂ (Matches Prod.fst (h * clock τ j)) xs (ys j))
    (hy : ∀ j, QueryCut.Batch Prod.fst (h * clock τ j) univ univ (sizes j) (ys j)) :
    ActiveTape τ w L p r A C (cut D xs) (fun j => ((ys j).map Prod.snd).prod)
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Aligned
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every length, row, cycle, band and retained column is aligned with its
printed action. Idle padding through the last public address is included. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (rotations rotation_count rotation_at)
open QueryNarrow
open InteractionLayerNext.BandTree (factor_at)
open InteractionLayerShare (FullFamily Positive)
open InteractionLayerLedger (evolveAll cycles)
open TwoGroupsCoherent (family)
variable {N M d D w k : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ} {h : ℝ}

theorem chain [Nonempty (Fin d)] (hN : least ≤ N)
    (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hdD : d ≤ D) (hkD : k ≤ D^2) (hw : w ≤ D)
    (hk' : (k:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (x : X → Full k d) (hv : ∀ i, Supported w (x i)) :
    Chain N M D w u 0 (N^6) x (fun i => op k d (family k d h) (x i)) := by sorry

theorem track [Nonempty (Fin d)] (hN : least ≤ N)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (v : FullFamily M d X) (hv : ∀ k i, Supported w (v k i)) :
    Track N M d D w (-(D:ℝ)*h) u v (evolveAll h v) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Translating the alignment choices into exact physical stage actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations turnAt tree printedArm)
open QuerySegmentsFlow (Data)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open InteractionLayerNext.BandTree (Complete)
open Finset
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x : X → Full k d} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a}

abbrev gain (θ : Model.Bits a) := clock (fun _ : Unit => θ) ()

theorem turn_row (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {fs : List (O k d)} {z : QueryCapacity.Row (Sites k)}
    (hz : z ∈ rotations k) (hl : z.n ≤ 2^Nat.clog 2 k) (ha : z.Valid (zone k z.b))

    {e : ℕ} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm z.b).val*Nat.clog 2 k+e) (hy : Dyadic z e)
    (hf : QueryCapacity.Row.matches Prod.fst univ (h * gain θ) z fs) :
    Row N M D w r a (gain θ) (u r) x (fun j => fs.reverse.prod (x j)) ∧
    ∀ j, Both w (fs.reverse.prod (x j)) := by sorry

theorem cut_row (hk : 0 < k) (hm : k ≤ M)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {xs : QueryCutLevel.Row (Sites k) d} {ys : List (QueryCapacity.Wire (Sites k) (Fin d))}
    {rows : List (QueryCutLevel.Row (Sites k) d)} {sizes : Finset ℕ}
    (hv : ∀ j, Guard (source k) w (xs::rows) (x j))
    (hm' : List.Forall₂ (Matches Prod.fst (h * gain θ)) xs ys)
    (hb : QueryCut.Batch Prod.fst (h * gain θ) univ univ sizes ys)
    (hy : QueryCutLevelRows.Cuts xs) (hl : QuerySegmentsAncestry.Later (xs::rows))
    {i : ℕ} (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d) (hr : r = 2*Nat.clog 2 k+i)
    (he : Complete (tree k) (Nat.clog 2 d) i xs) :
    Row N M D w r a (gain θ) (u r) x (fun j => (ys.map Prod.snd).prod (x j)) ∧
    ∀ j, Guard (source k) w rows ((ys.map Prod.snd).prod (x j)) := by sorry

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Retained Registers Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenating the true rows with their original, absolute indices.
Validity of the next row is propagated on the exact comparison state. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution

open RegisterBus RegisterBus.Schedule

open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations tree)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open QuerySegmentsAncestry (Later)
open InteractionLayerNext.BandTree (Complete)
open Finset
variable [Timing]
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x y : X → Full k d} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a}

def Chain (θ : Model.Bits a) (N M D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ) (r n : ℕ) (x y : X → Full k d) :=
  Steps (fun j => Row N M D w j a (gain θ) (u j)) r n x y

theorem turns (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {ls : List (List (O k d))} {rs : List (QueryCapacity.Row (Sites k))}
    (hr : ∀ z ∈ rs, z ∈ rotations k ∧ z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b))
    (hi : ∀ i (h : i < rs.length), ∃ e < Nat.clog 2 k,
      r+i = (finTwoEquiv.symm rs[i].b).val*Nat.clog 2 k+e ∧ Dyadic rs[i] e)
    (hf : List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ (h * gain θ)) rs ls) :
    Chain θ N M D w u r rs.length x (fun j => ls.flatten.reverse.prod (x j)) ∧
    ∀ j, Both w (ls.flatten.reverse.prod (x j)) := by sorry

theorem cuts (hk : 0 < k) (hm : k ≤ M)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {rows : List (QueryCutLevel.Row (Sites k) d)} {zs : List (List (QueryCapacity.Wire (Sites k) (Fin d)))}
    {bs : List (Finset ℕ)}
    (hv : ∀ j, Guard (source k) w rows (x j))
    (hy : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs) (hl : Later rows)
    (he : ∀ i (h : i < rows.length), ∃ j < (Nat.clog 2 k+2)*Nat.clog 2 d,
      r+i = 2*Nat.clog 2 k+j ∧ Complete (tree k) (Nat.clog 2 d) j rows[i])
    (hm' : List.Forall₂ (List.Forall₂ (Matches Prod.fst (h * gain θ))) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst (h * gain θ) univ univ) bs zs) :
    Chain θ N M D w u r rows.length x
      (fun j => (zs.map fun z => (z.map Prod.snd).prod).reverse.prod (x j)) := by sorry

theorem postpone (θ : Model.Bits a) (hr : rounds k d ≤ r) (n : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (N M D w : ℕ) (x : X → Full k d) :
    Chain θ N M D w u r n x x := by sorry

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Circuit Printer Panel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One enable lookup followed by parallel lane lookups at their own
cut positions. The resulting bits are arranged in the physical row order. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
open OriginalAlphabet.Hot (rows)
open GridTensorCore (read)
def fee (w h M r : ℕ) := Clock.count w 1 M + span w h r * (2*M)
def base (n w h M r i : ℕ) := n + Clock.count w 1 M + span w h r * i
def flag (n w M : ℕ) := word n w 1 M 0
def taps (n w h M r j : ℕ) :=
  muxWord (mask (base n w h M r (j/h)) w h r) (j%h)
def gates (n w h M r : ℕ) (X : ℕ → ℕ) (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :=
  concatAt (Clock.count w 1 M) (Clock.rows n w 1 X (fun k _ => en k))
    (tile (span w h r) (fun i =>
      lane (base n w h M r i) w h r (flag n w M) X (Y i) (T i) u))

theorem taps_before (n w h M r : ℕ) : Accepts (n+fee w h M r) (2*M*h) (taps n w h M r) := by sorry

theorem gates_safe {n w : ℕ} (h M r : ℕ) {X : ℕ → ℕ} (hx : Accepts n w X)
    (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :
    Live n (fee w h M r) (gates n w h M r X Y T en u) := by sorry

def rule (n w h M r : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X)
    (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :
    WireRule n (2*M*h) (fee w h M r) where
  rows := gates n w h M r X Y T en u
  taps := taps n w h M r
  live := gates_safe h M r hx Y T en u
  before := taps_before _ _ _ _ _

theorem rule_run {n w h M r k : ℕ} {X : ℕ → ℕ} (hx : Accepts n w X)
    {Y : ℕ → Walls} {T : ℕ → Values} {en u : Field} {v : ℕ → Bool}
    (hk : k ≤ M) (hw : M < 2^w) (hy : ∀ i < 2*M, ∀ j ≤ r, Y i j < 2^w)
    (he : Encodes v w X k)
    (hr : Runs n (fee w h M r) (rule n w h M r X hx Y T en u).rows v) :
    Reads v (rule n w h M r X hx Y T en u).taps
      ((read (rows (2*M) h)).symm (fun i =>
        if en k then bits h (choose k (Y i.val) (T i.val) u (r+1)) else bits h u)) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical entry to a common band. The low register contains the word
and the high register its length. A single bounded lookup supplies the
shared clock. The site taps and length are kept coherent. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model Model.Generation EffectiveLibraryBits SmallUniform
open NandCompiler (ket join zeros)
open RegisterBus
open InteractionLayerNext (Printed)
open SmallEraseTM (parameters)
variable {M b w m h t : ℕ}

def source (b w : ℕ) := b+w
def target (b w m h : ℕ) := (w+1)+((h+m)+b)
def span (w h M t : ℕ) := t+Clock.count w h M
def bank (b w m h M t : ℕ) := source b w + target b w m h + span w h M t + 1

def forward (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) :
    WireRule (source b w) (target b w m h) (span w h M t) where
  rows := concatAt t a.rows (Clock.rows (b+w+t) w h (fun i => b+i) T)
  taps := joinAt (w+1) (joinAt w (fun i => b+i) (fun _ => b+w+t))
    (joinAt (h+m) (joinAt h (Clock.word (b+w+t) w h M) a.taps) id)
  live := concat_safe a.live (Clock.safe ((seq_at b w).weaken (Nat.le_add_right _ _)) h M T)
  before := by
    unfold source target span
    rw [← Nat.add_assoc]
    refine join_safe (join_safe ((seq_at b w).weaken (by omega)) ?_)
      (join_safe (join_safe (Clock.before _ _ _ _) (a.before.weaken (by omega)))
        ((seq_safe b).weaken (by omega)))
    intro i _
    dsimp only
    unfold Clock.count
    omega

def back (b w m h M t : ℕ) :
    WireRule (target b w m h) (source b w) (span w h M t) where
  rows := firstPair
  taps := joinAt b (fun i => w+1+(h+m)+i) id
  live := by
    intro i _ e
    simp [firstPair,fixedStep] at e
  before := by
    unfold source target
    rw [← Nat.add_assoc (w+1) (h+m) b]
    exact join_safe ((seq_at (w+1+(h+m)) b).weaken (Nat.le_add_right _ _))
      ((seq_safe w).weaken (((Nat.le_add_right w 1).trans (Nat.le_add_right _ _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))

def encoded (k : Bits w) (x : Bits b) (tag : Bits h) (arms : Bits m) :=
  join (join k (zeros 1)) (join (join tag arms) x)

theorem forward_maps {a : WireRule (b+w) m t} (T : Clock.Plan) {k : Bits w} {x : Bits b}
    {i : ℕ} (hi : i ≤ M) (hw : M < 2^w) (hk : ∀ j : Fin w, k j = i.testBit j.val)
    {arms : Bits m} (ha : a.Maps (join x k) arms) (h : ℕ) :
    (forward a T M h).Maps (join x k) (encoded k x (Clock.row T i h) arms) := by sorry

theorem back_maps (M t : ℕ) (k : Bits w) (x : Bits b) (tag : Bits h) (arms : Bits m) :
    (back b w m h M t).Maps (encoded k x tag arms) (join x k) := by sorry

theorem source_pos (b : ℕ) (hw : 0 < w) : 0 < source b w := by sorry

theorem target_pos (b w m h : ℕ) : 0 < target b w m h := by sorry

def pack (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) (hw : 0 < w) :
    Σ n, Circuit n :=
  ⟨bank b w m h M t, wireBridge (forward a T M h) (back b w m h M t)
    (source_pos b hw) (target_pos _ _ _ _) (Nat.lt_succ_self _)⟩

theorem pack_cost (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) (hw : 0 < w) :
    (pack a T M h hw).2.length ≤ 24*span w h M t+source b w+2*target b w m h := by sorry

theorem pack_run {a : WireRule (b+w) m t} (T : Clock.Plan) (h : ℕ) (hw : 0 < w)
    {k : Bits w} {x : Bits b} {i : ℕ} (hi : i ≤ M) (hm : M < 2^w)
    (hk : ∀ j : Fin w, k j = i.testBit j.val)
    {arms : Bits m} (ha : a.Maps (join x k) arms)
    (hin : b+w ≤ (pack a T M h hw).1)
    (hout : target b w m h ≤ (pack a T M h hw).1) :
    run (pack a T M h hw).2 (ReachPad hin (ket (join x k))) =
      ReachPad hout (ket (encoded k x (Clock.row T i h) arms)) := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Main Swap Load Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary test on the whole length header.  The input NAND
table does not need any specification at the zero word. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform
open NandCompiler (join zeros left right join_left join_right)
open SmallCycleControl (registers off Digit)
variable {n m h t M : ℕ} {v : ℕ → Bool}

def shift (h : ℕ) (s : Step) : Step := (s.1,s.2.1,h+s.2.2.1,h+s.2.2.2)

def align (h : ℕ) (r : ℕ → Step) (i : ℕ) := shift h (r i)

theorem align_live {r : ℕ → Step} (hr : Live n t r) (h : ℕ) :
    Live (h+n) t (align h r) := by sorry

theorem align_run {r : ℕ → Step} (hr : Runs (h+n) t (align h r) v) :
    Runs n t r (fun i => v (h+i)) := by sorry

def work (h m t : ℕ) := t + 2 + (1+7*h) + 4*m

def count (h n t : ℕ) := h+n+t+2+(1+7*h)

def rows (h n t : ℕ) (r : ℕ → Step) (b : ℕ → ℕ) :=
  let a := h+n+t
  concatAt (t+2+(1+7*h))
    (concatAt (t+2) (concatAt t (align h r) firstPair)
      (compareRows (a+2) (fixedWord a 0) id))
    (moveRows (count h n t) (a+2+7*h) (fun i => h+b i) (fun _ => a))

def taps (h n t : ℕ) := joinAt h id (moved (count h n t))

theorem safe (r : WireRule n m t) (h : ℕ) :
    Live (h+n) (work h m t) (rows h n t r.rows r.taps) := by sorry

def guardRule (h : ℕ) (r : WireRule n m t) : WireRule (h+n) (h+m) (work h m t) :=
  ⟨rows h n t r.rows r.taps,taps h n t,safe r h,by
    refine join_safe (fun i hi => Nat.lt_of_lt_of_le hi (by omega)) ?_
    exact (moved_before _ _).weaken (by unfold count work; omega)⟩

theorem word {k : Digit M} (h : AtBits v 0 (off k)) :
    Encodes v (registers M) id k.val := by sorry

theorem apply_guard {k : Digit M} {r : WireRule n m t} {x : Bits n} {y : Bits m}
    (hr : 0 < k.val → r.Maps x y) (hz : k.val = 0 → y = zeros m) :
    (guardRule (registers M) r).Maps (join (off k) x) (join (off k) y) := by sorry

theorem vacuum (r : WireRule n m t) (M : ℕ) :
    (guardRule (registers M) r).Maps (join (off (0 : Fin (M+1))) (zeros n))
      (join (off (0 : Fin (M+1))) (zeros m)) := by sorry

end FourierSchur.RegisterLoading.Guard

end
end

-- Circuit Printer Panel TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
def FieldFast (u : ℕ → Field) :=
  ∀ {j : ℕ → ℕ}, Fast j → Fast (fun q => u q (j q))
def WallsFast (Y : ℕ → ℕ → Walls) :=
  ∀ {i : ℕ → ℕ}, Fast i → TableBits (fun q => Y q (i q))
def ValuesFast (T : ℕ → ℕ → Values) :=
  ∀ {i : ℕ → ℕ}, Fast i → Clock.Indexed (fun q => T q (i q))
variable {n i w h r c M : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {u en : ℕ → Field}

theorem span_fast (hw : Fast w) (hh : Fast h) (hr : Fast r) :
    Fast (fun q => span (w q) (h q) (r q)) := by sorry

theorem fee_fast (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r) :
    Fast (fun q => fee (w q) (h q) (M q) (r q)) := by sorry

theorem base_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M)
    (hr : Fast r) (hi : Fast i) : Fast (fun q => base (n q) (w q) (h q) (M q) (r q) (i q)) := by sorry

theorem addr_fast (hn : Fast n) (hu : FieldFast u) : TableBits (fun q => addr (n q) (u q)) := by sorry

theorem prior_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i)
    (hu : FieldFast u) : TableBits (fun q => prior (n q) (w q) (h q) (i q) (u q)) := by sorry

theorem tick_fast {Y : ℕ → Walls} {T : ℕ → Values}
    (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (hy : TableBits Y) (ht : Clock.Indexed T) (hu : FieldFast u) (hi : Fast i) :
    TableRows (fun q => tick (n q) (w q) (h q) (X q) (Y q) (T q) (u q) (i q)) := by sorry

theorem lane_fast {Y : ℕ → Walls} {T : ℕ → Values}
    (hn : Fast n) (hw : Fast w) (hh : Fast h) (hr : Fast r) (hc : Fast c)
    (hx : TableBits X) (hy : TableBits Y) (ht : Clock.Indexed T) (hu : FieldFast u) :
    TableRows (fun q => lane (n q) (w q) (h q) (r q) (c q) (X q) (Y q) (T q) (u q)) := by sorry

variable {Y : ℕ → ℕ → Walls} {T : ℕ → ℕ → Values}

theorem gates_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M)
    (hr : Fast r) (hx : TableBits X) (hy : WallsFast Y) (ht : ValuesFast T)
    (he : FieldFast en) (hu : FieldFast u) :
    TableRows (fun q => gates (n q) (w q) (h q) (M q) (r q) (X q) (Y q) (T q) (en q) (u q)) := by sorry

theorem taps_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r) :
    TableBits (fun q => taps (n q) (w q) (h q) (M q) (r q)) := by sorry

theorem rule_printed (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r)
    (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (hy : WallsFast (fun z => Y z.unpair.1)) (ht : ValuesFast (fun z => T z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (hu : FieldFast (fun z => u z.unpair.1))
    (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => rule (n q) (w q) (h q) (M q) (r q) (X q) (ha q)
      (Y q) (T q) (en q) (u q)) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Prepare TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform compilation of the in-place length-to-clock adapter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model Model.Generation EffectiveLibraryBits SmallUniform
open RegisterBus
open InteractionLayerNext (Printed)
open SmallEraseTM (parameters)
variable {M b w m h t : ℕ → ℕ}
    {A : ∀ q, WireRule (b q+w q) (m q) (t q)} {T : ℕ → Clock.Plan}

theorem side_fast {l : ℕ → ℕ} (hl : Fast l) : TableBits (fun z j => l z + j) := by sorry

theorem low_fast : TableBits (fun _ : ℕ => id) := by sorry

theorem forward_print (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h)
    (ht : Fast t) (hM : Fast M) (ha : WireRule.Printed A)
    (hT : Clock.Indexed (fun z => T z.unpair.1)) :
    WireRule.Printed (fun z => forward (A z) (T z) (M z) (h z)) := by sorry

theorem back_print (M t : ℕ → ℕ) (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h) :
    WireRule.Printed (fun z => back (b z) (w z) (m z) (h z) (M z) (t z)) := by sorry

theorem pack_printed (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h)
    (ht : Fast t) (hM : Fast M) (ha : WireRule.Printed A)
    (hT : Clock.Indexed (fun z => T z.unpair.1)) (hp : ∀ z, 0 < w z) :
    Printed (fun z => pack (A z) (T z) (M z) (h z) (hp z)) := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Lane Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
theorem pair_bound {L M b w n h : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ M) (hb : b ≤ 2*M*L)
    (hw : w ≤ L) (hn : n+1 ≤ L) (hh : h ≤ 14*L) :
    let t := Panel.fee w 1 M n
    bank b (1+w) (2*M) h (2*M+1) t ≤ 16384*(M*(L*L)) ∧
      24*span (1+w) h (2*M+1) t+source b (1+w)+2*target b (1+w) (2*M) h ≤ 16384*(M*(L*L)) := by sorry

theorem pair_budget {N M b w n h : ℕ}
    (a : WireRule (b+(1+w)) (2*M) (Panel.fee w 1 M n))
    (T : Clock.Plan)
    (hN : 4 ≤ N) (hm : 1 ≤ M) (hb : b ≤ 2*M*N^2)
    (hw : w ≤ N^2) (hn : n+1 ≤ N^2) (hh : h ≤ 14*N^2) :
    let p := pack a T (2*M+1) h (by omega)
    p.1 ≤ M*N^11 ∧ p.2.length ≤ M*N^11 := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
theorem bound {L M b w n h : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ M) (hb : b ≤ 2*M*L)
    (hw : w ≤ L) (hn : n+1 ≤ L) (hh : h ≤ 14*L) :
    let t := Panel.fee w 1 M n
    bank b w (2*M) h M t ≤ 4096*(M*(L*L)) ∧
      24*span w h M t+source b w+2*target b w (2*M) h ≤ 4096*(M*(L*L)) := by sorry

theorem budget {N M b w n h : ℕ} (a : WireRule (b+w) (2*M) (Panel.fee w 1 M n))
    (T : Clock.Plan) (hp : 0 < w)
    (hN : 4 ≤ N) (hm : 1 ≤ M) (hb : b ≤ 2*M*N^2)
    (hw : w ≤ N^2) (hn : n+1 ≤ N^2) (hh : h ≤ 14*N^2) :
    (pack a T M h hp).1 ≤ M*N^10 ∧ (pack a T M h hp).2.length ≤ M*N^10 := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Main Swap Load Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bidirectional length-preserving headers and clean NAND work.
No assumption is made about the tables at length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform
open InteractionLayerNext (Trace)
open InteractionLayerShare (Positive ordering)
open InteractionLayerCommonPhase (Arms)
open SmallCycleControl (registers off)
open RegisterBus (basisPort Outputs input bits)
open PrefixCoordinates (Sites)
open NandCompiler (join ket)
variable {n m t u M : ℕ}

def volume (M n m t u : ℕ) :=
  let h := registers M
  (h+n)+(h+m)+work h m t+work h n u+1

def fee (M n m t u : ℕ) := 256*(registers M+n+m+t+u)

theorem before (M n m t u : ℕ) :
    (registers M+n)+(registers M+m)+work (registers M) m t < volume M n m t u ∧
    (registers M+m)+(registers M+n)+work (registers M) n u < volume M n m t u := by sorry

theorem nonempty (M n : ℕ) : 0 < registers M+n := by sorry

def build (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) : Σ N, Circuit N :=
  let hw := before M n m t u
  let a := nonempty M n
  let b := nonempty M m
  ⟨volume M n m t u,frontBridge (show (registers M+n)+(registers M+m) ≤ volume M n m t u by omega)
    (wireGate (guardRule (registers M) r) a b hw.1)
    (wireGate (guardRule (registers M) s) b a hw.2)⟩

theorem price (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) :
    (build M r s).1 ≤ fee M n m t u ∧ (build M r s).2.length ≤ fee M n m t u := by sorry

theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N d D : ℕ} {H : ℝ}
    (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) :
    Trace V lib N M d D (fee M n m t u) H (build M r s) [] := by sorry

theorem effect {r : WireRule n m t} {s : WireRule m n u}
    {x : Bits (registers M+n)} {y : Bits (registers M+m)}
    (hl : registers M+n ≤ (build M r s).1) (hr : registers M+m ≤ (build M r s).1)
    (hf : (guardRule (registers M) r).Maps x y)
    (hg : (guardRule (registers M) s).Maps y x) :
    run (build M r s).2 (ReachPad hl (ket x)) = ReachPad hr (ket y) := by sorry

theorem port {d : ℕ} {a : Arms M} {p : Positive M → Bits n} {f : Outputs M d m}
    {r : WireRule (RegisterBus.input n (2*M) d) m t} {s : WireRule m (RegisterBus.input n (2*M) d) u}
    (hr : ∀ k : Positive M, ∀ x : Sites M → Fin d,
      r.Maps (bits (p k) (a k) (x ∘ ordering M)) (f k x))
    (hs : ∀ k : Positive M, ∀ x : Sites M → Fin d,
      s.Maps (f k x) (bits (p k) (a k) (x ∘ ordering M))) :
    basisPort a p f (build M r s).2 := by sorry

end FourierSchur.RegisterLoading.Guard

end
end

-- Circuit Printer Records
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Real clock-driven routing records. The same table printer supports
both four-field records and the one-bit view needed in the phase stage. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel InteractionLayerNext
open EffectiveLibraryBinary (nat_sub nat_lt)
open GridTensorCore (read)
open OriginalAlphabet.Hot (rows)
def east (M i : ℕ) := decide (M ≤ i)
def localX (M i : ℕ) := if i < M then i else i-M
def fences (M i : ℕ) := fence M (localX M i)
def head (M : ℕ) := Nat.clog 2 (2*M+1)
def info (M D i k : ℕ) :=
  eval M k (localX M i) (east M i) (Nat.clog 2 M) D
def window (M p : ℕ) (v : Code) : Field := fun j => atBit (head M) (p+j) v
def fields (M D p i : ℕ) : Values :=
  fun j => window M p (info M D i (fences M i j + 1))
def blank (M p : ℕ) := window M p (empty M)
def cost (M w h : ℕ) := fee w h M (Nat.clog 2 M)
def extract (n w M D p h : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :
    WireRule n (2*M*h) (cost M w h) :=
  rule n w h M (Nat.clog 2 M) X hx (fences M) (fields M D p) en (blank M p)
def bank (n w M D : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :=
  extract n w M D 0 (head M+3) X hx en
def sides (n w M D : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :=
  extract n w M D (head M+1) 1 X hx en

section
variable {M k x l n w d r : ℕ}
theorem stack_same (b : Bool) (hk : l ≤ k)
    (hp : ∀ e < r, fork x e < k → fork x e < l) (d : ℕ) :
    stack M l x b r d = stack M k x b r d := by sorry

theorem fields_eq (hk : k ≤ M) (D p i : ℕ) :
    choose k (fences M i) (fields M D p i) (blank M p) (Nat.clog 2 M+1) =
      window M p (info M D i k) := by sorry

theorem extract_run {X : ℕ → ℕ} (hx : Accepts n w X) {en : Field} {v : ℕ → Bool}
    {D p h : ℕ} (hk : k ≤ M) (hw : M < 2^w)
    (he : Encodes v w X k) (hr : Runs n (cost M w h) (extract n w M D p h X hx en).rows v) :
    Reads v (extract n w M D p h X hx en).taps
      ((read (rows (2*M) h)).symm (fun i =>
        bits h (window M p (if en k then info M D i.val k else empty M)))) := by sorry

end
section
variable {M n w D i p h : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {en : ℕ → Field}

theorem localX_fast (hm : Fast M) (hi : Fast i) :
    Fast (fun q => localX (M q) (i q)) := by sorry

theorem head_fast (hm : Fast M) : Fast (fun q => head (M q)) := by sorry

theorem fences_fast (hm : Fast M) : WallsFast (fun q => fences (M q)) := by sorry

theorem fields_fast (hm : Fast M) (hd : Fast D) (hp : Fast p) :
    ValuesFast (fun q => fields (M q) (D q) (p q)) := by sorry

theorem extract_printed (hn : Fast n) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (hp : Fast p) (hh : Fast h) (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => extract (n q) (w q) (M q) (D q) (p q) (h q)
      (X q) (ha q) (en q)) := by sorry

end
end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Turn Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The owner of a static rotation site is an explicit dyadic quotient.
Inactive arms receive disjoint singleton addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPair
open InteractionLayerAddress InteractionLayerEvolve
open InteractionLayerShare (ordering)
open PrefixCoordinates (Sites)
open InteractionLayerCommon (index)
open BitCircuit (code)
open CircuitPrinter.Panel (Field bits)
open scoped Classical
variable {M g : ℕ}

def pos (M i : ℕ) : ℕ := if i < M then i else i-M
def orient (M i : ℕ) := !decide (i < M)

theorem site (i : Fin (2*M)) :
    pos M i.val = (ordering M i).2.val ∧ orient M i.val = (ordering M i).1 := by sorry

def hop (g j : ℕ) := if j < g+1 then j else 0

theorem hop_eq (g j : ℕ) : hop g j = (index g j).val := by sorry

def quotient (x p : ℕ) := x / 2^p
def good (x p : ℕ) := decide (quotient x p % 2 = 0) || decide (p = 0) || decide (x % 2 = 0)
def second (x p : ℕ) := decide (quotient x p % 2 = 1)

theorem picks (e : ℕ) (j : Fin (g+1)) (l : Fin (2^g)) (a : Sites M) :
    (pickSide e j l a false ↔ quotient (ix e a) j.val = 2*l.val) ∧
    (pickSide e j l a true ↔ (j.val = 0 ∨ ix e a % 2 = 0) ∧
      quotient (ix e a) j.val = 2*l.val+1) := by sorry

def hit (g x p : ℕ) (b a : Bool) :=
  decide (a = b) && decide (quotient x p / 2 < 2^g) && good x p

abbrev mask (M e : ℕ) (b : Bool) (j : Fin (g+1)) := staticMask M e b j

theorem covered (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) (l : Fin (2^g)) :
    a ∈ mask M e b j false l ∪ mask M e b j true l ↔
      hit g (ix e a) j.val b a.1 = true ∧ quotient (ix e a) j.val / 2 = l.val := by sorry

theorem assigned (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) :
    (∃ l, a ∈ mask M e b j false l ∪ mask M e b j true l) ↔
      hit g (ix e a) j.val b a.1 = true := by sorry

theorem assigned_right (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) :
    (∃ l, a ∈ mask M e b j true l) ↔
      hit g (ix e a) j.val b a.1 = true ∧ second (ix e a) j.val = true := by sorry

def raw (g x p i : ℕ) (b a : Bool) : ℕ × Bool :=
  if hit g x p b a then (quotient x p / 2,second x p) else (2^g+i,false)

def record (M g e j i : ℕ) (side : Bool) :=
  raw g (pos M i / 2^e) (hop g j) i side (orient M i)

def off (g i : ℕ) : ℕ × Bool := (2^g+i,false)

def shape (s : Fin (2^g+2*M)) (b : Bool) : ℕ × Bool := (s.val,b)

theorem shape_record (e j : ℕ) (b : Bool) (i : Fin (2*M)) :
    let l := index g j
    let P := mask M e b l false
    let Q := mask M e b l true
    shape (M:=M) (g:=g) (finSumFinEquiv (owner (ordering M) P Q i))
      (decide (∃ u, ordering M i ∈ Q u)) = record M g e j i.val b := by sorry

def word (w : ℕ) (t : ℕ × Bool) (i : ℕ) :=
  if i < w then t.1.testBit i else t.2

abbrev width (M g : ℕ) := Nat.clog 2 (2^g+2*M)

open SmallUniform InteractionLayerWindow
variable {v : ℕ → Bool} {X : ℕ → ℕ}

theorem encode (s : Fin (2^g+2*M)) (b : Bool) :
    Reads v X (bits (width M g+1) (word (width M g) (shape (M:=M) (g:=g) s b))) →
    Reads v X (code (RectMark.addr s,b)) := by sorry

theorem live_word (e j : ℕ) (b : Bool) (i : Fin (2*M)) :
    Reads v X (bits (width M g+1) (word (width M g) (record M g e j i.val b))) →
    Reads v X (code (rotationKey (ordering M) (mask M e b (index g j) false)
        (mask M e b (index g j) true) i)) := by sorry

theorem idle_word (i : Fin (2*M)) :
    Reads v X (bits (width M g+1) (word (width M g) (off g i.val))) →
    Reads v X (code (rotationKey (ordering M) (blankArm M (2^g)) (blankArm M (2^g)) i)) := by sorry

def edge (M e i : ℕ) :=
  min M (max (pos M i) ((2*((pos M i / 2^e) / 2)+1)*2^e))

theorem edge_eq (e : ℕ) (i : Fin (2*M)) (k : Fin (M+1)) :
    edge M e i.val < k.val ↔ cutoff e (ordering M i) < k.val := by sorry

end FourierSchur.RegisterLoading.TurnPair

end
end

-- Circuit Printer Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Spending the length of the physical output on a local precision
index. All public requests are still purely binary. -/
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open SmallUniform
def work (z : ℕ) := reqN (requestAt z)
def fallback := itemKey (request 0 0 0 0 0 0 0) 0 0 0 0 0
def clamp (f : ℕ → ℕ) (k z : ℕ) :=
  if f z.unpair.1 ≤ unaryValue z then z.unpair.1 else k
def funded := clamp work fallback
def extend (q : ℕ) := unaryIndex work q
theorem work_fast : Fast work := by sorry

theorem clamp_fast {f : ℕ → ℕ} (hf : Fast f) (k : ℕ) : Fast (clamp f k) := by sorry

theorem funded_fast : Fast funded := by sorry

theorem clamp_small {f : ℕ → ℕ} (hf : Fast f) {k : ℕ} (hk : f k = 0) :
    Small (fun z => f (clamp f k z)) := by sorry

theorem funded_small : Small (fun z => reqN (requestAt (funded z))) := by sorry

@[simp] theorem restore (q : ℕ) : funded (extend q) = q := by sorry

theorem unpad {U : ℕ → Σ n, Circuit n} (hu : Printed U)
    (hw : Fast (fun q => (U (extend q)).1))
    (hc : ∀ q, work q ≤ (U (extend q)).2.length) :
    Printed (fun q => U (extend q)) := by sorry

namespace Prepare
theorem pack_floor {b w m h M t : ℕ} (a : WireRule (b+w) m t) (T : RegisterBus.Clock.Plan)
    (hw : 0 < w) : h ≤ (pack a T M h hw).2.length := by sorry

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Main Swap Load Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary row addresses for the guarded bidirectional circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed)
open SmallCycleControl (registers)
open SmallEraseTM (parameters)
variable {n m h t u M : ℕ → ℕ}

theorem header_fast (hM : Fast M) : Fast (fun z => registers (M z)) := by sorry

theorem test_fast (hh : Fast h) : Fast (fun z => 1+7*h z) := by sorry

theorem work_fast (hh : Fast h) (hm : Fast m) (ht : Fast t) :
    Fast (fun z => work (h z) (m z) (t z)) := by sorry

theorem align_fast {r : ℕ → ℕ → Step} (hh : Fast h) (hr : TableRows r) :
    TableRows (fun q => align (h q) (r q)) := by sorry

theorem rows_fast {r : ℕ → ℕ → Step} {b : ℕ → ℕ → ℕ}
    (hh : Fast h) (hn : Fast n) (ht : Fast t) (hr : TableRows r) (hb : TableBits b) :
    TableRows (fun q => rows (h q) (n q) (t q) (r q) (b q)) := by sorry

theorem taps_fast (hh : Fast h) (hn : Fast n) (ht : Fast t) :
    TableBits (fun q => taps (h q) (n q) (t q)) := by sorry

variable {r : ∀ q, WireRule (n q) (m q) (t q)} {s : ∀ q, WireRule (m q) (n q) (u q)}

theorem guarded_printed (hh : Fast h) (hn : Fast n) (ht : Fast t)
    (hr : WireRule.Printed r) :
    WireRule.Printed (fun q => guardRule (h q) (r q)) := by sorry

theorem printed (hM : Fast M) (hn : Fast n) (hm : Fast m) (ht : Fast t) (hu : Fast u)
    (hr : WireRule.Printed r) (hs : WireRule.Printed s) :
    Printed (fun q => build (M q) (r q) (s q)) := by sorry

end FourierSchur.RegisterLoading.Guard

end
end
