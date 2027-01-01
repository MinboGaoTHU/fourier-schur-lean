import FourierSchur.PulseGeneration.BookPlane
import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.SparsePulses.BridgeTrajectory

-- Digital Pulse Edge TM Book Tape View
section

/-! The same orthonormal families with the type of the externally printed query register. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate
def directView (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    EntryMap p l l₁ (2*c) m (area (Unpack.raw k (p+1) 0) n m k p c d h (occupiedWidth c a)) :=
  fun i hi => tape d h (other g i.2.2) z a P C (PulseSlot.Variable.Flex.direct f g i hi)

def swapView (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    EntryMap p l l₁ (2*c) m (area (Unpack.raw k (p+1) 0) n m k p c d h (occupiedWidth c a)) :=
  fun i hi => tape d h (other f i.2.1) z a P C (PulseSlot.Variable.Flex.reversed f g i hi)

theorem directView_inj (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : delta (directView m d h a P C z f g) := by
  intro i j hi hj
  by_cases h' : i = j
  · subst j
    rw [if_pos rfl]
    exact tape_unit _ _ _ _ _ _ _ _
  rw [if_neg h']
  by_contra he
  have hx := tape_injective he
  apply h'
  exact Prod.ext hx.2.2 (Prod.ext (f.inj hx.2.1) ((other_iff g _ _).mp hx.1).symm)

theorem swapView_inj (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : delta (swapView m d h a P C z f g) := by
  intro i j hi hj
  by_cases h' : i = j
  · subst j
    rw [if_pos rfl]
    exact tape_unit _ _ _ _ _ _ _ _
  rw [if_neg h']
  by_contra he
  have hx := tape_injective he
  apply h'
  exact Prod.ext hx.2.2 (Prod.ext ((other_iff f _ _).mp hx.1).symm (g.inj hx.2.1))

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Two Kernels
section

/-! Both orientations of the rotating two-register pulse realize the required kernels. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

theorem first (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (u₀ : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates k E J (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) (lift u₀)) := by
  intro d E U h₀ V W J y x hy hx he
  unfold E J directView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm i h T (other g x.2.2) (other g y.2.2) z u₀ hz
    (PulseSlot.Variable.Flex.direct f g x hx) (PulseSlot.Variable.Flex.direct f g y hy)
    f x.2.1 y.2.1 rfl rfl (no_overflow _ he) P r C]
  unfold PulseSparseBridge.ordinary
  by_cases h₁ : other g x.2.2 = other g y.2.2
  · rw [if_pos h₁,if_pos ((other_iff g _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff g _ _).mpr h₁)]

theorem second (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (u₀ : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates k E J (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) (lift u₀)) := by
  intro d E U h₀ V W J y x hy hx he
  unfold E J swapView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm i h T (other f x.2.1) (other f y.2.1) z u₀ hz
    (PulseSlot.Variable.Flex.reversed f g x hx) (PulseSlot.Variable.Flex.reversed f g y hy)
    g x.2.2 y.2.2 rfl rfl (no_overflow _ he) P r C]
  unfold PulseSparseBridge.other
  by_cases h₁ : other f x.2.1 = other f y.2.1
  · rw [if_pos h₁,if_pos ((other_iff f _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff f _ _).mpr h₁)]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Paired Pulse
section

/-! Physical two-register pulses satisfy the sampled error bound with the bank preparation term. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

theorem directView_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (u₀ : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) (lift u₀)) x y := by
  intro d E U h₀ V W G
  exact readout_gap (directView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (first hk hb hq hc hm i h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) hx hr hy

theorem swapView_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (u₀ : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) (lift u₀)) x y := by
  intro d E U h₀ V W G
  exact readout_gap (swapView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (second hk hb hq hc hm i h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) hx hr hy

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Back Address
section

/-! Computing the inverse of the row merge on binary lengths, including zero-width scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

def back (g m n i : ℕ) :=
  if i < g*m then i%m + (m+n)*(i/m)
  else m+(i-g*m)%n + (m+n)*((i-g*m)/n)

theorem back_eq (g m n : ℕ) (i : Fin (g*m+g*n)) :
    back g m n i.val = ((ClockLift.Stripe.merge g m n).symm i).val := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (g*m) ⊕ Fin (g*n) ≃ _).surjective i
  cases j with
  | inl u =>
    change back g m n u.val =
      ((ClockLift.Stripe.merge g m n).symm (NandCompiler.left _ _ u)).val
    rw [back,if_pos u.isLt]
    obtain ⟨⟨j,t⟩,rfl⟩ := (Hot.rows g m).surjective u
    rw [← ClockLift.Stripe.first,Equiv.symm_apply_apply,OriginalAlphabet.Select.rows_div]
    change (t.val+m*j.val)%m + (m+n)*j.val = t.val + (m+n)*j.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  | inr u =>
    change back g m n (g*m+u.val) =
      ((ClockLift.Stripe.merge g m n).symm (NandCompiler.right _ _ u)).val
    rw [back,if_neg (by omega),Nat.add_sub_cancel_left]
    obtain ⟨⟨j,t⟩,rfl⟩ := (Hot.rows g n).surjective u
    rw [← ClockLift.Stripe.last,Equiv.symm_apply_apply,OriginalAlphabet.Select.rows_div]
    change m+(t.val+n*j.val)%n + (m+n)*j.val = m+t.val + (m+n)*j.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]

theorem back_fast (hg : Fast K) (hm : Fast M) (hn : Fast W) :
    Fast (fun z : ℕ × ℕ => back (K z.1) (M z.1) (W z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have h₁ := hm.comp h.fst
  have h₂ := hn.comp h.fst
  have hx := fmul (hg.comp h.fst) h₁
  have hi := RawShuffle.difference h.snd hx
  exact A2TM.choose (nat_lt.comp (h.snd.pair hx))
    (fadd (fmod h.snd h₁) (fmul (fadd h₁ h₂) (fdiv h.snd h₁)))
    (fadd (fadd h₁ (fmod hi h₂)) (fmul (fadd h₁ h₂) (fdiv hi h₂)))

theorem wire_address (m c a : ℕ) (i : Fin (stripe m c a)) :
    back m (digits c) (extra a) i.val = ((wires m c a).symm i).val := by
  have h := back_eq m (grid (2*c)) (extra a) ((adjustWidth m c a).symm i)
  change back m (grid (2*c)) (extra a) i.val = _ at h
  exact (congrArg (fun t => back m t (extra a) i.val) (grid_width (2*c)).symm).trans h

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book New Order TM
section

/-! Printing the inverse stripe order with a contiguous trailing processor. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

theorem stripe_size (m c a : ℕ) : stripe m c a = m * occupiedWidth c a := by
  rw [occupiedWidth,Nat.mul_add,grid_width]

def dispatchAddr (m d a i : ℕ) :=
  if i < m*d+m*a then back m d a i else i

theorem order_address (m c a N : ℕ) (i : Fin (stripe m c a + N)) :
    dispatchAddr m (digits c) (extra a) i.val =
    (newOrder m c a N i).val := by
  obtain ⟨s,rfl⟩ := (finSumFinEquiv : Fin (stripe m c a) ⊕ Fin N ≃ _).surjective i
  rw [dispatchAddr,newOrder,RowMove.combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    change (if i.val < stripe m c a then _ else _) = _
    rw [if_pos i.isLt]
    exact wire_address m c a i
  | inr i =>
    change (if stripe m c a+i.val < stripe m c a then _ else _) = m*occupiedWidth c a+i.val
    rw [if_neg (by omega)]
    exact congrArg (·+i.val) (stripe_size _ _ _)

theorem stripe_fast (hm : Fast M) (hc : Fast C) (ha : Fast A₁) :
    Fast (fun z => stripe (M z) (C z) (A₁ z)) :=
  fadd (fmul hm (digits_fast hc)) (fmul hm (fmul (fast_const _) ha))

theorem dispatchAddr_fast (hm : Fast M) (hc : Fast C) (ha : Fast A₁) :
    Fast (fun z : ℕ × ℕ => dispatchAddr (M z.1) (C z.1) (A₁ z.1) z.2) := by
  have hi := fast_id (α:=ℕ × ℕ)
  have hx := fadd (fmul hm hc) (fmul hm ha)
  exact A2TM.choose (nat_lt.comp (hi.snd.pair (hx.comp hi.fst))) (back_fast hm hc ha) hi.snd

theorem extra_fast (ha : Fast A₁) : Fast (fun z => extra (A₁ z)) :=
  fmul (fast_const (dim 1 1)) ha

theorem order_function (hm : Fast M) (hc : Fast C) (ha : Fast A₁) :
    Fast (fun z : ℕ × ℕ => dispatchAddr (M z.1) (digits (C z.1)) (extra (A₁ z.1)) z.2) :=
  dispatchAddr_fast (C:=fun z => digits (C z)) (A₁:=fun z => extra (A₁ z)) hm (digits_fast hc) (extra_fast ha)

theorem order_room (hm : Fast M) (hc : Fast C) (ha : Fast A₁) (hn : Fast N₀) :
    Fast (fun z => M z * occupiedWidth (C z) (A₁ z) + N₀ z) :=
  fadd (fmul hm (occupiedWidth_fast hc ha)) hn

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Box TM
section

/-! Binary uniform generation of the relabelled processor and grid exchange. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
theorem order_printed (hm : Fast M) (hc : Fast C) (ha : Fast A₁) (hn : Fast N₀)
    {D : ∀ z, Circuit (stripe (M z) (C z) (A₁ z) + N₀ z)}
    (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => relabel (newOrder (M z) (C z) (A₁ z) (N₀ z)) (D z)) :=
  ClockLift.Stripe.uniform (C:=D) (M:=fun z => stripe (M z) (C z) (A₁ z) + N₀ z)
    (W:=fun z => M z*occupiedWidth (C z) (A₁ z) + N₀ z) (fun z => newOrder (M z) (C z) (A₁ z) (N₀ z))
    (fun z => dispatchAddr (M z) (digits (C z)) (extra (A₁ z)))
    (order_function hm hc ha)
    (fun z => order_address (M z) (C z) (A₁ z) (N₀ z)) (order_room hm hc ha hn) hD

variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀) (ha : Fast A₁)

include hs hn hm hk hp hc hd hh ha

theorem box_uniform {D : ∀ z, Circuit (Clock.width (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z))}
    (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => box (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (A₁ z) (D z)) := by
  have hW := width_fast hs hn hm hk hp hc hd hh
  have hL := stripe_fast hm hc ha
  have h₀ := RowMove.beside_uniform hL hW (stage_uniform hs hn hm hk hp hc hd hh hD)
  have h₁ := Connect.uniform (fadd hL (start_fast hs hn hc)) (fast_const 0)
    (fmul hm (digits_fast hc)) (fadd hL hW)
    (fun _ => (Nat.zero_add _).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (fun _ => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((top_room _ _ _ _).trans (Nat.le_add_right _ _)) _)) h₀
  exact order_printed hm hc ha hW h₁

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Outreach TM
section

/-! Uniform source unpacking and the three contiguous exchanges with live processor data. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀) (ha : Fast A₁)

include hs hn hm hk hp hc hd hh ha

theorem rail_fast :
    Fast (fun z => rail (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) :=
  fadd (fmul hm ha) (width_fast hs hn hm hk hp hc hd hh)

theorem area_fast :
    Fast (fun z => area (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) :=
  fadd (Feed.room_fast hm hk hp ha) (rail_fast hs hn hm hk hp hc hd hh ha)

theorem prepare_uniform :
    Generation.Uniform parameters _ (fun z => prepare (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (A₁ z)) :=
  SmallEraseTM.uniform_flat (Feed.generated hm hk hp ha).2.1 _ (area_fast hs hn hm hk hp hc hd hh ha)

theorem outreach_uniform {D : ∀ z, Circuit (rail (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z)
    (H₀ z) (A₁ z))} (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => outreach (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (A₁ z) (D z)) := by
  have hL := Feed.room_fast hm hk hp ha
  have hT := top_fast hs hn hm hc
  have hN := area_fast hs hn hm hk hp hc hd hh ha
  have hW := Feed.ports_fast hk hp
  have hA := fmul hm ha
  have hB := fadd (fadd hW (Feed.half_fast hm hp ha)) (fast_const 1)
  have h₀ := RowMove.beside_uniform hL (rail_fast hs hn hm hk hp hc hd hh ha) hD
  have h₁ := Connect.uniform (fadd hL (fadd hA (fadd hT (fadd hW hk)))) (fadd hB (size_fast hm hp ha))
    (fmul hm (fadd hp (fast_const 2))) hN
    (fun z => (room _ _ _ _).2.2.trans (Nat.le_add_right _ _))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((Nat.add_assoc _ _ _).trans_le
        (Nat.add_le_add_left ((Nat.add_assoc _ _ _).trans_le
          (Nat.add_le_add_left (load_room _ _ _ _ _).2 _)) _)) _)) h₀
  have h₂ := Connect.uniform (fadd hL (fast_const 0)) (fadd hB (prefix_fast hm hp)) hA hN
    (fun z => (room _ _ _ _).2.1.trans (Nat.le_add_right _ _))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((Nat.zero_add _).trans_le (Nat.le_add_right _ _)) _)) h₁
  exact Connect.uniform (fadd hL (fadd hA hT)) (fast_const 0) hW hN
    (fun z => (Nat.zero_add _).trans_le ((room _ _ _ _).1.trans (Nat.le_add_right _ _)))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((Nat.add_assoc _ _ _).trans_le
        (Nat.add_le_add_left (Nat.add_le_add_left (load_room _ _ _ _ _).1 _) _)) _)) h₂

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Readout TM
section

/-! One binary printer for both physical orientations, both directions and arbitrary recursive gates. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀) (ha : Fast A₁)

include hs hn hm hk hp hc hd hh ha

theorem readout_uniform {D : ∀ z, Circuit (M z * A₁ z)}
    (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => readout (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (A₁ z) (D z)) :=
  TMAdjoint.uniform_append (prepare_uniform hs hn hm hk hp hc hd hh ha)
    (outreach_uniform hs hn hm hk hp hc hd hh ha
      (SmallEraseTM.uniform_flat hD _ (rail_fast hs hn hm hk hp hc hd hh ha)))

theorem pulse_uniform (hm₀ : ∀ z, 0 < M z) (hc₀ : ∀ z, 0 < C z) (hr : Fast R')
    {U₀ : ∀ z, Circuit (2*C z+A₁ z)} (hu : Uniform parameters _ U₀)
    {D : ∀ z, Circuit (Clock.width (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z))}
    (hD : Generation.Uniform parameters _ D) :
    let W := fun z => area (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (occupiedWidth (C z) (A₁ z))
    let V := fun z => pulse (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (A₁ z) (R' z) (U₀ z) (D z)
    Fast W ∧ Uniform parameters W V ∧ Uniform parameters W (fun z => dagger (V z)) := by
  have hw := occupiedWidth_fast hc ha
  have hV := readout_uniform hs hn hm hk hp hc hd hh hw (printed hm hm₀ hc hc₀ ha hr hu).2.1
  have hU := outreach_uniform hs hn hm hk hp hc hd hh hw (box_uniform hs hn hm hk hp hc hd hh ha hD)
  have hC := TMAdjoint.uniform_append (TMAdjoint.uniform_append hV hU) (TMAdjoint.uniform_dagger hV)
  exact ⟨area_fast hs hn hm hk hp hc hd hh hw,hC,TMAdjoint.uniform_dagger hC⟩

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical TM
section

/-! Specialization of the uniform printer to a given child list and to the built-in list. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

def extent (s n m k p b q c a N : ℕ) :=
  area s n m k p c (b^2) (trail m k b q c (padding b c N)) (occupiedWidth c a)

def sparse (s k p b q c a : ℕ) (r : Bool) (C : Circuit (2*c+a)) (hm : 1 ≤ m) (i : Fin n)
    (h : Idle.input b c ≤ N) (T : Circuit N) : Circuit (extent s n m k p b q c a N) :=
  pulse s n m k p c (b^2) (trail m k b q c (padding b c N)) a r C
    (engine s k p b q c hm i (branch h T))

def builtin (s k p q c a : ℕ) (r : Bool) (C : Circuit (2*c+a)) (hb : 2 ≤ b)
    (hm : 1 ≤ m) (i : Fin n) :=
  sparse s k p b q c a r C hm i (Deploy.room hb c) (Deploy.table hb c)

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
variable {U₀ : ∀ z, Circuit (2*C z + A₁ z)}
variable (ha : Fast A₁) (hc₀ : ∀ z, 0 < C z) (hr : Fast R')
variable (hu : Uniform parameters _ U₀)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf ha hc₀ hr hu

theorem recursive_printed (h : ∀ z, Idle.input (B₁ z) (C z) ≤ J₁ z) :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (J₁ z)
    let V₁ := fun z => sparse (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (R' z) (U₀ z)
      (hm₁ z) (I₁ z) (h z) (F₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  obtain ⟨ht,hf',_⟩ := Idle.compiled (Idle.input_fast hb hc) hj h hf
  have hj' := fadd ht ht
  have hv := Echo.Local.uniform_trigger hf'
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr' : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have hs' := ActiveKeys.span_fast hk hm hw hr' hb hq hc hj' hq₁ hv
  have hd : Fast (fun z => (B₁ z)^2) := by simp only [sq]; exact fmul hb hb
  exact pulse_uniform hs hn hm hk hp hc hd (fmul hm hs') ha hm₁ hc₀ hr hu
    (engine_issued hs hn hm hk hp hb hq hc hj' hm₁ hq₁ hi hv)

omit hj hf in
theorem builtin_printed (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z)
      (Deploy.wires (hb₁ z) (C z))
    let V₁ := fun z => builtin (S₀ z) (K z) (P z) (Q₁ z) (C z) (A₁ z) (R' z) (U₀ z)
      (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  obtain ⟨ht,hf',_⟩ := Deploy.raw_uniform hb₁ hb hc
  exact recursive_printed hs hn hm hk hp hb hq hc ht hm₁ hq₁ hi hf' ha hc₀ hr hu
    (fun z => Deploy.room (hb₁ z) (C z))

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical Calls
section

/-! Exact length and recursive call count inside the source routing, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

theorem list_length (r : Bool) (C : Circuit (2*c+a)) (U : Circuit (Clock.width s n m k p c d h)) :
    (pulse s n m k p c d h a r C U).length =
      U.length + 2 * ((Feed.circuit m k p (occupiedWidth c a)).length + (allGates m c a r C).length) := by
  simp only [pulse,readout,dispatch,prepare,outreach,box,List.length_append,dagger_cost,
    relabel_length,PulseCompact.beside_length,place_length,stage,Unpack.print]
  omega

theorem pulse_trace (r : Bool) (C : Circuit (2*c+a))
    {U : Circuit (Clock.width s n m k p c d h)} {F : Circuit N} (hU : Trace F U j) :
    Trace F (pulse s n m k p c d h a r C U) j :=
  Guard.both_sides _ (Trace.permute _ (Trace.permute _ (Trace.permute _
    (Trace.atWires _ (Trace.permute _ (Trace.permute _ (Trace.atWires _
      (Unpack.tracked (Unpack.fits _ _ _ _ _ _) hU))))))))

theorem sparse_trace (s k p b q c a : ℕ) (r : Bool) (C : Circuit (2*c+a))
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N) :
    let V := sparse s k p b q c a r C hm i h T
    let U := branch h T
    Trace U V (m*q) ∧ Trace (dagger U) (dagger V) (m*q) := by
  intro V U
  have hu := ClockLift.Cell.calls coeff (ClockLift.Active.offset s n m 1 c)
    m k (2^widthN (k+m)) (2^(0+1)) 1 b q c (fan s 1 c hm i) U
  have hs : Trace U (engine s k p b q c hm i U) (m*q) :=
    Window.trace (p+1) (GroupRows.enough k m k 0 b q c (padding b c N)) hu
  have hv : Trace U V (m*q) := pulse_trace r C hs
  exact ⟨hv,Guard.inverted hv⟩

theorem sparse_length (s k p b q c a : ℕ) (r : Bool) (C : Circuit (2*c+a))
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N) :
    let V := sparse s k p b q c a r C hm i h T
    V.length = Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) +
      m*q*(branch h T).length + 2 * ((Feed.circuit m k p (occupiedWidth c a)).length +
        (allGates m c a r C).length) := by
  intro V
  unfold V sparse
  erw [list_length,engine_length]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical Cost
section

/-! The recursive pulse pays for the widened feed buffer, and for exactly two banks. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open Dispatch.Coordinate.Inline.Rates
variable {R₁ : ℕ}

def upkeep (m k p b q c a : ℕ) :=
  Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) +
    2*(Feed.circuit m k p (occupiedWidth c a)).length

theorem upkeep_le (hm : 0 < m) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁) (h₂ : widthN (k+m*b^2) ≤ R₁)
    (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁) (hw₀ : occupiedWidth c a ≤ R₁) (hs : span c ≤ R₁) :
    upkeep m k p b q₀ c a ≤ (k+m*b^2)*ledger.eval R₁ := by
  rw [ledger_eval]
  have hd : digits c ≤ R₁ := by
    rw [occupiedWidth,grid_width] at hw₀
    exact (Nat.le_add_right _ _).trans hw₀
  have hw : m+k ≤ k+m*b^2 := by
    have ht₀ := Nat.le_mul_of_pos_right m (pow_pos (by omega : 0 < b) 2)
    omega
  have hn : 0 < k+m*b^2 := by omega
  have h₃ := Feed.charge hn hw ((width_mono hw).trans h₂) (by omega : p+1 ≤ R₁) hw₀
  have h₄ := (Dispatch.Ma.routeBounded k m k (p+1) (by simpa : 2*2^0 ≤ b) hq hc).trans
    (Dispatch.Coordinate.Inline.Rates.route hm (by omega) (by omega) h₁ h₂ hp (by omega) ht)
  have h₅ := Nat.mul_le_mul (by omega : m ≤ k+m*b^2) (Nat.add_le_add hs hd)
  refine (Nat.add_le_add (Nat.add_le_add h₄ (Nat.mul_le_mul_left 2 h₅))
    (Nat.mul_le_mul_left 2 h₃)).trans_eq ?_
  unfold Clock.toll
  ring

theorem accounting (s : ℕ) (hm : 1 ≤ m) (i : Fin n) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hw : occupiedWidth c a ≤ R₁) (hs : span c ≤ R₁)
    (h : Idle.input b c ≤ N) (T : Circuit N) (r : Bool) (C : Circuit (2*c+a)) :
    let V := sparse s k p b q₀ c a r C hm i h T
    let U := branch h T
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) +
        2*(m*(4*(C.length + 2 + ((2*c)^2 + 3*(2*c) + 2)))) ∧
      (dagger V).length = V.length := by
  intro V U
  obtain ⟨he,hg⟩ := sparse_trace s k p b q₀ c a r C hm i h T
  refine ⟨he,hg,?_,dagger_cost _⟩
  have hl : U.length ≤ b^2*allowance R₁ + 900*T.length := by
    apply (Echo.Local.trigger_bound _).2.trans
    refine (Nat.mul_le_mul_left 30 (Idle.silent_length h T).2).trans ?_
    refine le_trans ?_ (Nat.add_le_add_right (ticket hb h₁ ht) (900*T.length))
    exact le_of_eq (by ring)
  have hp' := upkeep_le hm hb hq hc h₁ h₂ hp ht hw hs
  have hv := sparse_length s k p b q₀ c a r C hm i h T
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add hp' (Nat.mul_le_mul_left (m*q₀) hl))
    (Nat.mul_le_mul_left 2 (price hc m r C)))
  unfold V U upkeep
  rw [hv]
  exact le_of_eq (by ring)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical Orientation
section

/-! Readout in the two quadratures and the orientation selected by the pulse descriptor. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

def view (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    EntryMap p l l₁ (2*c) m (area (Unpack.raw k (p+1) 0) n m k p c d h (occupiedWidth c a)) :=
  if y.1 then swapView m d h a P C z f g else directView m d h a P C z f g

theorem view_inj (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    delta (view m d h a P C z f g y) := by
  unfold view
  split
  · exact swapView_inj _ _ _ _ _ _ _ _ _
  exact directView_inj _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1750000 in
theorem oriented (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hs : PulseCompact.clock c sample = sample)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code (header dual y (clockWord c sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := view m (b^2) (trail m k b q₀ c d) a P C z f g y
    let U := pulse (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q₀ c d)
      a y.2.2.1 C (engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) i (branch h T))
    let A := reference m k b q₀ c (branch h T)
    ‖run U (write E x) - write E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      digitalError k (refBound hk hm f.le b q₀ c d)
        (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample) x w := by
  intro d E U A
  have hl := ClockLift.header_clock dual y c sample
  rw [hs] at hl
  rw [digitalError,← PulseSparseRotate.stage_gap]
  unfold E view PulseSparseRotate.stage
  split
  · rw [← hl]
    exact swapView_gap hk hb hq hc hm i h T z _ hz f g P y.2.2.1 C hP hC hx hr hw
  rw [← hl]
  exact directView_gap hk hb hq hc hm i h T z _ hz f g P y.2.2.1 C hP hC hx hr hw

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Raw Register
section

/-! The two masked query registers for arbitrary word amplitudes, including all spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

def register (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    Space (BitCircuit.width (Pair p 0 k)) :=
  ∑ i, v i • ket (code (PulseSlot.Variable.paired f g i))

theorem at_code (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) (i : Words p l l₁) :
    register f g v (code (PulseSlot.Variable.paired f g i)) = v i := by
  rw [register,BinaryQFT.sum_at,Finset.sum_eq_single i]
  · simp [ket]
  · intro j _ hj
    have he : code (PulseSlot.Variable.paired f g i) ≠ code (PulseSlot.Variable.paired f g j) :=
      fun he => hj ((paired_inj f g (Encoding.inj he)).symm)
    simp [ket,he]
  · simp

theorem off_range (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁)
    (y : Pair p 0 k) (hy : y ∉ Set.range (PulseSlot.Variable.paired f g)) :
    register f g v (code y) = 0 := by
  rw [register,BinaryQFT.sum_at]
  apply Finset.sum_eq_zero
  intro i _
  have he : code y ≠ code (PulseSlot.Variable.paired f g i) := fun he => hy ⟨i,(Encoding.inj he).symm⟩
  simp [ket,he]

theorem raw_apply (v : DataState p l l₁) (i : Words p l l₁) :
    PulseSparseBridge.raw v (code i) = v i := PulseGrid.wordRegister_at _ _

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Raw Change
section

/-! A masked pair of tensor powers on arbitrary amplitudes implements the active word circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

theorem change (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {A B : Circuit (BitCircuit.width (CharAt p 0))}
    {C D : Circuit (BitCircuit.width (Initial p 0 k))}
    {U V : Haar.Mat (2*(2^p*2^0))}
    (ha : Letter (p:=p) (w:=0) A U) (hb : Letter (p:=p) (w:=0) B V)
    (hc : gated k (2*(2^p*2^0)) A C) (hd : gated k (2*(2^p*2^0)) B D)
    (v : DataState p l l₁) :
    run (both C D) (register f g v) = register f g
      (PulseSparseSample.action (pairedCircuit l l₁ (2*(2^p*2^0)) A B) v) := by
  apply PiLp.ext
  intro z
  obtain ⟨y,rfl⟩ := pair_full p 0 k z
  by_cases hy : y ∈ Set.range (PulseSlot.Variable.paired f g)
  · obtain ⟨i,rfl⟩ := hy
    rw [at_code,← raw_apply _ i,← action_run,register,PulseSparseBridge.raw,map_sum,map_sum,
      BinaryQFT.sum_at,BinaryQFT.sum_at]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply,both_entry]
    simp only [PulseSlot.Variable.paired,on_frame f ha hc,on_frame g hb hd]
    exact congrArg (v j • ·) (pair_at U V A B ha hb j i).symm
  rw [off_range f g _ _ hy,register,map_sum,BinaryQFT.sum_at]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,both_entry]
  refine mul_eq_zero_of_right _ ?_
  by_contra h
  obtain ⟨x,hx⟩ := in_frame f ha hc j.1 y.1 (left_ne_zero_of_mul h)
  obtain ⟨u,hu⟩ := in_frame g hb hd j.2 y.2 (right_ne_zero_of_mul h)
  exact hy ⟨(x,u),Prod.ext hx hu⟩

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Raw Head
section

/-! Exact physical query head on arbitrary slices, without any invariant-state restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

theorem route (p l l₁ : ℕ) (y : PulseChoice) :
    pairedCircuit l l₁ (2*(2^p*2^0))
      (Masked.pick p 0 y.2.1 (!y.1)) (Masked.pick p 0 y.2.1 y.1) = wordGate p l l₁ y := by
  unfold wordGate PulseGrid.routeCircuit Masked.pick
  cases he : y.1 <;> rfl

def arrayOf (A : Circuit (BitCircuit.width (CharAt p 0))) :
    Haar.Mat (2*(2^p*2^0)) := Matrix.of fun i j => run A (ket (code j)) (code i)

theorem arrayOf_action (A : Circuit (BitCircuit.width (CharAt p 0))) :
    Letter (p:=p) (w:=0) A (arrayOf (p:=p) A) := fun _ _ => rfl

theorem gate_action (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (y : PulseChoice) (v : DataState p l l₁) :
    run (Masked.circuit k p 0 y.2.1 y.1) (Masked.loaded k p 0 (register f g v)) =
      Masked.loaded k p 0 (register f g (PulseSparseSample.action (wordGate p l l₁ y) v)) := by
  obtain ⟨C,hc⟩ := Masked.available k p 0 y.2.1 (!y.1)
  obtain ⟨D,hd⟩ := Masked.available k p 0 y.2.1 y.1
  rw [Masked.install y.2.1 y.1 hc hd,← route]
  exact congrArg (Masked.loaded k p 0) (change f g (arrayOf_action _) (arrayOf_action _) hc.1 hd.1 v)

def released (x : Pair p 0 k) :=
  Model.clean (Masked.Link.data k p 0) (Masked.Link.scratch k)
    (transport (Masked.Link.matchWidth k p 0).symm (ket (Masked.Link.out x)))

theorem head_action (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (y : PulseChoice) (v : DataState p l l₁) :
    run (Masked.Link.head k p 0 y.2.1 y.1) (Masked.loaded k p 0 (register f g v)) =
      ∑ i, PulseSparseSample.action (wordGate p l l₁ y) v i •
        released (PulseSlot.Variable.paired f g i) := by
  erw [Masked.Link.head,run_append,gate_action,register,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_smul,map_smul]
  exact congrArg (_ • ·) (Masked.Link.placed _)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Slot
section

/-! Separating the two query words and the stored oscillator table at the processor input. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

abbrev ports (k p : ℕ) := Unpack.raw k (p+1) 0

def stowed (m k : ℕ) (x : Bits (ports k p)) (v : Word p → Bits b) : Bits (Feed.room m k p b) :=
  let t := fun j => bitsWord (v j)
  GroupFlat.state (ports k p) (Feed.half m p b) (Feed.work m k p b)
    (spread x) (glue (size m p b) (imageBits (PulseSparse.rows m t (support t)) false) (fun _ => false))
    (fun _ => false)

theorem first_word (m k : ℕ) (v : Word p → Bits b) : Writes 0 (fun x => stowed m k x v) := by
  unfold stowed GroupFlat.state
  refine Holds.writes ?_ _
  refine Holds.append ?_ (n:=ports k p + half m p b + 1) (by omega) _
  exact (located _).append (by omega) _

theorem filled (x : State p (4*(2*c)) m k) (v : Word p → Bits b)
    (hv : support (fun j => bitsWord (v j)) = support x.z) :
    rowState x v = ket (stowed m k (Connect.first x) v) := by
  rw [rowState,dif_pos hv]
  unfold stowed Connect.first plain ports Unpack.raw
  rw [spread_words]
  rfl

def dock (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b) (x y : Bits (ports k p)) :
    Bits (area (ports k p) n m k p c d h b) :=
  join (stowed m k x v) (initialRight m k p d h b y z)

theorem tape_expand (d h a : ℕ) (y : Bits (ports k p)) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (x : State p (4*(2*c)) m k) :
    tape d h y z a P C x =
      ∑ v, weight (placedWeight c a P C) x.z v • ket (dock m k d h z v (Connect.first x) y) := by
  rw [tape,storedTable,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul]
  by_cases hv : weight (placedWeight c a P C) x.z v = 0
  · rw [hv,zero_smul,zero_smul]
  erw [filled x v (Wave.retained c a P C x.z v hv),slot_ket]
  rfl

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Header
section

/-! Bit addresses of both halves of the masked head, including empty words. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

def mark (k p : ℕ) (x y : Bits (ports k p)) : Bits (Masked.total k p 0) :=
  join (join x y ∘ matchWidth k p 0) (zeros (scratch k))

theorem released_ket (x : Pair p 0 k) :
    released x = ket (mark k p (plain (source x.1)) (plain (source x.2))) := by
  rw [released,transport_ket,NandCompiler.clean_ket]
  rfl

theorem head_room (k p : ℕ) : ports k p + ports k p = data k p 0 := by
  unfold ports Masked.Link.data Unpack.raw
  ring

theorem room_left (k p : ℕ) : 0 + ports k p ≤ Masked.total k p 0 := by
  unfold Masked.total
  have h := head_room k p
  unfold Masked.Link.data at h
  omega

theorem room_right (k p : ℕ) : ports k p + ports k p ≤ Masked.total k p 0 :=
  (head_room k p).trans_le (Nat.le_add_right _ _)

theorem writes_cast {f : Bits r → Bits s} (hf : Writes j f) (e : Fin t ≃ Fin s)
    (he : ∀ i, (e i).val = i.val) : Writes j (fun x => f x ∘ e) := by
  exact ⟨fun x i q hi => hf.1 x (e i) q ((he i).trans hi),
    fun x y i hi => hf.2 x y (e i) (by rwa [he])⟩

theorem writes_head (k p : ℕ) (y : Bits (ports k p)) :
    Writes 0 (fun x => mark k p x y) := by
  have hw := writes_cast ((Writes.refl (ports k p)).append (by omega) y) (matchWidth k p 0)
    (fun _ => rfl)
  exact hw.append ((Nat.zero_add _).trans_le ((Nat.le_add_right _ _).trans_eq (head_room k p))) (zeros (scratch k))

theorem writes_tail (k p : ℕ) (x : Bits (ports k p)) :
    Writes (ports k p) (fun y => mark k p x y) := by
  have ht := (Writes.refl (ports k p)).prepend x
  rw [Nat.add_zero] at ht
  have hw := writes_cast ht (matchWidth k p 0) (fun _ => rfl)
  exact hw.append (head_room k p).le (zeros (scratch k))

theorem mark_empty (k p : ℕ) :
    mark k p (zeros _) (zeros _) = zeros _ := by
  have hm : join (zeros (ports k p)) (zeros (ports k p)) = zeros _ :=
    GridFlagAux.pack_zero (flat _ _)
  rw [mark,hm]
  exact GridFlagAux.pack_zero (flat _ _)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Dock Positions
section

/-! Contiguous source fields in the sparse tape before any sorting or masking. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

abbrev space (n m k p c d h b : ℕ) := area (ports k p) n m k p c d h b
abbrev offset (m k p b : ℕ) := Feed.room m k p b + (m*b+0)

theorem dock_low (n m k p c d h b : ℕ) : 0 + ports k p ≤ space n m k p c d h b :=
  (Nat.zero_add _).trans_le ((room m k p b).1.trans (Nat.le_add_right _ _))

theorem dock_high (n m k p c d h b : ℕ) : offset m k p b + ports k p ≤ space n m k p c d h b := by
  unfold offset space area rail Clock.width top ClockLift.Active.offset ClockLift.carry ClockLift.pre
    Fan.body
  omega

theorem writes_low (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b)
    (y : Bits (ports k p)) :
    Writes 0 (fun x => dock m k d h z v x y) :=
  (first_word m k v).append ((Nat.zero_add _).trans_le (room _ _ _ _).1)
    (initialRight m k p d h b y z)

theorem writes_high (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b)
    (x : Bits (ports k p)) :
    Writes (offset m k p b) (fun y => dock m k d h z v x y) := by
  have h₁ := (Writes.refl (ports k p)).append (by omega) z
  have h₂ := h₁.append (by omega) (zeros (m*digits c))
  have h₃ := h₂.append (by omega) (zeros (m*(span c+digits c)))
  have h₄ := h₃.append (by omega) (zeros 1)
  have h₅ := h₄.append (by omega) (zeros (m*ClockLift.Cell.head 1 c))
  have h₆ := h₅.append (by omega) (Connect.load k m p d h (zeros _) (zeros _))
  exact (h₆.prepend (zeros (m*b))).prepend (stowed m k x v)

abbrev width (n m k p c d h b : ℕ) := Masked.total k p 0 + space n m k p c d h b

def wireLow (n m k p c d h b : ℕ) (side : Bool) : Equiv.Perm (Fin (width n m k p c d h b)) :=
  if side then moveAt (room_right k p) (dock_low n m k p c d h b)
  else moveAt (room_left k p) (dock_low n m k p c d h b)

def wireHigh (n m k p c d h b : ℕ) (side : Bool) : Equiv.Perm (Fin (width n m k p c d h b)) :=
  if side then moveAt (room_left k p) (dock_high n m k p c d h b)
  else moveAt (room_right k p) (dock_high n m k p c d h b)

def crossed (n m k p c d h b : ℕ) (side : Bool) :=
  (transport (wireLow n m k p c d h b side)).trans (transport (wireHigh n m k p c d h b side))

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Dock Crossed
section

/-! Both query orientations map to the correct physical dock, clearing the head and its scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

theorem crossed_action (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b)
    (x y : Bits (ports k p)) (side : Bool) :
    crossed n m k p c d h b side
      (ket (join (mark k p x y) (dock m k d h z v (zeros _) (zeros _)))) =
    SmallCycleControl.tagged (zeros (Masked.total k p 0))
      (ket (dock m k d h z v (if side then y else x) (if side then x else y))) := by
  rw [RowMove.tagged_ket,crossed,LinearIsometryEquiv.trans_apply,← mark_empty k p]
  cases side
  · have h₁ := exchange_word (writes_head k p y) (writes_low m k d h z v (zeros _))
      (room_left k p) (dock_low n m k p c d h b) x (zeros _)
    have h₂ := exchange_word (writes_tail k p (zeros _)) (writes_high m k d h z v x)
      (room_right k p) (dock_high n m k p c d h b) y (zeros _)
    exact (congrArg (transport (wireHigh n m k p c d h b false)) h₁).trans h₂
  have h₁ := exchange_word (writes_tail k p x) (writes_low m k d h z v (zeros _))
    (room_right k p) (dock_low n m k p c d h b) y (zeros _)
  have h₂ := exchange_word (writes_head k p (zeros _)) (writes_high m k d h z v y)
    (room_left k p) (dock_high n m k p c d h b) x (zeros _)
  exact (congrArg (transport (wireHigh n m k p c d h b true)) h₁).trans h₂

def insert (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b) :=
  slot (flat (Masked.total k p 0) _) (dock m k d h z v (zeros _) (zeros _))

theorem inserted (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (t : Words p l l₁) (side : Bool) :
    crossed n m k p c d h b side (insert m k d h z v (released (PulseSlot.Variable.paired f g t))) =
      SmallCycleControl.tagged (zeros (Masked.total k p 0)) (ket (dock m k d h z v
        (if side then other g t.2 else other f t.1) (if side then other f t.1 else other g t.2))) := by
  rw [released_ket,insert,slot_ket]
  exact crossed_action m k d h z v (other f t.1) (other g t.2) side

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Parked
section

/-! One common physical encoding for all clock choices and for both word orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

def park (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) :
    Space (width n m k p c d h (occupiedWidth c a)) :=
  ∑ u : Modes p (4*(2*c)), ∑ v, weight (placedWeight c a P C) u v •
    insert m k d h z v (Masked.loaded k p 0 (register f g (PulseSparseSample.slice (PulseSparseBridge.project m x) u)))

def openedWord (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) (i : Dense p l l₁ (2*c)) :=
  ∑ v, weight (placedWeight c a P C) i.1 v •
    ket (dock m k d h z v
      (if y.1 then other g i.2.2 else other f i.2.1)
      (if y.1 then other f i.2.1 else other g i.2.2))

theorem word_view (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) (i : Dense p l l₁ (2*c))
    (hi : fits m i) :
    view m d h a P C z f g y i hi = openedWord m d h a P C z f g y i := by
  unfold view openedWord
  split
  · unfold swapView
    exact tape_expand d h a (other f i.2.1) z P C (PulseSlot.Variable.Flex.reversed f g i hi)
  unfold directView
  exact tape_expand d h a (other g i.2.2) z P C (PulseSlot.Variable.Flex.direct f g i hi)

theorem write_eq (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) (x : Vec p l l₁ (2*c)) :
    write (view m d h a P C z f g y) x =
      ∑ i, PulseSparseBridge.project m x i • openedWord m d h a P C z f g y i := by
  rw [write]
  apply Finset.sum_congr rfl
  intro i _
  rw [entryAt,PulseSparseBridge.project_apply]
  split
  · rw [word_view]
  simp

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head Open
section

/-! Action of the printed mask head on the full sparse encoding for any entangled input. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

def expose (n m k p c d h b : ℕ) (y : PulseChoice) :=
  place (flat _ (space n m k p c d h b)) (Masked.Link.head k p 0 y.2.1 y.1)

def path (n m k p c d h b : ℕ) (y : PulseChoice) :=
  (run (expose n m k p c d h b y)).trans (crossed n m k p c d h b y.1)

theorem path_insert (m k d h : ℕ) (z : Bits (n*span c)) (v : Word p → Bits b)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (y : PulseChoice) (X : DataState p l l₁) :
    path n m k p c d h b y (insert m k d h z v (Masked.loaded k p 0 (register f g X))) =
      ∑ t, PulseSparseSample.action (wordGate p l l₁ y) X t •
        SmallCycleControl.tagged (zeros (Masked.total k p 0)) (ket (dock m k d h z v
          (if y.1 then other g t.2 else other f t.1) (if y.1 then other f t.1 else other g t.2))) := by
  erw [path,LinearIsometryEquiv.trans_apply,expose,insert,slot_run,head_action,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  erw [map_smul,map_smul]
  exact congrArg (_ • ·) (inserted m k d h z v f g t y.1)

theorem opened_park (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) (x : Vec p l l₁ (2*c)) :
    path n m k p c d h (occupiedWidth c a) y (park m d h a P C z f g x) =
      SmallCycleControl.tagged (zeros (Masked.total k p 0))
        (write (view m d h a P C z f g y) (PulseSparseSample.words (wordGate p l l₁ y) x)) := by
  rw [park,map_sum,write_eq,← PulseSparseSample.words_project,Fintype.sum_prod_type]
  unfold SmallCycleControl.tagged
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_sum,map_sum]
  simp only [map_smul,path_insert,openedWord,Finset.smul_sum,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro v _
  exact smul_comm _ _ _

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head Circuit
section

/-! Uncomputing the masked word transformation while preserving the sparse pulse error exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

def enclosed (n m k p c d h b : ℕ) (side : Bool) (U : Circuit (space n m k p c d h b)) :=
  relabel (wireLow n m k p c d h b side).symm (relabel (wireHigh n m k p c d h b side).symm
    (beside (Masked.total k p 0) U))

def switched (n m k p c d h b : ℕ) (y : PulseChoice) (U : Circuit (space n m k p c d h b)) :=
  let H := expose n m k p c d h b y
  H ++ enclosed n m k p c d h b y.1 U ++ dagger H

theorem reverse_relabel (e : Equiv.Perm (Fin n)) (U : Circuit n) (x : Space n) :
    transport e (run (relabel e.symm U) x) = run U (transport e x) := by
  have hu (V : Space n) : transport e.symm (transport e V) = V := by
    apply PiLp.ext
    intro t
    rw [PulseRoutePlace.transport_apply,PulseRoutePlace.transport_apply]
    apply congrArg V.ofLp
    funext i
    exact congrArg t (e.symm_apply_apply i)
  apply (transport e.symm).injective
  rw [hu,← run_relabel,hu]

theorem path_run (U : Circuit (space n m k p c d h b)) (y : PulseChoice)
    (X : Space (width n m k p c d h b)) :
    path n m k p c d h b y (run (switched n m k p c d h b y U) X) =
      run (beside (Masked.total k p 0) U) (path n m k p c d h b y X) := by
  unfold switched path crossed enclosed
  rw [run_append,run_dagger,run_append]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,reverse_relabel]

theorem switched_error (m d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) (x w : Vec p l l₁ (2*c))
    (U : Circuit (space n m k p c d h (occupiedWidth c a))) :
    let E := park m d h a P C z f g
    let J := switched n m k p c d h (occupiedWidth c a) y U
    let F := fun x => write (view m d h a P C z f g y)
      (PulseSparseSample.words (wordGate p l l₁ y) x)
    ‖run J (E x) - E w‖ = ‖run U (F x) - F w‖ := by
  intro E J F
  rw [← (path n m k p c d h (occupiedWidth c a) y).norm_map,map_sub]
  unfold E J F
  rw [path_run,opened_park,opened_park]
  unfold SmallCycleControl.tagged beside
  rw [slot_run,← map_sub,LinearIsometry.norm_map]

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Projected Step
section

/-! Keeping the discarded tail in quadrature, including the physical bank approximation. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

theorem projected_step {A : Kernel p l l₁ κ} (ha : Growth k A) (hb : Compared A)
    (r : ℕ) (x y : Vec p l l₁ κ) :
    gap A (PulseSparseBridge.project r x) (PulseSparseBridge.project (r+k) y) ^ 2 +
      tail (r+k) y ^ 2 ≤ (tail r x + gap A x y)^2 := by
  have h := hb.left (PulseSparseBridge.project r x) x y
  rw [norm_sub_rev] at h
  have hn : 0 ≤ gap A (PulseSparseBridge.project r x) y := Real.sqrt_nonneg _
  refine le_trans ?_ (pow_le_pow_left₀ hn h 2)
  rw [hb.square,hb.square,project_inner y (act_small ha (project_small _ _))]
  linarith only [PulseSparseBridge.decompose (r+k) y]

theorem quadrature {u d h e t : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hu' : u ≤ e + d) (hd' : d^2 + h^2 ≤ t^2) : u^2 + h^2 ≤ (t+e)^2 := by
  have hj : d ≤ t := (sq_le_sq₀ hd ht).mp (by linarith [sq_nonneg h])
  nlinarith only [pow_le_pow_left₀ hu hu' 2,hd',mul_le_mul_of_nonneg_left hj he]

theorem stage_ok (p k : ℕ) (f : PulseSparsePlace.rowWidth l m B₂ κ τ₁ ≤ M₁)
    (g : PulseSparsePlace.rowWidth l₁ m B₂ κ τ₁ ≤ N) (U : Circuit M₁) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ₁+2)) :
    let A := PulseSparseRotate.stage p k f g U V P dual y s
    Growth k A ∧ Compared A := by
  intro A
  constructor
  · unfold A PulseSparseRotate.stage
    split
    · exact PulseSparseBridge.other_growth _ _ _ _ _ _
    exact PulseSparseBridge.ordinary_growth _ _ _ _ _ _
  exact PulseSparseSample.coordinate_compared p k f g
    (rotated f (rowChange _ _ _ _ P y.2.2.1) U) (rotated g (rowChange _ _ _ _ P y.2.2.1) V) dual y s

theorem stage_charge (k : ℕ) (f : PulseSparsePlace.rowWidth l m B₂ κ τ₁ ≤ M₁)
    (g : PulseSparsePlace.rowWidth l₁ m B₂ κ τ₁ ≤ N) (U : Circuit M₁) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ₁+2))
    (r : ℕ) (x w : Vec p l l₁ κ) :
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let E := digitalError k f g U V P dual y s
    E (F (PulseSparseBridge.project r x)) (F (PulseSparseBridge.project (r+k) w)) ^ 2 +
      tail (r+k) w ^ 2 ≤ (tail r x + E (F x) (F w))^2 := by
  intro F E
  obtain ⟨ha,hb⟩ := stage_ok p k f g U V P dual y s
  have hh := projected_step ha hb r (F x) (F w)
  unfold F at hh
  rw [words_tail,words_tail,← words_project,← words_project,stage_gap,stage_gap] at hh
  exact hh

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head Charge
section

/-! Combining the two-sided preparation estimate with the projected sparse-kernel loss. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

theorem gate_small (r : ℕ) (y : PulseChoice) (x : Vec p l l₁ κ) :
    Small r (PulseSparseSample.words (wordGate p l l₁ y) (PulseSparseBridge.project r x)) := by
  rw [words_project]
  exact project_small _ _

theorem norm_cut (r : ℕ) (x : Vec p l l₁ κ) :
    ‖PulseSparseBridge.project r x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← PulseSparseBridge.decompose r x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem charge (k : ℕ) (f : PulseSparsePlace.rowWidth l m B₂ κ τ₁ ≤ M₁)
    (g : PulseSparsePlace.rowWidth l₁ m B₂ κ τ₁ ≤ N) (U : Circuit M₁) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ₁+2))
    (r : ℕ) (x w : Vec p l l₁ κ) (u e : ℝ) (hu : 0 ≤ u) (he : 0 ≤ e) :
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let E := digitalError k f g U V P dual y s
    let x' := F (PulseSparseBridge.project r x)
    u ≤ e * ‖x'‖ + E x' (F (PulseSparseBridge.project (r+k) w)) →
    u ^ 2 + tail (r+k) w ^ 2 ≤ (tail r x + E (F x) (F w) + e * ‖x‖)^2 := by
  intro F E x' hx
  have ht := stage_charge k f g U V P dual y s r x w
  have hF : ‖x'‖ ≤ ‖x‖ := by unfold x' F; rw [words_norm]; exact norm_cut r x
  refine quadrature hu (Real.sqrt_nonneg _) (mul_nonneg he (norm_nonneg _))
    (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (hx.trans (add_le_add (mul_le_mul_of_nonneg_left hF he) le_rfl)) ht

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
