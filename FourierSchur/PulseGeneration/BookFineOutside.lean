import FourierSchur.PulseGeneration.BookFinePorts
import FourierSchur.Hecke.BasisChange
import FourierSchur.PulseCircuits.SparseCapSeedAction
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.PulseCircuits.PortFullEncoded

-- Digital Pulse Edge TM Book Fine Outside
section

/-! Unrequested positions and the route controls remain unchanged. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem needed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (ht : tags x y) (hz : blocked (sheet y) = false) (hr : recorded b x = recorded b y)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (hne : ∏ j, mixed b q₀ (branch h T) a x y (array P r x) (array P r y) j ≠ 0) :
    compatible (b^2) k x.z y.z u v := by
  have hs : keys x = keys y := congrArg ActiveKeys.list (stable ht (ask_eq b hr))
  have hv (j) (hj : PulseRoute.slots (sheet x) j = none) : values x j = values y j := by
    by_contra hn
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      ((quiet hk hb hq hc h T a x y hs j hj P r).trans (if_neg (Ne.symm hn)))
  refine ⟨?_,(recorded_iff b x y f u v hx hy ht (ht.2.trans hz)).mp hr⟩
  intro i hi
  apply outside x y ht hv i
  change i ∉ occupied (PulseSlot.Variable.Flex.asks x.data.1)
  rw [hx,requested]
  exact hi

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Aggregate
section

/-! Every sparse matrix coefficient matches the rotated reference kernel. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem aggregate (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (hz : blocked (sheet y) = false) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (he : compatible (b^2) k x.z y.z u v) :
    let F := branch h T
    (∏ j, mixed b q₀ F a x y (array P r x) (array P r y) j) =
      integrated m k b q₀ F a P r x.z y.z u v := by
  intro F
  obtain ⟨ht,hv⟩ := visible_tags f u v hx hy hz he
  have hr := (recorded_iff b x y f u v hx hy ht (ht.2.trans hz)).mpr he.2
  have hs := stable ht (ask_eq b hr)
  have hw : occupied (sheet x).q = occupied (request k u) := by
    change occupied (PulseSlot.Variable.Flex.asks x.data.1) = _
    rw [hx,requested]
  unfold integrated
  rw [← hw]
  apply product_slots (sheet x) (ht.2.trans hz)
  · intro j i hj
    exact active b q₀ F a x y f u v hx hy j i hj (by rw [← hs,hj]) P r
  intro j hj
  have hz' := PulseSparseBridge.passive_rows (ht.2.trans hz) hv
    (fun i hi => he.1 i (by rwa [← hw])) j ((empty_slot x j).mp hj)
  have ht' : values y j = values x j := congrArg Prod.snd hz'.symm
  exact (quiet hk hb hq hc h T a x y (congrArg ActiveKeys.list hs) j hj P r).trans (if_pos ht')

theorem transformed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (2*span c)) (a : Header (ticks c))
    (hz : z = Fine.fill a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    let d := padding b c N
    let E := fun (v : Bits s) (x : State p (4*(2*c)) m k) =>
      superpose (b^2) (trail m k b q₀ c d) v z x (array P r x)
    let U := engine s k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    (if tags x y then ⟪E v x,run U (E w y)⟫_ℂ else 0) =
      if v = w then rowKernel k h₀ (rotated h₀ W V) a y.z x.z t u else 0 := by
  intro d E U h₀ V W
  unfold E U W V h₀
  rw [coefficient b q₀ (hk.trans_le hm) (branch h T) v w z a hz,rotated_kernel hk hm f.le b q₀ h T]
  by_cases hm' : compatible (b^2) k x.z y.z u t
  · have ht := (visible_tags f u t hx hy he hm').1
    have hr := (recorded_iff b x y f u t hx hy ht (ht.2.trans he)).mpr hm'.2
    rw [if_pos ht,if_pos hm',aggregate hk hb hq hc h T a x y f u t hx hy he P r hm']
    simp only [hr,true_and]
  rw [if_neg hm',ite_self]
  split
  next ht =>
    split
    next hr =>
      by_contra hne
      exact hm' (needed hk hb hq hc h T a x y f u t hx hy ht he hr.1 P r hne)
    rfl
  rfl

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Projection
section

/-! The physical release on occupied slots implements the full-precision projected row. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem projection_value (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := fun v x => tape (b^2) (trail m k b q₀ c d) v z a P C x
    let U := engine s k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    let J := projection s 2 m k p c (b^2) (trail m k b q₀ c d) a P r C U
    ⟪E v x,J (E w y)⟫_ℂ =
      if v = w then rowKernel k h₀ (rotated h₀ W V) u₀ y.z x.z t u else 0 := by
  intro d E U h₀ V W J
  unfold E J
  rw [projection_inner hc]
  exact transformed hk hb hq hc hm h T v w z u₀ hz x y f u t hx hy he P r

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Sparse Reference
section

/-! Full entangled reference systems for the sparse-clock implementation. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Vacua (precisionFactor)
theorem machine_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hsparse : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (hj : J z ≤ Fan.Request.dim z)
    (x : I → sparseFamily A (precisionFactor a) z (J z))
    (hn : HasSum (fun i => ∑ t, ‖x i t‖^2) 1)
    (ht : ∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A (precisionFactor a) a dual T z (hj.trans (sparseDim_room hsparse)) (sparseDim_room hsparse)
    let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
    let G := SparseFees.machine A (precisionFactor a) a dual ha₀ T Z Q J z
    let E := fun i => ‖run G (B (x i)) - B (y i)‖^2
    let F := fun i => ‖run (dagger G) (B (y i)) - B (x i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  intro B y G E F
  let n := fun i => Real.sqrt (∑ t, ‖x i t‖^2)
  have ha' : HasSum (fun i => n i ^ 2) 1 := by
    simp only [n,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hn
  unfold E F
  with_reducible refine (ActiveKeys.by_reference G (fun i => B (x i)) (fun i => B (y i))
    n _ (Real.exp_pos _).le ha' ?_)
  intro i
  unfold n G B y
  with_reducible exact (machine_bound A a dual ha₀ Q J z hQ hz hA ha hL hd hd₁ hsparse hj
    (x i) (ht i))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Sparse Cap Seed Time Bundle
section

/-! Exact Hilbert distance between two physical preparations. This does not
require either word pair to be supported in any particular set of masks. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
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

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Fan.Request.exponent Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

theorem stampedDifference {n m : ℕ} {D : Stamp n m} {u : Bits m} {x y : Space n}
    (hx : D.Stamped u x) (hy : D.Stamped u y) : D.Stamped u (x-y) := by
  unfold Stamp.Stamped at *
  rw [map_sub,map_sub,map_sub,hx,hy]

theorem stampedDistance {n m : ℕ} {D : Stamp n m} {ι : Type} [Fintype ι]
    {u : ι → Bits m} (hu : Function.Injective u) (x y : ι → Space n)
    (hx : ∀ i, D.Stamped (u i) (x i)) (hy : ∀ i, D.Stamped (u i) (y i)) :
    ‖Model.clean n m (∑ i, x i) - Model.clean n m (∑ i, y i)‖^2 =
      ∑ i, ‖x i-y i‖^2 := by
  rw [← map_sub,LinearIsometry.norm_map,← Finset.sum_sub_distrib]
  exact seedEnergy _ (fun i t h => sparseStamp_orthogonal
    (stampedDifference (hx i) (hy i)) (stampedDifference (hx t) (hy t)) (hu.ne h))

theorem seedPairDistance {α E : Type} [Fintype α] [SeminormedAddCommGroup E] [Module ℂ E]
    {m n : ℕ} (F : α → Space m →ₗᵢ[ℂ] Space n) (P : E →ₗᵢ[ℂ] Space m)
    (B : (α → E) → Space n)
    (hb : ∀ x, B x = ∑ i, F i (P (x i)))
    (hn : ∀ x : α → Space m, ‖∑ i, F i (x i)‖^2 = ∑ i, ‖x i‖^2)
    (x y : α → E) :
    ‖B x-B y‖^2 = ∑ i, ‖x i-y i‖^2 := by
  rw [hb,hb,← Finset.sum_sub_distrib]
  have h := hn (fun i => P (x i-y i))
  simp only [LinearIsometry.norm_map] at h
  simp only [map_sub] at h
  exact h

theorem sparseBundle_distance (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (v u : sparseFamily A C z j) :
    ‖sparseBundle A C a dual T z hj hw v - sparseBundle A C a dual T z hj hw u‖^2 =
      ∑ t, ‖v t-u t‖^2 := by
  exact seedPairDistance (E:=sparseRaw z j) (α:=Clocks A C z) (sparsePacket A C a dual T z) (packet (j:=j) (D:=Fan.Request.dim z) hj hw hc)
    (sparseBundle A C a dual T z hj hw) (sparseBundle_eq A C a dual T z hj hw hc)
    (sparsePacket_norm A C a dual T z) v u

open ActiveKeys (dimension branchInput Family stamped_case)

theorem denseBundle_distance (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ ActiveKeys.dimension z) (hw : Fan.Request.dim z ≤ ActiveKeys.dimension z)
    (v u : Family A C z j) :
    ‖ActiveKeys.bundle A C a dual M z w hj hw v - ActiveKeys.bundle A C a dual M z w hj hw u‖^2 =
      ∑ t, ‖v t-u t‖^2 := by
  let tag := fun i : ActiveKeys.Index A C z => Stamp.tagWord i.2 i.1
  have hi : Function.Injective tag := Stamp.tag_injective (Fan.Request.limit z)
    (Rack.groupBits z) (Rack.localBits z) (Timed.clock A C (Fan.Request.input z))
  unfold ActiveKeys.bundle
  refine (stampedDistance hi (branchInput A C a dual M z w hj hw v) (branchInput A C a dual M z w hj hw u) (stamped_case A C a dual M z w hj hw v)
    (stamped_case A C a dual M z w hj hw u)).trans ?_
  refine Eq.trans ?_ (ActiveKeys.branch_energy (A:=A) (C:=C) (z:=z) (j:=j) (fun i => v i-u i))
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold branchInput ActiveKeys.encoded
  rw [ActiveKeys.fresh_dist,← map_sub,pad_norm]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Digital Pulse Edge TM Book Fine Kernels
section

/-! Identify the two choices of word with their physical entry maps. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem first (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates k E J (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) := by
  intro d E U h₀ V W J y x hy hx he
  unfold E J directView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm h T (other g x.2.2) (other g y.2.2) z u₀ hz
    (PulseSlot.Variable.Flex.direct f g x hx) (PulseSlot.Variable.Flex.direct f g y hy)
    f x.2.1 y.2.1 rfl rfl (no_overflow _ he) P r C]
  unfold PulseSparseBridge.ordinary
  by_cases h₁ : other g x.2.2 = other g y.2.2
  · rw [if_pos h₁,if_pos ((other_iff g _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff g _ _).mpr h₁)]

theorem second (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates k E J (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) := by
  intro d E U h₀ V W J y x hy hx he
  unfold E J swapView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm h T (other f x.2.1) (other f y.2.1) z u₀ hz
    (PulseSlot.Variable.Flex.reversed f g x hx) (PulseSlot.Variable.Flex.reversed f g y hy)
    g x.2.2 y.2.2 rfl rfl (no_overflow _ he) P r C]
  unfold PulseSparseBridge.other
  by_cases h₁ : other f x.2.1 = other f y.2.1
  · rw [if_pos h₁,if_pos ((other_iff f _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff f _ _).mpr h₁)]

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Encoded
section

/-! Allow all padded letters, independently of the Schur width bound. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

theorem wide_encoded_digit
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z)) (hn : ‖x‖ = 1)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let B := encoded A C a dual T z t f g hj hw
    let y := angleAt A C (Fan.Request.input z) t h
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digit A C a dual (seedMemory a) T Q z j V Z h.val
    ‖run U (B x) - B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro B y V U
  let i := hj
  let v := pad k l (inside i) hw x
  have hv : ‖v‖ = 1 := (pad_norm (inside i) hw x).trans hn
  have hx : SetZero v := pad_setZero i hw x
  have hh := digit_step (z:=z) (θ:=θ) hQ hr hs t h ha hA H hD hd hk f g hZ ha₀ v hx hv i hb
  dsimp only at hh
  have eq : ActiveKeys.dimension z = 2^Fan.Request.exponent z * 1 := by
    rw [ActiveKeys.dimension_eq, mul_one]
  rw [ActiveKeys.selected_eq, eq] at hh
  have heq := exact_evolution i hw (hd.trans hw) dual (Fan.Request.dim z) y x
  unfold v at hh
  unfold B encoded OriginalAlphabet.Retained.evolution
  let D := Query.Wire.seedStart A C a dual T z t f g
  have hg := ActiveKeys.change_target D (run U (D (pad k l (inside i) hw x)))
    heq (δ:=Real.exp (-(Tape.outer A a)*Fan.Request.level z))
    (by unfold D y U V; exact hh)
  unfold D i at hg
  with_reducible exact hg

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Digital Pulse Edge TM Book Fine Gap
section

/-! Bound both orientations, charging the position or momentum changes at the physically allocated slots only. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem directView_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) x y := by
  intro d E U h₀ V W G
  exact readout_gap (directView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (first hk hb hq hc hm h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) hx hr hy

theorem swapView_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) x y := by
  intro d E U h₀ V W G
  exact readout_gap (swapView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (second hk hb hq hc hm h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) hx hr hy

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Decode
section

/-! Decode at the full padded alphabet size. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

theorem wide_digital_unit
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z))
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (hn : ‖x‖ = 1)
    (ht : |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual T z t f g hj hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digital A C a dual (seedMemory a) T Q z j V Z
    ‖run U (B x) - B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-A*Fan.Request.level z) := by
  intro B y V U
  have hh := (ActiveKeys.request_level (Fan.Request.input z) H.1).1
  have hd' := ActiveKeys.digital_loss A C a (Fan.Request.input z) H.1 hp
  have heq := ActiveKeys.read_angles A C (Fan.Request.input z) hh t
  rw [PulseSlot.Signed.decoded _ ht] at heq
  unfold y U SparseFees.digital
  rw [← heq]
  refine le_trans ?_ hd'
  with_reducible refine (ActiveKeys.accumulate_range dual
    (SparseFees.digit A C a dual (seedMemory a) T Q z j V Z)
    B (angleAt A C (Fan.Request.input z) t) _ ?_ x hn)
  intro h v hn'
  have ha' := wide_encoded_digit (z:=z) (θ:=θ) hQ hr hs t h ha hA H hD hd hk f g hZ ha₀ v hn' hj hw hb
  unfold B V
  unfold Fan.Request.level at ha'
  with_reducible exact ha'

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Digital Pulse Edge TM Book Fine Rotate Gap
section

/-! Compare both choices of word on the given clock without replacing the physical time by a shorter sample. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
open PulseSparseRotate (digitalError)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseCompact (clockWord)
set_option maxHeartbeats 1750000 in
theorem oriented (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hz : z = Fine.fill (header dual y (clockWord (ticks c) sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := view m (b^2) (trail m k b q₀ c d) a P C z f g y
    let U := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d)
      a y.2.2.1 C (engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T))
    let A := reference m k b q₀ c (branch h T)
    ‖run U (write E x) - write E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      digitalError k (refBound hk hm f.le b q₀ c d)
        (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample) x w := by
  intro d E U A
  rw [digitalError,← PulseSparseRotate.stage_gap]
  unfold E view PulseSparseRotate.stage
  split
  · exact swapView_gap hk hb hq hc hm h T z _ hz f g P y.2.2.1 C hP hC hx hr hw
  exact directView_gap hk hb hq hc hm h T z _ hz f g P y.2.2.1 C hP hC hx hr hw

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
