import Reference.PulseGeneration.BookLabels
import Reference.PulseCircuits.FlexShift
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.PulseCircuits.VacuaPlane

-- Digital Pulse Edge TM Book Reference Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The logical row transfer is diagonal in the joint grid state and compares the same mask and retained data as the emitted sparse window. -/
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

theorem diagonal (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header c) (z w : Modes p (4*(2*c))) (t u : Source p 0 l)
    (hw : w ≠ z) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) (lift a) z w t u = 0 := by sorry

theorem symmetric (B k : ℕ) (u t : Source p 0 l) : agrees B k u t → agrees B k t u := by sorry

theorem registered (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c (padding b c N)) (reference m k b q c (branch h T))
        (lift a) z w t u =
      if w = z ∧ agrees (b^2) k u t then kernel m k b q h T a w u t else 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Transfer Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact clocked physical matrix elements agree with the pre-existing ordered logical kernel. Only the input must have room to expand. -/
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

theorem match_sheets (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u t : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t)
    (he : x.z = y.z) (ha : PulseRoute.mask u = PulseRoute.mask t) : sheet x = sheet y := by sorry

theorem evaluate (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false) :
    let E := fun (v : Bits s) (x : State p (4*(2*c)) m k) => startAt b q₀ (padding b c N) v z x
    let U := sparse s k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E v x,run U (E w y)⟫_ℂ =
      if v = w then rowKernel k (refBound hk hm f.le b q₀ c (padding b c N)) A (lift a) y.z x.z t u
      else 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book First Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The query word and its coherent spectator are actual masked source bits. Both orientations recover the old kernel, including zero-length slices. -/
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

abbrev other (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) :=
  plain (source (f.fill u))

theorem other_iff (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l) :
    other f u = other f v ↔ v = u := by sorry

theorem first (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (x y : Dense p l l₁ (2*c)) (hx : PulseSparseBridge.fits m x) (hy : PulseSparseBridge.fits m y)
    (he : (support y.1).card+k ≤ m) :
    let E := fun (u : Dense p l l₁ (2*c)) (hu : PulseSparseBridge.fits m u) =>
      startAt b q₀ (padding b c N) (other g u.2.2) z (PulseSlot.Variable.Flex.direct f g u hu)
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E x hx,run U (E y hy)⟫_ℂ =
      PulseSparseBridge.ordinary p l₁ k (refBound hk hm f.le b q₀ c (padding b c N)) A (lift a) y x := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Second Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversed source uses the second word as the physical processor input, retaining the first word exactly. -/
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

theorem second (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (x y : Dense p l l₁ (2*c)) (hx : PulseSparseBridge.fits m x) (hy : PulseSparseBridge.fits m y)
    (he : (support y.1).card+k ≤ m) :
    let E := fun (u : Dense p l l₁ (2*c)) (hu : PulseSparseBridge.fits m u) =>
      startAt b q₀ (padding b c N) (other f u.2.1) z (PulseSlot.Variable.Flex.reversed f g u hu)
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E x hx,run U (E y hy)⟫_ℂ =
      PulseSparseBridge.other p l k (refBound hk hm g.le b q₀ c (padding b c N)) A (lift a) y x := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Verified Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The auxiliary scratch rotation preserves the original row-error theorem and all protected signals. -/
set_option autoImplicit false
set_option maxHeartbeats 485000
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

abbrev core (k b q c : ℕ) (F : Circuit (N+1))
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q c N) :=
  Binary.Order.logical (cellOrder k 1 b c) h (RowMove.Matrix.token coeff k 1 b q c F)

theorem streamed (hb : 2 ≤ b) (m : ℕ) (hw : totalWidth k 1 b (2*c) (ticks c) ≤ s)
    (U : Circuit s) (h : rowWidth m k b c ≤ N) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw U h V)
    (hc : noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2)) h V) :
    faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw U (Nat.le_add_right _ _)
      (Reference.row m h V) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2))
      (Nat.le_add_right _ _) (Reference.row m h V) := by sorry

theorem matched (hb : 2 ≤ b) (F : Circuit (N+1)) (m : ℕ)
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (hw : totalWidth k 1 b (2*c) (ticks c) ≤ RowMove.Matrix.extent k 1 b q₀ c N) :
    faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw (core k b q₀ c F h)
      (rowBound m k b q₀ c N) (reference m k b q₀ c F) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2))
      (rowBound m k b q₀ c N) (reference m k b q₀ c F) := by sorry

theorem matched_all (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k)
    (hb : 2 ≤ b) (F : Circuit (N+1))
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (hw : totalWidth k 1 b (2*c) (ticks c) ≤ RowMove.Matrix.extent k 1 b q₀ c N) :
    faithful (k:=l) (m:=referenceSize k m) (w:=0) (by simpa : 2*1 ≤ b) hb hw
      (core k b q₀ c F h) (refBound hk hm hl b q₀ c N) (reference m k b q₀ c F) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c))
      (R:=PulseRoutePlace.DataRow 0 l (referenceSize k m) (b^2))
      (refBound hk hm hl b q₀ c N) (reference m k b q₀ c F) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Storage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decoding the actual stored tape before opening any requested modes. -/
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

theorem decode_words {x y : Fin m → Word w} (h : ∀ i < m*w, words x i = words y i) : x = y := by sorry

theorem decode_table {x y : Table p b m}
    (h : ∀ i < size m p b, imageBits x false i = imageBits y false i) : x = y := by sorry

theorem decode_front {e f x y z w : ℕ → Bool}
    (h : GroupFlat.state s n d e x z = GroupFlat.state s n d f y w) :
    (∀ i < s, e i = f i) ∧ (∀ i < n, x i = y i) := by sorry

def savedBits (x : State p b m k) :=
  GroupFlat.state (Feed.ports k p) (half m p b) (Feed.work m k p b)
    (words (Feed.initial x.data.1)) (Feed.input (sheet x)) (fun _ => false)

theorem decode_saved (x y : State p b m k) (h : savedBits x = savedBits y) :
    x.data.1 = y.data.1 ∧ x.z = y.z := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Cell Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Injectivity of the physical representation, with both the spectator and clock retained. -/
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

def initial (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) :
    Bits (total s n m k p c d h) :=
  join (savedBits (prepared x)) (blank m k p d h v z)

theorem initial_eq (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) :
    storedState d h v z x = ket (initial d h v z x) := by sorry

theorem capture (d h : ℕ) {v w : Bits s} {z t : Bits (n*span c)}
    {x y : State p (4*(2*c)) m k} (he : initial d h v z x = initial d h w t y) :
    v = w ∧ z = t ∧ x.data.1 = y.data.1 ∧ x.z = y.z := by sorry

abbrev BasisMap (p l l₁ κ m N : ℕ) :=
  (x : Dense p l l₁ κ) → fits m x → Bits N

def distinct (E : BasisMap p l l₁ κ m N) : Prop :=
  ∀ i j hi hj, E i hi = E j hj → i = j

def primary (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  fun i hi => initial d h (other g i.2.2) z (PulseSlot.Variable.Flex.direct f g i hi)

def alternate (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  fun i hi => initial d h (other f i.2.1) z (PulseSlot.Variable.Flex.reversed f g i hi)

theorem primary_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : distinct (primary m d h z f g) := by sorry

theorem alternate_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : distinct (alternate m d h z f g) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Coherence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact transport of coherent errors on the admissible occupation subspace, with all leakage retained. -/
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

def bitsOf (E : BasisMap p l l₁ κ m N) (i : Dense p l l₁ κ) : Bits N :=
  if h : fits m i then E i h else zeros N

def encode (E : BasisMap p l l₁ κ m N) (x : Vec p l l₁ κ) : Space N :=
  ∑ i, x i • ket (bitsOf E i)

theorem encode_norm {E : BasisMap p l l₁ κ m N} (he : distinct E)
    {x : Vec p l l₁ κ} (hx : Small m x) : ‖encode E x‖^2 = ‖x‖^2 := by sorry

def evaluates (k : ℕ) (E : BasisMap p l l₁ κ m N) (U : Circuit N) (A : Kernel p l l₁ κ) : Prop :=
  ∀ i j hi hj, (support i.1).card+k ≤ m → ⟪ket (E j hj),run U (ket (E i hi))⟫_ℂ = A i j

theorem coherent {E : BasisMap p l l₁ κ m N} {U : Circuit N} {A : Kernel p l l₁ κ}
    (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ⟪encode E y,run U (encode E x)⟫_ℂ = ⟪y,act A x⟫_ℂ := by sorry

theorem physical_gap {E : BasisMap p l l₁ κ m N} {U : Circuit N} {A : Kernel p l l₁ κ}
    (he : distinct E) (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ‖run U (encode E x) - encode E y‖ = gap A x y := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pair Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact full-space errors of both masked sparse queries for arbitrary work registers. -/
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

theorem primary_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x y : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := primary m (b^2) (trail m k b q₀ c d) z f g
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E y‖ =
      gap (PulseSparseBridge.ordinary p l₁ k (refBound hk hm f.le b q₀ c d) A (lift a)) x y := by sorry

theorem alternate_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x y : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := alternate m (b^2) (trail m k b q₀ c d) z f g
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E y‖ =
      gap (PulseSparseBridge.other p l k (refBound hk hm g.le b q₀ c d) A (lift a)) x y := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Calibrate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! NAND vacuum guards fit inside the binary precision chosen for a general recursive tensor circuit. -/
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

open Dispatch.Coordinate.Inline (Valid installed)
open PulseCompact.Program.Expanded (Calibrated)
variable {X₀ Y₀ Z₀ : ℝ}

theorem direct_valid (hb : 2 ≤ b) (c : ℕ) :
    Valid hb c (Deploy.table hb c) ((2:ℝ)^c)⁻¹ := by sorry

theorem guard_budget (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀) :
    4*((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹ ≤ Real.exp (-(X₀+1+Y₀+2)*Z₀) := by sorry

theorem silent_valid (hb : 2 ≤ b) (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀)
    (h : Idle.input b (Arithmetic.digits X₀ Y₀ Z₀) ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits X₀ Y₀ Z₀) T
      ((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹) :
    Valid hb (Arithmetic.digits X₀ Y₀ Z₀) (Idle.silent h T)
      (Real.exp (-(X₀+1+Y₀+2)*Z₀)) := by sorry

theorem calibration (k g : ℕ) (hrb : 2*1 ≤ b) (hb : 2 ≤ b) (hk : 0 < k)
    (hq : 0 < q₀) (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀)
    (hu : 7*((X₀+2+4*Y₀+2)/Real.log 2 + 4) ≤ Z₀)
    (he : (b:ℝ) ≤ Real.exp (Y₀*Z₀)) (hq' : (q₀:ℝ) ≤ Real.exp (Y₀*Z₀))
    (h : Idle.input b (Arithmetic.digits X₀ Y₀ Z₀) ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits X₀ Y₀ Z₀) T
      ((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹) :
    let d := Arithmetic.digits X₀ Y₀ Z₀
    ∃ e, Calibrated hrb hb (physical_room (cellOrder k 1 b d).symm e)
      (core k b q₀ d (branch h T) e) g q₀ d (Real.exp (-X₀*Z₀)) := by sorry

open HaarFinalParam (degree power)
theorem depth_room {j L : ℕ} {A a : ℝ} (ha : (power j:ℝ) ≤ a) (hA : 0 < A)
    (hA' : Real.exp (A+1+4*(a+1)) ≤ L) :
    7*(((A+1)+2+4*(a+(HaarFinalParam.degree j:ℝ)+2)+2)/Real.log 2 + 4) ≤ L := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Scheduled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Calibration and averaged error at the prescribed capacity, depth and repeat count. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

theorem scheduled (hk : 0 < k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A') (hA' : Real.exp (A'+1+4*(a'+1)) ≤ L')
    (h : Idle.input (capacity 1 L' J') (clockDepth a' A' L' J') ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL J' (r:=1)) (clockDepth a' A' L' J') T
      ((2:ℝ)^clockDepth a' A' L' J')⁻¹) :
    let d := clockDepth a' A' L' J'
    let q := repeats L' (HaarFinalParam.degree J')
    let b := capacity 1 L' J'
    ∃ e, estimate.{τ₀} d hg hr (capacity_room 1 hL J') (capacity_two hL J')
      (physical_room (cellOrder k 1 b d).symm e) (core k b q d (branch h T) e) A' C' := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Averages
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Average comparison at the true time for the physical sparse row implementation. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops PulseCoordinate
open PulseSparseSample (comparison atStep)
open PulseGrid (CoherentBound)
open PulseCompact (clockWord)
open HaarTail (groupedPulse)
open HaarFinalParam (cut)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
set_option maxHeartbeats 2300000

theorem averages (hk : 0 < k) (hm : k ≤ m) (hk₀ : l ≤ k) (hl₀ : l₁ ≤ k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (e : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (ha : estimate.{τ₀} c hg hr hrb hb (physical_room (cellOrder k 1 b c).symm e)
      (core k b q₀ c F e) A' C')
    {ι' : Type τ₀} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : ι' → States l l₁ (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' J') (Real.exp (-(C'*cut L' J'*L'))))
    (hh : j ≤ HaarFinalParam.cap L' J') (hk' : l ≤ 2^p*1*1) (hl' : l₁ ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < j, |time i| ≤ HaarFinalParam.duration L' J')
    (sample : ℝ) (hs : Represents c sample (time j)) :
    let v := atStep dual dist x y time j
    let op := chosen 1 (chosen_count hg) dual (y j)
    let T := groupedPulse l l₁ op b (time j)
    let f := refBound hk hm hk₀ b q₀ c N
    let g := refBound hk hm hl₀ b q₀ c N
    let U := reference m k b q₀ c F
    CoherentBound (fun i z => comparison (m:=referenceSize k m) (B:=b^2) (κ:=2*c) (τ:=ticks c)
      (k:=l) (l:=l₁) p k f g U U dual (y j) (clockWord (ticks c) sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A'*L'))) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Protocol
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Time error for the two row kernels with the concrete guarded recursive call. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops PulseCoordinate
open PulseSparseSample (comparison atStep)
open PulseGrid (CoherentBound)
open PulseCompact (clockWord)
open HaarTail (groupedPulse)
open HaarFinalParam (cut)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
set_option maxHeartbeats 2300000

theorem protocol (hk : 0 < k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A') (hA' : Real.exp (A'+1+4*(a'+1)) ≤ L')
    (h : Idle.input (capacity 1 L' J') (clockDepth a' A' L' J') ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL J' (r:=1)) (clockDepth a' A' L' J') T
      ((2:ℝ)^clockDepth a' A' L' J')⁻¹)
    (hm : k ≤ m) (hk₀ : l ≤ k) (hl₀ : l₁ ≤ k)
    {ι' : Type τ₀} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : ι' → States l l₁ (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' J') (Real.exp (-(C'*cut L' J'*L'))))
    (hh : j ≤ HaarFinalParam.cap L' J') (hk' : l ≤ 2^p*1*1) (hl' : l₁ ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht' : ∀ i < j, |time i| ≤ HaarFinalParam.duration L' J')
    (sample : ℝ) (hs : Represents (clockDepth a' A' L' J') sample (time j)) :
    let d := clockDepth a' A' L' J'
    let q := repeats L' (HaarFinalParam.degree J')
    let b := capacity 1 L' J'
    let v := atStep dual dist x y time j
    let op := chosen 1 (chosen_count hg) dual (y j)
    let P := groupedPulse l l₁ op b (time j)
    let f := refBound hk hm hk₀ b q d (padding b d N)
    let g := refBound hk hm hl₀ b q d (padding b d N)
    let U := reference m k b q d (branch h T)
    CoherentBound (fun i z => comparison (m:=referenceSize k m) (B:=b^2) (κ:=2*d) (τ:=ticks d)
      (k:=l) (l:=l₁) p k f g U U dual (y j) (clockWord (ticks d) sample) (v i z) (P (v i z)))
      ((2:ℝ)^p * Real.exp (-(A'*L'))) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Orientation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both branches use the retained physical clock at its original precision. -/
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

open PulseCompact (clockWord)
open PulseSparseRotate (coordinateStage)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseCompact.Program.Expanded (Represents)

def layout (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  if y.1 then alternate m d h z f g else primary m d h z f g

theorem layout_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    distinct (layout m d h z f g y) := by sorry

theorem oriented (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hs : PulseCompact.clock c sample = sample)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code (header dual y (clockWord c sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := layout m (b^2) (trail m k b q₀ c d) z f g y
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E w‖ =
      gap (coordinateStage p k (refBound hk hm f.le b q₀ c d)
        (refBound hk hm g.le b q₀ c d) A A dual y (clockWord (ticks c) sample)) x w := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separating the coherent matrix payload from the opened keys, without imposing any conditions on its entries. -/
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

abbrev SlotMap (m c : ℕ) := Fin m → Word (4*(2*c))
def payload (D : SlotMap m c) := fun j => Connect.planes (D j)

theorem payload_inj : Function.Injective (payload (m:=m) (c:=c)) := by sorry

def sorted (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k)
    (D : SlotMap m c) :=
  Window.input h d (keys δ) (source δ.data.1) (withPort v z (payload D))

def sample (b q N : ℕ) (a : Header c) (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :=
  Coherent.rows (Nat.le_refl k) b q N (keys δ) (source δ.data.1) (lift a) (payload D)

def rowEmbed (b q N : ℕ) (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) (J : Space (m*Dispatch.frame k m k 0 b q c N)) :=
  Coherent.flag k b q c N (keys δ) (source δ.data.1) (Coherent.carried v z a (payload D)) J

theorem measured (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :
    let U := engine s k p b q c hm i F
    let E := inspectStage s k p b q c N hm i
    let x := sorted (b^2) (trail m k b q c N) v z δ D
    let t := sample b q N a δ D
    let T := rowEmbed b q N v z a δ D
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by sorry

def recorded (b : ℕ) (x : State p (4*(2*c)) m k) :=
  (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1

theorem diagonal (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (D E : SlotMap m c) :
    let L := trail m k b q c N
    ⟪sorted (b^2) L v z x D,run (engine s k p b q c hm i F) (sorted (b^2) L w z y E)⟫_ℂ =
      if recorded b x = recorded b y then
        if v = w ∧ D = E then ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y E)⟫_ℂ
          else 0
      else 0 := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tensor factorization of each diagonal entry at arbitrary grid data. -/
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

abbrev Point (c : ℕ) := Word (4*(2*c))

def component (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) : Space (widthAt m k b q c N) :=
  ket (Dispatch.fields k b q N (keys x) (source x.data.1) (lift a) (fun _ => Connect.planes u) j)

def input (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c) :
    Line m k b c :=
  (PulseSparsePlace.signal (lift a) u,(line b a x j).2)

theorem restored_at (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) :
    restoredRow k k m 0 b q c N (component b q N a x j u) =
      ReachPad (fit k k m 0 b q c N) (ket (code (input b a x j u))) := by sorry

theorem rows (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    sample b q N a x D =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N)) (fun j => component b q N a x j (D j)) := by sorry

theorem parallel (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    run (batch m k b q c F) (sample b q N a x D) =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N))
        (fun j => run (worker m k b q c F) (component b q N a x j (D j))) := by sorry

def factor (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :=
  ⟪component b q N a x j u,run (worker m k b q c F) (component b q N a y j u)⟫_ℂ

theorem product (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (D : SlotMap m c) :
    ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ =
      ∏ j, factor b q F a x y j (D j) := by sorry

theorem entry (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :
    factor b q F a x y j u = PulseSparseBridge.entry
      (fit k k m 0 b q c N) (localRun m k b q c F) (input b a y j u) (input b a x j u) := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The product of row sums is the coherent coefficient, with the true retained spectator and clock registers. -/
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

abbrev Array (m c : ℕ) := Fin m → Point c → ℂ
def amplitudes (R : Array m c) (D : SlotMap m c) := ∏ j, R j (D j)

def superpose (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k)
    (R : Array m c) :=
  ∑ D, amplitudes R D • sorted d h v z x D

def mixed (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) (j : Fin m) :=
  ∑ u, (starRingEnd ℂ) (R j u) * (S j u * factor b q F a x y j u)

theorem distribute (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) :
    ∏ j, mixed b q F a x y R S j =
      ∑ D, (starRingEnd ℂ) (amplitudes R D) *
        (amplitudes S D * ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ) := by sorry

theorem coefficient (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (R S : Array m c) :
    let L := trail m k b q c N
    ⟪superpose (b^2) L v z x R,run (engine s k p b q c hm i F) (superpose (b^2) L w z y S)⟫_ℂ =
      if recorded b x = recorded b y ∧ v = w then ∏ j, mixed b q F a x y R S j else 0 := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Park
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All unrequested rows are exact identities on every matrix word. -/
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
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

open ShearGatesWords (Block)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open GridFlagAux (turn)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {ε : ℝ}

open FourierSchur.DigitalPulse.Edge.Binary.Order (physical_room interpreted logical)
open PulseCompact (defect)

open FourierSchur.DigitalPulse.Edge.Binary.Order
  (inSize outSize letters tensorState letterState payloadState tensor_apply payload_apply
   packet inletCount tensorCount cellOrder)
open SmallAmplifyTM (copies copies_succ)
variable {τ : ℕ}

open SmallCycleControl (off Digit)
open FourierSchur.DigitalPulse.Edge.Binary.Order (Computes enclosing)
open RowMove (tagged_order)

open PulseSlot (Slice)
open RowMove (Matrix.inside Matrix.token)
open FourierSchur.DigitalPulse.Edge.Binary.Order (at_request)

theorem parked (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (hj : PulseRoute.slots (sheet x) j = none) :
    run (worker m k b q₀ c F) (component b q₀ N a x j u) = component b q₀ N a x j u := by sorry

theorem dormant (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hj : PulseRoute.slots (sheet x) j = none) :
    let v := component b q₀ (padding b c N) a x j u
    run (worker m k b q₀ c (branch h T)) v = v := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Quiet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integrating either Fourier branch over an idle slot recovers the Kronecker delta. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

theorem parked_equal (b q N : ℕ) (a : Header c) (x y : State p (4*(2*c)) m k)
    (hk : keys x = keys y) (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) (u : Point c) :
    component b q N a x j u = component b q N a y j u := by sorry

theorem one (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (he : keys x = keys y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) (u : Point c) :
    factor b q₀ (branch h T) a x y j u = 1 := by sorry

def values (x : State p (4*(2*c)) m k) (j : Fin m) := ((opened (sheet x)).2.1 j).2

def array (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x : State p (4*(2*c)) m k) :
    Array m c := fun j => amp P r (values x j)

theorem quiet (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (he : keys x = keys y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    mixed b q₀ (branch h T) a x y (array P r x) (array P r y) j =
      if values y j = values x j then 1 else 0 := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Blend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Factoring a coherent sum over all oscillator labels into the requested local amplitudes. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

def blend (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) (j : Word p) : ℂ :=
  ∑ t, conj (amp P r (x j) t) * (amp P r (y j) t * query m k b q F a (fun _ => t) u v j)

def compatible (B k : ℕ) (x y : Modes p (4*(2*c))) (u v : Source p 0 l) : Prop :=
  (∀ j, j ∉ occupied (request k u) → x j = y j) ∧ agrees B k u v

def integrated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) : ℂ :=
  ∏ j ∈ occupied (request k u), blend m k b q F a P r x y u v j

theorem guarded_product {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ι) (f : ι → ℂ) :
    ∏ j : ι, (if j ∈ D then f j else 1) = ∏ j ∈ D, f j := by sorry

theorem selective_product {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ι) (f : ι → ℂ)
    (Q : ι → Prop) [DecidablePred Q] :
    ∏ j : ι, (if j ∈ D then f j else if Q j then 1 else 0) =
      if ∀ j, j ∉ D → Q j then ∏ j ∈ D, f j else 0 := by sorry

theorem blended (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x y : Modes p (4*(2*c))) (u v : Source p 0 l) :
    (∑ z, tensor P r y z * conj (tensor P r x z) * kernel m k b q h T a z u v) =
      if ∀ j, j ∉ occupied (request k u) → x j = y j then
        integrated m k b q (branch h T) a P r x y u v else 0 := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The integrated coefficients are precisely the conjugated transfer kernel, even with a shared work area. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

theorem rotated_kernel (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x y : Modes p (4*(2*c))) (u v : Source p 0 l) :
    let f := refBound hk hm hl b q c (padding b c N)
    let V := reference m k b q c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    rowKernel k f (rotated f W V) (lift a) y x v u =
      if compatible (b^2) k x y u v then integrated m k b q (branch h T) a P r x y u v else 0 := by sorry

theorem live_at (b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (j : Fin m) (i : Word p) (hj : PulseRoute.slots (sheet x) j = some i)
    (hj' : PulseRoute.slots (sheet y) j = some i) (t : Point c) :
    factor b q F a x y j t = query m k b q F a (fun _ => t) u v i := by sorry

theorem active (b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (j : Fin m) (i : Word p) (hj : PulseRoute.slots (sheet x) j = some i)
    (hj' : PulseRoute.slots (sheet y) j = some i)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    mixed b q F a x y (array P r x) (array P r y) j = blend m k b q F a P r x.z y.z u v i := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Controls and visible keys on two different occupation words. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

def tags (x y : State p (4*(2*c)) m k) := labels x = labels y ∧ blocked (sheet x) = blocked (sheet y)

theorem stable {x y : State p (4*(2*c)) m k} (he : tags x y)
    (hq : (sheet x).q = (sheet y).q) :
    PulseRoute.slots (sheet x) = PulseRoute.slots (sheet y) := by sorry

theorem recorded_iff (b : ℕ) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : tags x y) (hz : blocked (sheet x) = false) :
    recorded b x = recorded b y ↔ agrees (b^2) k u v := by sorry

theorem visible_tags {x y : State p (4*(2*c)) m k}
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v) (hz : blocked (sheet y) = false)
    (he : compatible b k x.z y.z u v) :
    tags x y ∧ visible (sheet x) = visible (sheet y) := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical amplitudes vanish on every incompatible pair of occupation words. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

open PulseSparse (selected selected_iff key key_inj opened_rep visible_ok mem_support)

theorem empty_slot (x : State p (4*(2*c)) m k) (j : Fin m) :
    PulseRoute.slots (sheet x) j = none ↔ selected (sheet x) j = false := by sorry

theorem passive_agree (x y : State p (4*(2*c)) m k) (ht : tags x y)
    (hv : ∀ j, PulseRoute.slots (sheet x) j = none → values x j = values y j)
    (i : Word p) (ho : i ∉ occupied (sheet x).q)
    (j : Fin m) (hj : ((opened (sheet x)).2.1 j).1 = key i) :
    x.z i = y.z i := by sorry

theorem outside (x y : State p (4*(2*c)) m k) (ht : tags x y)
    (hv : ∀ j, PulseRoute.slots (sheet x) j = none → values x j = values y j)
    (i : Word p) (ho : i ∉ occupied (sheet x).q) :
    x.z i = y.z i := by sorry

theorem needed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (ht : tags x y) (hz : blocked (sheet y) = false) (hr : recorded b x = recorded b y)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (hne : ∏ j, mixed b q₀ (branch h T) a x y (array P r x) (array P r y) j ≠ 0) :
    compatible (b^2) k x.z y.z u v := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Aggregate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual grouped pulse, in the changed basis, has the sparse rotated kernel including all inactive labels. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

theorem aggregate (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (hz : blocked (sheet y) = false) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (he : compatible (b^2) k x.z y.z u v) :
    let F := branch h T
    (∏ j, mixed b q₀ F a x y (array P r x) (array P r y) j) =
      integrated m k b q₀ F a P r x.z y.z u v := by sorry

theorem transformed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    let d := padding b c N
    let E := fun (v : Bits s) (x : State p (4*(2*c)) m k) =>
      superpose (b^2) (trail m k b q₀ c d) v z x (array P r x)
    let U := engine s k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    (if tags x y then ⟪E v x,run U (E w y)⟫_ℂ else 0) =
      if v = w then rowKernel k h₀ (rotated h₀ W V) (lift a) y.z x.z t u else 0 := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Mirror
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A unitary change of local encoding that sends any unit vector to the negative of another. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mirror (a b : E) : E →ₗ[ℂ] E where
  toFun x := x - (⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ) • (a+b)
  map_add' x y := by rw [inner_add_right,add_div,add_smul]; abel
  map_smul' z x := by
    simp only [RingHom.id_apply,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

theorem mirror_apply (a b x : E) :
    mirror a b x = x - (⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ) • (a+b) := by sorry

theorem unit_vector {a : E} (h : ‖a‖ = 1) : ⟪a,a⟫_ℂ = 1 := by sorry

theorem combined {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪a+b,a+b⟫_ℂ = ⟪a+b,a⟫_ℂ + conj ⟪a+b,a⟫_ℂ := by sorry

theorem mirror_inner {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x y : E) :
    ⟪mirror a b x,mirror a b y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

theorem action {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : mirror a b a = -b := by sorry

variable [FiniteDimensional ℂ E]

def turn {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : E ≃ₗᵢ[ℂ] E :=
  ((mirror a b).isometryOfInner (mirror_inner ha hb)).toLinearIsometryEquiv rfl

theorem turn_apply {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    turn ha hb x = mirror a b x := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Mirror Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Off-diagonal control of the local change of encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem denominator {a b : E} (ha : ‖a‖ = 1) (hd : ‖b-a‖ ≤ 1) :
    1 ≤ ‖⟪a+b,a⟫_ℂ‖ := by sorry

theorem residual {a b : E} (ha : ‖a‖ = 1) (hd : ‖b-a‖ ≤ 1) (x : E) :
    ‖⟪a,x⟫_ℂ - ⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ‖ ≤ 2*‖b-a‖*‖x‖ := by sorry

theorem diagonal {a : E} (ha : ‖a‖ = 1) (x : E) :
    mirror a a x = x - ⟪a,x⟫_ℂ • (a+a) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Alignment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Near-identity unitary alignment. The bound is independent of the dimension and of all other columns. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

theorem turn_distance {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    ‖turn ha hb x - turn ha ha x‖ ≤ 5*‖b-a‖*‖x‖ := by sorry

def align {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :=
  (turn ha ha).symm.trans (turn ha hb)

theorem align_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    align ha hb a = b := by sorry

theorem align_distance {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    ‖align ha hb x - x‖ ≤ 5*‖b-a‖*‖x‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Axes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four centered transforms commute. The printed row-major order realizes the analytical Fourier convention. -/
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

theorem commute (hκ : 0 < κ) (i j : Axis 1 1) (x : Space (gridBits 1 1 κ)) :
    run (axisCircuit κ i) (run (axisCircuit κ j) x) =
      run (axisCircuit κ j) (run (axisCircuit κ i) x) := by sorry

theorem permuted (hκ : 0 < κ) {l r : List (Axis 1 1)} (h : l.Perm r)
    (x : Space (gridBits 1 1 κ)) :
    run (gridSequence κ l) x = run (gridSequence κ r) x := by sorry

def shape (κ : ℕ) := GridPrinter.rename (index 1 1) κ
def transform (κ : ℕ) (u : Bool) : Circuit (dim 1 1 * κ) :=
  if u then GridPrinter.bank (dim 1 1) κ else []

theorem transform_run (hκ : 0 < κ) (u : Bool) (x : Space (gridBits 1 1 κ)) :
    run (transform κ u) (transport (shape κ) x) =
      transport (shape κ) (run (PulseSparsePlace.fourier κ u) x) := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Grid Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical bit order of a vacuum-preparation array is the order of the sparse grid fields. -/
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

abbrev grid (κ : ℕ) := dim 1 1 * κ

theorem grid_width (κ : ℕ) : grid κ = bytes 1 κ := by sorry

theorem grid_axis (x : Word (4*κ)) (i : Fin (grid κ)) :
    digitBits x ((shape κ).symm i) =
    code (Connect.planes x) (Binary.Order.axes 1 κ (Fin.cast (grid_width κ) i)) := by sorry

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
