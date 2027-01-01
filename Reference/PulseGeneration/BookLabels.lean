import Reference.PulseGeneration.BookGateUniform
import Reference.PulseGeneration.RouteSwitchMass
import Reference.PulseCircuits.FlexMask
import Reference.PulseCircuits.FlexWidth
import Reference.PulseCircuits.FlexLogical

-- Digital Pulse Edge TM Book Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the retained sorted addresses from the physical gap between the two stores. Together with the planes these recover all modes. -/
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

namespace Clock

def labels (x : State p (4*(2*c)) m k) := PulseSparse.keys (opened (sheet x)).2.1
def retained (x : State p (4*(2*c)) m k) :=
  let t := glue (m*(p+1)) (words (labels x)) (glue (m*digits c) (fun _ => false)
    (fun _ => blocked (sheet x)))
  glue (size m p (digits c)) t (fun _ => false)

theorem labels_preserved (x : State p (4*(2*c)) m k) :
    PulseSparse.keys (opened (sheet (prepared x))).2.1 = labels x := by sorry

theorem left_eq (x : State p (4*(2*c)) m k) :
    left x = GroupFlat.state (Feed.ports k p) (Feed.half m p (digits c))
      (Feed.work m k p (digits c)) (fun _ => false) (fun _ => false) (retained x) := by sorry

theorem label_eq {x y : State p (4*(2*c)) m k} (h : left x = left y) :
    labels x = labels y := by sorry

theorem recover {x y : State p (4*(2*c)) m k}
    (hl : left x = left y) (hm : matrix x = matrix y) (hq : (sheet x).q = (sheet y).q) :
    sheet x = sheet y := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Invariant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical equality of the retained controls is exactly equality of the sparse frame, routing history and external bystanders. -/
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

namespace Clock

open PulseSlot.Variable.Physical.Masked.Link (mask_source group_eq)
theorem asked {x y : Initial p 0 k}
    (h : PulseRoute.mask (source x) = PulseRoute.mask (source y)) :
    PulseSlot.Variable.Flex.asks x = PulseSlot.Variable.Flex.asks y := by sorry

theorem ask_eq (b : ℕ) {x y : State p (4*(2*c)) m k}
    (h : (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1 =
         (PulseRoute.bank (b^2) (keys y) (source y.data.1)).1) :
    (sheet x).q = (sheet y).q := by sorry

theorem left_ref (x : State p (4*(2*c)) m k) (y : State p (4*(2*c)) m k)
    (h : sheet x = sheet y) : left x = left y := by sorry

theorem same_iff (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k) :
    same b v w x y ↔ sheet x = sheet y ∧
      (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1 =
      (PulseRoute.bank (b^2) (keys y) (source y.data.1)).1 ∧ v = w := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Erase masked and spare coordinates from the overlap test and recover exactly the original-alphabet routing condition. -/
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

theorem active_project (a : Requests p m) (ha : PulseRoute.Unique a) (B : ℕ)
    (e : PulseSlot.Variable.Frame p 0 k l) (x y : Source p 0 l) :
    (PulseRoute.bank B (ActiveKeys.list a) (source (e.fill x))).1 =
      (PulseRoute.bank B (ActiveKeys.list a) (source (e.fill y))).1 ↔
      mask x = mask y ∧ spill B a x = spill B a y := by sorry

theorem project (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k)
    (e : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = e.fill u) (hy : y.data.1 = e.fill t) :
    same b v w x y ↔
      x.z = y.z ∧ v = w ∧ mask u = mask t ∧
        spill (b^2) (PulseRoute.slots (sheet x)) u = spill (b^2) (PulseRoute.slots (sheet x)) t := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Recursive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An actual matrix solver is plugged into the emitted cell. The trace also counts its backwards calls. -/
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

abbrev device (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :=
  pulse s k p b q c hm i (trigger T)

theorem installed (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :
    let U := device s k p b q c hm i T
    Trace (trigger T) U (m*q) ∧ Trace (dagger (trigger T)) (dagger U) (m*q) := by sorry

variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf

theorem device_issued :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (J₁ z+J₁ z)
    let U₁ := fun z => device (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fees
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact gate count decomposed into the NAND tables, retained clocks, routing, and m*q controlled calls. -/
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

def ordinary (m k p b q c : ℕ) :=
  Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) +
    2*(Feed.circuit m k p (digits c)).length

theorem engine_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    (engine s k p b q c hm i F).length =
      Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) + m*q*F.length := by sorry

theorem pulse_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    (pulse s k p b q c hm i F).length = ordinary m k p b q c + m*q*F.length := by sorry

theorem device_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :
    let V := device s k p b q c hm i T
    let x := ordinary m k p b q c
    let y := m*q*T.length
    V.length = x + m*q*(trigger T).length ∧
      x+16*y ≤ V.length ∧ V.length ≤ x+30*y ∧ (dagger V).length = V.length := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One polynomial in record width bounds the non-recursive part of the sparse step. -/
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

open Dispatch.Coordinate.Inline.Rates
open PulseGrid (loadAllowance shiftAllowance)
variable {R₁ : ℕ}

def toll {X : Type} [CommSemiring X] (R : X) :=
  routing R + 2*(R+R) + 2*Feed.toll R

def ledger : Polynomial ℕ := toll Polynomial.X
theorem ledger_eval (R : ℕ) : ledger.eval R = toll R := by sorry

theorem ordinary_le (hm : 0 < m) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁) (h₂ : widthN (k+m*b^2) ≤ R₁)
    (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁) (hd : digits c ≤ R₁) (hs : span c ≤ R₁) :
    ordinary m k p b q₀ c ≤ (k+m*b^2)*toll R₁ := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Explicit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete binary gate-list printer using the supplied in-place matrix expansion. No external circuit is passed. -/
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

abbrev built (s k p q c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (i : Fin n) :=
  device s k p b q c hm i (Deploy.table hb c)

variable {B₁ Q₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val))
include hs hn hm hk hp hb hq hc hm₁ hq₁ hi

theorem built_issued (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let T := fun z => Deploy.wires (hb₁ z) (C z)
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (T z+T z)
    let U₁ := fun z => built (S₀ z) (K z) (P z) (Q₁ z) (C z) (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical decomposition into fixed-width cells with both the word and the matrix taken from the expanded table. -/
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

abbrev widthAt (m k b q c N : ℕ) := Dispatch.frame k m k 0 b q c N

def component (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    Space (widthAt m k b q c N) :=
  ket (Dispatch.fields k b q N (keys x) (source x.data.1) (lift a) (matrix x) j)

theorem decompose (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) :
    sample b q N a x =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N)) (component b q N a x) := by sorry

def worker (m k b q c : ℕ) (F : Circuit (N+1)) : Circuit (widthAt m k b q c N) :=
  Dispatch.physicalRow k k m 0 b q c F

theorem parallel (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x : State p (4*(2*c)) m k) :
    run (batch m k b q c F) (sample b q N a x) =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N))
        (fun j => run (worker m k b q c F) (component b q N a x j)) := by sorry

def factor (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) :=
  ⟪component b q N a x j,run (worker m k b q c F) (component b q N a y j)⟫_ℂ

theorem product (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k) :
    ⟪sample b q N a x,run (batch m k b q c F) (sample b q N a y)⟫_ℂ =
      ∏ j, factor b q F a x y j := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible prefix-zero test. The diagnostic bit is the second temporary wire of the compiled NAND expression. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def check (n : ℕ) := someOf n (fun i => bit i)
theorem safe (h : n ≤ N) : Good N (check n) := by sorry

abbrev bytes (n N : ℕ) := flatWidth N 0 (check n).cost
theorem cost (n : ℕ) : (check n).cost = 1+5*n+1 := by sorry

abbrev fits (n N : ℕ) : N ≤ bytes n N := Nat.le_add_right _ _
theorem room (n N : ℕ) : N+1+1 ≤ bytes n N := by sorry

def detect (h : n ≤ N) : Circuit (bytes n N) := gate (safe h)
def flag (n : ℕ) (b : Bool) : Space N →ₗᵢ[ℂ] Space (bytes n N) :=
  (ReachPad (room n N)).comp ((slot (flat (N+1) 1) (fun _ => b)).comp
    (slot (flat N 1) (zeros _)))

theorem enabled (h : n ≤ N) (x : Bits n) :
    (check n).test (Packed.read (fun i : Fin N => if hi : i.val < n then x ⟨i,hi⟩ else false)) = true ↔
      x ≠ zeros n := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact action of the comparator, with the physical position of its flag verified. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

theorem flag_ket (n : ℕ) (b : Bool) (x : Bits N) :
    flag n b (ket x) = ket (join x (label (check n).cost b)) := by sorry

theorem run_detect (h : n ≤ N) (x : Bits n) :
    run (detect h) (ReachPad (h.trans (fits n N)) (ket x)) =
      flag n (decide (x ≠ zeros n)) (ReachPad h (ket x)) := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single existing controlled row call makes the extended program exactly inert on the all-zero input. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def insert (n : ℕ) (F : Circuit (N+1)) :=
  widen (room n N) (Guard.embedded (flat N 1) F)

def around (h : n ≤ N) (F : Circuit (N+1)) : Circuit (bytes n N) :=
  detect h ++ insert n F ++ dagger (detect h)

theorem toggle (hf : Controls D₁ F) (v : Bits 1) (x : Space N) :
    run F (slot (flat N 1) v x) =
      slot (flat N 1) v (if v 0 then run D₁ x else x) := by sorry

theorem selected (hf : Controls D₁ F) (n : ℕ) (x : Space N) (b : Bool) :
    run (insert n F) (flag n b x) =
      flag n b (if b then run D₁ x else x) := by sorry

theorem blank (h : n ≤ N) (hf : Controls D₁ F) :
    run (around h F) (ket (zeros _)) = ket (zeros _) := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separating the zero ray from the joint input preserves coherent references, including arbitrary superpositions of lengths. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def tail (x : Space n) := x - x (zeros n) • ket (zeros n)

theorem tail_zero (x : Space n) : tail x (zeros n) = 0 := by sorry

theorem positive (h : n ≤ N) (x : Space n) (hx : x (zeros n) = 0) :
    run (detect h) (ReachPad (h.trans (fits n N)) x) =
      flag n true (ReachPad h x) := by sorry

theorem positive_error (h : n ≤ N) (hf : Controls D₁ F) (x y : Space n)
    (hx : x (zeros n) = 0) (hy : y (zeros n) = 0) :
    let u := h.trans (fits n N)
    ‖run (around h F) (ReachPad u x) - ReachPad u y‖ =
      ‖run D₁ (ReachPad h x) - ReachPad h y‖ := by sorry

theorem error (h : n ≤ N) (hf : Controls D₁ F) (x y : Space n)
    (he : x (zeros n) = y (zeros n)) (hx : ‖x‖ = 1) {δ : ℝ}
    (ha : ‖run D₁ (ReachPad h x) - ReachPad h y‖ ≤ δ)
    (hb : ‖run D₁ (ket (zeros N)) - ket (zeros N)‖ ≤ δ) :
    let u := h.trans (fits n N)
    ‖run (around h F) (ReachPad u x) - ReachPad u y‖ ≤ 2*δ := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Ray
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The target preserves the amplitude of the all-zero address of the full tensor register. -/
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

namespace Idle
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

theorem vacuum (hb : 2 ≤ b) (x : TensorCall.Input l b p j) :
    exactInput hb x (zeros _) = exactOutput hb x (zeros _) := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From any tensor solver to one fixing the zero register exactly. The error increases by at most a factor four. -/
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

namespace Idle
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

def silent (h : n ≤ N) (T : Circuit N) :=
  around (h.trans (Nat.le_add_right N N)) (trigger T)

theorem exact_zero (h : n ≤ N) (T : Circuit N) :
    run (silent h T) (ket (zeros _)) = ket (zeros _) := by sorry

theorem exact_back (h : n ≤ N) (T : Circuit N) :
    run (dagger (silent h T)) (ket (zeros _)) = ket (zeros _) := by sorry

theorem silent_length (h : n ≤ N) (T : Circuit N) :
    let e := h.trans (Nat.le_add_right N N)
    (silent h T).length = 2*(detect e).length + (trigger T).length ∧
      (silent h T).length ≤ 2*(12*(1+5*n+1)+1) + 30*T.length := by sorry

theorem certified (hb : 2 ≤ b) {e : Fin n ≃ Fin (Guard.widthAt b j)} {h : n ≤ N} {T : Circuit N}
    (hs : Guard.Solves hb (physical_room e.symm h) (Binary.Order.logical e h T) ε) :
    let h' := (h.trans (Nat.le_add_right N N)).trans (fits n (N+N))
    Guard.Solves hb (physical_room e.symm h') (Binary.Order.logical e h' (silent h T)) (4*ε) := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The all-zero bypass and its exact conjugate are generated directly from length, width and the original gate printer. -/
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

namespace Idle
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

theorem location (i : Fin (N+1)) :
    (Guard.flagAt (flat N 1) (.inl i)).val = Guard.offset 0 N (N+1) i.val := by sorry

theorem print_test {α : Type} [EffectiveLibraryBits.Data α] {A : α → ℕ}
    (ha : Fast A) : Printable (fun z => check (A z)) := by sorry

variable {T₁ : ∀ z, Circuit (J z)}
theorem compiled (hn : Fast K) (hw : Fast J) (h : ∀ z, K z ≤ J z)
    (ht : Generation.Uniform parameters _ T₁) :
    let W₁ := fun z => bytes (K z) (J z+J z)
    let U₁ := fun z => silent (h z) (T₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Empty rows force a zero matrix independently of the grid digits. Repetitions then act as the identity exactly. -/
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

namespace Idle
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

theorem zero_matrix (b f : ℕ) (z : ℤ) (x : Arithmetic.Input r κ τ) (hx : x.1.1 = true) :
    Arithmetic.output b f z x = 0 := by sorry

theorem powers (q : ℕ) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N)) :
    run (copies T q) (ket (zeros N)) = ket (zeros N) := by sorry

theorem joins (b w : ℕ) :
    tagged (Binary.matrix (0 : Block b w)) (letterState b (ket (zeros _))) =
      ket (zeros (outSize b w)) := by sorry

theorem ready (q : ℕ) (P : Circuit h) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N))
    (hi : inSize r κ τ b ≤ h) (ho : Binary.source r κ τ + outSize b w ≤ h)
    (hw : outSize b w ≤ N) (x : Arithmetic.Input r κ τ)
    (hp : ∀ v : Space (letters b),
      run P (ReachPad hi (tagged (Binary.inlet x) v)) =
        ReachPad ho (tagged (Binary.inlet x)
          (tagged (Binary.matrix (0 : Block b w)) v))) :
    let C := Guard.machine (Binary.source r κ τ) q P T
    let e := hi.trans (Nat.le_max_left h (Binary.source r κ τ+N))
    let u := payloadState r κ τ b (tagged (code x) (ket (zeros _)))
    run C (ReachPad e u) = ReachPad e u := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The row guard, physical matrix loader and its inverse restore a dormant packet exactly. -/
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

namespace Idle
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

theorem machine (q : ℕ) (P : Circuit h) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N))
    (hi : inSize r κ τ b ≤ h) (ho : Binary.source r κ τ + outSize b w ≤ h)
    (hw : outSize b w ≤ N) (x : Arithmetic.Input r κ τ)
    (hp : ∀ v : Space (letters b),
      run P (ReachPad hi (tagged (Binary.inlet x) v)) =
        ReachPad ho (tagged (Binary.inlet x)
          (tagged (Binary.matrix (0 : Block b w)) v))) (hk : 0 < k) (hf : Controls T F)
    (d : Digit (k+b^2)) :
    let C := Guard.device k b (Binary.source r κ τ) q P F
    let e := Guard.port k b (hi.trans (Nat.le_max_left h (Binary.source r κ τ+N)))
    let u := tagged (off d) (payloadState r κ τ b (tagged (code x) (ket (zeros _))))
    run C (ReachPad e u) = ReachPad e u := by sorry

theorem base (q : ℕ) {f : ℕ} {z : ℤ} {P : Circuit h} {T : Circuit N}
    (ht : run T (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (f+τ+3) ≤ N) (hp : Computes r b κ τ f z P)
    (x : Arithmetic.Input r κ τ) (hx : x.1.1 = true) (hk : 0 < k) (hf : Controls T F)
    (d : Digit (k+b^2)) :
    let C := Guard.device k b (Binary.source r κ τ) q P F
    let e := enclosing k b (Binary.Order.payloadOrder r κ τ b)
    let u := tagged (off d) (tagged (code x) (ket (zeros (letters b))))
    ∃ h, run (Binary.Order.logical e h C) (ReachPad (physical_room e.symm h) u) =
      ReachPad (physical_room e.symm h) u := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A zero-length prepared slice is an arbitrary scalar multiple of one packet, including overflow-label zero amplitudes. -/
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

namespace Idle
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

theorem ray (hb : 2 ≤ b) (v : Tableaux.Word 0 b → ℂ) :
    TensorCall.fixedSrc hb (0 : Fin (b^2+1)) v =
      (∑ z, v z) • ket (zeros _) := by sorry

theorem source_ray (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Slice k d r κ τ) (hx : x.n = 0) :
    ∃ z : ℂ, x.target hr hb =
      z • tagged (off (0 : Digit (k+b^2))) (tagged (code x.control) (ket (zeros (letters b)))) := by sorry

theorem token_clear (hr : 0 < r) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hk : 0 < k)
    (hq : 0 < q₀) (hc : 0 < c) (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (x : Slice k d r (2*c) (ticks c)) (hx : x.actual) (he : x.n = 0) :
    let e := cellOrder k r b c
    let U := RowMove.Matrix.token coeff k r b q₀ c F
    ∃ h : RowMove.Matrix.inside k r b c ≤ RowMove.Matrix.extent k r b q₀ c N,
      ‖defect (Binary.Order.logical e h U) (physical_room e.symm h)
        (x.target hrb hb) (x.target hrb hb)‖ = 0 := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Worker
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The guarded physical worker leaves every unrequested row unchanged. This covers nonzero spectator matrices, not just vacuum. -/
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

namespace Idle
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

theorem parked (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (hj : PulseRoute.slots (sheet x) j = none) :
    run (worker m k b q₀ c F) (component b q₀ N a x j) = component b q₀ N a x j := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle API
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specializing the reversible zero-address bypass to the physical R_b interface. -/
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

namespace Idle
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

open Dispatch.Coordinate.Inline (Valid)

abbrev input (b c : ℕ) := outSize b (tensorCount c)

theorem input_fast (hb : Fast K) (hc : Fast C) :
    Fast (fun z => input (K z) (C z)) := by sorry

theorem valid (hb : 2 ≤ b) (h : input b c ≤ N) (T : Circuit N)
    (ht : Valid hb c T ε) : Valid hb c (silent h T) (4*ε) := by sorry

theorem trigger_blank (h : n ≤ N) (T : Circuit N) :
    run (Echo.twin (silent h T)) (ket (zeros _)) = ket (zeros _) := by sorry

theorem dormant (h : input b c ≤ N) (T : Circuit N)
    (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hj : PulseRoute.slots (sheet x) j = none) :
    let W := silent h T
    let v := component b q₀ (bytes (input b c) (N+N)+bytes (input b c) (N+N)) a x j
    run (worker m k b q₀ c (trigger W)) v = v := by sorry

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform placement of the actual sparse engine, after making its vacuum branch exact. -/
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

abbrev adapted (b c N : ℕ) := Idle.bytes (Idle.input b c) (N+N)
abbrev padding (b c N : ℕ) := adapted b c N + adapted b c N

def sparse (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N) :=
  device s k p b q c hm i (Idle.silent h T)

def direct (s k p q c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (i : Fin n) :=
  sparse s k p b q c hm i (Deploy.room hb c) (Deploy.table hb c)

variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf

theorem sparse_printed (h : ∀ z, Idle.input (B₁ z) (C z) ≤ J₁ z) :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z)
      (padding (B₁ z) (C z) (J₁ z))
    let U₁ := fun z => sparse (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (h z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

omit hj hf in
theorem direct_printed (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let T := fun z => Deploy.wires (hb₁ z) (C z)
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z)
      (padding (B₁ z) (C z) (T z))
    let U₁ := fun z => direct (S₀ z) (K z) (P z) (Q₁ z) (C z) (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Pay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The zero-address test is paid per *logical* tensor input, independently of the solver's scratch width. -/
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

open Binary.Order (letters_width outSize tensorCount)
variable {R₁ : ℕ}

def allowance {X : Type} [CommSemiring X] (R : X) :=
  60*(12*(2+5*(2*(7*R+8)+R+R))+1)

theorem ticket (hb : 2 ≤ b) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (hc : ticks c ≤ R₁) :
    60*(12*(1+5*Idle.input b c+1)+1) ≤ b^2*allowance R₁ := by sorry

theorem accounting (s : ℕ) (hm : 1 ≤ m) (i : Fin n) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hd : digits c ≤ R₁) (hs : span c ≤ R₁)
    (h : Idle.input b c ≤ N) (T : Circuit N) :
    let V := sparse s k p b q₀ c hm i h T
    let U := trigger (Idle.silent h T)
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) ∧
      (dagger V).length = V.length := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reading a marked group gives precisely the address-based logical packet in the paper, with real occupation and retained clock fields. -/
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

abbrev Line (m k b c : ℕ) := RowBits (widthN (k+m)) (b^2) (2*c) (ticks c)

def line (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) : Line m k b c :=
  Dispatch.entry b (keys x) (source x.data.1) (lift a) (matrix x) j

theorem read_back (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    line b a x j = PulseSparsePlace.read j (PulseSlot.Variable.Flex.wired (b^2) (lift a) (sheet x) x.data.2 x.data.1) := by sorry

theorem live_line (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) (hx : x.data.1 = f.fill u)
    (j : Fin m) (t : Word p) (hj : PulseRoute.slots (sheet x) j = some t) :
    line b a x j = PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a) x.z u t := by sorry

theorem restored (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    restoredRow k k m 0 b q c N (component b q N a x j) =
      ReachPad (fit k k m 0 b q c N) (ket (code (line b a x j))) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clean coefficient of an actually executed physical cell is exactly its coefficient in the domain-level row convention. -/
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

abbrev localRun (m k b q c : ℕ) (F : Circuit (N+1)) := Dispatch.logicalRow k k m 0 b q c F

theorem physical (b q : ℕ) (F : Circuit (N+1)) (x : Space (widthAt m k b q c N)) :
    restoredRow k k m 0 b q c N (run (worker m k b q c F) x) =
      run (localRun m k b q c F) (restoredRow k k m 0 b q c N x) := by sorry

theorem entry (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) :
    factor b q F a x y j = PulseSparseBridge.entry
      (fit k k m 0 b q c N) (localRun m k b q c F) (line b a y j) (line b a x j) := by sorry

def query (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c) (z : Modes p (4*(2*c)))
    (x y : Source p 0 l) (t : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a) z
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V y t) (V x t)

theorem queried (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : sheet x = sheet y) (j : Fin m) (t : Word p)
    (hj : PulseRoute.slots (sheet x) j = some t) :
    factor b q F a x y j = query m k b q F a x.z u v t := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The stable sparse expansion visits each occupied address exactly once and pays unit coefficients on all dormant rows. -/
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

open PulseSparse (occupied)
theorem product_slots (z : PulseSparse.Frame p b m k) (hz : blocked z = false)
    (f : Fin m → ℂ) (g : Word p → ℂ)
    (ha : ∀ j t, PulseRoute.slots z j = some t → f j = g t)
    (hn : ∀ j, PulseRoute.slots z j = none → f j = 1) :
    ∏ j, f j = ∏ t ∈ occupied z.q, g t := by sorry

theorem equal_parked (b q N : ℕ) (a : Header c) (x y : State p (4*(2*c)) m k)
    (he : sheet x = sheet y) (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) :
    component b q N a x j = component b q N a y j := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every non-bypassed physical row contributes its exact clean logical coefficient. All other factors are one. -/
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

def branch (h : Idle.input b c ≤ N) (T : Circuit N) := trigger (Idle.silent h T)

theorem drop_parked (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (he : sheet x = sheet y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) :
    factor b q₀ (branch h T) a x y j = 1 := by sorry

theorem factors (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : sheet x = sheet y) (hz : blocked (sheet x) = false) :
    let w := padding b c N
    let F := branch h T
    ⟪sample b q₀ w a x,run (batch m k b q₀ c F) (sample b q₀ w a y)⟫_ℂ =
      ∏ t ∈ occupied (request k u), query m k b q₀ F a x.z u v t := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The only retained controls are the dormant matrix coordinate, spectator register, group mask, and saved overflowing letters. -/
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

open PulseSparseBridge (saved saved_eq)
open PulseRoute (mask spill)

def agrees (B k : ℕ) (u t : Source p 0 l) :=
  mask u = mask t ∧ PulseSparseBridge.saved B (request k u) u = PulseSparseBridge.saved B (request k u) t

theorem read_saved (B : ℕ) (x : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) (hx : x.data.1 = f.fill u)
    (hz : blocked (sheet x) = false) (t : Source p 0 l) :
    spill B (PulseRoute.slots (sheet x)) t = PulseSparseBridge.saved B (request k u) t := by sorry

theorem project_saved (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t)
    (hz : blocked (sheet x) = false) :
    same b v w x y ↔ x.z = y.z ∧ v = w ∧ agrees (b^2) k u t := by sorry

theorem coefficient (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) :
    ⟪startAt b q N v z x,run (pulse s k p b q c hm i F) (startAt b q N w z y)⟫_ℂ =
      if same b v w x y then
        ⟪sample b q N a x,run (batch m k b q c F) (sample b q N a y)⟫_ℂ else 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full sparse clean kernel on a variable-length masked word, with an explicit proof of identity in the overflow branch. -/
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

def kernel (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (z : Modes p (4*(2*c))) (u t : Source p 0 l) : ℂ :=
  ∏ r ∈ occupied (request k u), query m k b q (branch h T) a z u t r

theorem sparse_entry (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet x) = false) :
    let E := fun (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) => startAt b q₀ (padding b c N) v z x
    let U := sparse s k p b q₀ c hm i h T
    ⟪E v z x,run U (E w z y)⟫_ℂ =
      if x.z = y.z ∧ v = w ∧ agrees (b^2) k u t then kernel m k b q₀ h T a x.z u t else 0 := by sorry

theorem bypass (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x : State p (4*(2*c)) m k) (he : blocked (sheet x) = true) :
    let E := startAt b q₀ (padding b c N) v z x
    run (sparse s k p b q₀ c hm i h T) E = E := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reference-only permutation visiting a fresh scratch block at each logical address. This permutation is not charged to the parallel hardware. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

theorem scripted (e : Equiv.Perm (Fin n)) :
    ∃ U : Circuit n, ∀ x : Bits n, run U (ket x) = ket (x ∘ e) := by sorry

def roll (d w : ℕ) : Equiv.Perm (Fin (d+w)) :=
  ((finCongr (Nat.add_comm w d)).symm.trans (flat w d).symm).trans (GridFlagAux.turn (flat d w))

theorem rolled (x : Bits d) (y : Bits w) :
    join x y ∘ roll d w = tailBits (Nat.add_comm w d) y x := by sorry

def spin (d w : ℕ) := Classical.choose (scripted (roll d w))
theorem spin_ket (x : Bits d) (y : Bits w) :
    run (spin d w) (ket (join x y)) = ket (tailBits (Nat.add_comm w d) y x) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Workspace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reserve adjacent scratch blocks and rotate after every logical row. The next row then sees the next untouched block. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

def layout (n d w : ℕ) : Layout (n+(d+w)) (n+d) w :=
  (flat (n+d) w).trans (finCongr (Nat.add_assoc n d w))

theorem packing (x : Bits n) (a : Bits d) (s : Bits w) :
    slot (layout n d w) s (ket (join x a)) = ket (join x (join a s)) := by sorry

theorem moved (x : Bits n) (a : Bits d) (s : Bits w) :
    run (beside n (spin d w)) (ket (join x (join a s))) =
      ket (join x (tailBits (Nat.add_comm w d) s a)) := by sorry

def fresh (w : ℕ) (U : Circuit (n+d)) :=
  place (layout n d w) U ++ beside n (spin d w)

theorem element (U : Circuit (n+d)) (x y : Bits n) (a b : Bits d) (s t : Bits w) :
    run (fresh w U) (ket (join x (join a s))) (join y (tailBits (Nat.add_comm w d) t b)) =
      if t = s then run U (ket (join x a)) (join y b) else 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit scratch length for the ordered logical transfer. Its zero-initialized coefficient agrees with the original recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

noncomputable def chain (h : n+d = N) (U : Circuit N) : List (Bits n × Bits n) → Bits d → ℂ
  | [],s => if zeros d = s then 1 else 0
  | (x,y)::ts,s => ∑ t, run U (ket (tailBits h x s)) (tailBits h y t) * chain h U ts t

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

abbrev size (S R : Type) [Encoding S] [Encoding R] := BitCircuit.width (S × R)

def wires (v : (S × R) × (S × R)) : Bits (size S R) × Bits (size S R) :=
  (code v.1,code v.2)

theorem chain_exact (h : size S R ≤ N) (U : Circuit N) (xs : List ((S × R) × (S × R))) :
    ∀ s, transfer h U xs s (zeros _) =
      chain (Nat.add_sub_of_le h) U (xs.map wires) s := by sorry

theorem follows (h : size S R ≤ N) (u : size S R + d = N)
    (U : Circuit N) (xs : List ((S × R) × (S × R))) :
    transfer h U xs (zeros _) (zeros _) = chain u U (xs.map wires) (zeros _) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The unspent prefix stays blank under one move. Projecting the final scratch to zero forces each used scratch block to be zero. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

def clear (r : ℕ) (s : Bits N) := ∀ i : Fin N, i.val < r → s i = false

theorem first (k : ℕ) (a : Bits d) (z : Bits w) (hc : clear ((k+1)*d) (join a z)) :
    a = zeros d := by sorry

theorem next (k : ℕ) (a b : Bits d) (z : Bits w) (hk : k*d ≤ w)
    (hc : clear ((k+1)*d) (join a z)) :
    clear (k*d) (tailBits (Nat.add_comm w d) z b) := by sorry

theorem zero_join (a : Bits d) (z : Bits w) :
    zeros (d+w) = join a z ↔ a = zeros d ∧ z = zeros w := by sorry

theorem zero_tail (h : d+w=N) (a : Bits d) (z : Bits w) :
    zeros N = tailBits h a z ↔ a = zeros d ∧ z = zeros w := by sorry

theorem endpoint (U : Circuit (n+d)) (x y : Bits n) (z : Bits w) :
    run (fresh w U) (ket (join x (join (zeros d) z))) (join y (zeros _)) =
      if z = zeros w then run U (ket (join x (zeros d))) (join y (zeros d)) else 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Induction over the address list collapses the full dirty-scratch sum to a product of clean coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

def single (U : Circuit (n+d)) (p : Bits n × Bits n) :=
  run U (ket (join p.1 (zeros d))) (join p.2 (zeros d))

theorem step (U : Circuit (n+d)) (x y : Bits n) (k : ℕ) (hk : k*d ≤ w)
    (a : Bits d) (z : Bits w) (hc : clear ((k+1)*d) (join a z))
    (f : Bits (d+w) → ℂ) (u : ℂ) (hf : ∀ t, clear (k*d) t → f t = if zeros _ = t then u else 0) :
    ∑ t, run (fresh w U) (ket (join x (join a z))) (join y t) * f t =
      if zeros _ = join a z then single U (x,y) * u else 0 := by sorry

theorem split_chain (U : Circuit (n+d)) (xs : List (Bits n × Bits n)) (h : xs.length*d ≤ w) :
    ∀ s, clear (xs.length*d) s →
      chain (d:=d+w) rfl (fresh w U) xs s =
        if zeros _ = s then (xs.map (single U)).prod else 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reference scratch rotation preserves all clean row errors and all clean matrix coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

open PulseSparseBridge (coeff defect_square)
open PulseCompact (defect)

theorem clean_entry (U : Circuit (n+d)) (x y : Bits n) :
    coeff (Nat.le_add_right n d) U (ket x) (ket y) = single U (x,y) := by sorry

theorem clean_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Bits n) :
    coeff (Nat.le_add_right n (d+w)) (fresh w U) (ket x) (ket y) =
      coeff (Nat.le_add_right n d) U (ket x) (ket y) := by sorry

theorem all_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Space n) :
    coeff (Nat.le_add_right n (d+w)) (fresh w U) x y = coeff (Nat.le_add_right n d) U x y := by sorry

theorem error_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Space n) :
    ‖defect (fresh w U) (Nat.le_add_right n (d+w)) x y‖ =
      ‖defect U (Nat.le_add_right n d) x y‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Reference List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A bounded-length list of logical address pairs has exactly the clean coefficient product of the uniform parallel circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

open PulseSparseBridge (coeff defect_square)
open PulseCompact (defect)

def stream (h : n+d=N) (m : ℕ) (U : Circuit N) : Circuit (n+(d+m*d)) :=
  fresh (m*d) (show Circuit (n+d) from h.symm ▸ U)

theorem stream_error (h : n ≤ N) (u : n+d=N) (m : ℕ) (U : Circuit N) (x y : Space n) :
    ‖defect (stream u m U) (Nat.le_add_right n (d+m*d)) x y‖ =
      ‖defect U h x y‖ := by sorry

theorem stream_entry (h : size S R ≤ N) (u : size S R+d=N) (m : ℕ) (U : Circuit N)
    (x y : S × R) :
    PulseSparseBridge.entry (Nat.le_add_right (size S R) (d+m*d)) (stream u m U) x y = PulseSparseBridge.entry h U x y := by sorry

theorem stream_product (h : size S R ≤ N) (u : size S R+d=N) (m : ℕ) (U : Circuit N)
    (xs : List ((S × R) × (S × R))) (hl : xs.length ≤ m) :
    transfer (Nat.le_add_right (size S R) (d+m*d)) (stream u m U) xs (zeros _) (zeros _) =
      (xs.map (fun i => PulseSparseBridge.entry h U i.1 i.2)).prod := by sorry

abbrev amount (m n N : ℕ) := (N-n)+m*(N-n)
abbrev row (m : ℕ) (h : n ≤ N) (U : Circuit N) :=
  stream (Nat.add_sub_of_le h) m U

theorem clean (m : ℕ) (h : size S R ≤ N) (U : Circuit N) (xs : List ((S × R) × (S × R)))
    (hl : xs.length ≤ m) :
    transfer (Nat.le_add_right (size S R) (amount m (size S R) N)) (row m h U)
      xs (zeros _) (zeros _) = (xs.map (fun i => PulseSparseBridge.entry h U i.1 i.2)).prod := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Bridge Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single logical reference width works for all legal masks. The clean row coefficients remain unchanged. -/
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

open Reference (amount)

abbrev rowWidth (m k b c : ℕ) := PulseSparsePlace.rowWidth k m (b^2) (2*c) (ticks c)
abbrev auxWidth (m k b q c N : ℕ) :=
  rowWidth m k b c + amount m (rowWidth m k b c) (widthAt m k b q c N)

abbrev rowBound (m k b q c N : ℕ) : rowWidth m k b c ≤ auxWidth m k b q c N :=
  Nat.le_add_right _ _

abbrev refBound (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q c N : ℕ) :
    PulseSparsePlace.rowWidth l (referenceSize k m) (b^2) (2*c) (ticks c) ≤ auxWidth m k b q c N :=
  row_bound (shared hk hm hl).symm (rowBound m k b q c N)

def reference (m k b q c : ℕ) (F : Circuit (N+1)) : Circuit (auxWidth m k b q c N) :=
  Reference.row m (fit k k m 0 b q c N) (localRun m k b q c F)

theorem off_diagonal (m k b q c : ℕ) (F : Circuit (N+1)) :
    PulseSlot.noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c))
      (R:=PulseRoutePlace.DataRow 0 k m (b^2)) (fit k k m 0 b q c N)
      (localRun m k b q c F) := by sorry

theorem reference_clean (m k b q c : ℕ) (F : Circuit (N+1))
    (ts : List (Line m k b c × Line m k b c)) (hl : ts.length ≤ m) :
    PulseSparseBridge.transfer (rowBound m k b q c N) (reference m k b q c F) ts (zeros _) (zeros _) =
      (ts.map (fun i => PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F)
        i.1 i.2)).prod := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Canonical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resolving the chronological address traversal as the physical product over occupied keys. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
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

def atom (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a)
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V z t i) (V w u i)

theorem canonical (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header c) (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) (lift a) z w t u =
      if Compatible (b^2) (request k t) z w t u then
        ∏ i ∈ occupied (request k t), atom m k b q F a z w t u i else 0 := by sorry

theorem isolated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) (h : z i ≠ w i) :
    atom m k b q F a z w t u i = 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
