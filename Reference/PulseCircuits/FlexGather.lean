import Reference.PulseCircuits.FlexRequest
import Reference.SparsePulses.PlaceProgram

-- Pulse Slot Flex Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Opening and gathering all rows uses two batched joins. No
enumeration over effective word lengths is involved. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparse (opened selected stored blocked selectCost codeQ mux constant)

abbrev Staged (p u m K B : ℕ) :=
  PulseRoute.Header p u m × Variable.Out p 0 K m B × Initial p 0 K

def task (z : State p u m K) : Job p 0 K m := (PulseRoute.slots (sheet z),z.data.1)
def gathered (B : ℕ) (z : State p u m K) : Staged p u m K B :=
  (PulseRoute.header (sheet z),Variable.finish B (task z),z.data.2)

def gatheringCost (p u m K B : ℕ) :=
  access p u m K + (laneCost p m + (preCost p 0 K + forwardCost (p+1) 0 K m B))

def restoreCost (p u m K B : ℕ) :=
  reverseCost (p+1) 0 K m B + postCost p 0 K + PulseSparse.compressCost p u m

theorem gather (p u m K B : ℕ) :
    From (base (p:=p) (u:=u) (m:=m) (K:=K)) (gathered B) (gatheringCost p u m K B) := by sorry

theorem restore (p u m K B : ℕ) :
    From (gathered (p:=p) (u:=u) (m:=m) (K:=K) B) base (restoreCost p u m K B) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four mode digits move into the row operation. All other data
stays on the spectator wires, including the complement of both masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparsePlace (Context Live signal read_signal read_recover recover_signal)
open PulseRoutePlace (Meta DataRow)

abbrev Rest (p K : ℕ) := Initial p 0 K × Initial p 0 K
abbrev Prepared (p m K B κ τ : ℕ) :=
  PulseSlot.Header τ × Staged p (4*κ) m K B

abbrev Register (p m K B κ τ : ℕ) :=
  Live (Context p m τ) (Signals 1 κ τ) (Rest p K)
    (Meta (p+1) 0 K m) (DataRow 0 K m B) m

def pack (x : Prepared p m K B κ τ) : Register p m K B κ τ :=
  (((x.2.1.2,x.1,x.2.1.1.1,fun i => (x.2.1.1.2 i).1),
     fun i => signal x.1 (x.2.1.1.2 i).2),
    (x.2.2.2,x.2.2.1.1),x.2.2.1.2)

theorem load (p m K B κ τ : ℕ) :
    From (fun x : Prepared p m K B κ τ => x) pack 0 := by sorry

theorem unload (p m K B κ τ : ℕ) :
    From (pack (p:=p) (m:=m) (K:=K) (B:=B) (κ:=κ) (τ:=τ)) (fun x => x) 0 := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
