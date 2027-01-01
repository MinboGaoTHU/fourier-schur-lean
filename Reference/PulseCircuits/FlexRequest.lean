import Reference.PulseCircuits.Masks
import Reference.SparsePulses.Resources
import Reference.PulseCircuits.Run

-- Pulse Slot Flex Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Masked sparse addresses. Repeated active groups are combined, and even
a nonzero spare letter at an inactive position makes no request. -/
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

open PulseSparse (request codeQ mux constant)

def asks (x : Initial p 0 K) : Requests p K :=
  fun i => if x.1 i then some (outer (x.2 i)) else none

theorem asks_cost (p K : ℕ) :
    From (fun v : Initial p 0 K => v) (fun v => codeQ (asks v)) (K*(2+5*(p+1))) := by sorry

theorem exists_site (s : Bits K) (i : Fin K) (hi : s i = true) :
    ∃ j, (occupied s).orderEmbOfFin rfl j = i := by sorry

theorem requested (c : Frame p 0 K k) (x : Source p 0 k) :
    PulseSparse.occupied (asks (c.fill x)) = PulseSparse.occupied (request K x) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Open
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible opening and compression on a masked word, with the
other word carried as a coherent spectator. -/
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

structure State (p u m K : ℕ) where
  z : Modes p u
  data : Initial p 0 K × Initial p 0 K
  bound : (support z).card ≤ m

def sheet (v : State p u m K) : PulseSparse.Frame p u m K :=
  ⟨v.z,asks v.data.1,v.bound⟩

abbrev Compressed (p u m K : ℕ) :=
  PulseSparse.Table p u m × Initial p 0 K × Initial p 0 K

def base (v : State p u m K) : Compressed p u m K :=
  (rows m v.z (support v.z),v.data)

def active (v : State p u m K) := (PulseRoute.header (sheet v),v.data)

def access (p u m K : ℕ) := K*(2+5*(p+1)) + PulseSparse.forwardCost p u m K + selectCost p m K

theorem activate (p u m K : ℕ) :
    From (base (p:=p) (u:=u) (m:=m) (K:=K)) active (access p u m K) := by sorry

theorem close (p u m K : ℕ) :
    From (active (p:=p) (u:=u) (m:=m) (K:=K)) base (PulseSparse.compressCost p u m) := by sorry

def laneCost (p m : ℕ) := m*(2+5*(p+2))

theorem lanes (p u m K : ℕ) :
    From (PulseRoute.header (p:=p) (u:=u) (m:=m) (K:=K))
      (fun z => codeQ (Variable.slots (PulseRoute.slots z))) (laneCost p m) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
