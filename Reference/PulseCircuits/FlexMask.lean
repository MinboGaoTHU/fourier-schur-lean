import Reference.PulseCircuits.FlexRequest

-- Pulse Slot Flex Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the physical masks and of their overflow fields can be
tested on the active word. Every position outside it is restored verbatim. -/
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

variable (c : Frame p 0 K k) (x y : Source p 0 k)

theorem masks :
    mask (separate (c.fill x)).2 = mask (separate (c.fill y)).2 ↔ mask x = mask y := by sorry

theorem same_asks (h : mask x = mask y) : asks (c.fill x) = asks (c.fill y) := by sorry

theorem kept : (separate (c.fill x)).1 = (separate (c.fill y)).1 := by sorry

theorem spills {q : Requests p m} (hu : Unique q) (B : ℕ) :
    spill B (Variable.slots q) (separate (c.fill x)).2 =
      spill B (Variable.slots q) (separate (c.fill y)).2 ↔ spill B q x = spill B q y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
