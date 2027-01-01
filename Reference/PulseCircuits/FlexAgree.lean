import Reference.PulseCircuits.FlexPassive

-- Pulse Slot Flex Agree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Characterization of all untouched wires on the masked physical sheet. -/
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

open PulseSparse (opened selected blocked selected_iff key_inj opened_rep visible_ok mem_support)
open PulseSparseBridge (Agree Compatible saved saved_eq passive_rows opened_keys)
open PulseSparsePlace (read signal recover_signal)

theorem empty (B : ℕ) (q : Requests p m) (x : Initial p 0 K) (t : Fin m) (h : q t = none) :
    (Variable.finish B (q,x)).2.2 t = (0,fun _ => 0) := by sorry

theorem frame_iff (B : ℕ) (c : PulseSlot.Header τ) (z w : PulseSparse.Frame p (4*κ) m K)
    (v v' : Initial p 0 K) (f : Frame p 0 K k) (x y : Source p 0 k) (hz : blocked z = false)
    (hq : mask x = mask y → z.q = w.q) :
    Agree (wired B c z v (f.fill x)) (wired B c w v' (f.fill y)) ↔
      v = v' ∧ Compatible B z.q z.x w.x x y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
