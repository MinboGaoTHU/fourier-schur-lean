import Reference.PulseCircuits.FlexSweep
import Reference.PulseCircuits.FlexMask

-- Pulse Slot Flex Passive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A nonzero compressed amplitude cannot change a passive oscillator,
even if it is the last nonzero entry at its address. -/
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

def wired (B : ℕ) (c : PulseSlot.Header τ) (q : PulseSparse.Frame p (4*κ) m K)
    (v x : Initial p 0 K) : Register p m K B κ τ :=
  pack (c,PulseRoute.header q,Variable.finish B (PulseRoute.slots q,x),v)

variable {c d : PulseSlot.Header τ} {q r : PulseSparse.Frame p (4*κ) m K}
    {v w x y : Initial p 0 K}

theorem keys_agree (ha : Agree (wired B c q v x) (wired B d r w y)) (t : Fin m) :
    ((opened q).2.1 t).1 = ((opened r).2.1 t).1 := by sorry

theorem passive_equal (ha : Agree (wired B c q v x) (wired B d r w y))
    (a : Word p) (ho : a ∉ PulseSparse.occupied q.q)
    (t : Fin m) (hk : ((opened q).2.1 t).1 = key a) : q.x a = r.x a := by sorry

theorem outside (ha : Agree (wired B c q v x) (wired B d r w y)) :
    ∀ a, a ∉ PulseSparse.occupied q.q → q.x a = r.x a := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
