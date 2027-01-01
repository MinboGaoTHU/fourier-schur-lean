import FourierSchur.PulseCircuits.FlexSweep
import FourierSchur.PulseCircuits.FlexMask

-- Pulse Slot Flex Passive
section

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
    ((opened q).2.1 t).1 = ((opened r).2.1 t).1 :=
  congrFun (congrArg (fun z => z.1.2.2.2) ha.1) t

theorem passive_equal (ha : Agree (wired B c q v x) (wired B d r w y))
    (a : Word p) (ho : a ∉ PulseSparse.occupied q.q)
    (t : Fin m) (hk : ((opened q).2.1 t).1 = key a) : q.x a = r.x a := by
  have ht : selected q t = false := by
    by_contra! he
    obtain ⟨_,b,hb,hk'⟩ := (selected_iff _ _).mp (Bool.eq_true_of_not_eq_false he)
    exact ho (key_inj (hk'.symm.trans hk) ▸ hb)
  have ht' := (keys_agree ha t).symm.trans hk
  have hz : signal c ((opened q).2.1 t).2 = signal d ((opened r).2.1 t).2 :=
    congrArg Prod.fst (ha.2 t ht)
  have hh := congrArg PulseSparsePlace.recover hz
  rwa [recover_signal,recover_signal,((opened_rep q).value t a hk).2,
    ((opened_rep r).value t a ht').2] at hh

theorem outside (ha : Agree (wired B c q v x) (wired B d r w y)) :
    ∀ a, a ∉ PulseSparse.occupied q.q → q.x a = r.x a := by
  intro a ho
  by_cases hq : q.x a = 0
  · by_cases hr : r.x a = 0
    · exact hq.trans hr.symm
    obtain ⟨t,ht⟩ := (opened_rep r).hit a ((visible_ok r).1 ((mem_support _ _).mpr hr))
    exact passive_equal ha a ho t ((keys_agree ha t).trans (congrArg Prod.fst ht))
  · obtain ⟨t,ht⟩ := (opened_rep q).hit a ((visible_ok q).1 ((mem_support _ _).mpr hq))
    exact passive_equal ha a ho t (congrArg Prod.fst ht)

end FourierSchur.PulseSlot.Variable.Flex

end
end
