import FourierSchur.PulseCircuits.FlexPassive

-- Pulse Slot Flex Agree
section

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
    (Variable.finish B (q,x)).2.2 t = (0,fun _ => 0) := by
  have hn : Variable.slots q t = none := by simp [Variable.slots,h]
  exact Prod.ext (length_zero _ _ _ hn) (funext (fun j => bank_none _ _ _ hn j))

theorem frame_iff (B : ℕ) (c : PulseSlot.Header τ) (z w : PulseSparse.Frame p (4*κ) m K)
    (v v' : Initial p 0 K) (f : Frame p 0 K k) (x y : Source p 0 k) (hz : blocked z = false)
    (hq : mask x = mask y → z.q = w.q) :
    Agree (wired B c z v (f.fill x)) (wired B c w v' (f.fill y)) ↔
      v = v' ∧ Compatible B z.q z.x w.x x y := by
  let u := (separate (f.fill x)).2
  let r := (separate (f.fill y)).2
  constructor
  · intro ha
    have ho := outside ha
    have hm : mask x = mask y := (masks f x y).mp
      (funext fun i => congrArg (fun a => (a.2.2.2 i).1) ha.1)
    have hq' := hq hm
    obtain ⟨hw,_,_,hr⟩ := slots_stable hq' hz ho
    refine ⟨congrArg (fun a => a.2.1.1) ha.1,ho,hm,?_⟩
    have he : spill B (Variable.slots (PulseRoute.slots z)) u =
        spill B (Variable.slots (PulseRoute.slots w)) r :=
      funext fun i => congrArg (fun a => (a.2.2.2 i).2.2) ha.1
    rw [← hr] at he
    have h := (spills f x y (PulseRoute.slots_unique z) B).mp he
    rw [saved_eq _ _ hz,hr,saved_eq _ _ hw,← hq'] at h
    exact h
  · rintro ⟨rfl,ho,hm,hs⟩
    have hq' := hq hm
    obtain ⟨hw,hv,hf,hr⟩ := slots_stable hq' hz ho
    have ht : mask u = mask r := (masks f x y).mpr hm
    have hp := (mask_congr B (Variable.slots (PulseRoute.slots z)) ht).1
    have hb : spill B (Variable.slots (PulseRoute.slots z)) u =
        spill B (Variable.slots (PulseRoute.slots z)) r := by
      apply (spills f x y (PulseRoute.slots_unique z) B).mpr
      rw [saved_eq _ _ hz,hr,saved_eq _ _ hw,← hq',hs]
    refine ⟨Prod.ext (Prod.ext hf (Prod.ext rfl (Prod.ext (hz.trans hw.symm) (opened_keys hv))))
      (Prod.ext (Prod.ext rfl (kept f x y)) ?_),?_⟩
    · change (bank B (Variable.slots (PulseRoute.slots z)) u).1 =
        (bank B (Variable.slots (PulseRoute.slots w)) r).1
      rw [← hr]
      simp only [bank,hp,ht,hb]
    · intro t ht
      change selected z t = false at ht
      have h₁ : PulseRoute.slots z t = none := by simp [PulseRoute.slots,ht]
      have h₂ : PulseRoute.slots w t = none := by rw [← hr,h₁]
      refine Prod.ext (congrArg (signal c) (congrArg Prod.snd (passive_rows hz hv ho t ht))) ?_
      exact (empty B _ _ _ h₁).trans (empty B _ _ _ h₂).symm

end FourierSchur.PulseSlot.Variable.Flex

end
end
