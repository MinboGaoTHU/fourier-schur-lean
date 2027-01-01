import FourierSchur.PulseCircuits.FlexRequest

-- Pulse Slot Flex Mask
section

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
    mask (separate (c.fill x)).2 = mask (separate (c.fill y)).2 ↔ mask x = mask y := by
  cases c with
  | sites s z =>
    let e := (occupied s).orderEmbOfFin rfl
    let u := tag s (live s z x)
    let v := tag s (live s z y)
    have hx : Tracks e x u := live_tracks s z x
    have hy : Tracks e y v := live_tracks s z y
    change mask u = mask v ↔ _
    constructor
    · intro h
      funext i
      apply PulseSparse.key_inj
      rw [← hx.mask_eq,← hy.mask_eq,h]
    · intro h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [hx.mask_eq,hy.mask_eq,h]
      simp only [mask,hx.2 _ hi,hy.2 _ hi]

theorem same_asks (h : mask x = mask y) : asks (c.fill x) = asks (c.fill y) := by
  have hm := (masks c x y).mpr h
  cases c with
  | sites s z =>
    funext i
    have hi := congrFun hm i
    change mask (tag s (live s z x)) i = mask (tag s (live s z y)) i at hi
    simp only [asks,Frame.fill]
    by_cases hs : s i = true
    · simp only [mask,tag,hs,if_true,lit,outer_letters] at hi
      simp only [hs,if_true,PulseSparse.key_inj hi]
    simp [hs]

theorem kept : (separate (c.fill x)).1 = (separate (c.fill y)).1 := by
  cases c with
  | sites s z => exact Prod.ext rfl (live_keep s z x y)

theorem spills {q : Requests p m} (hu : Unique q) (B : ℕ) :
    spill B (Variable.slots q) (separate (c.fill x)).2 =
      spill B (Variable.slots q) (separate (c.fill y)).2 ↔ spill B q x = spill B q y := by
  cases c with
  | sites s z =>
    let e := (occupied s).orderEmbOfFin rfl
    let u := tag s (live s z x)
    let v := tag s (live s z y)
    have hx : Tracks e x u := live_tracks s z x
    have hy : Tracks e y v := live_tracks s z y
    change spill B (Variable.slots q) u = spill B (Variable.slots q) v ↔ _
    constructor
    · intro h
      funext i
      rw [← hx.spill_eq hu,← hy.spill_eq hu,h]
    · intro h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [hx.spill_eq hu,hy.spill_eq hu,h]
      rw [(hx.idle q _ hi B).2,(hy.idle q _ hi B).2]

end FourierSchur.PulseSlot.Variable.Flex

end
end
