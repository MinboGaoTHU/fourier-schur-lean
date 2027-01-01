import FourierSchur.PulseCircuits.Masks
import FourierSchur.SparsePulses.Resources
import FourierSchur.PulseCircuits.Run

-- Pulse Slot Flex Request
section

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
    From (fun v : Initial p 0 K => v) (fun v => codeQ (asks v)) (K*(2+5*(p+1))) := by
  let a := fun v : Initial p 0 K => v
  have h := From.self a
  apply From.tab
  intro i
  have g := mux (h.fst.get i) ((h.snd.get i).map (PulseSparse.group_cost p)) (constant a (stop p))
  rw [SortedJoin.width_word] at g
  refine SparseLookup.from_eq (g.weaken (by omega)) ?_
  intro v
  simp only [asks,codeQ]
  split <;> rfl

theorem exists_site (s : Bits K) (i : Fin K) (hi : s i = true) :
    ∃ j, (occupied s).orderEmbOfFin rfl j = i := by
  have h : i ∈ occupied s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  change i ∈ Set.range ((occupied s).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact h

theorem requested (c : Frame p 0 K k) (x : Source p 0 k) :
    PulseSparse.occupied (asks (c.fill x)) = PulseSparse.occupied (request K x) := by
  have hk := c.le
  cases c with
  | sites s z =>
    ext a
    rw [PulseSparse.mem_occupied,PulseSparse.mem_occupied]
    have he := live_at s z x
    constructor
    · rintro ⟨i,hi⟩
      change (if s i then some (outer (live s z x i)) else none) = some a at hi
      split at hi
      next h =>
        obtain ⟨j,rfl⟩ := exists_site s i h
        refine ⟨⟨j.val,j.isLt.trans_le hk⟩,?_⟩
        simp only [request,dif_pos j.isLt,Fin.eta]
        exact (congrArg (fun v => some (outer v)) (congrFun he j).symm).trans hi
      · contradiction
    · rintro ⟨i,hi⟩
      rw [request] at hi
      split at hi
      next h =>
        let j : Fin (occupied s).card := ⟨i.val,h⟩
        let t := (occupied s).orderEmbOfFin rfl j
        have ht : s t = true := by
          have hs : t ∈ occupied s := Finset.orderEmbOfFin_mem (occupied s) rfl j
          exact (Finset.mem_filter.mp hs).2
        refine ⟨t,?_⟩
        change (if s t then some (outer (live s z x t)) else none) = some a
        rw [if_pos ht]
        exact (congrArg (fun v => some (outer v)) (congrFun he j)).trans hi
      · contradiction

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Open
section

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
    From (base (p:=p) (u:=u) (m:=m) (K:=K)) active (access p u m K) := by
  let d := base (p:=p) (u:=u) (m:=m) (K:=K)
  let v := fun z : State p u m K => (stored (sheet z),z.data)
  have a := From.self d
  have q := a.snd.fst.trans ((asks_cost p K).restrict (fun z : State p u m K => z.data.1))
  have av : From d v (K*(2+5*(p+1))) := ((a.fst.pair q).pair a.snd).weaken (by omega)
  have hv := From.self v
  have f := hv.fst.trans ((PulseSparse.forward p u m K).restrict sheet)
  have g := f.pair hv.snd
  let w := fun z : State p u m K => (opened (sheet z),z.data)
  have h := From.self w
  have c := h.fst.trans ((PulseSparse.selected_cost p u m K).restrict sheet)
  exact (av.trans (g.trans (((h.fst.fst.pair h.fst.snd.fst).pair c).pair h.snd))).weaken
    (by unfold access;omega)

theorem close (p u m K : ℕ) :
    From (active (p:=p) (u:=u) (m:=m) (K:=K)) base (PulseSparse.compressCost p u m) := by
  let f := active (p:=p) (u:=u) (m:=m) (K:=K)
  have h := From.self f
  have g := h.fst.fst.snd.trans ((PulseSparse.compress_cost p u m).restrict (fun z => (f z).1.1.2))
  refine SparseLookup.from_eq ((g.pair h.snd).weaken (by omega)) ?_
  intro z
  have hx := congrArg Prod.fst (PulseSparse.recover (sheet z))
  exact Prod.ext hx rfl

def laneCost (p m : ℕ) := m*(2+5*(p+2))

theorem lanes (p u m K : ℕ) :
    From (PulseRoute.header (p:=p) (u:=u) (m:=m) (K:=K))
      (fun z => codeQ (Variable.slots (PulseRoute.slots z))) (laneCost p m) := by
  let a := PulseRoute.header (p:=p) (u:=u) (m:=m) (K:=K)
  have h := From.self a
  apply From.tab
  intro i
  have c := mux (h.snd.get i) ((h.fst.snd.get i).fst.map (key_cost (p+1))) (constant a (stop (p+1)))
  rw [SortedJoin.width_word] at c
  refine SparseLookup.from_eq (c.weaken (by omega)) ?_
  intro z
  change (if selected z i then key ((opened z).2.1 i).1 else stop (p+1)) = _
  by_cases h : selected z i = true
  · obtain ⟨_,b,_,he⟩ := (PulseSparse.selected_iff z i).mp h
    rw [if_pos h,he,codeQ,Variable.slots,(slots_iff z i b).mpr ⟨h,he⟩]
    rfl
  rw [if_neg h,codeQ,Variable.slots,PulseRoute.slots,if_neg h]
  rfl

end FourierSchur.PulseSlot.Variable.Flex

end
end
