import FourierSchur.PulseCircuits.FlexGather
import FourierSchur.AlphabetCircuits.BankOuter

-- Pulse Slot Flex Circuit
section

/-! A physical preparation with either word order. The time word is
written with exactly the same clock gates for every mask and state. -/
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

open NandCompiler (ket)
open OriginalAlphabet.PulseAddress
open HaarDynamics (PulseChoice)

def source (side : Bool) (x : State p u m K) : Compressed p u m K :=
  if side then ((base x).1,x.data.2,x.data.1) else base x

theorem exchange (side : Bool) (p u m K : ℕ) :
    From (source (p:=p) (u:=u) (m:=m) (K:=K) side) base 0 ∧
    From (base (p:=p) (u:=u) (m:=m) (K:=K)) (source side) 0 := by
  cases side
  · exact ⟨From.self _,From.self _⟩
  · have a := From.self (source (p:=p) (u:=u) (m:=m) (K:=K) true)
    have b := From.self (base (p:=p) (u:=u) (m:=m) (K:=K))
    exact ⟨a.fst.pair (a.snd.snd.pair a.snd.fst),b.fst.pair (b.snd.snd.pair b.snd.fst)⟩

def placed (B : ℕ) (c : PulseSlot.Header τ) (x : State p (4*κ) m K) :
    Register p m K B κ τ := pack (c,gathered B x)

def fee (p m K B κ τ : ℕ) :=
  let w := width (Compressed p (4*κ) m K)
  let n := width (PulseSlot.Header τ)
  w+n+(2*(τ+2)+4) + (192*(gatheringCost p (4*κ) m K B + restoreCost p (4*κ) m K B)
    +3*(n+w+width (Register p m K B κ τ)))

theorem route (side : Bool) (p m K B κ τ : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) :
    Reach (fun x : State p (4*κ) m K => ket (code (source side x)))
      (fun x => ket (code (placed B (PulseSlot.header dual y v) x))) (fee p m K B κ τ) := by
  let X := State p (4*κ) m K
  let c := PulseSlot.header dual y v
  let f := fun x : X => (c,source side x)
  let g := fun x : X => (c,gathered B x)
  have he := exchange side p (4*κ) m K
  have h := From.self f
  have ht := h.fst.pair ((h.snd.trans he.1).trans (gather p (4*κ) m K B))
  have hf : From f (placed B c) (gatheringCost p (4*κ) m K B) :=
    (ht.trans ((load p m K B κ τ).restrict g)).weaken (by omega)
  have j := (unload p m K B κ τ).restrict g
  have hb : From (placed B c) f (restoreCost p (4*κ) m K B) :=
    (j.fst.pair ((j.snd.trans (restore p (4*κ) m K B)).trans he.2)).weaken (by omega)
  have hh := Playback.write_prefix (Clock.prepare (code v)).1 (fun x : X => code (source side x)) dual y
  have hp : Reach (fun x : X => ket (code (source side x))) (fun x => ket (code (f x)))
      (width (Compressed p (4*κ) m K)+width (PulseSlot.Header τ)+(2*(τ+2)+4)) := by
    simp only [f,GridFlagAux.code_pair]
    have hc : (Clock.circuit (code v)).length ≤ 2*(τ+2) := (Clock.length _).2
    exact hh.mono (Nat.add_le_add le_rfl (Nat.add_le_add hc le_rfl))
  exact hp.trans (Reach.of_from hf hb)

end FourierSchur.PulseSlot.Variable.Flex

end
end
