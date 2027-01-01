import Reference.PulseCircuits.FlexGather
import Reference.AlphabetCircuits.BankOuter

-- Pulse Slot Flex Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (base (p:=p) (u:=u) (m:=m) (K:=K)) (source side) 0 := by sorry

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
      (fun x => ket (code (placed B (PulseSlot.header dual y v) x))) (fee p m K B κ τ) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
