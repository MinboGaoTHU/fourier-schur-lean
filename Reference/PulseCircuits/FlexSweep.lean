import Reference.PulseCircuits.FlexCircuit
import Reference.PulseCircuits.TapePrinted

-- Pulse Slot Flex Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact compression of a sweep of controlled tensor calls. The
transfer sums over the actual shared work register between rows. -/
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

open PulseSparseBridge (Agree transfer trace entry entry_eq entry_tail)
open PulseSparsePlace (Controls Context sweep)
open PulseRoutePlace (Meta DataRow)
open PulseSlot.Visit (budget controlled_tiles)
open NandCompiler (zeros)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

def formula (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (v w : Register p m K B κ τ) : ℂ :=
  if Agree v w then transfer h U (trace v w (List.finRange m)) (zeros _) (zeros _) else 0

def program (p : ℕ) (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (D : Circuit (M+1)) :=
  sweep (Context p m τ) (Signals 1 κ τ) (Rest p K)
    (Meta (p+1) 0 K m) (DataRow 0 K m B) h D (List.finRange m)

theorem whole (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v w : Register p m K B κ τ) :
    PulseSparseBridge.entry (Nat.le_add_right _ _) (program p h D) v w = formula h U v w := by sorry

def pulseCost (p m K B κ τ a : ℕ) := 2*fee p m K B κ τ + m*(22*a)

theorem compile (p : ℕ) (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) (dual side : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Compressed p (4*κ) m K) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B κ τ a) ∧
      ∀ i j : State p (4*κ) m K,
        PulseSparseBridge.entry e C (source side i) (source side j) =
          formula h U (placed B (PulseSlot.header dual y v) i)
            (placed B (PulseSlot.header dual y v) j) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
