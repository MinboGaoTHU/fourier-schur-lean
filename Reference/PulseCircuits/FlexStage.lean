import Reference.PulseCircuits.FlexShift

-- Pulse Slot Flex Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical stage supplies the same comparison on every active
sector. Both orientations use the same protected processor. -/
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

open PulseSparseBridge (addressPort subword trace chronological addresses transfer)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros)

open PulseSparseBridge (Dense Kernel Vec fits Basis Growth Compared ordinary other)
open PulseSlot.Visit (budget)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

open PulseSparseBridge (Small project project_small project_inner act act_apply act_small gap tail decompose
  defect_square coeff)
open PulseCompact (defect)
open NandCompiler (ket)
variable {r : ℕ} {A : Kernel p k l κ} {e : width (Store p m K κ) ≤ M} {C : Circuit M}

open PulseSparseSample (DataState slice wordGate words words_slice words_project words_tail action action_route)
open PulseCompact (beside beside_length)
open PulseSparseRotate (rotated rotated_clean)
open ShuffleLift (slot slot_run slot_ket)
open Control (flat)
open HaarLoops (States)
open HaarTail (routeBasis)
open HaarDynamics (chosen)

open PulseSparseBridge (vacuum vacuum_small vacuum_norm rowChange Gaussian budget_step)
open PulseSparsePlace (localCost)
open PulseSparseRotate (stage)
open PulseCompact (gridBits)
open PulseSparseSample (accumulated)
open Finset (range sum_range_succ)
variable {t : ℕ}

def logicalStep (hK : 0 < K) (hm : K ≤ m) (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (U : Circuit M) (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (f : Frame p 0 K k) (g : Frame p 0 K l) :=
  stage p K (row_bound (shared hK hm f.le).symm h) (row_bound (shared hK hm g.le).symm h)
    U U P dual y v

theorem first_properties (p l K : ℕ) (h : PulseSparsePlace.rowWidth k m B κ τ ≤ M)
    (U : Circuit M) (c : PulseSlot.Header τ) :
    Growth K (ordinary p l K h U c) ∧ Compared (ordinary p l K h U c) := by sorry

theorem second_properties (p k K : ℕ) (h : PulseSparsePlace.rowWidth l m B κ τ ≤ M)
    (U : Circuit M) (c : PulseSlot.Header τ) :
    Growth K (other p k K h U c) ∧ Compared (other p k K h U c) := by sorry

theorem stage_all (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B (2*u) τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K (2*u)) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B (2*u) τ (2*localCost u+a)) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        let X := logicalStep hK hm h U P dual y v f g
        Growth K X ∧ Compared X ∧ Represents f g m X e C := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
