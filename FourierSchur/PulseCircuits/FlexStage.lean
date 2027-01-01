import FourierSchur.PulseCircuits.FlexShift

-- Pulse Slot Flex Stage
section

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
    Growth K (ordinary p l K h U c) ∧ Compared (ordinary p l K h U c) := by
  obtain ⟨D,_,hd⟩ := PulseSparsePlace.control U
  exact ⟨PulseSparseBridge.ordinary_growth _ _ _ _ _ _,
    _,_,_,_,_,_,PulseSparseBridge.reference_first p l K h U D hd c⟩

theorem second_properties (p k K : ℕ) (h : PulseSparsePlace.rowWidth l m B κ τ ≤ M)
    (U : Circuit M) (c : PulseSlot.Header τ) :
    Growth K (other p k K h U c) ∧ Compared (other p k K h U c) := by
  obtain ⟨D,_,hd⟩ := PulseSparsePlace.control U
  exact ⟨PulseSparseBridge.other_growth _ _ _ _ _ _,
    _,_,_,_,_,_,PulseSparseBridge.reference_second p k K h U D hd c⟩

theorem stage_all (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B (2*u) τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K (2*u)) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B (2*u) τ (2*localCost u+a)) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        let X := logicalStep hK hm h U P dual y v f g
        Growth K X ∧ Compared X ∧ Represents f g m X e C := by
  let V := rotated h (rowChange K m B τ P y.2.2.1) U
  have hv : budget T d V q (2*localCost u+a) :=
    (PulseSparseRotate.Counted.conjugate h _ hu).mono
      (Nat.add_le_add (Nat.mul_le_mul_left _ (hp.length K m B τ y.2.2.1)) le_rfl)
  cases hx : y.1
  · obtain ⟨N,e,C,hc,he⟩ := ordinary_sweep p hK hm h V hv dual y v
    refine ⟨N,e,C,hc,?_⟩
    intro k l f g X
    simp only [X,logicalStep,stage,hx,Bool.false_eq_true,if_false]
    have hr := he f g
    unfold V at hr
    rw [rotate_eq (shared hK hm f.le).symm h (row_bound (shared hK hm f.le).symm h)] at hr
    exact (and_assoc.mp ⟨first_properties _ _ _ _ _ _,hr⟩)
  · obtain ⟨N,e,C,hc,he⟩ := other_sweep p hK hm h V hv dual y v
    refine ⟨N,e,C,hc,?_⟩
    intro k l f g X
    simp only [X,logicalStep,stage,hx,if_true]
    have hr := he f g
    unfold V at hr
    rw [rotate_eq (shared hK hm g.le).symm h (row_bound (shared hK hm g.le).symm h)] at hr
    exact (and_assoc.mp ⟨second_properties _ _ _ _ _ _,hr⟩)

end FourierSchur.PulseSlot.Variable.Flex

end
end
