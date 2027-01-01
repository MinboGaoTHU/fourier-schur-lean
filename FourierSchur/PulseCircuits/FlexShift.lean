import FourierSchur.PulseCircuits.FlexLogical
import FourierSchur.PulseCircuits.VisitSparseCompile
import FourierSchur.SparsePulses.BridgeTrajectory

-- Pulse Slot Flex Shift
section

/-! The oscillator frame change and the protected row processor do not
depend on the choice of logical capacity with the same count width. -/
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

def spin (n B κ τ : ℕ) (P : Circuit (gridBits 1 1 κ)) (d : Bool)
    (U : Circuit M) (h : width (RowBits n B κ τ) ≤ M) : Circuit M :=
  rotated h (Control.place (flat (width (Signals 1 κ τ)) (width (Word n × (Fin B → Word 1))))
    (beside (width (PulseSlot.Header τ)) (PulseRoutePlace.relabel (PulseSparsePlace.lanes κ)
      (P ++ PulseSparsePlace.fourier κ d)))) U

theorem rotate_eq {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (h' : PulseSparsePlace.rowWidth k m' B κ τ ≤ M)
    (U : Circuit M) (P : Circuit (gridBits 1 1 κ)) (d : Bool) :
    rotated h (rowChange K m B τ P d) U = rotated h' (rowChange k m' B τ P d) U := by
  revert h'
  change ∀ e : width (RowBits (widthN (k+m')) B κ τ) ≤ M,
    spin (widthN (K+m)) B κ τ P d U h = spin (widthN (k+m')) B κ τ P d U e
  rw [← hs]
  intro
  rfl

def safe (n : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : PulseCompact.totalWidth K 1 b κ τ ≤ N) (W : Circuit N)
    (U : Circuit M) (h : width (RowBits n (b^2) κ τ) ≤ M) : Prop :=
  (∀ x y : Slice K (2^n) (2^0) κ τ, x.actual → y.actual → x.control = y.control →
    ‖defect U h (x.start b (cap_letters 0) (by positivity)) (y.start b (cap_letters 0) (by positivity))‖ =
      ‖defect W hw (x.target hr hb) (y.target hr hb)‖) ∧ noCross h U

theorem port_eq {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : PulseCompact.totalWidth K 1 b κ τ ≤ N) (W : Circuit N)
    (h : rowWidth K m b 0 κ τ ≤ M) (U : Circuit M)
    (hf : faithful (k:=K) (m:=m) (w:=0) hr hb hw W h U) (hc : noCross h U) :
    faithful (k:=k) (m:=m') (w:=0) hr hb hw W (row_bound hs h) U ∧
      noCross (row_bound hs h) U := by
  have aux : ∀ e : width (RowBits (widthN (k+m')) (b^2) κ τ) ≤ M,
      safe (widthN (k+m')) hr hb hw W U e := by
    rw [← hs]
    exact fun _ => ⟨hf,hc⟩
  exact aux (row_bound hs h)

end FourierSchur.PulseSlot.Variable.Flex

end
end
