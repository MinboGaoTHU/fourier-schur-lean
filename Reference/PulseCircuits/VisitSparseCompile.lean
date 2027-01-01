import Reference.PulseCircuits.TapePrinted
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.BankOuter
import Reference.SparsePulses.BridgeTrajectory

-- Pulse Slot Visit Sparse Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical sparse calls for either orientation, with the tensor
multiplicity charged only to the installed rows. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace.Counted
open Model BitCircuit
open PulseSparse (frame blocked selected_bypass)
open NandCompiler (ket)
open scoped Classical
variable {K p k l h T κ τ M N : ℕ}

open PulseSlot.Visit (budget)
variable {o d q a : ℕ} {Z : Circuit o}

theorem first_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth k (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      budget Z (d+1) C (h*K*q) (K * rate p (Nat.clog 2 K) h T κ τ a) ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (first K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by sorry

theorem second_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth l (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      budget Z (d+1) C (h*K*q) (K * rate p (Nat.clog 2 K) h T κ τ a) ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by sorry

end FourierSchur.PulseSparsePlace.Counted

end
end

-- Pulse Slot Visit Sparse Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge.Counted
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Raw start local_circuit rowWidth first second first_sparse second_sparse
  Controls control rate)
open PulseSlot (Header)
variable {p m k l K B κ τ M N t T : ℕ}

open PulseSlot.Visit (budget)
variable {o d q a : ℕ} {Z : Circuit o}

def Compiled (Z : Circuit o) (d q m K : ℕ) (A : Kernel p k l κ) (n : ℕ) : Prop :=
  Growth K A ∧ Compared A ∧ ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
    budget Z d C q n ∧ Represents m K A e C

theorem Compiled.mono {A : Kernel p k l κ} {n b : ℕ} (hc : Counted.Compiled Z d q m K A n) (hn : n ≤ b) :
    Counted.Compiled Z d q m K A b := by sorry

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Counted.Compiled Z (d+1) (t*K*q) (t*K) K (ordinary p l K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ a) := by sorry

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Counted.Compiled Z (d+1) (t*K*q) (t*K) K (other p k K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ a) := by sorry

end FourierSchur.PulseSparseBridge.Counted

end
end

-- Pulse Slot Visit Sparse Stages
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate.Counted
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls localCost)
open PulseSlot (Header header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

open PulseSlot.Visit (budget)
variable {o d q a b : ℕ} {Z : Circuit o}

theorem conjugate {n : ℕ} (e : n ≤ M) (P : Circuit n) {V : Circuit M} (hV : budget Z d V q a) :
    budget Z d (rotated e P V) q (2*P.length+a) := by sorry

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (hU : budget Z d U q a) (hV : budget Z d V q b)
    {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    PulseSparseBridge.Counted.Compiled Z (d+1) (t*K*q) (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ a b) := by sorry

end FourierSchur.PulseSparseRotate.Counted

end
end
