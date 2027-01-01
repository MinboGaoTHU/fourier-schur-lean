import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.SparsePulses.BridgeTrajectory

-- Pulse Slot Visit Sparse Compile
section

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
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by
  obtain ⟨N,j,C,hc,he⟩ := Counted.compile (x:=start (p:=p) (k:=k) (l:=l)) (y:=first K ((2*T)^2))
    (first_reach K p (h*K) k l ((2*T)^2) κ τ) e U hu
  refine ⟨N,j,C,hc.mono (charge_bound hs hK hh hk hl hT κ τ _),he,?_⟩
  intro i ho
  exact he.off i (selected_bypass _ ho)

theorem second_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth l (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      budget Z (d+1) C (h*K*q) (K * rate p (Nat.clog 2 K) h T κ τ a) ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by
  obtain ⟨N,j,C,hc,he⟩ := Counted.compile (x:=start (p:=p) (k:=k) (l:=l)) (y:=second K ((2*T)^2))
    (second_reach K p (h*K) k l ((2*T)^2) κ τ) e U hu
  refine ⟨N,j,C,hc.mono (charge_bound hs hK hh hl hk hT κ τ _),he,?_⟩
  intro i ho
  exact he.off i (selected_bypass _ ho)

end FourierSchur.PulseSparsePlace.Counted

end
end

-- Pulse Slot Visit Sparse Bridge
section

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
    Counted.Compiled Z d q m K A b := by
  obtain ⟨ha,hb,N,e,C,ht,he⟩ := hc
  exact ⟨ha,hb,N,e,C,ht.mono hn,he⟩

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Counted.Compiled Z (d+1) (t*K*q) (t*K) K (ordinary p l K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ a) := by
  let c := PulseSlot.header dual y s
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨ordinary_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_first p l K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := PulseSparsePlace.Counted.first_sparse hs hK ht hk hl hT h U hu
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.Counted.finish (PulseSlot.Playback.setup p (t*K) k l κ dual y s false) e C hc
  refine ⟨M',e',C',hc'.mono ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) (le_refl _)).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_first he c i j hi hj)

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (hu : budget Z d U q a) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Counted.Compiled Z (d+1) (t*K*q) (t*K) K (other p k K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ a) := by
  let c := PulseSlot.header dual y s
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨other_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_second p k K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := PulseSparsePlace.Counted.second_sparse hs hK ht hk hl hT h U hu
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.Counted.finish (PulseSlot.Playback.setup p (t*K) k l κ dual y s true) e C hc
  refine ⟨M',e',C',hc'.mono ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) (le_refl _)).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_second he c i j hi hj)

end FourierSchur.PulseSparseBridge.Counted

end
end

-- Pulse Slot Visit Sparse Stages
section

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
    budget Z d (rotated e P V) q (2*P.length+a) :=
  PulseSlot.Visit.wrapped e (le_refl _) hV

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (hU : budget Z d U q a) (hV : budget Z d V q b)
    {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    PulseSparseBridge.Counted.Compiled Z (d+1) (t*K*q) (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ a b) := by
  rw [stage]
  split
  · apply (PulseSparseBridge.Counted.compiled_second hs hK ht hk hl hT g _
      (conjugate g (rowChange l (t*K) ((2*T)^2) τ P y.2.2.1) hV) dual y s).mono
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_right _ _))) _)
  · apply (PulseSparseBridge.Counted.compiled_first hs hK ht hk hl hT f _
      (conjugate f (rowChange k (t*K) ((2*T)^2) τ P y.2.2.1) hU) dual y s).mono
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_left _ _))) _)

end FourierSchur.PulseSparseRotate.Counted

end
end
