import Reference.PulseCircuits.FlexWidth
import Reference.PulseCircuits.VariableSites
import Reference.AlphabetCircuits.ScheduleTM
import Reference.SparsePulses.BridgeTrajectory
import Reference.CircuitPrimitives.CFourBlocks

-- Pulse Slot Flex Logical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality with the full logical kernel on a fixed mask summand.
The row program and physical length field are chosen before the masks. -/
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

open PulseSparse (request)
open PulseSparseBridge (rowKernel)

theorem request_compatible (B : ℕ) (z w : Modes p u)
    (f : Frame p 0 K k) (x y : Source p 0 k) :
    Compatible B (asks (f.fill x)) z w x y ↔ Compatible B (request K x) z w x y := by sorry

theorem logical {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (e : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (e' : PulseSparsePlace.rowWidth k m' B κ τ ≤ M) (U : Circuit M)
    (c : PulseSlot.Header τ) (z w : PulseSparse.Frame p (4*κ) m K)
    (v v' : Initial p 0 K) (f : Frame p 0 K k) (x y : Source p 0 k)
    (hz : blocked z = false) (hx : z.q = asks (f.fill x)) (hy : w.q = asks (f.fill y)) :
    formula e U (wired B c z v (f.fill x)) (wired B c w v' (f.fill y)) =
      if v = v' then rowKernel K e' U c z.x w.x x y else 0 := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical basis encoding of the two variable words and their sparse
oscillators. The same map is used at both ends of every pulse. -/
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

abbrev Store (p m K κ : ℕ) := Compressed p (4*κ) m K

def compress (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ)
    (i : Dense p k l κ) : Store p m K κ :=
  (rows m i.1 (support i.1),paired f g i.2)

theorem compress_inj (f : Frame p 0 K k) (g : Frame p 0 K l)
    {i j : Dense p k l κ} (hi : fits m i) (hj : fits m j)
    (he : compress f g m i = compress f g m j) : i = j := by sorry

def Represents (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (A : Kernel p k l κ)
    (e : width (Store p m K κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ i j, (support i.1).card + K ≤ m → fits m j →
    PulseSparseBridge.entry e C (compress f g m i) (compress f g m j) = A i j

def direct (f : Frame p 0 K k) (g : Frame p 0 K l) (i : Dense p k l κ)
    (hi : fits m i) : State p (4*κ) m K :=
  ⟨i.1,(f.fill i.2.1,g.fill i.2.2),hi⟩

def reversed (f : Frame p 0 K k) (g : Frame p 0 K l) (i : Dense p k l κ)
    (hi : fits m i) : State p (4*κ) m K :=
  ⟨i.1,(g.fill i.2.2,f.fill i.2.1),hi⟩

theorem no_overflow (i : State p u m K) (hi : (support i.z).card + K ≤ m) :
    blocked (sheet i) = false := by sorry

theorem row_bound {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) :
    PulseSparsePlace.rowWidth k m' B κ τ ≤ M := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Compiled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single counted physical program per orientation. Both logical
ports use the same reference capacity independently of k and l. -/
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

theorem ordinary_sweep (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K κ) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B κ τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Represents f g m (ordinary p l K (row_bound (shared hK hm f.le).symm h)
          U (PulseSlot.header dual y v)) e C := by sorry

theorem other_sweep (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K κ) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B κ τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Represents f g m (other p k K (row_bound (shared hK hm g.le).symm h)
          U (PulseSlot.header dual y v)) e C := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent loss at the moving support cutoff, on each sector of
the same register. The inequality keeps all physical work qubits. -/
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

abbrev HW (p m K κ : ℕ) := Space (width (Store p m K κ))

def encode (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ)
    (x : Vec p k l κ) : HW p m K κ :=
  ∑ i, x i • ket (code (compress f g m i))

variable (f : Frame p 0 K k) (g : Frame p 0 K l)

theorem encode_norm_sq {x : Vec p k l κ} (hx : Small m x) :
    ‖encode f g m x‖^2 = ‖x‖^2 := by sorry

theorem encode_norm {x : Vec p k l κ} (hx : Small m x) : ‖encode f g m x‖ = ‖x‖ := by sorry

theorem coherent (hc : Represents f g m A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    coeff e C (encode f g m x) (encode f g m y) = ⟪y,act A x⟫_ℂ := by sorry

theorem error_square (hc : Represents f g m A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode f g m x) (encode f g m y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by sorry

theorem step_charge (hc : Represents f g m A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (x y : Vec p k l κ) :
    ‖defect C e (encode f g m (project r x)) (encode f g m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A x y)^2 := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On the sparse branch the width promise holds on every word
slice, even in the projected intermediate oscillator states. -/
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

abbrev Gate (p K : ℕ) := Circuit (width (Pair p 0 K))

def raw (f : Frame p 0 K k) (g : Frame p 0 K l) (x : DataState p k l) :
    Space (width (Pair p 0 K)) := ∑ i, x i • ket (code (paired f g i))

theorem unrestricted (hs : K < 2^p) (f : Frame p 0 K k) (g : Frame p 0 K l)
    (x : DataState p k l) : x ∈ HaarPair.space k l (2*(2^p*1)) (2^p*1) := by sorry

def Reads (U : Gate p K) (y : PulseChoice) : Prop :=
  ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l) (x : DataState p k l),
    run U (raw f g x) = raw f g (action (wordGate p k l y) x)

theorem change_all (hs : K < 2^p) (dual : Bool) (y : PulseChoice) :
    ∃ U : Gate p K, U.length ≤ walshCost K p y ∧ Reads U y := by sorry

def basisGate (m κ : ℕ) (U : Gate p K) : Circuit (width (Store p m K κ)) :=
  beside (width (PulseSparse.Table p (4*κ) m)) U

def attach (m : ℕ) (z : Modes p (4*κ)) : Space (width (Pair p 0 K)) →ₗᵢ[ℂ] HW p m K κ :=
  slot (GridFlagAux.turn (flat (width (PulseSparse.Table p (4*κ) m)) (width (Pair p 0 K))))
    (code (rows m z (support z)))

theorem encoded (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (x : Vec p k l κ) :
    encode f g m x = ∑ z, attach m z (raw f g (slice x z)) := by sorry

theorem basis_action (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (U : Gate p K)
    (y : PulseChoice) (hu : Reads U y) (x : Vec p k l κ) :
    run (basisGate m κ U) (encode f g m x) = encode f g m (words (wordGate p k l y) x) := by sorry

theorem word_charge (f : Frame p 0 K k) (g : Frame p 0 K l) (hc : Represents f g m A e C)
    (ha : Growth K A) (hb : Compared A) (hr : r+K ≤ m) (U : Gate p K) (b : PulseChoice)
    (hu : Reads U b) (x y : Vec p k l κ) :
    ‖defect (rotated e (basisGate m κ U) C) e
      (encode f g m (project r x)) (encode f g m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A (words (wordGate p k l b) x) (words (wordGate p k l b) y))^2 := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
