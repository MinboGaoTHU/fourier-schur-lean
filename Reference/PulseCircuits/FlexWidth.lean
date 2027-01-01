import Reference.PulseCircuits.Masks
import Reference.PulseCircuits.TapePrinted
import Reference.PulseCircuits.FlexAgree

-- Pulse Slot Flex Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose a single reference length for the logical count register.
Only the logical comparison uses this length. The physical number of
oscillator slots remains m, even when the active words have length zero. -/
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

def referenceSize (K m : ℕ) := 2^(widthN (K+m)-1)

theorem size_pos (K m : ℕ) : 0 < referenceSize K m := by sorry

theorem shared (hK : 0 < K) (hm : K ≤ m) (hk : k ≤ K) :
    widthN (k+referenceSize K m) = widthN (K+m) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A row port depends on the width of its length field, and not on
the number of other rows. Identify both physical and reference reads. -/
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

abbrev RowBits (n B κ τ : ℕ) :=
  Signals 1 κ τ × Word n × (Fin B → Word 1)

def port (n B : ℕ) (c : PulseSlot.Header τ) (z : Modes p (4*κ)) (x : Source p 0 k)
    (a : Word p) : RowBits n B κ τ :=
  (signal c (z a),⟨(packed a x).1.card % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    (subword 0 B a x).2)

theorem card_lt (x : Source p 0 k) (a : Word p) (hk : k ≤ K) (m : ℕ) :
    (packed a x).1.card < 2^widthN (K+m) := by sorry

theorem read_ref (m B : ℕ) (c : PulseSlot.Header τ) (z : Modes p (4*κ)) (x : Source p 0 k)
    (a : Word p) : addressPort m B c z x a = port (widthN (k+m)) B c z x a := by sorry

theorem read_cell (B : ℕ) (c : PulseSlot.Header τ) (z : PulseSparse.Frame p (4*κ) m K)
    (v : Initial p 0 K) (f : Frame p 0 K k) (x : Source p 0 k)
    (t : Fin m) (a : Word p) (ht : PulseRoute.slots z t = some a) :
    read t (wired B c z v (f.fill x)) = port (widthN (K+m)) B c z.x x a := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Active hardware rows appear in increasing address order, including
when dormant oscillator words are interleaved in the compressed table. -/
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

def stream (n B : ℕ) (c : PulseSlot.Header τ) (z w : Modes p (4*κ))
    (x y : Source p 0 k) (as : List (Word p)) :=
  as.map fun a => (port n B c z x a,port n B c w y a)

theorem ordered (B : ℕ) (c : PulseSlot.Header τ) (z w : PulseSparse.Frame p (4*κ) m K)
    (v v' : Initial p 0 K) (f : Frame p 0 K k) (x y : Source p 0 k)
    (hz : blocked z = false) (he : PulseRoute.slots z = PulseRoute.slots w) :
    trace (wired B c z v (f.fill x)) (wired B c w v' (f.fill y)) (List.finRange m) =
      stream (widthN (K+m)) B c z.x w.x x y (addresses z.q) := by sorry

theorem same_transfer {r n : ℕ} (h : r = n) (B : ℕ) (c : PulseSlot.Header τ)
    (z w : Modes p (4*κ)) (x y : Source p 0 k) (as : List (Word p))
    (e : width (RowBits r B κ τ) ≤ M) (e' : width (RowBits n B κ τ) ≤ M) (U : Circuit M) :
    transfer e U (stream r B c z w x y as) (zeros _) (zeros _) =
      transfer e' U (stream n B c z w x y as) (zeros _) (zeros _) := by sorry

theorem as_reference {m' : ℕ} (h : widthN (K+m) = widthN (k+m')) (B : ℕ)
    (c : PulseSlot.Header τ) (z w : Modes p (4*κ)) (x y : Source p 0 k) (as : List (Word p))
    (e : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (e' : PulseSparsePlace.rowWidth k m' B κ τ ≤ M) (U : Circuit M) :
    transfer e U (stream (widthN (K+m)) B c z w x y as) (zeros _) (zeros _) =
      transfer e' U (as.map fun a =>
        (addressPort m' B c z x a,addressPort m' B c w y a)) (zeros _) (zeros _) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
