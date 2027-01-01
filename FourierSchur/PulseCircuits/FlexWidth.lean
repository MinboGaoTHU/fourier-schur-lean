import FourierSchur.PulseCircuits.Masks
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.PulseCircuits.FlexAgree

-- Pulse Slot Flex Width
section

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

theorem size_pos (K m : ℕ) : 0 < referenceSize K m := by
  unfold referenceSize
  positivity

theorem shared (hK : 0 < K) (hm : K ≤ m) (hk : k ≤ K) :
    widthN (k+referenceSize K m) = widthN (K+m) := by
  let n := widthN (K+m)
  have hn : 0 < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp;omega)
  have he : 2^n = 2 * referenceSize K m := by
    change 2^n = 2 * 2^(n-1)
    rw [← pow_succ',Nat.sub_add_cancel hn]
  have hb : K+m+1 ≤ 2^n := Nat.le_pow_clog (by decide) _
  rw [he] at hb
  apply Nat.le_antisymm
  · exact Nat.clog_le_of_le_pow (he.symm ▸ (show k+referenceSize K m+1 ≤ 2*referenceSize K m by omega))
  · have hl : n-1 < widthN (k+referenceSize K m) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
        (show referenceSize K m < k+referenceSize K m+1 by omega)
    change n ≤ _
    omega

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Port
section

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
    (packed a x).1.card < 2^widthN (K+m) :=
  (PulseCompact.mask_le hk _).trans_lt (cap_count K m)

theorem read_ref (m B : ℕ) (c : PulseSlot.Header τ) (z : Modes p (4*κ)) (x : Source p 0 k)
    (a : Word p) : addressPort m B c z x a = port (widthN (k+m)) B c z x a := by
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
  change min (packed a x).1.card (k+m) = (packed a x).1.card % 2^widthN (k+m)
  rw [Nat.mod_eq_of_lt (card_lt x a le_rfl m)]
  exact min_eq_left ((PulseCompact.mask_le le_rfl _).trans (Nat.le_add_right _ _))

theorem read_cell (B : ℕ) (c : PulseSlot.Header τ) (z : PulseSparse.Frame p (4*κ) m K)
    (v : Initial p 0 K) (f : Frame p 0 K k) (x : Source p 0 k)
    (t : Fin m) (a : Word p) (ht : PulseRoute.slots z t = some a) :
    read t (wired B c z v (f.fill x)) = port (widthN (K+m)) B c z.x x a := by
  have hk := ((slots_iff _ _ _).mp ht).2
  have hv := ((opened_rep z).value t a hk).2
  refine Prod.ext (congrArg (signal c) hv) (Prod.ext (Fin.ext ?_) ?_)
  · have he : ((f.out (PulseRoute.slots z) B x).2.2 t).1.val =
        ((bank B (PulseRoute.slots z) x).2 t).1.val := by
      cases f with
      | sites s w => exact (live_cell (PulseRoute.slots_unique z) s w x t B).1
    exact he.trans ((sparse_length B z x t a ht).trans (Nat.mod_eq_of_lt (card_lt x a f.le m)).symm)
  · refine (f.cell _ (PulseRoute.slots_unique z) x t B).trans ?_
    funext j
    apply Fin.ext
    refine (sparse_body z x t a ht j).trans ?_
    simp only [port,subword]
    split <;> rfl

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Order
section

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
      stream (widthN (K+m)) B c z.x w.x x y (addresses z.q) := by
  rw [stream,← chronological _ hz,List.map_filterMap]
  unfold trace
  apply congrArg (fun g => (List.finRange m).filterMap g)
  funext t
  change (if selected z t then _ else _) = _
  cases h : PulseRoute.slots z t with
  | none =>
    have hn : selected z t ≠ true := by
      intro ht
      simp [PulseRoute.slots,ht] at h
    rw [if_neg hn]
    rfl
  | some a =>
    have ht := ((slots_iff _ _ _).mp h).1
    rw [if_pos ht,read_cell B c z v f x t a h,read_cell B c w v' f y t a (he ▸ h)]
    rfl

theorem same_transfer {r n : ℕ} (h : r = n) (B : ℕ) (c : PulseSlot.Header τ)
    (z w : Modes p (4*κ)) (x y : Source p 0 k) (as : List (Word p))
    (e : width (RowBits r B κ τ) ≤ M) (e' : width (RowBits n B κ τ) ≤ M) (U : Circuit M) :
    transfer e U (stream r B c z w x y as) (zeros _) (zeros _) =
      transfer e' U (stream n B c z w x y as) (zeros _) (zeros _) := by
  subst n
  rfl

theorem as_reference {m' : ℕ} (h : widthN (K+m) = widthN (k+m')) (B : ℕ)
    (c : PulseSlot.Header τ) (z w : Modes p (4*κ)) (x y : Source p 0 k) (as : List (Word p))
    (e : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (e' : PulseSparsePlace.rowWidth k m' B κ τ ≤ M) (U : Circuit M) :
    transfer e U (stream (widthN (K+m)) B c z w x y as) (zeros _) (zeros _) =
      transfer e' U (as.map fun a =>
        (addressPort m' B c z x a,addressPort m' B c w y a)) (zeros _) (zeros _) := by
  simp only [read_ref]
  exact same_transfer h B c z w x y as e e' U

end FourierSchur.PulseSlot.Variable.Flex

end
end
