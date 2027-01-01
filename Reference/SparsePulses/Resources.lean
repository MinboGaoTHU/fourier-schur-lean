import Reference.Interactions.ApproximateDesigns
import Mathlib.LinearAlgebra.UnitaryGroup
import Reference.Recursion.RecursionNodeBatch
import Reference.Recursion.RecursionNodeTreeCost
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.CircuitPrimitives.PulseCompactPhysical

-- Pulse Sparse Resources
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sparse table and dense group accounting for Appendix H.1

The table arrays have h*K persistent entries and (h+1)*K temporary
entries in the forward DAG. No term counts an address-space sized bank
in the sparse case.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open FourierSchur.Moments
namespace FourierSchur.PulseSparse

variable {n m K h p b : ℕ}

def factor (p b n : ℕ) := (p+1+b+Nat.clog 2 (2*n)) * (Nat.clog 2 (2*n))^2

theorem factor_ge (p b : ℕ) (hn : 0 < n) : p+1+b ≤ factor p b n := by sorry

theorem sort_bound (p b : ℕ) (hm : 0 < m) (hle : m ≤ n) :
    192*SortedJoin.sortNodes p b m ≤ 130000*(n * factor p b n) := by sorry

theorem row_bound (p b : ℕ) (hn : 0 < n) (hle : m ≤ n) :
    m*rowCost p b ≤ 22*(n * factor p b n) := by sorry

theorem price_bound (p b : ℕ) (hm : 0 < m) (K : ℕ) :
    price p b m K ≤ 500000*((m+K)*factor p b (m+K)) := by sorry

def routingGates (K p b h : ℕ) :=
  if 2^p ≤ K then 0 else 2*price p b (h*K) K

theorem routing_bound (p b : ℕ) (hK : 0 < K) (hh : 0 < h) :
    routingGates K p b h ≤ K*(1000000*(h+1)*factor p b ((h+1)*K)) := by sorry

theorem dense_groups (T : ℕ) (hk : 2^p ≤ K) :
    groupCount K p * (2 * groupSize K p * T)^2 ≤ 8*K*T^2 := by sorry

theorem sparse_groups (hk : K < 2^p) :
    groupSize K p = 1 ∧ groupCount K p = 2^p ∧ slots K p h = h*K := by sorry

/-- Aggregate table and weighted call count for M pulses. A unit of weight
is the cost per b² of the controlled data bank. -/
theorem total_bound (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h) :
    M*routingGates K p b h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1000000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The reversible sparse update and the hK capacity argument

Requests may be repeated, missing, or chosen anew at every step. Labels
on occupied addresses are free to disappear as well as appear. No history
of previously occupied addresses needs to be kept.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.PulseSparse

variable {p b m K h : ℕ}

abbrev Local (q : Requests p K) (b : ℕ) := ↥(occupied q) → Word b

def read (q : Requests p K) (x : Modes p b) : Local q b := fun a => x a

def write (q : Requests p K) (x : Modes p b) (y : Local q b) : Modes p b :=
  fun a => if h : a ∈ occupied q then y ⟨a,h⟩ else x a

theorem read_write (q : Requests p K) (x : Modes p b) (y : Local q b) :
    read q (write q x y) = y := by sorry

theorem write_read (q : Requests p K) (x : Modes p b) :
    write q x (read q x) = x := by sorry

theorem write_twice (q : Requests p K) (x : Modes p b) (y z : Local q b) :
    write q (write q x y) z = write q x z := by sorry

theorem write_outside (q : Requests p K) (x : Modes p b) (y : Local q b) (a : Word p)
    (ha : a ∉ occupied q) : x a = write q x y a := by sorry

theorem write_domain (q : Requests p K) (x : Modes p b) (y : Local q b) :
    domain (write q x y) q = domain x q := by sorry

theorem write_bound (q : Requests p K) (x : Modes p b) (y : Local q b)
    (hs : (domain x q).card ≤ m) : (support (write q x y)).card ≤ m := by sorry

/-- Overflow bypasses every local operation before its inverse is requested. -/
def change (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    Frame p b m K :=
  if h : (domain z.x z.q).card ≤ m then
    ⟨write z.q z.x (F z.q (read z.q z.x)), z.q, write_bound _ _ _ h⟩
  else z

theorem change_blocked (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (h : blocked z = true) : change F z = z := by sorry

theorem change_q (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    (change F z).q = z.q := by sorry

theorem change_outside (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (a : Word p) (ha : a ∉ occupied z.q) : z.x a = (change F z).x a := by sorry

theorem change_domain (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    domain (change F z).x (change F z).q = domain z.x z.q := by sorry

theorem change_flag (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    blocked (change F z) = blocked z := by sorry

theorem change_visible (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    visible (change F z) = visible z := by sorry

theorem key_unchanged (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (i : Fin m) : ((opened (change F z)).2.1 i).1 = ((opened z).2.1 i).1 := by sorry

theorem change_apply (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (hz : (domain z.x z.q).card ≤ m) :
    (change F z).x = write z.q z.x (F z.q (read z.q z.x)) := by sorry

theorem frame_ext (z w : Frame p b m K) (hx : z.x = w.x) (hq : z.q = w.q) : z = w := by sorry

theorem change_cancel (F G : ∀ q : Requests p K, Local q b → Local q b)
    (h : ∀ q, Function.LeftInverse (G q) (F q)) (z : Frame p b m K) :
    change G (change F z) = z := by sorry

def reversible (F : ∀ q : Requests p K, Equiv.Perm (Local q b)) :
    Equiv.Perm (Frame p b m K) where
  toFun := change (fun q => F q)
  invFun := change (fun q => (F q).symm)
  left_inv := change_cancel _ _ (fun q => (F q).left_inv)
  right_inv := change_cancel _ _ (fun q => (F q).right_inv)

/-- Every branch, including one chosen from the support of a superposition,
is realized by the same reachable-frame invariant. -/
theorem path_bound (qs : ℕ → Requests p K) (states : ℕ → Modes p b)
    (initial : states 0 = 0)
    (inactive : ∀ i < h, ∀ a, a ∉ occupied (qs i) → states i a = states (i+1) a) :
    (∀ i ≤ h, (support (states i)).card ≤ i*K) ∧
    (∀ i < h, (domain (states i) (qs i)).card ≤ h*K) := by sorry

/-- Starting from vacuum, every pulse fits even its transient union.
No amplitude can encounter the overflow branch along such a path. -/
theorem path_open (qs : ℕ → Requests p K) (states : ℕ → Modes p b)
    (initial : states 0 = 0)
    (inactive : ∀ i < h, ∀ a, a ∉ occupied (qs i) → states i a = states (i+1) a)
    (i : ℕ) (hi : i < h) :
    ∃ z : Frame p b (h*K) K, z.x = states i ∧ z.q = qs i ∧
      opened z = (false,rows (h*K) (states i) (domain (states i) (qs i)),codeQ (qs i)) := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Quantum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Unitary update on the capacity-limited table

A selected pulse can entangle a data register with all occupied modes.
The outside labels specify complete finite blocks. Every enabled block
has its full local dimension, and disabled blocks use the identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.RoutingRecord
open scoped Classical Matrix
namespace FourierSchur.PulseSparse

variable {p b m K : ℕ} {D : Type}

abbrev Config (p b m : ℕ) (D : Type) := {x : Modes p b // (support x).card ≤ m} × D
abbrev Slice (q : Requests p K) (b : ℕ) (D : Type) := Local q b × D

def spectator (q : Requests p K) (x : Config p b m D) :
    {a : Word p // a ∉ occupied q} → Word b := fun a => x.1.val a

def enabled (q : Requests p K) (x : Config p b m D) : Prop := (domain x.1.val q).card ≤ m

def project (q : Requests p K) (x : Config p b m D) : Slice q b D := (read q x.1.val,x.2)

def inject (q : Requests p K) (x : Config p b m D) (h : enabled q x) (v : Slice q b D) :
    Config p b m D := (⟨write q x.1.val v.1,write_bound _ _ _ h⟩,v.2)

theorem project_inject (q : Requests p K) (x : Config p b m D) (h : enabled q x)
    (v : Slice q b D) : project q (inject q x h v) = v := by sorry

theorem spectator_inject (q : Requests p K) (x : Config p b m D) (h : enabled q x)
    (v : Slice q b D) : spectator q (inject q x h v) = spectator q x := by sorry

theorem config_ext (q : Requests p K) {x y : Config p b m D}
    (hs : spectator q x = spectator q y) (ha : project q x = project q y) : x = y := by sorry

theorem inject_project (q : Requests p K) (x y : Config p b m D) (h : enabled q x)
    (hs : spectator q x = spectator q y) : inject q x h (project q y) = y := by sorry

theorem enabled_iff (q : Requests p K) {x y : Config p b m D}
    (hs : spectator q x = spectator q y) : enabled q x ↔ enabled q y := by sorry

variable [DecidableEq D]

def extend (m : ℕ) (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ) :
    Matrix (Config p b m D) (Config p b m D) ℂ := Matrix.of fun x y =>
  if enabled q x then
    if spectator q x = spectator q y then U (project q x) (project q y) else 0
  else if x = y then 1 else 0

theorem extend_off (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hs : spectator q x ≠ spectator q y) : extend m q U x y = 0 := by sorry

theorem extend_bypass (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hh : ¬ enabled q x) :
    extend m q U x y = if x = y then 1 else 0 := by sorry

theorem extend_local (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hx : enabled q x) (hy : spectator q y = spectator q x)
    (v : Slice q b D) : extend m q U y (inject q x hx v) = U (project q y) v := by sorry

variable [Fintype D]

theorem extend_row (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x : Config p b m D) (hx : enabled q x) (f : Config p b m D → ℂ) :
    ∑ y, extend m q U x y * f y = ∑ v, U (project q x) v * f (inject q x hx v) := by sorry

theorem extend_unitary (m : ℕ) (q : Requests p K)
    (U : Matrix.unitaryGroup (Slice q b D) ℂ) :
    extend m q U.val ∈ Matrix.unitaryGroup (Config p b m D) ℂ := by sorry

theorem propagate (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (v : Config p b m D → ℂ) (x : Config p b m D)
    (h : (extend m q U *ᵥ v) x ≠ 0) :
    ∃ y, v y ≠ 0 ∧ spectator q y = spectator q x ∧
      (support x.1.val).card ≤ (support y.1.val).card + K := by sorry

noncomputable def evolve (m : ℕ) (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) :
    ℕ → Config p b m D → ℂ
  | 0 => fun x => if x.1.val = 0 then v x.2 else 0
  | i+1 => extend m (qs i) (U i).val *ᵥ evolve m qs U v i

theorem evolve_support (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) (i : ℕ)
    (x : Config p b m D) (h : evolve m qs U v i x ≠ 0) :
    (support x.1.val).card ≤ i*K := by sorry

theorem evolve_unblocked (h : ℕ) (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) (i : ℕ) (hi : i < h)
    (x : Config p b (h*K) D) (hx : evolve (h*K) qs U v i x ≠ 0) : enabled (qs i) x := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Actual word fibers and the combined dense / sparse cost

Changing a compacted group word leaves the entire request register intact,
including multiplicities and positions. This property is needed to erase
that register coherently after a controlled group operation.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.Moments FourierSchur.SiteWidth
open FourierSchur.PulseCompact (letters)
namespace FourierSchur.PulseSparse

variable {p b m K k l h : ℕ}

theorem group_insert (a : Word p) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) (i : Fin k) :
    groupOf (PulseCompact.insert (letters 1 a) s x z i) =
      groupOf (PulseCompact.insert (letters 1 a) s x w i) := by sorry

theorem request_insert (K : ℕ) (a : Word p) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) :
    request K (PulseCompact.insert (letters 1 a) s x z) =
      request K (PulseCompact.insert (letters 1 a) s x w) := by sorry

theorem requests_left (K : ℕ) (a : Word p) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) (v : Fin l → Symbol p) :
    requests K (false,PulseCompact.insert (letters 1 a) s x z,v) =
      requests K (false,PulseCompact.insert (letters 1 a) s x w,v) := by sorry

theorem requests_right (K : ℕ) (a : Word p) (s : Finset (Fin l)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) (v : Fin k → Symbol p) :
    requests K (true,v,PulseCompact.insert (letters 1 a) s x z) =
      requests K (true,v,PulseCompact.insert (letters 1 a) s x w) := by sorry

theorem same_union (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a) :
    domain x.x (requests K x.data) = domain y.x (requests K y.data) ∧
      (dst K x).1 = (dst K y).1 := by sorry

theorem same_rows (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a)
    (hz : (dst K x).1 = false) (i : Fin m) :
    ((dst K x).2.1 i).1 = ((dst K y).2.1 i).1 := by sorry

theorem access_bound (p b : ℕ) (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K) :
    accessPrice p b m k l K ≤ 510000*((m+K)*factor p b (m+K)) := by sorry

def actualRouting (K p b k l h : ℕ) :=
  if 2^p ≤ K then 0 else 2*accessPrice p b (h*K) k l K

theorem actual_routing_bound (p b : ℕ) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K) (hl : l ≤ K) :
    actualRouting K p b k l h ≤ K*(1020000*(h+1)*factor p b ((h+1)*K)) := by sorry

/-- Two directions of the clean table circuit and the complete weighted
group-bank term. The factor multiplying the latter is kept explicit. -/
theorem actual_total_bound (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*actualRouting K p b k l h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1020000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Selection flags on all sparse rows

One batched sorted join computes the exact membership bits. Both padding
and repeated requests are admitted. No occupied group is acted on twice.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.PulseSparse

variable {p b m K k l : ℕ}

def updates (q : Requests p K) (j : Fin K) := (codeQ q j,codeQ q j)
def keys (t : Table p b m) (i : Fin m) := (t i).1

def hits (z : Frame p b m K) (i : Fin m) : Bool :=
  (SortedJoin.answer (SparseLookup.merged (updates z.q) (keys (opened z).2.1))
    (Fin.natAdd K i)).1

def selected (z : Frame p b m K) (i : Fin m) : Bool :=
  (!blocked z && hits z i) && decide (((opened z).2.1 i).1 < stop p)

theorem hits_iff (z : Frame p b m K) (i : Fin m) :
    hits z i = true ↔ ∃ j, codeQ z.q j = ((opened z).2.1 i).1 := by sorry

theorem selected_iff (z : Frame p b m K) (i : Fin m) :
    selected z i = true ↔ blocked z = false ∧
      ∃ a ∈ occupied z.q, ((opened z).2.1 i).1 = key a := by sorry

theorem selected_once (z : Frame p b m K) (hz : blocked z = false)
    (a : Word p) (ha : a ∈ occupied z.q) :
    ∃! i, selected z i = true ∧ (opened z).2.1 i = (key a,z.x a) := by sorry

theorem selected_bypass (z : Frame p b m K) (hz : blocked z = true) (i : Fin m) :
    selected z i = false := by sorry

def hitCost (p m K : ℕ) :=
  (K+m)*((p+1+1)*2) + SortedJoin.nodes (p+1) (p+1) (K+m)

theorem hits_cost (p b m K : ℕ) :
    From (opened (p:=p) (b:=b) (m:=m) (K:=K)) hits (hitCost p m K) := by sorry

def selectCost (p m K : ℕ) := hitCost p m K + m*(4*(p+1)+9)

theorem selected_cost (p b m K : ℕ) :
    From (opened (p:=p) (b:=b) (m:=m) (K:=K)) selected (selectCost p m K) := by sorry

def marked (K : ℕ) (z : Carrier p b m k l) : (Bool × Raw p b m k l) × (Fin m → Bool) :=
  (dst K z,selected (frame K z))

theorem marked_forward (p b m k l K : ℕ) :
    From (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (marked K)
      (queryCost K p + forwardCost p b m K + selectCost p m K) := by sorry

theorem marked_backward (p b m k l K : ℕ) :
    From (marked (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K) src (compressCost p b m) := by sorry

def markedPrice (p b m k l K : ℕ) := accessPrice p b m k l K + 192*selectCost p m K + 3*m

theorem marked_circuit (p b m k l K : ℕ) :
    Reach (fun z : Carrier p b m k l => NandCompiler.ket (code (src z)))
      (fun z => NandCompiler.ket (code (marked K z))) (markedPrice p b m k l K) := by sorry

theorem marked_physical (p b m k l K : ℕ) :
    PhysicalRouting.Reversible (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (marked K)
      (markedPrice p b m k l K) := by sorry

theorem select_bound (p b : ℕ) (hm : 0 < m) (K : ℕ) :
    192 * selectCost p m K ≤ 270000 * ((m+K)*factor p b (m+K)) := by sorry

theorem marked_bound (p b : ℕ) (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K) :
    markedPrice p b m k l K ≤ 800000*((m+K)*factor p b (m+K)) := by sorry

def markedRouting (K p b k l h : ℕ) :=
  if 2^p ≤ K then 0 else 2*markedPrice p b (h*K) k l K

theorem marked_total_bound (p b T M q unit : ℕ) {h : ℕ} (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*markedRouting K p b k l h + M*q*Moments.slots K p h*(2*Moments.groupSize K p*T)^2*unit ≤
    K*(M*(1600000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Charged sparse table with the actual routed data words

The gate count includes extraction of the request lists, insertion,
selection, compression, erasure of the overflow bit and all scratch.
In the sparse branch the logarithmic factor is bounded using K < 2^p.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.Moments
open FourierSchur.HaarPulse FourierSchur.HaarTail
namespace FourierSchur.PulseSparse

variable {p b m K k l h w : ℕ}

def joint (d : Pulse (2^p) 1) (v : PairWords k l (2^p) 1)
    (x : Labels p w) (hs : (support (modeWords x)).card ≤ m) : Carrier p (4*w) m k l :=
  ⟨modeWords x,(d.which,v),hs⟩

theorem marked_once (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (v : PairWords k l (2^p) 1) (x : Labels p w) (hs : (support (modeWords x)).card ≤ m)
    (hu : (domain (modeWords x) (requests K (d.which,v))).card ≤ m)
    (a : Word p) (ha : 0 < routeCount d a v) :
    let z := joint d v x hs
    ∃! i, (marked K z).2 i = true ∧ (marked K z).1.2.1 i = (key a,modeWords x a) := by sorry

theorem marked_vacuum (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (v : PairWords k l (2^p) 1) (x : Labels p w) (hs : (support (modeWords x)).card ≤ m)
    (hu : (domain (modeWords x) (requests K (d.which,v))).card ≤ m)
    (a : Word p) (ha : 0 < routeCount d a v) (hz : ∀ u, x (axis a u) = 0) :
    let z := joint d v x hs
    ∃! i, (marked K z).2 i = true ∧ (marked K z).1.2.1 i = (key a,0) := by sorry

theorem marked_off (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (v : PairWords k l (2^p) 1) (x : Labels p w) (hs : (support (modeWords x)).card ≤ m)
    (i : Fin m) (hi : (marked K (joint d v x hs)).2 i = true) :
    ∃ a, 0 < routeCount d a v ∧ (marked K (joint d v x hs)).1.2.1 i = (key a,modeWords x a) := by sorry

theorem marks_stable (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a) :
    (marked K x).2 = (marked K y).2 := by sorry

def poly (p b h : ℕ) := (p+1+b+(1+h+p)) * (1+h+p)^2

theorem factor_sparse (b h : ℕ) (hs : K < 2^p) : factor p b ((h+1)*K) ≤ poly p b h := by sorry

theorem total_polynomial (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*markedRouting K p b k l h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1600000*(h+1)*poly p b h) + (4*(2+h)*M*q*T^2)*unit) := by sorry

end FourierSchur.PulseSparse

end
end

-- Pulse Route Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Near-linear Boolean and physical costs of the word-wide router

The three types of networks have lengths k+m, k+m*B and m*B+k.
In particular no network has size k*m merely to recover group masks.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open FourierSchur.StableRouting
namespace FourierSchur.PulseRoute

variable {N a b c k m p w B t : ℕ}

def logSize (N : ℕ) := Nat.clog 2 (2*N)
def span (p w N : ℕ) := p+1+(w+1)+2*logSize N
def mass (p w N : ℕ) := N*span p w N*(logSize N)^2

theorem mass_base (p w : ℕ) (hN : 0 < N) : N ≤ mass p w N := by sorry

theorem mass_bound (hN : 0 < N) (hk : k ≤ N) (ht : t ≤ c*span p w N) :
    k*t ≤ c*mass p w N := by sorry

theorem node_bound (hk : 0 < k) (hn : k ≤ N) (hw : a+b+logSize N ≤ span p w N) :
    192*SortedJoin.nodes a b k ≤ 130000*mass p w N := by sorry

theorem rank_bound (w : ℕ) (hk : 0 < k) (hn : k ≤ N) :
    192*rankCost (p+1) k ≤ 150000*mass p w N := by sorry

theorem lookup_bound (hk : 0 < k+m) (hn : k+m ≤ N) (hw : a+b+logSize N ≤ span p w N) :
    192*lookupCost a b k m ≤ 135000*mass p w N := by sorry

theorem linear_bound (p w : ℕ) (hk : 0 < k+m) (hn : k+m ≤ N) (hb : k+m*B ≤ N) :
    192*(2+k*((p+1)*2) + m*(4*(p+1)+9+widthN (k+m)*3)
      + 2*keysCost p k m B + 2*tailCost w k) +
      3*(inputWidth p w k m+outputWidth p w k m B) ≤ 30000*mass p w N := by sorry

theorem price_bound (p w k : ℕ) (hm : 0 < m) (hB : 0 < B)
    (hn : k+m*B ≤ N) : price p w k m B ≤ 600000*mass p w N := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Route Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sparse lanes taken directly from the marked mode table

The table may contain nonzero dormant groups. Only active rows become
requests. A bypassed table has no requests, even on occupied addresses.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.SiteWidth
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Frame Carrier marked selected opened blocked Requests codeQ
  key stop occupied selected_iff opened_rep selected_once constant mux)
namespace FourierSchur.PulseRoute

variable {k l p m u K w B : ℕ}

def low (v : Word (p+1)) : Word p := ⟨v.val % 2^p,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem low_key (a : Word p) : low (key a) = a := by sorry

def slots (z : Frame p u m K) (s : Fin m) : Option (Word p) :=
  if selected z s then some (low ((opened z).2.1 s).1) else none

theorem slots_iff (z : Frame p u m K) (s : Fin m) (a : Word p) :
    slots z s = some a ↔ selected z s = true ∧ ((opened z).2.1 s).1 = key a := by sorry

theorem slots_unique (z : Frame p u m K) : Unique (slots z) := by sorry

theorem slots_complete (z : Frame p u m K) (hz : blocked z = false) (a : Word p)
    (ha : a ∈ occupied z.q) : ∃! i, slots z i = some a := by sorry

theorem slots_bypass (z : Frame p u m K) (hz : blocked z = true) (i : Fin m) :
    slots z i = none := by sorry

theorem code_slots (z : Frame p u m K) (i : Fin m) :
    codeQ (slots z) i = if selected z i then ((opened z).2.1 i).1 else stop p := by sorry

def sparse (B : ℕ) (z : Frame p u m K) (x : Source p w k) : Layout p w k m B :=
  bank B (slots z) x

theorem sparse_inj (B : ℕ) (z : Frame p u m K) :
    Function.Injective (sparse (w:=w) (k:=k) B z) := by sorry

theorem sparse_length (B : ℕ) (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : slots z s = some a) :
    ((sparse B z x).2 s).1.val = (packed a x).1.card := by sorry

theorem sparse_body (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : slots z s = some a) (j : Fin B) :
    (((sparse B z x).2 s).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by sorry

theorem sparse_none (B : ℕ) (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (h : slots z s = none) : (sparse B z x).2 s = (0,fun _ => 0) := by sorry

theorem sparse_bypass (B : ℕ) (z : Frame p u m K) (hz : blocked z = true) (x : Source p w k) :
    (∀ s, (sparse B z x).2 s = (0,fun _ => 0)) ∧
    (∀ i, ((sparse B z x).1.2 i).2.2 = body (x i)) := by sorry

section Fiber
open FourierSchur.PulseCompact (letters OutsideOnly)
variable (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
  (hx : OutsideOnly (letters (2^w) a) S x)
include hx

theorem sparse_spectators (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (sparse B r (family a S x z)).1 = (sparse B r (family a S x v)).1 ∧
    (∀ s, s ≠ t → (sparse B r (family a S x z)).2 s = (sparse B r (family a S x v)).2 s) ∧
    ((sparse B r (family a S x z)).2 t).1 = ((sparse B r (family a S x v)).2 t).1 := by sorry

theorem sparse_family (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (z : Tableaux.Word S.card (2*2^w)) (j : Fin B) :
    (((sparse B r (family a S x z)).2 t).2 j).val =
      if h : S.card ≤ B ∧ j.val < S.card then (z ⟨j.val,h.2⟩).val else 0 := by sorry

theorem sparse_long (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (hs : B < S.card) (z : Tableaux.Word S.card (2*2^w)) :
    (∀ j, ((sparse B r (family a S x z)).2 t).2 j = 0) ∧
    (∀ i ∈ S, ((sparse B r (family a S x z)).1.2 i).2.2 = body (family a S x z i)) := by sorry

end Fiber

end FourierSchur.PulseRoute

end
end

-- Pulse Route Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Connecting the sparse word bank to the mode-table circuit

The same two join networks are used as in the dense case. The requests
are extracted from the live rows of the opened table. The other word,
pulse side, labels, validity flags and overflow bit pass through.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Frame Carrier marked selected opened blocked Requests codeQ
  key stop occupied selected_iff opened_rep selected_once constant mux)
namespace FourierSchur.PulseRoute

variable {k l p m u K w B : ℕ}

abbrev Header (p u m : ℕ) := (Bool × PulseSparse.Table p u m) × (Fin m → Bool)

def header (z : Frame p u m K) : Header p u m :=
  ((blocked z,(opened z).2.1),selected z)

def slotCost (p m : ℕ) := m*(2+(p+1)*3)

theorem slot_cost (p u m K : ℕ) :
    From (header (p:=p) (u:=u) (m:=m) (K:=K)) (fun z => codeQ (slots z)) (slotCost p m) := by sorry

theorem sparse_forward (p u m K w k B : ℕ) :
    From (fun z : Frame p u m K × Source p w k => (header z.1,z.2))
      (fun z => (header z.1,sparse B z.1 z.2)) (slotCost p m + forwardCost p w k m B) := by sorry

theorem sparse_backward (p u m K w k B : ℕ) :
    From (fun z : Frame p u m K × Source p w k => (header z.1,sparse B z.1 z.2))
      (fun z => (header z.1,z.2)) (reverseCost p w k m B) := by sorry

abbrev SparseOutput (p u m k l B : ℕ) :=
  (Header p u m × Layout p 0 k m B) × Bool × Source p 0 l

def left (K B : ℕ) (z : Carrier p u m k l) : SparseOutput p u m k l B :=
  let r := PulseSparse.frame K z
  ((header r,sparse B r z.data.2.1),z.data.1,z.data.2.2)

def right (K B : ℕ) (z : Carrier p u m k l) : SparseOutput p u m l k B :=
  let r := PulseSparse.frame K z
  ((header r,sparse B r z.data.2.2),z.data.1,z.data.2.1)

theorem left_forward (p u m k l K B : ℕ) :
    From (marked (p:=p) (b:=u) (m:=m) (k:=k) (l:=l) K) (left K B)
      (slotCost p m + forwardCost p 0 k m B) := by sorry

theorem right_forward (p u m k l K B : ℕ) :
    From (marked (p:=p) (b:=u) (m:=m) (k:=k) (l:=l) K) (right K B)
      (slotCost p m + forwardCost p 0 l m B) := by sorry

theorem left_backward (p u m k l K B : ℕ) :
    From (left (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) (marked K) (reverseCost p 0 k m B) := by sorry

theorem right_backward (p u m k l K B : ℕ) :
    From (right (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) (marked K) (reverseCost p 0 l m B) := by sorry

def extra (p u m k l : ℕ) := 192*slotCost p m + 6*(1+PulseSparse.rawWidth p u m k l + m)

def sparsePrice (p u m k l K B : ℕ) :=
  PulseSparse.markedPrice p u m k l K + (price p 0 k m B + extra p u m k l)

theorem header_width (p u m : ℕ) :
    width (Header p u m) = 1+m*(p+1+u)+m := by sorry

theorem sparse_output_width (p u m k l B : ℕ) :
    width (SparseOutput p u m k l B) =
      ((1+m*(p+1+u)+m)+outputWidth p 0 k m B)+(1+l*(p+1)) := by sorry

theorem left_circuit (p u m k l K B : ℕ) :
    Reach (fun z : Carrier p u m k l => NandCompiler.ket (code (PulseSparse.src z)))
      (fun z => NandCompiler.ket (code (left K B z))) (sparsePrice p u m k l K B) := by sorry

theorem right_circuit (p u m k l K B : ℕ) :
    Reach (fun z : Carrier p u m k l => NandCompiler.ket (code (PulseSparse.src z)))
      (fun z => NandCompiler.ket (code (right K B z))) (sparsePrice p u m l k K B) := by sorry

theorem left_inj (p u m k l K B : ℕ) :
    Function.Injective (left (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) := by sorry

theorem right_inj (p u m k l K B : ℕ) :
    Function.Injective (right (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Route Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The two regimes of H.1 have a common K times polynomial router budget

Here p is the padded alphabet exponent, u the number of bits in the four
sparse mode labels together, T the integer cutoff, and B the square of
the local padded alphabet. The proof specializes every network length.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open FourierSchur.Moments
namespace FourierSchur.PulseRoute

variable {K p k l m h T N : ℕ}

def overhead (h T : ℕ) := 1 + 4*(2+h)*T^2
def scale (K h T : ℕ) := 1+Nat.clog 2 K+overhead h T
def cap (K p T : ℕ) := (2*groupSize K p*T)^2

theorem cap_pos (K p : ℕ) (hT : 0 < T) : 0 < cap K p T := by sorry

theorem total_size (p h T : ℕ) (hk : k ≤ K) :
    k + Moments.slots K p h * cap K p T ≤ K * overhead h T := by sorry

theorem scale_bound (K h T : ℕ) : logSize (K * overhead h T) ≤ scale K h T := by sorry

def poly (p d h T : ℕ) := overhead h T * (p+2+2*(1+d+overhead h T)) *
  (1+d+overhead h T)^2

theorem mass_poly (K p h T a b : ℕ) (hab : a+b ≤ p) :
    mass a b (K*overhead h T) ≤ K * poly p (Nat.clog 2 K) h T := by sorry

theorem extra_bound (p u : ℕ) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) :
    extra p u m k l ≤ 1500*((m+K)*PulseSparse.factor p u (m+K)) := by sorry

def rate (p u d h T : ℕ) :=
  600000*poly p d h T + 802000*(h+1)*PulseSparse.poly p u h

theorem dense_bound (u h : ℕ) (hd : 2^p ≤ K) (hk : k ≤ K) (hT : 0 < T) :
    price (p-groupBits K p) (groupBits K p) k (groupCount K p) (cap K p T) ≤
    K * rate p u (Nat.clog 2 K) h T := by sorry

theorem sparse_bound (u : ℕ) (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    sparsePrice p u (h*K) k l K (cap K p T) ≤ K * rate p u (Nat.clog 2 K) h T := by sorry

def routePrice (K p u k l h T : ℕ) :=
  if 2^p ≤ K then price (p-groupBits K p) (groupBits K p) k (groupCount K p) (cap K p T)
  else sparsePrice p u (h*K) k l K (cap K p T)

theorem combined_bound (p u : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    routePrice K p u k l h T ≤ K * rate p u (Nat.clog 2 K) h T := by sorry

theorem full_charge (p u M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    M*2*routePrice K p u k l h T + M*q*Moments.slots K p h*cap K p T*unit ≤
    K*(M*2*rate p u (Nat.clog 2 K) h T + (4*(2+h)*M*q*T^2)*unit) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Route Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sparse pulse fibers with simultaneous data and auxiliary changes

Each occupied group has a unique physical slot. A local unitary can
change both the compacted short word and the selected auxiliary labels
without affecting the registers outside that slot. This includes creating
or erasing the last nonzero occupation word at the active address.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.SiteWidth
open FourierSchur.PulseCompact (letters OutsideOnly)
open FourierSchur.PulseSparse (Frame Carrier marked selected opened blocked Requests codeQ
  key stop occupied selected_iff opened_rep selected_once constant mux domain visible)
namespace FourierSchur.PulseRoute

variable {k l p m u K w B : ℕ}

theorem occupied_iff (z : Frame p u m K) (hz : blocked z = false) (a : Word p) :
    (∃! i, slots z i = some a) ↔ a ∈ occupied z.q := by sorry

theorem active_left (hk : k ≤ K) (z : Carrier p u m k l) (hd : z.data.1 = false)
    (hz : blocked (PulseSparse.frame K z) = false) (a : Word p) :
    (∃! i, slots (PulseSparse.frame K z) i = some a) ↔
      0 < HaarTail.groupCountWord a z.data.2.1 := by sorry

theorem active_right (hl : l ≤ K) (z : Carrier p u m k l) (hd : z.data.1 = true)
    (hz : blocked (PulseSparse.frame K z) = false) (a : Word p) :
    (∃! i, slots (PulseSparse.frame K z) i = some a) ↔
      0 < HaarTail.groupCountWord a z.data.2.2 := by sorry

theorem slots_stable {z y : Frame p u m K} (hq : z.q = y.q) (hz : blocked z = false)
    (hs : ∀ a, a ∉ occupied z.q → z.x a = y.x a) :
    blocked y = false ∧ visible z = visible y ∧ selected z = selected y ∧ slots z = slots y := by sorry

theorem label_stable {z y : Frame p u m K} (a : Word p) (t : Fin m)
    (ht : slots z t = some a) (hq : z.q = y.q)
    (ha : ∀ b, b ≠ a → z.x b = y.x b) :
    blocked z = blocked y ∧ selected z = selected y ∧ slots z = slots y ∧
    ∀ i, i ≠ t → (opened z).2.1 i = (opened y).2.1 i := by sorry

theorem joint_spectators (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
    (hx : OutsideOnly (letters (2^w) a) S x) (z y : Frame p u m K)
    (t : Fin m) (ht : slots z t = some a) (hq : z.q = y.q)
    (ha : ∀ b, b ≠ a → z.x b = y.x b) (hs : S.card ≤ B)
    (d e : Tableaux.Word S.card (2*2^w)) :
    let Z := sparse B z (family a S x d)
    let Y := sparse B y (family a S x e)
    blocked z = blocked y ∧ selected z = selected y ∧
    (∀ i, i ≠ t → (opened z).2.1 i = (opened y).2.1 i) ∧
    Z.1 = Y.1 ∧ (∀ i, i ≠ t → Z.2 i = Y.2 i) ∧ (Z.2 t).1 = (Y.2 t).1 := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Word Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact basis strings on the group inlet -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open Control (pack flat)
open Tableaux (Word)
open Finset
open scoped Classical Matrix
variable {n m u b g r K κ τ : ℕ}

def concat (x : Bits m) (y : Bits n) := pack (flat m n) y x

theorem concat_ket (x : Bits m) (y : Bits n) :
    tagged x (ket y) = ket (concat x y) := by sorry

theorem letterInclusion (e : Fin u ↪ Fin b) (x : Word n b) (y : Word n u) :
    wordInclusion n e x y = if x = e ∘ y then 1 else 0 := by sorry

theorem wordSum {E : Type} [AddCommMonoid E] [Module ℂ E] (e : Fin u ↪ Fin b)
    (x : Word n u → ℂ) (f : Word n b → E) :
    ∑ y, (wordInclusion n e *ᵥ x) y • f y = ∑ z, x z • f (e ∘ z) := by sorry

def inletBits (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2) (R : Input r κ τ)
    (x : Word n (2*r)) : Bits (totalWidth K r b κ τ) :=
  concat (off (k:=K+b^2) ⟨n,by omega⟩) (concat (code R)
    (SchurFront.variableWord hb (n:=b^2) ⟨n,by omega⟩ (Fin.castLEEmb hr ∘ x)))

theorem inlet_word (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) (v : Word n (2*r) → ℂ) :
    inlet K hr hb h R (WithLp.toLp 2 v) = ∑ z, v z • ket (inletBits K hr hb h R z) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Word Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Basis strings including the untouched payload on a long group -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open Tableaux (Word)
open Finset
open scoped Classical Matrix
variable {n m u b g r K κ τ : ℕ}

def branchBits (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K) (R : Input r κ τ)
    (p : Option (Word n (2*r)) → Bits m) (x : Word n (2*r)) :
    Bits (m + totalWidth K r b κ τ) :=
  if hs : n ≤ b^2 then concat (p none) (inletBits K hr hb hs R x)
  else concat (p (some x)) (concat (off (k:=K+b^2) ⟨n,by omega⟩)
    (fun _ : Fin (payloadWidth r b κ τ) => false))

theorem branch_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K) (R : Input r κ τ)
    (p : Option (Word n (2*r)) → Bits m) (v : Word n (2*r) → ℂ) :
    ∑ i, tagged (p i) (packetPart hr hb hn R v i) =
      ∑ z, v z • ket (branchBits hr hb hn R p z) := by sorry

variable {k l : ℕ}
def rowBits {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (R : ℕ → Input r κ τ)
    (v : Word l (2*(g*r))) (w : Packed k (letters r a)) :=
  branchBits hr hb (mask_le hk w.1) (R w.1.card)
    (fun i => p (v,⟨w.1,w.2.1,i⟩)) w.2.2

theorem row_word {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (R : ℕ → Input r κ τ) (x : Distribution k l r a) :
    join p (distribute hr hb hk R x) =
      ∑ v, ∑ w : Packed k (letters r a),
        x v w.1 w.2.1 w.2.2 • ket (rowBits hr hb hk p R v w) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Word Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable order on the full computational basis, including all spectator words -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate
open Tableaux (Word)
open Finset
open scoped Classical Matrix
variable {k l n m u b g r K κ τ : ℕ}

def groupBits (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis g r → ZMod (2^κ)) (X : PairWords k l g r) :=
  rowBits hr hb hk (address (k:=k) (l:=l) (r:=r) (a:=a))
    (fun n => register a dual y n v z) X.2 ((order k (letters r a)).symm X.1)

def readRow (a : Fin g) (x : PairWords k l g r → ℂ) : Distribution k l r a :=
  fun w s i z => x (insert (letters r a) s i.val z,w)

theorem group_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis g r → ZMod (2^κ)) (x : PairWords k l g r → ℂ) :
    assembled hr hb hk (address (k:=k) (l:=l) (r:=r) (a:=a)) dual y v z (readRow a x) =
      ∑ w, x w • ket (groupBits hr hb hk a dual y v z w) := by sorry

theorem group_mass (a : Fin g) (x : PairWords k l g r → ℂ) :
    mass (readRow a x) = ∑ w, ‖x w‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Place Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Choosing one signal and its data row by a fixed permutation of addresses

The physical register, including its width, is independent of the row.
All signals are stored once. The remaining data word and the shared
metadata are spectators and are not replicated inside a row.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit
variable {m M : ℕ}

abbrev Payload (V D R : Type) (m : ℕ) := V × D × (Fin m → R)
abbrev Full (E S V D R : Type) (m : ℕ) := (E × (Fin m → S)) × Payload V D R m
abbrev Front (E S : Type) (t : Fin m) := E × (Other t → S)
abbrev Idle (V D R : Type) (t : Fin m) := V × D × (Other t → R)
abbrev Table (S V D R : Type) (t : Fin m) := Idle V D R t × S × R
abbrev Sliced (E S V D R : Type) (t : Fin m) := Front E S t × Table S V D R t

variable {X E S V D R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding D] [Encoding R]

def label (t : Fin m) (env : E) (f : Fin m → S) : Front E S t := (env,without t f)

def idle (t : Fin m) (x : Payload V D R m) : Idle V D R t :=
  (x.1,x.2.1,without t x.2.2)

def table (t : Fin m) (s : S) (x : Payload V D R m) : Table S V D R t :=
  (idle t x,s,x.2.2 t)

def slice (t : Fin m) (z : Full E S V D R m) : Sliced E S V D R t :=
  (label t z.1.1 z.1.2,table t (z.1.2 t) z.2)

def leftSlice (t : Fin m) (env : X → E) (f : X → Fin m → S) :
    Wiring (fun x => (env x,f x)) (fun x => (label t (env x) (f x),f x t)) :=
  ((Wiring.refl env).pair (cut t f)).trans
    (assoc env (fun x => without t (f x)) (fun x => f x t))

def rightSlice (t : Fin m) (v : X → V) (d : X → D) (r : X → Fin m → R) :
    Wiring (fun x => (v x,d x,r x)) (fun x => (idle t (v x,d x,r x),r x t)) :=
  ((Wiring.refl v).pair (((Wiring.refl d).pair (cut t r)).trans
    (assoc d (fun x => without t (r x)) (fun x => r x t)))).trans
      (assoc v (fun x => (d x,without t (r x))) (fun x => r x t))

def rowWiring (E S V D R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding D] [Encoding R]
    (t : Fin m) : Wiring (id : Full E S V D R m → _) (slice t) := by
  let A (z : Full E S V D R m) := label t z.1.1 z.1.2
  let B (z : Full E S V D R m) := z.1.2 t
  let C (z : Full E S V D R m) := idle t z.2
  let F (z : Full E S V D R m) := z.2.2.2 t
  let L := leftSlice t (fun z : Full E S V D R m => z.1.1) (fun z => z.1.2)
  let J := rightSlice t (fun z : Full E S V D R m => z.2.1) (fun z => z.2.2.1)
    (fun z => z.2.2.2)
  exact ((L.pair J).trans (exchange A B C F)).trans
    (assoc A C (fun z => (B z,F z))).symm

theorem slice_ket (t : Fin m) (z : Full E S V D R m) :
    transport (rowWiring E S V D R t).wires (NandCompiler.ket (code (slice t z))) =
      NandCompiler.ket (code z) := by sorry

theorem width_eq (E S V D R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding D]
    [Encoding R] (t : Fin m) :
    width (Full E S V D R m) =
      width (Front E S t) + (width (Idle V D R t) + width (S × R)) := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Word Injection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Injectivity of the actual group payload with the retained spectators -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate
open Tableaux (Word)
open Finset
open scoped Classical Matrix
variable {k l n m u b g r K κ τ : ℕ}

theorem ket_inj_of_mass {I : Type} [Fintype I] (f : I → Bits n)
    (h : ∀ x : I → ℂ, ‖∑ i, x i • ket (f i)‖^2 = ∑ i, ‖x i‖^2) :
    Function.Injective f := by sorry

theorem group_inj [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis g r → ZMod (2^κ)) :
    Function.Injective (groupBits (l:=l) hr hb hk a dual y v z) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Place Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A row circuit on the common register

The only circuit transformations here are identity extensions of each
existing gate and reassignment of its wire addresses. Clean scratch is
at the end of the common register. Its size is exactly the scratch of U.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit
open PulseCompact (beside defect beside_length)
open Control (flat)
open GridFlagAux (turn)
open ShuffleLift (slot slot_run)
variable {m M n N b : ℕ}
variable (E S V D R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding D] [Encoding R]

abbrev common (m M : ℕ) := width (Full E S V D R m) + (M-width (S × R))

theorem tail_eq (t : Fin m) (h : width (S × R) ≤ M) :
    width (Sliced E S V D R t) + (M-width (S × R)) =
      width (Front E S t) + (width (Idle V D R t)+M) := by sorry

def placed (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) :
    Circuit (common E S V D R m M) :=
  relabel (padWires (rowWiring E S V D R t).wires (M-width (S × R))
    (tail_eq E S V D R t h) rfl)
    (beside (width (Front E S t)) (beside (width (Idle V D R t)) U))

theorem placed_length (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) :
    (placed E S V D R t h U).length = U.length := by sorry

theorem placed_defect (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (x y : Space (width (Sliced E S V D R t))) :
    let T := transport (rowWiring E S V D R t).wires
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _) (T x) (T y)‖ =
      ‖defect (beside (width (Front E S t)) (beside (width (Idle V D R t)) U))
        (Nat.add_le_add_left (Nat.add_le_add_left h (width (Idle V D R t))) (width (Front E S t)))
        x y‖ := by sorry

theorem beside_slot (c : Circuit N) (h : n ≤ N) (z : Bits b) (x y : Space n) :
    defect (beside b c) (Nat.add_le_add_left h b)
      (slot (turn (flat b n)) z x) (slot (turn (flat b n)) z y) =
      slot (turn (flat b N)) z (defect c h x y) := by sorry

def embed (t : Fin m) (z : Front E S t) :
    Space (width (Table S V D R t)) →ₗᵢ[ℂ] Space (width (Full E S V D R m)) :=
  (transport (rowWiring E S V D R t).wires).toLinearIsometry.comp
    (slot (turn (flat (width (Front E S t)) (width (Table S V D R t)))) (code z))

theorem embed_ket (t : Fin m) (e : E) (f : Fin m → S) (x : Payload V D R m) :
    embed E S V D R t (label t e f) (NandCompiler.ket (code (table t (f t) x))) =
      NandCompiler.ket (code ((e,f),x)) := by sorry

theorem embed_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) (z : Front E S t)
    (x y : Space (width (Table S V D R t))) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (embed E S V D R t z x) (embed E S V D R t z y)‖ =
      ‖defect (beside (width (Idle V D R t)) U)
        (Nat.add_le_add_left h (width (Idle V D R t))) x y‖ := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Route Place Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Coherent action with orthogonal external labels

The retained labels may include extra control data and all the grid
coordinates. The other signals may depend arbitrarily on those labels.
No bound involves the number of labels or the number of basis vectors.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit
open PulseCompact (beside defect join join_error)
open Control (flat)
open GridFlagAux (turn)
open ShuffleLift (slot)
open scoped Classical

variable {m M : ℕ} {I : Type} [Fintype I]
variable {E S V D R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding D] [Encoding R]

theorem embed_as_transport (t : Fin m) (z : Front E S t)
    (x : Space (width (Table S V D R t))) :
    embed E S V D R t z x = transport (rowWiring E S V D R t).wires
      (slot (turn (flat (width (Front E S t)) (width (Table S V D R t)))) (code z) x) := by sorry

theorem embed_join (t : Fin m) (z : I → Front E S t) (x : I → Space (width (Table S V D R t))) :
    (∑ i, embed E S V D R t (z i) (x i)) =
      transport (rowWiring E S V D R t).wires (join (fun i => code (z i)) x) := by sorry

theorem whole_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (z : I → Front E S t) (hz : Function.Injective z)
    (x y : I → Space (width (Table S V D R t))) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (∑ i, embed E S V D R t (z i) (x i)) (∑ i, embed E S V D R t (z i) (y i))‖^2 =
      ∑ i, ‖defect (beside (width (Idle V D R t)) U)
        (Nat.add_le_add_left h (width (Idle V D R t))) (x i) (y i)‖^2 := by sorry

theorem whole_compare {n : ℕ} (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (z : I → Front E S t) (hz : Function.Injective z)
    (p : I → Bits n) (hp : Function.Injective p)
    (x y : I → Space (width (Table S V D R t))) :
    let T := beside (width (Idle V D R t)) U
    let j := Nat.add_le_add_left h (width (Idle V D R t))
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (∑ i, embed E S V D R t (z i) (x i)) (∑ i, embed E S V D R t (z i) (y i))‖ =
      ‖defect (beside n T) (Nat.add_le_add_left j n) (join p x) (join p y)‖ := by sorry

def physical (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x : I → ℂ) :=
  ∑ i, x i • NandCompiler.ket (code ((e,f),d i))

def analytic (t : Fin m) (s : S) (d : I → Payload V D R m) (x : I → ℂ) :=
  ∑ i, x i • NandCompiler.ket (code (table t s (d i)))

theorem physical_eq (t : Fin m) (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x : I → ℂ) :
    physical e f d x = embed E S V D R t (label t e f) (analytic t (f t) d x) := by sorry

theorem physical_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x y : I → ℂ) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (physical e f d x) (physical e f d y)‖ =
      ‖defect (beside (width (Idle V D R t)) U) (Nat.add_le_add_left h (width (Idle V D R t)))
        (analytic t (f t) d x) (analytic t (f t) d y)‖ := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Sparse Place Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Control of an entire sparse slot by its stored selection bit

A single controlled version of the local gate list can be reused at
every slot. Both spectator layers are addressed without swaps.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model Control GridFlagAux ShuffleLift BitCircuit
open PulseCompact (beside defect)
variable {m n N a b : ℕ}

def Controls (U : Circuit N) (D : Circuit (N+1)) : Prop :=
  ∀ (ψ : Space (N+1)) (v : Bits 1),
    split (flat N 1) (run D ψ) v =
      if v 0 = true then run U (split (flat N 1) ψ v) else split (flat N 1) ψ v

theorem control (U : Circuit N) :
    ∃ D : Circuit (N+1), D.length ≤ 22*U.length ∧ Controls U D := by sorry

def armed (i : Fin a) (b : ℕ) (D : Circuit (N+1)) : Circuit (a+(b+N)) :=
  place (promote (nest (turn (flat a (b+N))) (turn (flat b N)))
    (bitLayout (flat b a (.inr i)))) D

theorem armed_length (i : Fin a) (b : ℕ) (D : Circuit (N+1)) :
    (armed i b D).length = D.length := by sorry

theorem armed_split (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (ψ : Space (a+(b+N))) (s : Bits a) :
    split (turn (flat a (b+N))) (run (armed i b D) ψ) s =
      if s i then run (beside b U) (split (turn (flat a (b+N))) ψ s)
      else split (turn (flat a (b+N))) ψ s := by sorry

theorem armed_run (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (s : Bits a) (x : Space (b+N)) :
    let L := slot (turn (flat a (b+N))) s
    run (armed i b D) (L x) = L (if s i then run (beside b U) x else x) := by sorry

theorem armed_padded (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (h : n ≤ N) (s : Bits a) (x : Space (b+n)) :
    let L := slot (turn (flat a (b+n))) s
    let j := Nat.add_le_add_left h b
    run (armed i b D) (ReachPad (Nat.add_le_add_left j a) (L x)) =
      slot (turn (flat a (b+N))) s
        (if s i then run (beside b U) (ReachPad j x) else ReachPad j x) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Route Place Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# All grid coordinates, a common header and the nonselected signals

The same auxiliary tail works for every grid point. The comparison
retains exactly the analytic register used by allCells.
-/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit PulseCoordinate
open PulseCompact (beside defect allCells gridBits gridCode grid_inj)
open scoped Classical
variable {m M g r κ : ℕ} {I : Type} [Fintype I]
variable {H S V D R : Type}

abbrev Cells (g r κ : ℕ) := Axis g r → ZMod (2^κ)
abbrev Header (H : Type) (g r κ : ℕ) := H × (Axis g r → BitVec κ)

def header (a : H) (z : Cells g r κ) : Header H g r κ :=
  (a,fun i => (ShearGatesDigits.toMod κ).symm (z i))

theorem header_inj (a : Cells g r κ → H) :
    Function.Injective (fun z => header (a z) z) := by sorry

def retain (t : Fin m) (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S) (z : Cells g r κ) :=
  label t (header (a z) z) (f z)

theorem retain_inj (t : Fin m) (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S) :
    Function.Injective (retain t a f) := by sorry

variable [Encoding H] [Encoding S] [Encoding V] [Encoding D] [Encoding R]

def gridState (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S)
    (d : I → Payload V D R m) (x : Cells g r κ → I → ℂ) :=
  ∑ z, physical (header (a z) z) (f z) d (x z)

def tableGrid (t : Fin m) (f : Cells g r κ → Fin m → S)
    (d : I → Payload V D R m) (x : Cells g r κ → I → ℂ) :=
  allCells (fun z => analytic t (f z t) d (x z))

theorem gridState_eq (t : Fin m) (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S)
    (d : I → Payload V D R m) (x : Cells g r κ → I → ℂ) :
    gridState a f d x =
      ∑ z, embed (Header H g r κ) S V D R t (retain t a f z) (analytic t (f z t) d (x z)) := by sorry

theorem grid_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S)
    (d : I → Payload V D R m) (x y : Cells g r κ → I → ℂ) :
    let T := beside (width (Idle V D R t)) U
    let j := Nat.add_le_add_left h (width (Idle V D R t))
    ‖defect (placed (Header H g r κ) S V D R t h U) (Nat.le_add_right _ _)
      (gridState a f d x) (gridState a f d y)‖ =
      ‖defect (beside (gridBits g r κ) T) (Nat.add_le_add_left j (gridBits g r κ))
        (tableGrid t f d x) (tableGrid t f d y)‖ := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Sparse Place Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A physical selection wire bypasses even the local coordinate transform

An unselected slot is the identity for every possible signal, data
word and oscillator value. On a selected slot, the vector is exactly
the output of the original uncontrolled placement.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit PulseRoutePlace
open Control (flat)
open GridFlagAux (turn)
open ShuffleLift (slot)
open PulseCompact (beside)
variable {m M : ℕ}

abbrev Flags (E : Type) (m : ℕ) := (Fin m → Bool) × E

variable (E S V A R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def index (t : Fin m) : Fin (width (Front (Flags E m) S t)) :=
  flat (width (Flags E m)) (width (Other t → S)) (.inl
    (flat (width (Fin m → Bool)) (width E) (.inl (loc (Fin m) (width Bool) (t,0)))))

theorem read_index (t : Fin m) (z : Front (Flags E m) S t) :
    code z (index E S t) = z.1.1 t := by sorry

def atSlot (t : Fin m) (h : width (S × R) ≤ M) (D : Circuit (M+1)) :
    Circuit (common (Flags E m) S V A R m M) :=
  relabel (padWires (rowWiring (Flags E m) S V A R t).wires (M-width (S × R))
    (tail_eq (Flags E m) S V A R t h) rfl)
    (armed (index E S t) (width (Idle V A R t)) D)

theorem atSlot_length (t : Fin m) (h : width (S × R) ≤ M) (D : Circuit (M+1)) :
    (atSlot E S V A R t h D).length = D.length := by sorry

theorem slot_run (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (z : Front (Flags E m) S t) (x : Space (width (Table S V A R t))) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (embed (Flags E m) S V A R t z x)
    run (atSlot E S V A R t h D) v =
      if z.1.1 t then run (placed (Flags E m) S V A R t h U) v else v := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Route Place Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Exact specialization to the shared bank, including the unselected word

Here p and w are bit widths. The payload capacity B may be set to b²,
and the dense request vector is allGroups p. No uniqueness promise is
needed for the wire-level identities.
-/
set_option autoImplicit false
set_option maxHeartbeats 325000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit RoutingRecord
open PulseRoute (bank Source Count)
open PulseSparse (Requests)
open PulseCompact (beside defect gridBits allCells)
open scoped Classical
variable {k l p w m B M κ : ℕ}
variable {H S : Type} [Encoding H] [Encoding S]

abbrev Meta (p w k m : ℕ) :=
  (Fin m → Word (p+1)) × (Fin k → Word p × Count (k+m) × Word (w+1))

abbrev DataRow (w k m B : ℕ) := Count (k+m) × (Fin B → Word (w+1))
abbrev Two (p w k l : ℕ) := Source p w k × Source p w l
abbrev Ambient (H : Type) (p w κ : ℕ) := Header H (2^p) (2^w) κ

abbrev Register (H S : Type) (p w κ k l m B : ℕ) :=
  Full (Ambient H p w κ) S (Source p w l) (Meta p w k m) (DataRow w k m B) m

abbrev Rest (p w k l B : ℕ) (t : Fin m) :=
  Idle (Source p w l) (Meta p w k m) (DataRow w k m B) t

def contents (q : Requests p m) (B : ℕ) (u : Two p w k l) :
    Payload (Source p w l) (Meta p w k m) (DataRow w k m B) m :=
  (u.2,bank B q u.1)

abbrev Amplitudes (k l p w κ : ℕ) := Cells (2^p) (2^w) κ → Two p w k l → ℂ

abbrev registerState (q : Requests p m) (B : ℕ) (a : Cells (2^p) (2^w) κ → H)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :=
  gridState a f (contents q B) x

theorem registerState_eq (q : Requests p m) (B : ℕ) (a : Cells (2^p) (2^w) κ → H)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :
    registerState q B a f x =
      ∑ z, ∑ u, x z u • NandCompiler.ket (code ((header (a z) z,f z),u.2,bank B q u.1)) := by sorry

abbrev rowGrid (q : Requests p m) (t : Fin m) (B : ℕ)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :=
  tableGrid t f (contents q B) x

theorem rowGrid_eq (q : Requests p m) (t : Fin m) (B : ℕ)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :
    rowGrid q t B f x =
      allCells (fun z => ∑ u, x z u • NandCompiler.ket (code
        ((u.2,(bank B q u.1).1,fun j : {j : Fin m // j ≠ t} => (bank B q u.1).2 j.val),
          f z t,(bank B q u.1).2 t))) := by sorry

abbrev rowGate (H S : Type) [Encoding H] [Encoding S] (p w κ k l B : ℕ) (t : Fin m)
    (h : width (S × DataRow w k m B) ≤ M) (U : Circuit M) :=
  placed (Ambient H p w κ) S (Source p w l) (Meta p w k m) (DataRow w k m B) t h U

theorem register_error (q : Requests p m) (t : Fin m) (B : ℕ)
    (h : width (S × DataRow w k m B) ≤ M) (U : Circuit M)
    (a : Cells (2^p) (2^w) κ → H) (f : Cells (2^p) (2^w) κ → Fin m → S)
    (x y : Amplitudes k l p w κ) :
    let T := beside (width (Idle (Source p w l) (Meta p w k m) (DataRow w k m B) t)) U
    let j := Nat.add_le_add_left h (width (Idle (Source p w l) (Meta p w k m) (DataRow w k m B) t))
    ‖defect (placed (Header H (2^p) (2^w) κ) S (Source p w l) (Meta p w k m) (DataRow w k m B) t h U)
      (Nat.le_add_right _ _) (gridState a f (contents q B) x) (gridState a f (contents q B) y)‖ =
      ‖defect (beside (gridBits (2^p) (2^w) κ) T) (Nat.add_le_add_left j (gridBits (2^p) (2^w) κ))
        (tableGrid t f (contents q B) x) (tableGrid t f (contents q B) y)‖ := by sorry

end FourierSchur.PulseRoutePlace

end
end
