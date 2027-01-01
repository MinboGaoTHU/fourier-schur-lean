import FourierSchur.Interactions.ApproximateDesigns
import Mathlib.LinearAlgebra.UnitaryGroup
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.CircuitPrimitives.PulseCompactPhysical

-- Pulse Sparse Resources
section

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

theorem factor_ge (p b : ℕ) (hn : 0 < n) : p+1+b ≤ factor p b n := by
  have hl : 0 < Nat.clog 2 (2*n) := Nat.clog_pos (by decide) (by omega)
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos hl _))

theorem sort_bound (p b : ℕ) (hm : 0 < m) (hle : m ≤ n) :
    192*SortedJoin.sortNodes p b m ≤ 130000*(n * factor p b n) := by
  have h := SortedJoin.budget_bound p b m hm
  have hs : SortedJoin.sortNodes p b m ≤ SortedJoin.nodes p b m := by
    unfold SortedJoin.nodes
    omega
  have hb : 192*SortedJoin.sortNodes p b m ≤ SortedJoin.budget p b m := by omega
  have hl : Nat.clog 2 (2*m) ≤ Nat.clog 2 (2*n) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
  refine hb.trans ?_
  unfold SortedJoin.budget factor
  rw [← mul_assoc n,← mul_assoc 130000,← mul_assoc 130000]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 130000 hle)
    (by omega)) (Nat.pow_le_pow_left hl 2)

theorem row_bound (p b : ℕ) (hn : 0 < n) (hle : m ≤ n) :
    m*rowCost p b ≤ 22*(n * factor p b n) := by
  have h := factor_ge p b hn
  have hl : rowCost p b ≤ 22*factor p b n := by unfold rowCost; omega
  exact (Nat.mul_le_mul hle hl).trans_eq (by ring)

theorem price_bound (p b : ℕ) (hm : 0 < m) (K : ℕ) :
    price p b m K ≤ 500000*((m+K)*factor p b (m+K)) := by
  let n := m+K
  have hn : 0 < n := by unfold n; omega
  have hm' : m ≤ n := Nat.le_add_right _ _
  have hK : K ≤ n := Nat.le_add_left _ _
  have hf := factor_ge p b hn
  have hu : factor p b n ≤ n * factor p b n := Nat.le_mul_of_pos_left _ hn
  have hs : n ≤ n * factor p b n := Nat.le_mul_of_pos_right _ (by omega)
  have hw := Nat.mul_le_mul hm' hf
  have hv := Nat.mul_le_mul hK (show p+1 ≤ factor p b n by omega)
  have hs₁ := sort_bound p b hm hm'
  have hs₂ := sort_bound p b hn le_rfl
  have hr₁ := row_bound p b hn hm'
  have hr₂ := row_bound p b hn le_rfl
  unfold price forwardCost expandCost compressCost bookWidth
  unfold n at *
  omega

def routingGates (K p b h : ℕ) :=
  if 2^p ≤ K then 0 else 2*price p b (h*K) K

theorem routing_bound (p b : ℕ) (hK : 0 < K) (hh : 0 < h) :
    routingGates K p b h ≤ K*(1000000*(h+1)*factor p b ((h+1)*K)) := by
  unfold routingGates
  split
  · exact Nat.zero_le _
  · have e := price_bound p b (Nat.mul_pos hh hK) K
    calc
      _ ≤ 2*(500000*((h*K+K)*factor p b (h*K+K))) := Nat.mul_le_mul_left _ e
      _ = _ := by rw [show h*K+K = (h+1)*K by ring]; ring

theorem dense_groups (T : ℕ) (hk : 2^p ≤ K) :
    groupCount K p * (2 * groupSize K p * T)^2 ≤ 8*K*T^2 := by
  calc
    _ = 4*(2^p * groupSize K p)*T^2 := by rw [← group_partition K p]; ring
    _ ≤ 4*(2*K)*T^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dense_capacity hk))
    _ = _ := by ring

theorem sparse_groups (hk : K < 2^p) :
    groupSize K p = 1 ∧ groupCount K p = 2^p ∧ slots K p h = h*K := by
  have hr := sparse_group_size hk.le
  have hg := group_partition K p
  rw [hr,mul_one] at hg
  exact ⟨hr,hg,if_neg hk.not_ge⟩

/-- Aggregate table and weighted call count for M pulses. A unit of weight
is the cost per b² of the controlled data bank. -/
theorem total_bound (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h) :
    M*routingGates K p b h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1000000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left M (routing_bound p b hK hh))
    (Nat.mul_le_mul_right unit (pulse_call_weight K p h T M q))).trans_eq ?_
  ring

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Update
section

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
    read q (write q x y) = y := by
  funext a
  simp [read,write,a.property]

theorem write_read (q : Requests p K) (x : Modes p b) :
    write q x (read q x) = x := by
  funext a
  simp [write,read]

theorem write_twice (q : Requests p K) (x : Modes p b) (y z : Local q b) :
    write q (write q x y) z = write q x z := by
  funext a
  by_cases ha : a ∈ occupied q <;> simp [write,ha]

theorem write_outside (q : Requests p K) (x : Modes p b) (y : Local q b) (a : Word p)
    (ha : a ∉ occupied q) : x a = write q x y a := by rw [write,dif_neg ha]

theorem write_domain (q : Requests p K) (x : Modes p b) (y : Local q b) :
    domain (write q x y) q = domain x q :=
  (domain_same _ _ q (write_outside q x y)).symm

theorem write_bound (q : Requests p K) (x : Modes p b) (y : Local q b)
    (hs : (domain x q).card ≤ m) : (support (write q x y)).card ≤ m :=
  (Finset.card_le_card (acquired _ _ q (write_outside q x y))).trans hs

/-- Overflow bypasses every local operation before its inverse is requested. -/
def change (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    Frame p b m K :=
  if h : (domain z.x z.q).card ≤ m then
    ⟨write z.q z.x (F z.q (read z.q z.x)), z.q, write_bound _ _ _ h⟩
  else z

theorem change_blocked (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (h : blocked z = true) : change F z = z := by
  simp only [blocked,decide_eq_true_eq] at h
  rw [change,dif_neg h.not_ge]

theorem change_q (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    (change F z).q = z.q := by rw [change]; split <;> rfl

theorem change_outside (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (a : Word p) (ha : a ∉ occupied z.q) : z.x a = (change F z).x a := by
  rw [change]
  split
  · exact write_outside _ _ _ _ ha
  · rfl

theorem change_domain (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    domain (change F z).x (change F z).q = domain z.x z.q := by
  rw [change_q]
  exact (domain_same _ _ _ (change_outside F z)).symm

theorem change_flag (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    blocked (change F z) = blocked z := by rw [blocked,change_domain]; rfl

theorem change_visible (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K) :
    visible (change F z) = visible z := by
  by_cases h : blocked z = true
  · rw [change_blocked F z h]
  · simp only [visible,change_flag,if_neg h,change_domain]

theorem key_unchanged (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (i : Fin m) : ((opened (change F z)).2.1 i).1 = ((opened z).2.1 i).1 := by
  simp only [opened,change_visible,rows]
  split <;> rfl

theorem change_apply (F : ∀ q : Requests p K, Local q b → Local q b) (z : Frame p b m K)
    (hz : (domain z.x z.q).card ≤ m) :
    (change F z).x = write z.q z.x (F z.q (read z.q z.x)) := by rw [change,dif_pos hz]

theorem frame_ext (z w : Frame p b m K) (hx : z.x = w.x) (hq : z.q = w.q) : z = w := by
  cases z
  cases w
  congr

theorem change_cancel (F G : ∀ q : Requests p K, Local q b → Local q b)
    (h : ∀ q, Function.LeftInverse (G q) (F q)) (z : Frame p b m K) :
    change G (change F z) = z := by
  by_cases hz : (domain z.x z.q).card ≤ m
  · refine frame_ext _ _ ?_ (by rw [change_q,change_q])
    rw [change_apply G _ (by rw [change_domain]; exact hz),change_q,change_apply F _ hz,
      read_write,h _ _,write_twice,write_read]
  · rw [change,dif_neg (by rw [change_domain]; exact hz),change,dif_neg hz]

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
    (∀ i < h, (domain (states i) (qs i)).card ≤ h*K) := by
  have hstep (i : ℕ) (hi : i < h) : support (states (i+1)) ⊆
      support (states i) ∪ occupied (qs i) := acquired _ _ _ (inactive i hi)
  have bound (i : ℕ) (hi : i ≤ h) : (support (states i)).card ≤ i*K :=
    Moments.sparse_table (fun j => support (states j)) (fun j => occupied (qs j))
      (by simp [initial,support]) (fun j hj => hstep j (hj.trans_le hi))
      (fun j _ => occupied_le (qs j))
  refine ⟨bound,fun i hi => (domain_le _ _).trans ?_⟩
  exact (Nat.add_le_add_right (bound i hi.le) K).trans
    ((Nat.succ_mul i K).symm.le.trans (Nat.mul_le_mul_right K hi))

/-- Starting from vacuum, every pulse fits even its transient union.
No amplitude can encounter the overflow branch along such a path. -/
theorem path_open (qs : ℕ → Requests p K) (states : ℕ → Modes p b)
    (initial : states 0 = 0)
    (inactive : ∀ i < h, ∀ a, a ∉ occupied (qs i) → states i a = states (i+1) a)
    (i : ℕ) (hi : i < h) :
    ∃ z : Frame p b (h*K) K, z.x = states i ∧ z.q = qs i ∧
      opened z = (false,rows (h*K) (states i) (domain (states i) (qs i)),codeQ (qs i)) := by
  obtain ⟨ha,hb⟩ := path_bound qs states initial inactive
  let z : Frame p b (h*K) K :=
    ⟨states i,qs i,(ha i hi.le).trans (Nat.mul_le_mul_right K hi.le)⟩
  have hf : blocked z = false := decide_eq_false (not_lt.mpr (hb i hi))
  exact ⟨z,rfl,rfl,by simp only [opened,visible,hf,Bool.false_eq_true,if_false]; rfl⟩

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Quantum
section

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
    (v : Slice q b D) : project q (inject q x h v) = v :=
  Prod.ext (read_write _ _ _) rfl

theorem spectator_inject (q : Requests p K) (x : Config p b m D) (h : enabled q x)
    (v : Slice q b D) : spectator q (inject q x h v) = spectator q x := by
  funext a
  exact (write_outside q x.1.val v.1 a.val a.property).symm

theorem config_ext (q : Requests p K) {x y : Config p b m D}
    (hs : spectator q x = spectator q y) (ha : project q x = project q y) : x = y := by
  have ht := congrArg Prod.fst ha
  have hu := congrArg Prod.snd ha
  refine Prod.ext (Subtype.ext ?_) hu
  funext a
  by_cases h : a ∈ occupied q
  · exact congrFun ht ⟨a,h⟩
  · exact congrFun hs ⟨a,h⟩

theorem inject_project (q : Requests p K) (x y : Config p b m D) (h : enabled q x)
    (hs : spectator q x = spectator q y) : inject q x h (project q y) = y :=
  config_ext q ((spectator_inject _ _ _ _).trans hs) (project_inject _ _ _ _)

theorem enabled_iff (q : Requests p K) {x y : Config p b m D}
    (hs : spectator q x = spectator q y) : enabled q x ↔ enabled q y := by
  have e := domain_same x.1.val y.1.val q (fun a ha => congrFun hs ⟨a,ha⟩)
  rw [enabled,enabled,e]

variable [DecidableEq D]

def extend (m : ℕ) (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ) :
    Matrix (Config p b m D) (Config p b m D) ℂ := Matrix.of fun x y =>
  if enabled q x then
    if spectator q x = spectator q y then U (project q x) (project q y) else 0
  else if x = y then 1 else 0

theorem extend_off (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hs : spectator q x ≠ spectator q y) : extend m q U x y = 0 := by
  have hn : x ≠ y := fun e => hs (congrArg (spectator q) e)
  simp [extend,hs,hn]

theorem extend_bypass (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hh : ¬ enabled q x) :
    extend m q U x y = if x = y then 1 else 0 := by simp [extend,hh]

theorem extend_local (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x y : Config p b m D) (hx : enabled q x) (hy : spectator q y = spectator q x)
    (v : Slice q b D) : extend m q U y (inject q x hx v) = U (project q y) v := by
  have h := (enabled_iff q hy).mpr hx
  simp only [extend,Matrix.of_apply,if_pos h,spectator_inject,if_pos hy,project_inject]

variable [Fintype D]

theorem extend_row (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (x : Config p b m D) (hx : enabled q x) (f : Config p b m D → ℂ) :
    ∑ y, extend m q U x y * f y = ∑ v, U (project q x) v * f (inject q x hx v) := by
  have hi : Function.Injective (inject q x hx) :=
    Function.LeftInverse.injective (g := project q) (project_inject q x hx)
  let S := Finset.univ.image (inject q x hx)
  calc
    _ = ∑ y ∈ S, extend m q U x y * f y := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro y _ hy
      have hs : spectator q x ≠ spectator q y := fun h =>
        hy (Finset.mem_image.mpr ⟨project q y,Finset.mem_univ _,inject_project q x y hx h⟩)
      rw [extend_off q U _ _ hs,zero_mul]
    _ = _ := by
      rw [Finset.sum_image hi.injOn]
      exact Finset.sum_congr rfl fun v _ => by rw [extend_local q U x x hx rfl]

theorem extend_unitary (m : ℕ) (q : Requests p K)
    (U : Matrix.unitaryGroup (Slice q b D) ℂ) :
    extend m q U.val ∈ Matrix.unitaryGroup (Config p b m D) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.star_apply]
  by_cases hs : spectator q x = spectator q y
  · by_cases hx : enabled q x
    · rw [extend_row q U.val x hx (fun z => star (extend m q U.val y z))]
      have he : project q x = project q y ↔ x = y :=
        ⟨config_ext q hs,congrArg (project q)⟩
      have hu := congrArg (fun A : Matrix (Slice q b D) (Slice q b D) ℂ =>
        A (project q x) (project q y)) (Matrix.mem_unitaryGroup_iff.mp U.property)
      simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,he] at hu
      simp only [extend_local q U.val x y hx hs.symm]
      exact hu
    · have hy : ¬ enabled q y := fun h => hx ((enabled_iff q hs).mpr h)
      simp only [extend_bypass q U.val x _ hx,extend_bypass q U.val y _ hy,ite_mul,
        one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      by_cases e : x = y <;> simp [e,Ne.symm]
  · have hxy : x ≠ y := fun e => hs (congrArg (spectator q) e)
    rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : spectator q x = spectator q z
    · rw [extend_off q U.val y z (fun h => hs (hz.trans h.symm)),star_zero,mul_zero]
    · rw [extend_off q U.val x z hz,zero_mul]

theorem propagate (q : Requests p K) (U : Matrix (Slice q b D) (Slice q b D) ℂ)
    (v : Config p b m D → ℂ) (x : Config p b m D)
    (h : (extend m q U *ᵥ v) x ≠ 0) :
    ∃ y, v y ≠ 0 ∧ spectator q y = spectator q x ∧
      (support x.1.val).card ≤ (support y.1.val).card + K := by
  change (∑ y, extend m q U x y * v y) ≠ 0 at h
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs : spectator q y = spectator q x := by
    by_contra hc
    exact hy (by rw [extend_off q U _ _ (Ne.symm hc),zero_mul])
  have hu := acquired y.1.val x.1.val q (fun a ha => congrFun hs ⟨a,ha⟩)
  exact ⟨y,right_ne_zero_of_mul hy,hs,(Finset.card_le_card hu).trans (domain_le _ _)⟩

noncomputable def evolve (m : ℕ) (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) :
    ℕ → Config p b m D → ℂ
  | 0 => fun x => if x.1.val = 0 then v x.2 else 0
  | i+1 => extend m (qs i) (U i).val *ᵥ evolve m qs U v i

theorem evolve_support (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) (i : ℕ)
    (x : Config p b m D) (h : evolve m qs U v i x ≠ 0) :
    (support x.1.val).card ≤ i*K := by
  induction i generalizing x with
  | zero =>
    have hx : x.1.val = 0 := by
      by_contra hn
      exact h (by simp only [evolve,if_neg hn])
    simp [hx,support]
  | succ i ih =>
    rw [evolve] at h
    obtain ⟨y,hy,_,hc⟩ := propagate _ _ _ _ h
    rw [Nat.succ_mul]
    exact hc.trans (Nat.add_le_add_right (ih y hy) K)

theorem evolve_unblocked (h : ℕ) (qs : ℕ → Requests p K)
    (U : ∀ i, Matrix.unitaryGroup (Slice (qs i) b D) ℂ) (v : D → ℂ) (i : ℕ) (hi : i < h)
    (x : Config p b (h*K) D) (hx : evolve (h*K) qs U v i x ≠ 0) : enabled (qs i) x := by
  have hn := evolve_support qs U v i x hx
  refine (domain_le _ _).trans ((Nat.add_le_add_right hn K).trans ?_)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right K hi

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Call
section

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
      groupOf (PulseCompact.insert (letters 1 a) s x w i) := by
  by_cases hi : i ∈ s
  · obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    have he : (s.orderIsoOfFin rfl j).val = i := congrArg Subtype.val hj
    rw [← he,PulseCompact.inside,PulseCompact.inside]
    have hg (v : Fin (2*1)) : groupOf (letters 1 a v) = a :=
      (PulseCompact.range_letters a _).mp ⟨v,rfl⟩
    rw [hg,hg]
  · rw [PulseCompact.outside _ _ _ _ _ hi,PulseCompact.outside _ _ _ _ _ hi]

theorem request_insert (K : ℕ) (a : Word p) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) :
    request K (PulseCompact.insert (letters 1 a) s x z) =
      request K (PulseCompact.insert (letters 1 a) s x w) := by
  funext i
  rw [request,request]
  split
  · rw [group_insert a s x z w]
  · rfl

theorem requests_left (K : ℕ) (a : Word p) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) (v : Fin l → Symbol p) :
    requests K (false,PulseCompact.insert (letters 1 a) s x z,v) =
      requests K (false,PulseCompact.insert (letters 1 a) s x w,v) := request_insert K a s x z w

theorem requests_right (K : ℕ) (a : Word p) (s : Finset (Fin l)) (x : Outside s (2*(2^p*1)))
    (z w : Tableaux.Word s.card (2*1)) (v : Fin k → Symbol p) :
    requests K (true,v,PulseCompact.insert (letters 1 a) s x z) =
      requests K (true,v,PulseCompact.insert (letters 1 a) s x w) := request_insert K a s x z w

theorem same_union (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a) :
    domain x.x (requests K x.data) = domain y.x (requests K y.data) ∧
      (dst K x).1 = (dst K y).1 := by
  have e := (domain_same _ _ _ hs).trans (congrArg (domain y.x) hq)
  exact ⟨e,congrArg (fun S : Finset (Word p) => decide (m < S.card)) e⟩

theorem same_rows (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a)
    (hz : (dst K x).1 = false) (i : Fin m) :
    ((dst K x).2.1 i).1 = ((dst K y).2.1 i).1 := by
  obtain ⟨e,hf⟩ := same_union x y hq hs
  have hx : blocked (frame K x) = false := hz
  have hy : blocked (frame K y) = false := hf.symm.trans hz
  simp only [dst,opened,visible,hx,hy,Bool.false_eq_true,if_false]
  have he (S : Finset (Word p)) : (rows m x.x S i).1 = (rows m y.x S i).1 := by
    unfold rows
    split <;> rfl
  change (rows m x.x (domain x.x (requests K x.data)) i).1 =
    (rows m y.x (domain y.x (requests K y.data)) i).1
  rw [e]
  exact he _

theorem access_bound (p b : ℕ) (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K) :
    accessPrice p b m k l K ≤ 510000*((m+K)*factor p b (m+K)) := by
  let n := m+K
  have hn : 0 < n := by unfold n; omega
  have hK : K ≤ n := Nat.le_add_left _ _
  have hf := factor_ge p b hn
  have hv := Nat.mul_le_mul hK (show p+1 ≤ factor p b n by omega)
  have hk' := Nat.mul_le_mul_right (p+1) hk
  have hl' := Nat.mul_le_mul_right (p+1) hl
  have hp := price_bound p b hm K
  have hu : 1 ≤ n * factor p b n := Nat.mul_pos hn (by omega)
  have hq : queryCost K p = 7*(K*(p+1)) := by unfold queryCost; ring
  unfold price bookWidth at hp
  unfold accessPrice rawWidth
  unfold n at *
  omega

def actualRouting (K p b k l h : ℕ) :=
  if 2^p ≤ K then 0 else 2*accessPrice p b (h*K) k l K

theorem actual_routing_bound (p b : ℕ) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K) (hl : l ≤ K) :
    actualRouting K p b k l h ≤ K*(1020000*(h+1)*factor p b ((h+1)*K)) := by
  unfold actualRouting
  split
  · exact Nat.zero_le _
  · have e := access_bound p b (Nat.mul_pos hh hK) hk hl
    calc
      _ ≤ 2*(510000*((h*K+K)*factor p b (h*K+K))) := Nat.mul_le_mul_left _ e
      _ = _ := by rw [show h*K+K = (h+1)*K by ring]; ring

/-- Two directions of the clean table circuit and the complete weighted
group-bank term. The factor multiplying the latter is kept explicit. -/
theorem actual_total_bound (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*actualRouting K p b k l h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1020000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left M (actual_routing_bound p b hK hh hk hl))
    (Nat.mul_le_mul_right unit (pulse_call_weight K p h T M q))).trans_eq ?_
  ring

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Select
section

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
    hits z i = true ↔ ∃ j, codeQ z.q j = ((opened z).2.1 i).1 := by
  let d := updates z.q
  let a := keys (opened z).2.1
  let u := SparseLookup.merged d a
  have hi : SortedJoin.updateBit (u (Fin.natAdd K i)).1 = false := by
    rw [show u = SparseLookup.merged d a from rfl,SparseLookup.right]
    exact SortedJoin.update_pack _ true
  change (SortedJoin.answer u (Fin.natAdd K i)).1 = true ↔ _
  rcases SortedJoin.exact_spec u _ hi with ⟨he,hn⟩|⟨j,hj,_,he⟩
  · rw [he]
    refine iff_of_false (by decide) ?_
    rintro ⟨j,hj⟩
    apply hn (Fin.castAdd m j)
    simp only [SortedJoin.Match,u,SparseLookup.left,SparseLookup.right,
      SortedJoin.update_pack,SortedJoin.key_pack]
    exact ⟨rfl,hj⟩
  · rw [he]
    refine iff_of_true rfl ?_
    cases j using Fin.addCases with
    | left j =>
      have h := hj.2
      simp only [u,SparseLookup.left,SparseLookup.right,SortedJoin.key_pack] at h
      exact ⟨j,h⟩
    | right j =>
      have h := hj.1
      simp [u,SparseLookup.right,SortedJoin.update_pack] at h

theorem selected_iff (z : Frame p b m K) (i : Fin m) :
    selected z i = true ↔ blocked z = false ∧
      ∃ a ∈ occupied z.q, ((opened z).2.1 i).1 = key a := by
  simp only [selected,Bool.and_eq_true,Bool.not_eq_true',hits_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hb,j,hj⟩,hl⟩
    refine ⟨hb,?_⟩
    rw [codeQ] at hj
    cases h : z.q j with
    | none =>
      rw [h] at hj
      exact (hl.ne hj.symm).elim
    | some a =>
      rw [h] at hj
      exact ⟨a,(mem_occupied _ _).mpr ⟨j,h⟩,hj.symm⟩
  · rintro ⟨hb,a,ha,he⟩
    obtain ⟨j,hj⟩ := (mem_occupied _ _).mp ha
    exact ⟨⟨hb,j,by rw [codeQ,hj,he]; rfl⟩,he.symm ▸ key_lt a⟩

theorem selected_once (z : Frame p b m K) (hz : blocked z = false)
    (a : Word p) (ha : a ∈ occupied z.q) :
    ∃! i, selected z i = true ∧ (opened z).2.1 i = (key a,z.x a) := by
  have hv : a ∈ visible z := by simp [visible,hz,domain,ha]
  obtain ⟨i,hi⟩ := (opened_rep z).hit a hv
  exact ⟨i,⟨(selected_iff z i).mpr ⟨hz,a,ha,congrArg Prod.fst hi⟩,hi⟩,
    fun j hj => (opened_rep z).unique _ _ a (congrArg Prod.fst hj.2) (congrArg Prod.fst hi)⟩

theorem selected_bypass (z : Frame p b m K) (hz : blocked z = true) (i : Fin m) :
    selected z i = false := by simp [selected,hz]

def hitCost (p m K : ℕ) :=
  (K+m)*((p+1+1)*2) + SortedJoin.nodes (p+1) (p+1) (K+m)

theorem hits_cost (p b m K : ℕ) :
    From (opened (p:=p) (b:=b) (m:=m) (K:=K)) hits (hitCost p m K) := by
  let u := opened (p:=p) (b:=b) (m:=m) (K:=K)
  have h := (From.self u).snd
  have d : From u (fun z => updates z.q) 0 :=
    From.wires (fun j => (h.snd.get j).pair (h.snd.get j))
  have a : From u (fun z => keys (opened z).2.1) 0 :=
    From.wires (fun i => (h.fst.get i).fst)
  let v := fun z : Frame p b m K => SparseLookup.merged (updates z.q) (keys (opened z).2.1)
  have g := (SparseLookup.merged_cost d a).trans ((SortedJoin.answer_cost _ _ _).restrict v)
  refine g.trans (t := 0) ?_
  exact From.wires (fun i => ((From.self _).get (Fin.natAdd K i)).fst)

def selectCost (p m K : ℕ) := hitCost p m K + m*(4*(p+1)+9)

theorem selected_cost (p b m K : ℕ) :
    From (opened (p:=p) (b:=b) (m:=m) (K:=K)) selected (selectCost p m K) := by
  let u := opened (p:=p) (b:=b) (m:=m) (K:=K)
  have g := (hits_cost p b m K).pair (From.self u)
  refine g.trans ?_
  apply From.tab
  intro i
  let v := fun z : Frame p b m K => (hits z,opened z)
  have h := From.self v
  have c := cmp (constant v (stop p)) ((h.snd.snd.fst.get i).fst)
  have a := PrefixCircuit.gate (fun x y => !x && y) h.snd.fst (h.fst.get i)
  exact (PrefixCircuit.gate (· && ·) a c).weaken (by omega)

def marked (K : ℕ) (z : Carrier p b m k l) : (Bool × Raw p b m k l) × (Fin m → Bool) :=
  (dst K z,selected (frame K z))

theorem marked_forward (p b m k l K : ℕ) :
    From (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (marked K)
      (queryCost K p + forwardCost p b m K + selectCost p m K) := by
  let u := src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)
  let v := fun z : Carrier p b m k l => (stored (frame K z),z.data)
  have a := From.self u
  have q := a.snd.trans ((requests_cost p k l K).restrict Carrier.data)
  have av : From u v (queryCost K p) := ((a.fst.pair q).pair a.snd).weaken (by omega)
  have hv := From.self v
  have f := hv.fst.trans ((forward p b m K).restrict (frame K))
  have g := f.pair hv.snd
  let w := fun z : Carrier p b m k l => (opened (frame K z),z.data)
  have h := From.self w
  have v₁ := h.fst.fst.pair (h.fst.snd.fst.pair h.snd)
  have v₂ := h.fst.trans ((selected_cost p b m K).restrict (frame K))
  exact (av.trans (g.trans (v₁.pair v₂))).weaken (by omega)

theorem marked_backward (p b m k l K : ℕ) :
    From (marked (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K) src (compressCost p b m) := by
  have a := (From.self (marked (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K)).fst
  exact (a.trans (src_backward p b m k l K)).weaken (by omega)

def markedPrice (p b m k l K : ℕ) := accessPrice p b m k l K + 192*selectCost p m K + 3*m

theorem marked_circuit (p b m k l K : ℕ) :
    Reach (fun z : Carrier p b m k l => NandCompiler.ket (code (src z)))
      (fun z => NandCompiler.ket (code (marked K z))) (markedPrice p b m k l K) := by
  apply (Reach.of_from (marked_forward p b m k l K) (marked_backward p b m k l K)).mono
  rw [width_product (Bool × Raw p b m k l),width_product Bool,raw_width,width_function,
    Fintype.card_fin]
  change _ + 3 * (_ + (1 + _ + m*1)) ≤ _
  unfold markedPrice accessPrice
  omega

theorem marked_physical (p b m k l K : ℕ) :
    PhysicalRouting.Reversible (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (marked K)
      (markedPrice p b m k l K) := by
  refine PhysicalRouting.realize (marked_forward p b m k l K) (marked_backward p b m k l K) _ ?_
  rw [width_product (Bool × Raw p b m k l),width_product Bool,raw_width,width_function,
    Fintype.card_fin]
  change _ + (1 + _ + m*1) ≤ _
  unfold markedPrice accessPrice
  omega

theorem select_bound (p b : ℕ) (hm : 0 < m) (K : ℕ) :
    192 * selectCost p m K ≤ 270000 * ((m+K)*factor p b (m+K)) := by
  let n := m+K
  have hn : 0 < n := by unfold n; omega
  have hf := factor_ge p b hn
  have hp : p+1 ≤ factor p b n := by omega
  have hb₁ := Nat.mul_le_mul (Nat.le_add_right m K) hp
  have hb₂ := Nat.mul_le_mul_left n hp
  have hj := SortedJoin.budget_bound (p+1) (p+1) n hn
  have he : SortedJoin.budget (p+1) (p+1) n ≤ 260000 * (n*factor p b n) := by
    let L := Nat.clog 2 (2*n)
    unfold SortedJoin.budget factor
    calc
      _ ≤ 130000*n*(2*(p+1+b+L))*L^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by unfold L; omega))
      _ = _ := by unfold L; ring
  have hw : 192 * SortedJoin.nodes (p+1) (p+1) n ≤ 260000 * (n*factor p b n) := by omega
  have e : n*((p+1+1)*2) ≤ 4*(n*(p+1)) := by nlinarith
  have e' : m*(4*(p+1)+9) ≤ 13*(m*(p+1)) := by nlinarith
  unfold selectCost hitCost
  rw [Nat.add_comm K m]
  unfold n at *
  omega

theorem marked_bound (p b : ℕ) (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K) :
    markedPrice p b m k l K ≤ 800000*((m+K)*factor p b (m+K)) := by
  have h := access_bound p b hm hk hl
  have hs := select_bound p b hm K
  have hf := factor_ge p b (show 0 < m+K by omega)
  have h₁ : m+K ≤ (m+K)*factor p b (m+K) := Nat.le_mul_of_pos_right _ (by omega)
  unfold markedPrice
  omega

def markedRouting (K p b k l h : ℕ) :=
  if 2^p ≤ K then 0 else 2*markedPrice p b (h*K) k l K

theorem marked_total_bound (p b T M q unit : ℕ) {h : ℕ} (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*markedRouting K p b k l h + M*q*Moments.slots K p h*(2*Moments.groupSize K p*T)^2*unit ≤
    K*(M*(1600000*(h+1)*factor p b ((h+1)*K)) + (4*(2+h)*M*q*T^2)*unit) := by
  have hr : markedRouting K p b k l h ≤ K*(1600000*(h+1)*factor p b ((h+1)*K)) := by
    unfold markedRouting
    split
    · exact Nat.zero_le _
    · have e := marked_bound p b (Nat.mul_pos hh hK) hk hl
      calc
        _ ≤ 2*(800000*((h*K+K)*factor p b (h*K+K))) := Nat.mul_le_mul_left _ e
        _ = _ := by rw [show h*K+K = (h+1)*K by ring]; ring
  refine (Nat.add_le_add (Nat.mul_le_mul_left M hr)
    (Nat.mul_le_mul_right unit (Moments.pulse_call_weight K p h T M q))).trans_eq ?_
  ring

end FourierSchur.PulseSparse

end
end

-- Pulse Sparse Joint
section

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
    ∃! i, (marked K z).2 i = true ∧ (marked K z).1.2.1 i = (key a,modeWords x a) := by
  intro z
  exact selected_once (frame K z) (decide_eq_false (not_lt.mpr hu)) a
    ((actual_addresses hk hl d v a).mpr ha)

theorem marked_vacuum (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (v : PairWords k l (2^p) 1) (x : Labels p w) (hs : (support (modeWords x)).card ≤ m)
    (hu : (domain (modeWords x) (requests K (d.which,v))).card ≤ m)
    (a : Word p) (ha : 0 < routeCount d a v) (hz : ∀ u, x (axis a u) = 0) :
    let z := joint d v x hs
    ∃! i, (marked K z).2 i = true ∧ (marked K z).1.2.1 i = (key a,0) := by
  have he : modeWords x a = 0 := (fuse_zero_iff _).mpr hz
  simpa only [he] using marked_once hk hl d v x hs hu a ha

theorem marked_off (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (v : PairWords k l (2^p) 1) (x : Labels p w) (hs : (support (modeWords x)).card ≤ m)
    (i : Fin m) (hi : (marked K (joint d v x hs)).2 i = true) :
    ∃ a, 0 < routeCount d a v ∧ (marked K (joint d v x hs)).1.2.1 i = (key a,modeWords x a) := by
  let z := frame K (joint d v x hs)
  obtain ⟨_,a,ha,he⟩ := (selected_iff z i).mp hi
  exact ⟨a,(actual_addresses hk hl d v a).mp ha,Prod.ext he ((opened_rep z).value i a he).2⟩

theorem marks_stable (x y : Carrier p b m k l) (hq : requests K x.data = requests K y.data)
    (hs : ∀ a, a ∉ occupied (requests K x.data) → x.x a = y.x a) :
    (marked K x).2 = (marked K y).2 := by
  have hf : blocked (frame K x) = blocked (frame K y) := (same_union x y hq hs).2
  funext i
  change selected (frame K x) i = selected (frame K y) i
  by_cases hx : blocked (frame K x) = true
  · rw [selected_bypass _ hx,selected_bypass _ (hf.symm.trans hx)]
  have hz : (dst K x).1 = false := Bool.eq_false_iff.mpr hx
  have he : ((opened (frame K x)).2.1 i).1 = ((opened (frame K y)).2.1 i).1 :=
    same_rows x y hq hs hz i
  have hm : (frame K x).q = (frame K y).q := hq
  apply Bool.eq_iff_iff.mpr
  rw [selected_iff,selected_iff,hf,hm,he]

def poly (p b h : ℕ) := (p+1+b+(1+h+p)) * (1+h+p)^2

theorem factor_sparse (b h : ℕ) (hs : K < 2^p) : factor p b ((h+1)*K) ≤ poly p b h := by
  have hn : 2*((h+1)*K) ≤ 2^(1+h+p) := by
    rw [pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=h)) hs.le)
  have hl : Nat.clog 2 (2*((h+1)*K)) ≤ 1+h+p := Nat.clog_le_of_le_pow hn
  exact Nat.mul_le_mul (Nat.add_le_add_left hl _) (Nat.pow_le_pow_left hl 2)

theorem total_polynomial (p b T M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) :
    M*markedRouting K p b k l h + M*q*slots K p h*(2*groupSize K p*T)^2*unit ≤
    K*(M*(1600000*(h+1)*poly p b h) + (4*(2+h)*M*q*T^2)*unit) := by
  by_cases hd : 2^p ≤ K
  · rw [markedRouting,if_pos hd,mul_zero,zero_add]
    have e := Nat.mul_le_mul_right unit (pulse_call_weight K p h T M q)
    rw [mul_assoc K] at e
    exact e.trans (Nat.mul_le_mul_left K (Nat.le_add_left _ _))
  · exact (marked_total_bound p b T M q unit hK hh hk hl).trans
      (Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.mul_le_mul_left M
        (Nat.mul_le_mul_left _ (factor_sparse b h (lt_of_not_ge hd)))) _))

end FourierSchur.PulseSparse

end
end

-- Pulse Route Cost
section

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

theorem mass_base (p w : ℕ) (hN : 0 < N) : N ≤ mass p w N := by
  have hl : 0 < logSize N := Nat.clog_pos (by decide) (by omega)
  exact (Nat.le_mul_of_pos_right _ (by unfold span; omega : 0 < span p w N)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hl _))

theorem mass_bound (hN : 0 < N) (hk : k ≤ N) (ht : t ≤ c*span p w N) :
    k*t ≤ c*mass p w N := by
  have hl : 0 < logSize N := Nat.clog_pos (by decide) (by omega)
  calc
    _ ≤ N*(c*span p w N) := Nat.mul_le_mul hk ht
    _ = c*(N*span p w N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hl _))

theorem node_bound (hk : 0 < k) (hn : k ≤ N) (hw : a+b+logSize N ≤ span p w N) :
    192*SortedJoin.nodes a b k ≤ 130000*mass p w N := by
  have h := SortedJoin.budget_bound a b k hk
  have hb : 192*SortedJoin.nodes a b k ≤ SortedJoin.budget a b k := by omega
  have hl : Nat.clog 2 (2*k) ≤ logSize N := Nat.clog_mono_right _ (Nat.mul_le_mul_left _ hn)
  refine hb.trans ?_
  unfold SortedJoin.budget mass
  rw [← mul_assoc 130000,← mul_assoc 130000]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
    (by omega)) (Nat.pow_le_pow_left hl 2)

theorem rank_bound (w : ℕ) (hk : 0 < k) (hn : k ≤ N) :
    192*rankCost (p+1) k ≤ 150000*mass p w N := by
  have hN := hk.trans_le hn
  have h₀ := mass_base p w hN
  have hl : widthN k ≤ logSize N := Nat.clog_mono_right _ (by omega)
  have ha := node_bound (a:=p+1) (b:=widthN k) (p:=p) (w:=w) hk hn (by unfold span; omega)
  have hc : count k ≤ 2*k := by
    by_cases h : 1 < k
    · exact (Primitives.width_clog_lt k h).le
    · rw [show k = 1 by omega,count,Nat.clog_one_right,Primitives.width]
      decide
  have hs := mass_bound (c:=30) (p:=p) (w:=w) (t:=stepCost (p+1) k) hN hn
    (by unfold stepCost span; omega)
  have hs' := Nat.mul_le_mul_right (stepCost (p+1) k) hc
  rw [mul_assoc] at hs'
  unfold rankCost
  omega

theorem lookup_bound (hk : 0 < k+m) (hn : k+m ≤ N) (hw : a+b+logSize N ≤ span p w N) :
    192*lookupCost a b k m ≤ 135000*mass p w N := by
  have hN := hk.trans_le hn
  have ha := node_bound hk hn hw
  have hm := mass_bound (c:=6) (p:=p) (w:=w) (t:=(a+1)*2+2) hN hn (by unfold span at *; omega)
  have ht := mass_bound (c:=5) (p:=p) (w:=w) (t:=2+b*3) hN (show m ≤ N by omega)
    (by unfold span at *; omega)
  unfold lookupCost mergeCost
  omega

theorem linear_bound (p w : ℕ) (hk : 0 < k+m) (hn : k+m ≤ N) (hb : k+m*B ≤ N) :
    192*(2+k*((p+1)*2) + m*(4*(p+1)+9+widthN (k+m)*3)
      + 2*keysCost p k m B + 2*tailCost w k) +
      3*(inputWidth p w k m+outputWidth p w k m B) ≤ 30000*mass p w N := by
  have hN := hk.trans_le hn
  have hl : widthN (k+m) ≤ logSize N := Nat.clog_mono_right _ (by omega)
  have h₀ := mass_base p w hN
  have hu : k ≤ N := by omega
  have hv : m ≤ N := by omega
  have hz : m*B ≤ N := by omega
  have h₁ := mass_bound (c:=2) (p:=p) (w:=w) (t:=(p+1)*2) hN hu (by unfold span; omega)
  have h₂ := mass_bound (c:=16) (p:=p) (w:=w) (t:=4*(p+1)+9+widthN (k+m)*3) hN hv
    (by unfold span; omega)
  have h₃ := mass_bound (c:=24) (p:=p) (w:=w) (t:=cellCost p k m) hN hz
    (by unfold cellCost span; omega)
  have h₄ := mass_bound (c:=5) (p:=p) (w:=w) (t:=2+(w+1)*3) hN hu (by unfold span; omega)
  have h₅ := mass_bound (c:=1) (p:=p) (w:=w) (t:=p+1) hN hv (by unfold span; omega)
  have h₆ := mass_bound (c:=1) (p:=p) (w:=w) (t:=p+w+1) hN hu (by unfold span; omega)
  have h₇ := mass_bound (c:=1) (p:=p) (w:=w) (t:=p+(widthN (k+m)+(w+1))) hN hu
    (by unfold span; omega)
  have h₈ := mass_bound (c:=1) (p:=p) (w:=w) (t:=widthN (k+m)) hN hv (by unfold span; omega)
  have h₉ := mass_bound (c:=1) (p:=p) (w:=w) (t:=w+1) hN hz (by unfold span; omega)
  unfold keysCost tailCost inputWidth outputWidth
  rw [Nat.mul_add m (widthN (k+m)),← mul_assoc m B]
  omega

theorem price_bound (p w k : ℕ) (hm : 0 < m) (hB : 0 < B)
    (hn : k+m*B ≤ N) : price p w k m B ≤ 600000*mass p w N := by
  have hn' : k+m ≤ N := (Nat.add_le_add_left (Nat.le_mul_of_pos_right m hB) k).trans hn
  have hh : 0 < k+m := by omega
  have ht : 0 < k+m*B := by have := Nat.mul_pos hm hB; omega
  have hl : widthN (k+m) ≤ logSize N := Nat.clog_mono_right _ (by omega)
  have hw : p+1+widthN (k+m)+(w+1)+logSize N ≤ span p w N := by unfold span; omega
  have h₁ := rank_bound (p:=p) w hh hn'
  have h₂ := lookup_bound ht hn hw
  have h₃ := lookup_bound (show 0 < m*B+k by omega) (show m*B+k ≤ N by omega) hw
  have h₄ := linear_bound p w hh hn' hn
  unfold price forwardCost reverseCost summaryCost gatherCost scatterCost
  omega

end FourierSchur.PulseRoute

end
end

-- Pulse Route Sparse
section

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

theorem low_key (a : Word p) : low (key a) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

def slots (z : Frame p u m K) (s : Fin m) : Option (Word p) :=
  if selected z s then some (low ((opened z).2.1 s).1) else none

theorem slots_iff (z : Frame p u m K) (s : Fin m) (a : Word p) :
    slots z s = some a ↔ selected z s = true ∧ ((opened z).2.1 s).1 = key a := by
  by_cases h : selected z s = true
  · obtain ⟨_,v,_,hv⟩ := (selected_iff z s).mp h
    simp only [slots,h,if_true,hv,low_key,Option.some.injEq,PulseSparse.key_inj.eq_iff,true_and]
  · simp [slots,h]

theorem slots_unique (z : Frame p u m K) : Unique (slots z) := by
  intro s t a hs ht
  exact (opened_rep z).unique _ _ _ ((slots_iff _ _ _).mp hs).2 ((slots_iff _ _ _).mp ht).2

theorem slots_complete (z : Frame p u m K) (hz : blocked z = false) (a : Word p)
    (ha : a ∈ occupied z.q) : ∃! i, slots z i = some a := by
  obtain ⟨i,⟨hi,he⟩,_⟩ := selected_once z hz a ha
  have hv := (slots_iff _ _ _).mpr ⟨hi,congrArg Prod.fst he⟩
  exact ⟨i,hv,fun j hj => slots_unique z j i a hj hv⟩

theorem slots_bypass (z : Frame p u m K) (hz : blocked z = true) (i : Fin m) :
    slots z i = none := by simp [slots,PulseSparse.selected_bypass z hz]

theorem code_slots (z : Frame p u m K) (i : Fin m) :
    codeQ (slots z) i = if selected z i then ((opened z).2.1 i).1 else stop p := by
  by_cases h : selected z i = true
  · obtain ⟨_,a,_,ha⟩ := (selected_iff z i).mp h
    rw [if_pos h,ha,key_of_some ((slots_iff z i a).mpr ⟨h,ha⟩)]
  · rw [if_neg h,codeQ,slots,if_neg h]
    rfl

def sparse (B : ℕ) (z : Frame p u m K) (x : Source p w k) : Layout p w k m B :=
  bank B (slots z) x

theorem sparse_inj (B : ℕ) (z : Frame p u m K) :
    Function.Injective (sparse (w:=w) (k:=k) B z) := bank_inj _ _

theorem sparse_length (B : ℕ) (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : slots z s = some a) :
    ((sparse B z x).2 s).1.val = (packed a x).1.card :=
  length_exact _ (slots_unique z) x s a h

theorem sparse_body (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : slots z s = some a) (j : Fin B) :
    (((sparse B z x).2 s).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 :=
  bank_some _ (slots_unique z) x s a h j

theorem sparse_none (B : ℕ) (z : Frame p u m K) (x : Source p w k) (s : Fin m)
    (h : slots z s = none) : (sparse B z x).2 s = (0,fun _ => 0) :=
  Prod.ext (length_zero _ _ _ h) (funext (fun j => bank_none _ _ _ h j))

theorem sparse_bypass (B : ℕ) (z : Frame p u m K) (hz : blocked z = true) (x : Source p w k) :
    (∀ s, (sparse B z x).2 s = (0,fun _ => 0)) ∧
    (∀ i, ((sparse B z x).1.2 i).2.2 = body (x i)) := by
  refine ⟨fun s => sparse_none B z x s (slots_bypass z hz s),?_⟩
  intro i
  have hn : ¬(back B (slots z) x i).1 = true := by
    rw [flag_iff]
    rintro ⟨t,ht⟩
    obtain ⟨⟨s,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    rw [cells_at] at ht
    have h := ((destination_iff _ _ _ _ _).mp ht.symm).1
    rw [slots_bypass z hz] at h
    contradiction
  exact if_neg hn

section Fiber
open FourierSchur.PulseCompact (letters OutsideOnly)
variable (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
  (hx : OutsideOnly (letters (2^w) a) S x)
include hx

theorem sparse_spectators (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (sparse B r (family a S x z)).1 = (sparse B r (family a S x v)).1 ∧
    (∀ s, s ≠ t → (sparse B r (family a S x z)).2 s = (sparse B r (family a S x v)).2 s) ∧
    ((sparse B r (family a S x z)).2 t).1 = ((sparse B r (family a S x v)).2 t).1 :=
  bank_spectators a S x hx _ (slots_unique r) t ht hs z v

theorem sparse_family (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (z : Tableaux.Word S.card (2*2^w)) (j : Fin B) :
    (((sparse B r (family a S x z)).2 t).2 j).val =
      if h : S.card ≤ B ∧ j.val < S.card then (z ⟨j.val,h.2⟩).val else 0 := by
  rw [sparse_body r _ t a ht,packed_family a S x hx z]

theorem sparse_long (r : Frame p u m K) (t : Fin m) (ht : slots r t = some a)
    (hs : B < S.card) (z : Tableaux.Word S.card (2*2^w)) :
    (∀ j, ((sparse B r (family a S x z)).2 t).2 j = 0) ∧
    (∀ i ∈ S, ((sparse B r (family a S x z)).1.2 i).2.2 = body (family a S x z i)) := by
  constructor
  · intro j
    exact Fin.ext ((sparse_family a S x hx r t ht z j).trans
      (dif_neg (fun h => hs.not_ge h.1)))
  · intro i hi
    exact overflow_spill _ (slots_unique r) _ i (by
      rw [(family_mask _ _ _ hx z i).mpr hi,family_size _ _ _ hx z]
      exact hs)

end Fiber

end FourierSchur.PulseRoute

end
end

-- Pulse Route Circuit
section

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
    From (header (p:=p) (u:=u) (m:=m) (K:=K)) (fun z => codeQ (slots z)) (slotCost p m) := by
  let a := header (p:=p) (u:=u) (m:=m) (K:=K)
  have h := From.self a
  apply From.tab
  intro i
  have c := mux (h.snd.get i) (h.fst.snd.get i).fst (constant a (stop p))
  rw [SortedJoin.width_word] at c
  exact SparseLookup.from_eq (c.weaken (by omega)) (fun z => (code_slots z i).symm)

theorem sparse_forward (p u m K w k B : ℕ) :
    From (fun z : Frame p u m K × Source p w k => (header z.1,z.2))
      (fun z => (header z.1,sparse B z.1 z.2)) (slotCost p m + forwardCost p w k m B) := by
  let a := fun z : Frame p u m K × Source p w k => (header z.1,z.2)
  have h := From.self a
  have f := h.fst.trans ((slot_cost p u m K).restrict Prod.fst)
  have g := (f.pair h.snd).trans ((forward p w k m B).restrict
    (fun z : Frame p u m K × Source p w k => (slots z.1,z.2)))
  exact (h.fst.pair g).weaken (by omega)

theorem sparse_backward (p u m K w k B : ℕ) :
    From (fun z : Frame p u m K × Source p w k => (header z.1,sparse B z.1 z.2))
      (fun z => (header z.1,z.2)) (reverseCost p w k m B) := by
  let a := fun z : Frame p u m K × Source p w k => (header z.1,sparse B z.1 z.2)
  have h := From.self a
  have g := h.snd.trans ((backward p w k m B).restrict
    (fun z : Frame p u m K × Source p w k => (slots z.1,z.2)))
  exact (h.fst.pair g.snd).weaken (by omega)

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
      (slotCost p m + forwardCost p 0 k m B) := by
  have h := From.self (marked (p:=p) (b:=u) (m:=m) (k:=k) (l:=l) K)
  have a := (h.fst.fst.pair h.fst.snd.fst).pair h.snd
  have b := h.fst.snd.snd
  have g := (a.pair b.snd.fst).trans ((sparse_forward p u m K 0 k B).restrict
    (fun z : Carrier p u m k l => (PulseSparse.frame K z,z.data.2.1)))
  exact (g.pair (b.fst.pair b.snd.snd)).weaken (by omega)

theorem right_forward (p u m k l K B : ℕ) :
    From (marked (p:=p) (b:=u) (m:=m) (k:=k) (l:=l) K) (right K B)
      (slotCost p m + forwardCost p 0 l m B) := by
  have h := From.self (marked (p:=p) (b:=u) (m:=m) (k:=k) (l:=l) K)
  have a := (h.fst.fst.pair h.fst.snd.fst).pair h.snd
  have b := h.fst.snd.snd
  have g := (a.pair b.snd.snd).trans ((sparse_forward p u m K 0 l B).restrict
    (fun z : Carrier p u m k l => (PulseSparse.frame K z,z.data.2.2)))
  exact (g.pair (b.fst.pair b.snd.fst)).weaken (by omega)

theorem left_backward (p u m k l K B : ℕ) :
    From (left (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) (marked K) (reverseCost p 0 k m B) := by
  have h := From.self (left (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B)
  have a := h.fst.fst
  have g := h.fst.trans ((sparse_backward p u m K 0 k B).restrict
    (fun z : Carrier p u m k l => (PulseSparse.frame K z,z.data.2.1)))
  have b := h.snd.fst.pair (g.snd.pair h.snd.snd)
  exact ((a.fst.fst.pair (a.fst.snd.pair b)).pair a.snd).weaken (by omega)

theorem right_backward (p u m k l K B : ℕ) :
    From (right (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) (marked K) (reverseCost p 0 l m B) := by
  have h := From.self (right (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B)
  have a := h.fst.fst
  have g := h.fst.trans ((sparse_backward p u m K 0 l B).restrict
    (fun z : Carrier p u m k l => (PulseSparse.frame K z,z.data.2.2)))
  have b := h.snd.fst.pair (h.snd.snd.pair g.snd)
  exact ((a.fst.fst.pair (a.fst.snd.pair b)).pair a.snd).weaken (by omega)

def extra (p u m k l : ℕ) := 192*slotCost p m + 6*(1+PulseSparse.rawWidth p u m k l + m)

def sparsePrice (p u m k l K B : ℕ) :=
  PulseSparse.markedPrice p u m k l K + (price p 0 k m B + extra p u m k l)

theorem header_width (p u m : ℕ) :
    width (Header p u m) = 1+m*(p+1+u)+m := by
  rw [width_product,width_product Bool,input_width,width_function,Fintype.card_fin]
  change 1+_+m*1 = _
  rw [mul_one]

theorem sparse_output_width (p u m k l B : ℕ) :
    width (SparseOutput p u m k l B) =
      ((1+m*(p+1+u)+m)+outputWidth p 0 k m B)+(1+l*(p+1)) := by
  rw [width_product,width_product (Header p u m),header_width,output_width,width_product Bool,
    source_width]
  rfl

theorem left_circuit (p u m k l K B : ℕ) :
    Reach (fun z : Carrier p u m k l => NandCompiler.ket (code (PulseSparse.src z)))
      (fun z => NandCompiler.ket (code (left K B z))) (sparsePrice p u m k l K B) := by
  refine (PulseSparse.marked_circuit p u m k l K).trans ?_
  apply (Reach.of_from (left_forward p u m k l K B) (left_backward p u m k l K B)).mono
  rw [sparse_output_width,width_product,width_product Bool,PulseSparse.raw_width,
    width_function,Fintype.card_fin]
  change _ + 3*(1+_+m*1+_) ≤ _
  unfold price extra PulseSparse.rawWidth
  omega

theorem right_circuit (p u m k l K B : ℕ) :
    Reach (fun z : Carrier p u m k l => NandCompiler.ket (code (PulseSparse.src z)))
      (fun z => NandCompiler.ket (code (right K B z))) (sparsePrice p u m l k K B) := by
  have e : PulseSparse.markedPrice p u m l k K = PulseSparse.markedPrice p u m k l K := by
    unfold PulseSparse.markedPrice PulseSparse.accessPrice PulseSparse.rawWidth
    rw [Nat.add_comm (l*(p+1)) (k*(p+1))]
  unfold sparsePrice
  rw [e]
  refine (PulseSparse.marked_circuit p u m k l K).trans ?_
  apply (Reach.of_from (right_forward p u m k l K B) (right_backward p u m k l K B)).mono
  rw [sparse_output_width,width_product,width_product Bool,PulseSparse.raw_width,
    width_function,Fintype.card_fin]
  change _ + 3*(1+_+m*1+_) ≤ _
  unfold price extra PulseSparse.rawWidth
  omega

theorem left_inj (p u m k l K B : ℕ) :
    Function.Injective (left (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) := by
  obtain ⟨f,_,hf⟩ := (left_backward p u m k l K B).trans (PulseSparse.marked_backward p u m k l K)
  exact fun x y h => PulseSparse.src_inj ((hf x).symm.trans ((congrArg f h).trans (hf y)))

theorem right_inj (p u m k l K B : ℕ) :
    Function.Injective (right (p:=p) (u:=u) (m:=m) (k:=k) (l:=l) K B) := by
  obtain ⟨f,_,hf⟩ := (right_backward p u m k l K B).trans (PulseSparse.marked_backward p u m k l K)
  exact fun x y h => PulseSparse.src_inj ((hf x).symm.trans ((congrArg f h).trans (hf y)))

end FourierSchur.PulseRoute

end
end

-- Pulse Route Bound
section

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

theorem cap_pos (K p : ℕ) (hT : 0 < T) : 0 < cap K p T := by
  unfold cap groupSize
  positivity

theorem total_size (p h T : ℕ) (hk : k ≤ K) :
    k + Moments.slots K p h * cap K p T ≤ K * overhead h T := by
  have e := pulse_call_weight K p h T 1 1
  simp only [one_mul,mul_one] at e
  unfold overhead cap
  rw [Nat.mul_add K, mul_one]
  exact Nat.add_le_add hk e

theorem scale_bound (K h T : ℕ) : logSize (K * overhead h T) ≤ scale K h T := by
  apply Nat.clog_le_of_le_pow
  unfold scale
  rw [pow_add,pow_add,pow_one,mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_pow_clog (by decide) K)
    (Nat.lt_two_pow_self (n:=overhead h T)).le)

def poly (p d h T : ℕ) := overhead h T * (p+2+2*(1+d+overhead h T)) *
  (1+d+overhead h T)^2

theorem mass_poly (K p h T a b : ℕ) (hab : a+b ≤ p) :
    mass a b (K*overhead h T) ≤ K * poly p (Nat.clog 2 K) h T := by
  have hl := scale_bound K h T
  have hs : span a b (K*overhead h T) ≤ p+2+2*scale K h T := by unfold span; omega
  unfold mass
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.pow_le_pow_left hl 2)).trans_eq ?_
  unfold poly scale
  ring

theorem extra_bound (p u : ℕ) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) :
    extra p u m k l ≤ 1500*((m+K)*PulseSparse.factor p u (m+K)) := by
  let n := m+K
  have hn : 0 < n := by unfold n; omega
  have he := PulseSparse.factor_ge p u hn
  have hg : 1 ≤ PulseSparse.factor p u n := by omega
  have hm : m ≤ n := Nat.le_add_right _ _
  have hv : K ≤ n := Nat.le_add_left _ _
  have hc := Nat.mul_le_mul hm (show 2+(p+1)*3 ≤ 5*PulseSparse.factor p u n by omega)
  have hm' := Nat.mul_le_mul hm he
  have hk' := Nat.mul_le_mul (hk.trans hv) (show p+1 ≤ PulseSparse.factor p u n by omega)
  have hl' := Nat.mul_le_mul (hl.trans hv) (show p+1 ≤ PulseSparse.factor p u n by omega)
  have h₀ : n ≤ n*PulseSparse.factor p u n := Nat.le_mul_of_pos_right n hg
  rw [← mul_assoc,mul_comm _ 5,mul_assoc] at hc
  unfold extra slotCost PulseSparse.rawWidth
  unfold n at *
  omega

def rate (p u d h T : ℕ) :=
  600000*poly p d h T + 802000*(h+1)*PulseSparse.poly p u h

theorem dense_bound (u h : ℕ) (hd : 2^p ≤ K) (hk : k ≤ K) (hT : 0 < T) :
    price (p-groupBits K p) (groupBits K p) k (groupCount K p) (cap K p T) ≤
    K * rate p u (Nat.clog 2 K) h T := by
  have hen := total_size p h T hk
  rw [Moments.slots,if_pos hd] at hen
  have e := price_bound (p-groupBits K p) (groupBits K p) k
    (show 0 < groupCount K p by unfold groupCount; positivity) (cap_pos K p hT) hen
  have hm := mass_poly K p h T (p-groupBits K p) (groupBits K p)
    (Nat.sub_add_cancel (min_le_left p _)).le
  refine (e.trans (Nat.mul_le_mul_left _ hm)).trans ?_
  rw [mul_left_comm 600000]
  exact Nat.mul_le_mul_left K (Nat.le_add_right _ _)

theorem sparse_bound (u : ℕ) (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    sparsePrice p u (h*K) k l K (cap K p T) ≤ K * rate p u (Nat.clog 2 K) h T := by
  have hn := total_size p h T hk
  rw [Moments.slots,if_neg hs.not_ge] at hn
  have hm := Nat.mul_pos hh hK
  have hc := price_bound p 0 k hm (cap_pos K p hT) hn
  have h₀ := hc.trans (Nat.mul_le_mul_left _ (mass_poly K p h T p 0 le_rfl))
  have h₁ := PulseSparse.marked_bound p u hm hk hl
  have h₂ := extra_bound (m:=h*K) p u hK hk hl
  have hf := PulseSparse.factor_sparse u h hs
  have hsize : (h+1)*K = h*K+K := by ring
  rw [hsize] at hf
  have hraw : (h*K+K)*PulseSparse.factor p u (h*K+K) ≤ K*((h+1)*PulseSparse.poly p u h) := by
    exact (Nat.mul_le_mul_left _ hf).trans_eq (by ring)
  unfold sparsePrice rate
  rw [Nat.mul_add K,mul_left_comm K 600000]
  have h' : K * (802000*(h+1)*PulseSparse.poly p u h) =
      802000*(K*((h+1)*PulseSparse.poly p u h)) := by ring
  rw [h']
  omega

def routePrice (K p u k l h T : ℕ) :=
  if 2^p ≤ K then price (p-groupBits K p) (groupBits K p) k (groupCount K p) (cap K p T)
  else sparsePrice p u (h*K) k l K (cap K p T)

theorem combined_bound (p u : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    routePrice K p u k l h T ≤ K * rate p u (Nat.clog 2 K) h T := by
  unfold routePrice
  split
  next hd => exact dense_bound u h hd hk hT
  next hs => exact sparse_bound u (lt_of_not_ge hs) hK hh hk hl hT

theorem full_charge (p u M q unit : ℕ) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) :
    M*2*routePrice K p u k l h T + M*q*Moments.slots K p h*cap K p T*unit ≤
    K*(M*2*rate p u (Nat.clog 2 K) h T + (4*(2+h)*M*q*T^2)*unit) := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (combined_bound p u hK hh hk hl hT))
    (Nat.mul_le_mul_right unit (pulse_call_weight K p h T M q))).trans_eq ?_
  ring

end FourierSchur.PulseRoute

end
end

-- Pulse Route Joint
section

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
    (∃! i, slots z i = some a) ↔ a ∈ occupied z.q := by
  refine ⟨?_,slots_complete z hz a⟩
  rintro ⟨i,hi,_⟩
  obtain ⟨hs,he⟩ := (slots_iff z i a).mp hi
  obtain ⟨_,v,hv,e⟩ := (selected_iff z i).mp hs
  exact (PulseSparse.key_inj (e.symm.trans he)) ▸ hv

theorem active_left (hk : k ≤ K) (z : Carrier p u m k l) (hd : z.data.1 = false)
    (hz : blocked (PulseSparse.frame K z) = false) (a : Word p) :
    (∃! i, slots (PulseSparse.frame K z) i = some a) ↔
      0 < HaarTail.groupCountWord a z.data.2.1 := by
  rw [occupied_iff _ hz]
  change a ∈ occupied (PulseSparse.requests K z.data) ↔ _
  simp only [PulseSparse.requests,hd,Bool.false_eq_true,if_false]
  exact PulseSparse.request_mem hk _ _

theorem active_right (hl : l ≤ K) (z : Carrier p u m k l) (hd : z.data.1 = true)
    (hz : blocked (PulseSparse.frame K z) = false) (a : Word p) :
    (∃! i, slots (PulseSparse.frame K z) i = some a) ↔
      0 < HaarTail.groupCountWord a z.data.2.2 := by
  rw [occupied_iff _ hz]
  change a ∈ occupied (PulseSparse.requests K z.data) ↔ _
  simp only [PulseSparse.requests,hd,if_true]
  exact PulseSparse.request_mem hl _ _

theorem slots_stable {z y : Frame p u m K} (hq : z.q = y.q) (hz : blocked z = false)
    (hs : ∀ a, a ∉ occupied z.q → z.x a = y.x a) :
    blocked y = false ∧ visible z = visible y ∧ selected z = selected y ∧ slots z = slots y := by
  have hd := (PulseSparse.domain_same _ _ _ hs).trans (congrArg (domain y.x) hq)
  have hf : blocked z = blocked y :=
    congrArg (fun S : Finset (Word p) => decide (m < S.card)) hd
  have hy := hf.symm.trans hz
  have hv : visible z = visible y := by
    rw [visible,visible,if_neg (by simp [hz]),if_neg (by simp [hy])]
    exact hd
  have he (i : Fin m) : ((opened z).2.1 i).1 = ((opened y).2.1 i).1 := by
    have aux (S : Finset (Word p)) :
        (PulseSparse.rows m z.x S i).1 = (PulseSparse.rows m y.x S i).1 := by
      unfold PulseSparse.rows
      split <;> rfl
    change (PulseSparse.rows m z.x (visible z) i).1 = (PulseSparse.rows m y.x (visible y) i).1
    rw [hv]
    exact aux _
  have hm : selected z = selected y := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [selected_iff,selected_iff,hf,hq,he]
  refine ⟨hy,hv,hm,?_⟩
  funext i
  rw [slots,slots,hm,he]

theorem label_stable {z y : Frame p u m K} (a : Word p) (t : Fin m)
    (ht : slots z t = some a) (hq : z.q = y.q)
    (ha : ∀ b, b ≠ a → z.x b = y.x b) :
    blocked z = blocked y ∧ selected z = selected y ∧ slots z = slots y ∧
    ∀ i, i ≠ t → (opened z).2.1 i = (opened y).2.1 i := by
  obtain ⟨h₀,h₁⟩ := (slots_iff z t a).mp ht
  obtain ⟨hz,v,hv,he⟩ := (selected_iff z t).mp h₀
  have hoc : a ∈ occupied z.q := (PulseSparse.key_inj (he.symm.trans h₁)) ▸ hv
  obtain ⟨hy,hv,hm,hr⟩ := slots_stable (y:=y) hq hz (fun b h => ha b (by rintro rfl; contradiction))
  refine ⟨hz.trans hy.symm,hm,hr,?_⟩
  intro i hi
  have aux (S : Finset (Word p)) (hs : S = visible z) :
      PulseSparse.rows m z.x S i = PulseSparse.rows m y.x S i := by
    unfold PulseSparse.rows
    split
    next h =>
      let b := S.orderEmbOfFin rfl ⟨i.val,h⟩
      have hb : b ≠ a := by
        intro hba
        have e : ((opened z).2.1 i).1 = key a := by
          change (PulseSparse.rows m z.x (visible z) i).1 = _
          rw [← hs,PulseSparse.rows,dif_pos h]
          exact congrArg key hba
        exact hi ((opened_rep z).unique i t a e h₁)
      exact Prod.ext rfl (ha b hb)
    next => rfl
  change PulseSparse.rows m z.x (visible z) i = PulseSparse.rows m y.x (visible y) i
  rw [← hv]
  exact aux _ rfl

theorem joint_spectators (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
    (hx : OutsideOnly (letters (2^w) a) S x) (z y : Frame p u m K)
    (t : Fin m) (ht : slots z t = some a) (hq : z.q = y.q)
    (ha : ∀ b, b ≠ a → z.x b = y.x b) (hs : S.card ≤ B)
    (d e : Tableaux.Word S.card (2*2^w)) :
    let Z := sparse B z (family a S x d)
    let Y := sparse B y (family a S x e)
    blocked z = blocked y ∧ selected z = selected y ∧
    (∀ i, i ≠ t → (opened z).2.1 i = (opened y).2.1 i) ∧
    Z.1 = Y.1 ∧ (∀ i, i ≠ t → Z.2 i = Y.2 i) ∧ (Z.2 t).1 = (Y.2 t).1 := by
  obtain ⟨hf,hm,hr,ho⟩ := label_stable a t ht hq ha
  intro Z Y
  have h : Y = sparse B z (family a S x e) := by unfold Y sparse; rw [hr]
  rw [h]
  exact ⟨hf,hm,ho,sparse_spectators a S x hx z t ht hs d e⟩

end FourierSchur.PulseRoute

end
end

-- Pulse Word Input
section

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
    tagged x (ket y) = ket (concat x y) := by
  rw [tagged,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem letterInclusion (e : Fin u ↪ Fin b) (x : Word n b) (y : Word n u) :
    wordInclusion n e x y = if x = e ∘ y then 1 else 0 := by
  simp only [wordInclusion,wordMatrix,inclusion,Matrix.of_apply]
  by_cases he : x = e ∘ y
  · simp [he]
  rw [if_neg he]
  push Not at he
  have hn : ∃ i, x i ≠ e (y i) := by
    by_contra! hall
    exact he (funext hall)
  obtain ⟨i,hi⟩ := hn
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem wordSum {E : Type} [AddCommMonoid E] [Module ℂ E] (e : Fin u ↪ Fin b)
    (x : Word n u → ℂ) (f : Word n b → E) :
    ∑ y, (wordInclusion n e *ᵥ x) y • f y = ∑ z, x z • f (e ∘ z) := by
  simp only [Matrix.mulVec,dotProduct,letterInclusion,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp

def inletBits (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2) (R : Input r κ τ)
    (x : Word n (2*r)) : Bits (totalWidth K r b κ τ) :=
  concat (off (k:=K+b^2) ⟨n,by omega⟩) (concat (code R)
    (SchurFront.variableWord hb (n:=b^2) ⟨n,by omega⟩ (Fin.castLEEmb hr ∘ x)))

theorem inlet_word (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) (v : Word n (2*r) → ℂ) :
    inlet K hr hb h R (WithLp.toLp 2 v) = ∑ z, v z • ket (inletBits K hr hb h R z) := by
  change tagged _ (tagged _ (TensorCall.fixedSrc _ _ _)) = _
  rw [TensorCall.fixedSrc,wordSum]
  simp only [tagged,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,inletBits,concat]

end FourierSchur.PulseCompact

end
end

-- Pulse Word Packet
section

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
      ∑ z, v z • ket (branchBits hr hb hn R p z) := by
  rw [Fintype.sum_option]
  by_cases hs : n ≤ b^2
  · simp only [packetPart,dif_pos hs,if_pos hs,inlet_word,tagged,map_zero,
      map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,sum_const_zero,
      add_zero,branchBits,concat]
  · simp only [packetPart,dif_neg hs,if_neg hs,tagged,map_zero,
      map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,
      zero_add,branchBits,concat]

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
        x v w.1 w.2.1 w.2.2 • ket (rowBits hr hb hk p R v w) := by
  simp only [join,TensorCall.controlled,one_smul]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  exact branch_word hr hb (mask_le hk s) (R s.card) (fun i => p (v,⟨s,z,i⟩)) (x v s z)

end FourierSchur.PulseCompact

end
end

-- Pulse Word Rows
section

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
      ∑ w, x w • ket (groupBits hr hb hk a dual y v z w) := by
  rw [assembled,row_word,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← Equiv.sum_comp (order k (letters r a))]
  apply sum_congr rfl
  intro j _
  simp only [groupBits,Equiv.symm_apply_apply]
  rfl

theorem group_mass (a : Fin g) (x : PairWords k l g r → ℂ) :
    mass (readRow a x) = ∑ w, ‖x w‖^2 := by
  rw [mass,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← Equiv.sum_comp (order k (letters r a)),Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  rfl

end FourierSchur.PulseCompact

end
end

-- Pulse Route Place Layout
section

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
      NandCompiler.ket (code z) := (rowWiring E S V D R t).transport z

theorem width_eq (E S V D R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding D]
    [Encoding R] (t : Fin m) :
    width (Full E S V D R m) =
      width (Front E S t) + (width (Idle V D R t) + width (S × R)) :=
  (Fin.equiv_iff_eq.mp ⟨(rowWiring E S V D R t).wires⟩).symm

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Word Injection
section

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
    Function.Injective f := by
  intro i j he
  by_contra hn
  let x : I → ℂ := fun t => (if i = t then 1 else 0) - (if j = t then 1 else 0)
  have hx : ∑ t, x t • ket (f t) = 0 := by
    simp [x,sub_smul,sum_sub_distrib,ite_smul,he]
  have hm := h x
  rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
  have hb := single_le_sum (f:=fun t => ‖x t‖^2) (fun t _ => sq_nonneg _) (mem_univ i)
  rw [← hm] at hb
  norm_num [x,Ne.symm hn] at hb

theorem group_inj [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis g r → ZMod (2^κ)) :
    Function.Injective (groupBits (l:=l) hr hb hk a dual y v z) := by
  apply ket_inj_of_mass
  intro x
  rw [← group_word,assembly_mass _ _ _ _ (address_inj a),group_mass]

end FourierSchur.PulseCompact

end
end

-- Pulse Route Place Slot
section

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
      width (Front E S t) + (width (Idle V D R t)+M) := by
  change width (Front E S t) + (width (Idle V D R t)+width (S × R)) + _ = _
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_of_le h]

def placed (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) :
    Circuit (common E S V D R m M) :=
  relabel (padWires (rowWiring E S V D R t).wires (M-width (S × R))
    (tail_eq E S V D R t h) rfl)
    (beside (width (Front E S t)) (beside (width (Idle V D R t)) U))

theorem placed_length (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) :
    (placed E S V D R t h U).length = U.length := by
  rw [placed,relabel_length,beside_length,beside_length]

theorem placed_defect (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (x y : Space (width (Sliced E S V D R t))) :
    let T := transport (rowWiring E S V D R t).wires
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _) (T x) (T y)‖ =
      ‖defect (beside (width (Front E S t)) (beside (width (Idle V D R t)) U))
        (Nat.add_le_add_left (Nat.add_le_add_left h (width (Idle V D R t))) (width (Front E S t)))
        x y‖ :=
  defect_norm _ _ (tail_eq E S V D R t h) rfl _ _ _ x y

theorem beside_slot (c : Circuit N) (h : n ≤ N) (z : Bits b) (x y : Space n) :
    defect (beside b c) (Nat.add_le_add_left h b)
      (slot (turn (flat b n)) z x) (slot (turn (flat b n)) z y) =
      slot (turn (flat b N)) z (defect c h x y) := by
  rw [defect,beside,Reach.pad_front,Reach.pad_front,slot_run,defect,map_sub]

def embed (t : Fin m) (z : Front E S t) :
    Space (width (Table S V D R t)) →ₗᵢ[ℂ] Space (width (Full E S V D R m)) :=
  (transport (rowWiring E S V D R t).wires).toLinearIsometry.comp
    (slot (turn (flat (width (Front E S t)) (width (Table S V D R t)))) (code z))

theorem embed_ket (t : Fin m) (e : E) (f : Fin m → S) (x : Payload V D R m) :
    embed E S V D R t (label t e f) (NandCompiler.ket (code (table t (f t) x))) =
      NandCompiler.ket (code ((e,f),x)) := by
  change transport (rowWiring E S V D R t).wires
    (slot (turn (flat (width (Front E S t)) (width (Table S V D R t))))
      (code (label t e f)) (NandCompiler.ket (code (table t (f t) x)))) = _
  rw [ShuffleLift.slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair]
  exact slice_ket t ((e,f),x)

theorem embed_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) (z : Front E S t)
    (x y : Space (width (Table S V D R t))) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (embed E S V D R t z x) (embed E S V D R t z y)‖ =
      ‖defect (beside (width (Idle V D R t)) U)
        (Nat.add_le_add_left h (width (Idle V D R t))) x y‖ := by
  let L := slot (turn (flat (width (Front E S t)) (width (Table S V D R t)))) (code z)
  refine (placed_defect E S V D R t h U (L x) (L y)).trans ?_
  unfold L
  rw [beside_slot,LinearIsometry.norm_map]

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Route Place Whole
section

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
      (slot (turn (flat (width (Front E S t)) (width (Table S V D R t)))) (code z) x) := rfl

theorem embed_join (t : Fin m) (z : I → Front E S t) (x : I → Space (width (Table S V D R t))) :
    (∑ i, embed E S V D R t (z i) (x i)) =
      transport (rowWiring E S V D R t).wires (join (fun i => code (z i)) x) := by
  simp only [embed_as_transport,join,TensorCall.controlled,one_smul,map_sum]

theorem whole_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (z : I → Front E S t) (hz : Function.Injective z)
    (x y : I → Space (width (Table S V D R t))) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (∑ i, embed E S V D R t (z i) (x i)) (∑ i, embed E S V D R t (z i) (y i))‖^2 =
      ∑ i, ‖defect (beside (width (Idle V D R t)) U)
        (Nat.add_le_add_left h (width (Idle V D R t))) (x i) (y i)‖^2 := by
  rw [embed_join t z x,embed_join t z y]
  have hp : Function.Injective (fun i => code (z i)) := fun _ _ he => hz (Encoding.inj he)
  have ha := placed_defect E S V D R t h U (join (fun i => code (z i)) x)
    (join (fun i => code (z i)) y)
  rw [ha]
  exact join_error _ hp x y _ _

theorem whole_compare {n : ℕ} (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (z : I → Front E S t) (hz : Function.Injective z)
    (p : I → Bits n) (hp : Function.Injective p)
    (x y : I → Space (width (Table S V D R t))) :
    let T := beside (width (Idle V D R t)) U
    let j := Nat.add_le_add_left h (width (Idle V D R t))
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (∑ i, embed E S V D R t (z i) (x i)) (∑ i, embed E S V D R t (z i) (y i))‖ =
      ‖defect (beside n T) (Nat.add_le_add_left j n) (join p x) (join p y)‖ := by
  intro T j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [whole_error t h U z hz x y]
  exact (join_error p hp x y T j).symm

def physical (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x : I → ℂ) :=
  ∑ i, x i • NandCompiler.ket (code ((e,f),d i))

def analytic (t : Fin m) (s : S) (d : I → Payload V D R m) (x : I → ℂ) :=
  ∑ i, x i • NandCompiler.ket (code (table t s (d i)))

theorem physical_eq (t : Fin m) (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x : I → ℂ) :
    physical e f d x = embed E S V D R t (label t e f) (analytic t (f t) d x) := by
  simp only [physical,analytic,map_sum,map_smul,embed_ket]

theorem physical_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (e : E) (f : Fin m → S) (d : I → Payload V D R m) (x y : I → ℂ) :
    ‖defect (placed E S V D R t h U) (Nat.le_add_right _ _)
      (physical e f d x) (physical e f d y)‖ =
      ‖defect (beside (width (Idle V D R t)) U) (Nat.add_le_add_left h (width (Idle V D R t)))
        (analytic t (f t) d x) (analytic t (f t) d y)‖ := by
  rw [physical_eq t,physical_eq t]
  exact embed_error _ _ _ _ _ t h U _ _ _

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Sparse Place Control
section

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
    ∃ D : Circuit (N+1), D.length ≤ 22*U.length ∧ Controls U D :=
  controlled_circuit U true

def armed (i : Fin a) (b : ℕ) (D : Circuit (N+1)) : Circuit (a+(b+N)) :=
  place (promote (nest (turn (flat a (b+N))) (turn (flat b N)))
    (bitLayout (flat b a (.inr i)))) D

theorem armed_length (i : Fin a) (b : ℕ) (D : Circuit (N+1)) :
    (armed i b D).length = D.length := place_length _ _

theorem armed_split (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (ψ : Space (a+(b+N))) (s : Bits a) :
    split (turn (flat a (b+N))) (run (armed i b D) ψ) s =
      if s i then run (beside b U) (split (turn (flat a (b+N))) ψ s)
      else split (turn (flat a (b+N))) ψ s := by
  apply (split (turn (flat b N))).injective
  apply PiLp.ext
  intro v
  rw [← split_nest,armed,promote_control _ _ (run U) true D hd,bitLayout_index,pack_right,
    split_nest]
  split
  · rw [beside,place_run]
  · rfl

theorem armed_run (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (s : Bits a) (x : Space (b+N)) :
    let L := slot (turn (flat a (b+N))) s
    run (armed i b D) (L x) = L (if s i then run (beside b U) x else x) := by
  intro L
  apply (split (turn (flat a (b+N)))).injective
  apply PiLp.ext
  intro v
  unfold L
  rw [armed_split i b U D hd,slot_block,slot_block]
  by_cases he : v = s
  · subst v
    simp only [if_true]
  · simp [he]

theorem armed_padded (i : Fin a) (b : ℕ) (U : Circuit N) (D : Circuit (N+1))
    (hd : Controls U D) (h : n ≤ N) (s : Bits a) (x : Space (b+n)) :
    let L := slot (turn (flat a (b+n))) s
    let j := Nat.add_le_add_left h b
    run (armed i b D) (ReachPad (Nat.add_le_add_left j a) (L x)) =
      slot (turn (flat a (b+N))) s
        (if s i then run (beside b U) (ReachPad j x) else ReachPad j x) := by
  intro L j
  unfold L
  rw [Reach.pad_front j,armed_run i b U D hd]

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Route Place Grid
section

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
    Function.Injective (fun z => header (a z) z) := by
  intro x y h
  apply grid_inj g r κ
  exact congrArg (fun u : Header H g r κ => code u.2) h

def retain (t : Fin m) (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S) (z : Cells g r κ) :=
  label t (header (a z) z) (f z)

theorem retain_inj (t : Fin m) (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S) :
    Function.Injective (retain t a f) := by
  intro x y h
  exact header_inj a (congrArg Prod.fst h)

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
      ∑ z, embed (Header H g r κ) S V D R t (retain t a f z) (analytic t (f z t) d (x z)) :=
  Finset.sum_congr rfl (fun _ _ => physical_eq t _ _ _ _)

theorem grid_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S)
    (d : I → Payload V D R m) (x y : Cells g r κ → I → ℂ) :
    let T := beside (width (Idle V D R t)) U
    let j := Nat.add_le_add_left h (width (Idle V D R t))
    ‖defect (placed (Header H g r κ) S V D R t h U) (Nat.le_add_right _ _)
      (gridState a f d x) (gridState a f d y)‖ =
      ‖defect (beside (gridBits g r κ) T) (Nat.add_le_add_left j (gridBits g r κ))
        (tableGrid t f d x) (tableGrid t f d y)‖ := by
  intro T j
  rw [gridState_eq t a f d x,gridState_eq t a f d y]
  exact whole_compare t h U (retain t a f) (retain_inj t a f) gridCode (grid_inj g r κ)
    (fun z => analytic t (f z t) d (x z)) (fun z => analytic t (f z t) d (y z))

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Sparse Place Flag
section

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
    code z (index E S t) = z.1.1 t := by
  rcases z with ⟨⟨q,e⟩,f⟩
  rw [index,GridFlagAux.code_pair,Control.pack_left,GridFlagAux.code_pair,Control.pack_left,
    code_loc]
  rfl

def atSlot (t : Fin m) (h : width (S × R) ≤ M) (D : Circuit (M+1)) :
    Circuit (common (Flags E m) S V A R m M) :=
  relabel (padWires (rowWiring (Flags E m) S V A R t).wires (M-width (S × R))
    (tail_eq (Flags E m) S V A R t h) rfl)
    (armed (index E S t) (width (Idle V A R t)) D)

theorem atSlot_length (t : Fin m) (h : width (S × R) ≤ M) (D : Circuit (M+1)) :
    (atSlot E S V A R t h D).length = D.length := by
  rw [atSlot,relabel_length,armed_length]

theorem slot_run (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (z : Front (Flags E m) S t) (x : Space (width (Table S V A R t))) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (embed (Flags E m) S V A R t z x)
    run (atSlot E S V A R t h D) v =
      if z.1.1 t then run (placed (Flags E m) S V A R t h U) v else v := by
  intro v
  let n := width (Idle V A R t)
  let b := width (Front (Flags E m) S t)
  let j := Nat.add_le_add_left h n
  let r := (rowWiring (Flags E m) S V A R t).wires
  let s := padWires r (M-width (S × R)) (tail_eq (Flags E m) S V A R t h)
    (rfl : width (Full (Flags E m) S V A R m) + _ = _)
  let L := slot (turn (flat b (n+M))) (code z)
  have hv : v = transport s (L (ReachPad j x)) := by
    unfold v
    rw [embed_as_transport,← transport_pad r _ (tail_eq (Flags E m) S V A R t h)
      rfl (Nat.add_le_add_left j b) (Nat.le_add_right _ _)]
    exact congrArg (transport s) (Reach.pad_front j (code z) x)
  rw [hv,atSlot,placed,run_relabel,run_relabel]
  unfold L
  rw [armed_run (index E S t) n U D hd,read_index]
  change _ = if z.1.1 t then transport s
    (run (beside b (beside n U)) (slot (turn (flat b (n+M))) (code z) (ReachPad j x)))
    else _
  unfold beside
  rw [ShuffleLift.slot_run]
  split <;> rfl

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Route Place Route
section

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
      ∑ z, ∑ u, x z u • NandCompiler.ket (code ((header (a z) z,f z),u.2,bank B q u.1)) := rfl

abbrev rowGrid (q : Requests p m) (t : Fin m) (B : ℕ)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :=
  tableGrid t f (contents q B) x

theorem rowGrid_eq (q : Requests p m) (t : Fin m) (B : ℕ)
    (f : Cells (2^p) (2^w) κ → Fin m → S) (x : Amplitudes k l p w κ) :
    rowGrid q t B f x =
      allCells (fun z => ∑ u, x z u • NandCompiler.ket (code
        ((u.2,(bank B q u.1).1,fun j : {j : Fin m // j ≠ t} => (bank B q u.1).2 j.val),
          f z t,(bank B q u.1).2 t))) := rfl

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
        (tableGrid t f (contents q B) x) (tableGrid t f (contents q B) y)‖ :=
  grid_error (V:=Source p w l) (D:=Meta p w k m) (R:=DataRow w k m B) (I:=Two p w k l)
    t h U a f (contents q B) x y

end FourierSchur.PulseRoutePlace

end
end
