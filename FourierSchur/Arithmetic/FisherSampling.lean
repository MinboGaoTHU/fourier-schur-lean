import FourierSchur.ExteriorPowers.MomentEstimates
import Mathlib.Data.Fin.Tuple.Sort
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Log
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RepresentationTheory.YoungClassification
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Bitwise
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.Foundations.MatrixMultiplication
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.Foundations.Encodings
import Mathlib.Tactic.Group
import FourierSchur.Foundations.ErrorBounds
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Arithmetic.ModularOperations

-- Fisher Shortcut
section

/-!
# Lemma 4.3. Undoing half of the insertion product by pointer doubling

A high-half permutation R has at most one low point in each cycle.
Indeed, give each new vertex the label of the vertex it swaps with.
For a low point y, the first low point met starting at R y must be y.
The high-half image table therefore suffices to undo R on R y.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ} (t : Word w → Word w) (l : ℕ)

def owner (t : Word w → Word w) (l : ℕ) : ℕ → Word w → Word w
  | 0 => id
  | k+1 => fun x => if x = addr w (l+k) then owner t l k (t x) else owner t l k x

theorem owner_low (k : ℕ) (hl : l+k ≤ 2^w) (x : Word w) (hx : x.val < l) :
    owner t l k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : x ≠ addr w (l+k) := by
      intro e
      have h' := congrArg Fin.val e
      rw [addr_val (by omega)] at h'
      omega
    simp only [owner,if_neg h,ih (by omega)]

theorem owner_swap (k : ℕ) (x : Word w) :
    owner t l (k+1) (Equiv.swap (addr w (l+k)) (t (addr w (l+k))) x) =
      owner t l (k+1) x := by
  let a := addr w (l+k)
  have he : owner t l (k+1) a = owner t l (k+1) (t a) := by
    by_cases h : t a = a
    · rw [h]
    · change owner t l (k+1) (addr w (l+k)) = _
      simp [owner,← show a = addr w (l+k) from rfl,h]
  change owner t l (k+1) (Equiv.swap a (t a) x) = _
  by_cases hx : x = a
  · rw [hx,Equiv.swap_apply_left,he]
  by_cases hy : x = t a
  · rw [hy,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem owner_block (ht : Valid t) (k : ℕ) (hl : l+k ≤ 2^w) (x : Word w) :
    owner t l k (block t l k x) = owner t l k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfix := block_above t l ht k (addr w (l+k)) (by rw [addr_val (by omega)])
    rw [block,Equiv.Perm.mul_apply,owner_swap]
    by_cases hx : x = addr w (l+k)
    · rw [hx,hfix]
    have hy : block t l k x ≠ addr w (l+k) :=
      fun h => hx ((block t l k).injective (h.trans hfix.symm))
    simp only [owner,if_neg hy,if_neg hx,ih (by omega)]

/-- A permutation cannot have k+1 successive visits to k high positions
when the starting point is low and the interval is invariant. -/
theorem hits_low (p : Equiv.Perm (Word w)) (k : ℕ)
    (hp : ∀ x : Word w, x.val < l+k → (p x).val < l+k)
    (y : Word w) (hy : y.val < l) :
    ∃ j ≤ k, (p^[j] (p y)).val < l := by
  by_contra! h
  have hb (j : ℕ) : (p^[j] (p y)).val < l+k := by
    induction j with
    | zero => exact hp y (by omega)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hp _ ih
  let pos : Fin (k+1) → Fin k := fun i =>
    ⟨(p^[i.val] (p y)).val - l,by have := hb i.val; have := h i.val (by omega); omega⟩
  have separated (i j : Fin (k+1)) (hij : i < j) (e : pos i = pos j) : False := by
    have hi := h i.val (by omega)
    have hj := h j.val (by omega)
    have hv : p^[i.val] (p y) = p^[j.val] (p y) := by
      have eq := congrArg Fin.val e
      change (p^[i.val] (p y)).val - l = (p^[j.val] (p y)).val - l at eq
      exact Fin.ext (by omega)
    have hh := h (j.val-i.val-1) (by omega)
    have hr : y = p^[j.val-i.val-1] (p y) := by
      apply p.injective.iterate (i.val+1)
      rw [Function.iterate_succ_apply,← Function.iterate_add_apply,
        show i.val+1+(j.val-i.val-1) = j.val by omega]
      exact hv
    rw [← hr] at hh
    exact hy.not_ge hh
  have hpos : Function.Injective pos := by
    intro i j e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (separated i j hij e).elim
    · exact hij
    · exact (separated j i hij e.symm).elim
  have hc := Fintype.card_le_of_injective _ hpos
  simp at hc

variable (d : ℕ)

theorem step_returns (ht : Valid t) (hl : l+2^d ≤ 2^w) (y : Word w) (hy : y.val < l) :
    (step t l d)^[2^d] (block t l (2^d) y) = y := by
  let p := block t l (2^d)
  let f := step t l d
  let tag := owner t l (2^d)
  have hfix : f y = y := if_neg (fun h => hy.not_ge h.1)
  have hp := block_below t l ht (2^d)
  have he (j : ℕ) : tag (p^[j] (p y)) = y ∧ (p^[j] (p y)).val < l+2^d := by
    induction j with
    | zero =>
      exact ⟨(owner_block t l ht _ hl y).trans (owner_low t l _ hl y hy),hp y (hy.trans_le (Nat.le_add_right _ _))⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(owner_block t l ht _ hl _).trans ih.1, hp _ ih.2⟩
  have low (j : ℕ) (hj : (p^[j] (p y)).val < l) : p^[j] (p y) = y :=
    (owner_low t l _ hl _ hj).symm.trans (he j).1
  have traj (j : ℕ) : f^[j] (p y) = p^[j] (p y) ∨ f^[j] (p y) = y := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      rcases ih with e|e
      · rw [e]
        by_cases hz : (p^[j] (p y)).val < l
        · right
          rw [low j hz,hfix]
        · left
          exact if_pos ⟨Nat.le_of_not_lt hz,(he j).2⟩
      · right
        rw [e,hfix]
  obtain ⟨j,hj,hj'⟩ := hits_low l p (2^d) hp y hy
  have hs : f^[j] (p y) = y := (traj j).elim (fun e => e.trans (low j hj')) id
  change f^[2^d] (p y) = y
  conv_lhs => rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply]
  rw [hs,Function.iterate_fixed hfix]

theorem left_image (ht : Valid t) (hl : l+2^(d+1) ≤ 2^w) (i : Fin (2^d)) :
    images t l d i =
      (step t (l+2^d) d)^[2^d]
        (images t l (d+1) ⟨i.val,by rw [pow_succ,mul_two]; omega⟩) := by
  rw [pow_succ,mul_two] at hl
  change block t l (2^d) (addr w (l+i.val)) =
    (step t (l+2^d) d)^[2^d] (block t l (2^(d+1)) (addr w (l+i.val)))
  rw [block_merge,step_returns t (l+2^d) d ht (by omega) _
    (block_below t l ht (2^d) _ (by rw [addr_val (by omega)]; omega))]

end FourierSchur.Fisher

end
end

-- Capacity
section

/-! A.5. Packed lists and fixed slots. Each occupied carrier stores its
list name, length n, position p, and n+p. The last field is also the
position of a potential blank. For n in (u/2,u], the two sets of positions
together cover [0,u), and a static comparison selects the first u. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.Capacity

variable {b m : ℕ}

abbrev Index (m : ℕ) := Fin (2*m+1)
abbrev Header (m : ℕ) := Index m × Index m × Index m × Index m
abbrev Carrier (m b : ℕ) := Header m × Word b
abbrev Token (m b : ℕ) := Bool ×ₗ (Index m ×ₗ (Index m ×ₗ Word b))

/-- Empty lists occupy no carriers. The placement need not be contiguous. -/
structure Layout (m b : ℕ) where
  len : Fin m → ℕ
  value : Fin m → ℕ → Word b
  total : ∑ i, len i ≤ m
  addr : (Σ i, Fin (len i)) ↪ Fin m

theorem layout_exists (n : Fin m → ℕ) (v : Fin m → ℕ → Word b)
    (h : ∑ i, n i ≤ m) : ∃ x : Layout m b, x.len = n ∧ x.value = v := by
  have hc : Fintype.card (Σ i, Fin (n i)) ≤ Fintype.card (Fin m) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using h
  exact ⟨⟨n,v,h,(Function.Embedding.nonempty_of_card_le hc).some⟩,rfl,rfl⟩

def idx (m i : ℕ) : Index m := ⟨min i (2*m),by omega⟩

theorem idx_val (i : ℕ) (h : i ≤ 2*m) : (idx m i).val = i := min_eq_left h

theorem idx_lt {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    idx m i < idx m j ↔ i < j := by
  rw [Fin.lt_def,idx_val i hi,idx_val j hj]

theorem idx_eq {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    idx m i = idx m j ↔ i = j := by
  rw [Fin.ext_iff,idx_val i hi,idx_val j hj]

theorem length_le (x : Layout m b) (i : Fin m) : x.len i ≤ m :=
  (Finset.single_le_sum (f := x.len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans x.total

def blank (m b : ℕ) : Carrier m b := ((0,0,0,0),0)

def entry (x : Layout m b) (i : Fin m) (p : ℕ) : Carrier m b :=
  ((idx m i.val,idx m (x.len i),idx m p,idx m (x.len i+p)),x.value i p)

def packed (x : Layout m b) : Fin m → Carrier m b :=
  Function.extend x.addr (fun z => entry x z.1 z.2.val) (fun _ => blank m b)

theorem packed_entry (x : Layout m b) (i : Fin m) (p : Fin (x.len i)) :
    packed x (x.addr ⟨i,p⟩) = entry x i p.val :=
  x.addr.injective.extend_apply _ _ _

theorem packed_blank (x : Layout m b) (i : Fin m) (h : i ∉ Set.range x.addr) :
    packed x i = blank m b :=
  Function.extend_apply' _ _ _ h

theorem packed_sum (x : Layout m b) (f : Carrier m b → ℕ) (h : f (blank m b) = 0) :
    ∑ i, f (packed x i) = ∑ i, ∑ p ∈ Finset.range (x.len i), f (entry x i p) := by
  have hs := Fintype.sum_of_injective x.addr x.addr.injective
    (fun z => f (entry x z.1 z.2.val)) (fun i => f (packed x i))
    (fun i hi => by rw [packed_blank x i hi,h]) (fun z => by rw [packed_entry])
  rw [← hs,Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (fun p => f (entry x i p)) (x.len i))

def active (u : ℕ) (d : Bool) (r : Carrier m b) : Bool :=
  Primitives.inBin u r.1.2.1.val && decide ((if d then r.1.2.2.2 else r.1.2.2.1).val < u)

def token (u : ℕ) (d : Bool) (r : Carrier m b) : Token m b :=
  toLex (!(active u d r),toLex (r.1.1,toLex ((if d then r.1.2.2.2 else r.1.2.2.1),
    if active u d r && !d then r.2 else 0)))

def stream (u : ℕ) (x : Layout m b) (i : ℕ) : Token m b :=
  if h : i < m then token u false (packed x ⟨i,h⟩)
  else if h' : i < 2*m then token u true (packed x ⟨i-m,by omega⟩)
  else token u false (blank m b)

def slot (x : Layout m b) (i : Fin m) (p : ℕ) : Token m b :=
  toLex (false,toLex (idx m i.val,toLex (idx m p,if p < x.len i then x.value i p else 0)))

def eligible (x : Layout m b) (u : ℕ) (i : Fin m) := Primitives.inBin u (x.len i)

theorem token_entry (x : Layout m b) (u : ℕ) (i : Fin m) (p : ℕ) (hp : p < x.len i)
    (d : Bool) :
    let q := if d then x.len i+p else p
    let t := token u d (entry x i p)
    if eligible x u i && decide (q < u) then t = slot x i q else (ofLex t).1 = true := by
  have hn := length_le x i
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true,token,active,entry,eligible,
    idx_val _ (show x.len i ≤ 2*m by omega),idx_val _ (show p ≤ 2*m by omega),
    idx_val _ (show x.len i+p ≤ 2*m by omega)]
  · split <;> rename_i h
    · simp [h,slot,hp]
    · simp [h]
  · split <;> rename_i h
    · simp [h,slot]
    · simp [h]

theorem active_blank (u : ℕ) (d : Bool) :
    active u d (blank m b) = false := by
  simp [active,blank,Primitives.inBin]

theorem token_sum (x : Layout m b) (u : ℕ) (i : Fin m) (f : Token m b → ℕ)
    (h : ∀ y, (ofLex y).1 = true → f y = 0) :
    (∑ p ∈ Finset.range (x.len i), f (token u false (entry x i p))) +
    (∑ p ∈ Finset.range (x.len i), f (token u true (entry x i p))) =
    if eligible x u i then ∑ p ∈ Finset.range u, f (slot x i p) else 0 := by
  let g := fun p => if eligible x u i && decide (p < u) then f (slot x i p) else 0
  have h₀ (p : ℕ) (hp : p < x.len i) (d : Bool) :
      f (token u d (entry x i p)) = g (if d then x.len i+p else p) := by
    have ht := token_entry x u i p hp d
    unfold g
    dsimp only at ht
    by_cases hs : (eligible x u i && decide ((if d then x.len i+p else p) < u)) = true
    · rw [if_pos hs] at ht
      rw [if_pos hs,ht]
    · rw [if_neg hs] at ht
      rw [if_neg hs,h _ ht]
  have e : (∑ p ∈ Finset.range (x.len i), f (token u false (entry x i p))) +
      (∑ p ∈ Finset.range (x.len i), f (token u true (entry x i p))) =
      ∑ p ∈ Finset.range (x.len i+x.len i),g p := by
    rw [Finset.sum_range_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun p hp => h₀ p (Finset.mem_range.mp hp) false))
      (Finset.sum_congr rfl (fun p hp => h₀ p (Finset.mem_range.mp hp) true))
  rw [e]
  split <;> rename_i he
  · have hu : u < 2*x.len i := by
      simp only [eligible,Primitives.inBin,decide_eq_true_eq] at he
      exact he.1
    rw [← Nat.add_sub_of_le (show u ≤ x.len i+x.len i by omega),Finset.sum_range_add]
    have hz : ∀ p, g (u+p) = 0 := by simp [g]
    simp only [hz,Finset.sum_const_zero,add_zero]
    exact Finset.sum_congr rfl (fun p hp => by simp [g,he,Finset.mem_range.mp hp])
  · simp [g,he]

theorem capacity_le (m : ℕ) : 2*m ≤ count (2*m) := Primitives.width_clog _

theorem stream_sum (x : Layout m b) (u : ℕ) (f : Token m b → ℕ)
    (h : ∀ y, (ofLex y).1 = true → f y = 0) :
    ∑ i ∈ Finset.range (count (2*m)), f (stream u x i) =
      ∑ i, if eligible x u i then ∑ p ∈ Finset.range u, f (slot x i p) else 0 := by
  have hb (d : Bool) : f (token u d (blank m b)) = 0 :=
    h _ (by simp [token,active_blank])
  rw [← Nat.add_sub_of_le (capacity_le m), Finset.sum_range_add]
  have hz : ∀ i, f (stream u x (2*m+i)) = 0 := by
    intro i
    simp only [stream,dif_neg (show ¬ 2*m+i < m by omega),dif_neg (show ¬ 2*m+i < 2*m by omega),hb]
  simp only [hz,Finset.sum_const_zero,add_zero]
  rw [two_mul,Finset.sum_range_add,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  have he (i : Fin m) : stream u x i.val = token u false (packed x i) := by simp [stream]
  have he' (i : Fin m) : stream u x (m+i.val) = token u true (packed x i) := by
    simp [stream,show m+i.val < 2*m by omega]
  simp only [he,he']
  rw [packed_sum x (fun t => f (token u false t)) (hb false),
    packed_sum x (fun t => f (token u true t)) (hb true),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => token_sum x u i f h)

end FourierSchur.Capacity

end
end

-- Linear Occupation Sort
section

/-! # E.2. One sorted array suffices

The j-th largest count, incremented by one, is at most 2m/j.
Consequently its preparation needs only the low q-floor(log₂(j)) bits.
Every dyadic group costs at most 2 · 2^q in total. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.LinearOccupationSort
open Finset
variable {m : ℕ}

def bits (m : ℕ) := Nat.clog 2 (2*m)

def rank (i : Fin m) := m-i.val

def group (i : Fin m) := Nat.log 2 (rank i)

def localBits (i : Fin m) := bits m - group i

theorem bits_bound (m : ℕ) : 2*m ≤ 2^bits m :=
  Nat.le_pow_clog (by decide) _

theorem bits_upper_pos (hm : 0 < m) : 2^bits m ≤ 4*m := by
  have h := (Primitives.width_clog_lt (2*m) (by omega)).le
  rw [Primitives.width_pow] at h
  exact h.trans (by omega)

theorem rank_pos (i : Fin m) : 0 < rank i := by unfold rank; omega

theorem rank_lower (i : Fin m) : 2^group i ≤ rank i :=
  Nat.pow_log_le_self 2 (rank_pos i).ne'

theorem group_bound (i : Fin m) : group i ≤ bits m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (rank_lower i).trans ((show rank i ≤ 2*m by unfold rank; omega).trans (bits_bound _))

theorem local_le (i : Fin m) : localBits i ≤ bits m := Nat.sub_le _ _

theorem local_size (i : Fin m) : 2^bits m = 2^localBits i * 2^group i := by
  rw [← pow_add,localBits,Nat.sub_add_cancel (group_bound i)]

theorem fits (x : Fin m → ℕ) (h : Monotone x) (hx : ∑ i, x i ≤ m) (i : Fin m) :
    x i + 1 ≤ 2^localBits i := by
  have hw : (x i + 1)*rank i ≤ 2*m := by
    calc
      _ = ∑ _j ∈ Ici i, (x i + 1) := by
        rw [sum_const,smul_eq_mul,Fin.card_Ici,mul_comm]
        rfl
      _ ≤ ∑ j ∈ Ici i, (x j + 1) :=
        sum_le_sum (fun j hj => Nat.add_le_add_right (h (mem_Ici.mp hj)) _)
      _ ≤ ∑ j : Fin m, (x j + 1) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 2*m := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        omega
  have hl := (Nat.mul_le_mul_left (x i + 1) (rank_lower i)).trans
    (hw.trans (bits_bound m))
  rw [local_size i] at hl
  exact Nat.le_of_mul_le_mul_right hl (by positivity)

def level (i : Fin m) : Fin (bits m+1) := ⟨group i,Nat.lt_succ_of_le (group_bound i)⟩

theorem size_level (l : Fin (bits m+1)) :
    #{i : Fin m | level i = l} ≤ 2^(l.val+1) := by
  have hj : Function.Injective (rank (m:=m)) := by
    intro i j e
    unfold rank at e
    exact Fin.ext (by omega)
  rw [← card_image_of_injective _ hj,← card_range (2^(l.val+1))]
  apply card_le_card
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rw [mem_range,← (mem_filter.mp hi).2]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem level_cost (hm : 0 < m) (l : Fin (bits m+1)) :
    (∑ i : Fin m with level i = l, 2^localBits i) ≤ 8*m := by
  have he (i : Fin m) (hi : level i = l) : localBits i = bits m - l.val := by
    rw [← hi]; rfl
  calc
    _ = ∑ _i ∈ ({i : Fin m | level i = l} : Finset _), 2^(bits m-l.val) :=
      sum_congr rfl (fun i hi => by rw [he i (mem_filter.mp hi).2])
    _ ≤ 2^(l.val+1) * 2^(bits m-l.val) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (size_level l)
    _ ≤ 8*m := by
      rw [← pow_add,show l.val+1+(bits m-l.val)=bits m+1 by omega,pow_succ]
      have := bits_upper_pos hm
      omega

theorem budget_pos (hm : 0 < m) : (∑ i : Fin m, 2^localBits i) ≤ (bits m + 1)*(8*m) := by
  rw [← sum_fiberwise univ level (fun i : Fin m => 2^localBits i)]
  refine (sum_le_sum (fun l _ => level_cost hm l)).trans ?_
  simp

end FourierSchur.LinearOccupationSort

end
/-! # E.2. Parallel preparation, stable sorting with payload-independent addresses

The inverse sorts by the saved positions. Thus the payload can change while
the array is in rank order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.LinearOccupationSort
open BitCircuit RoutingCircuit RoutingNetwork RoutingRecord StableRouting
variable {A B : Type} [LinearOrder A] [Inhabited A] [Encoding A]
variable [LinearOrder B] [Inhabited B] [Encoding B] {m p q : ℕ}

abbrev PairArray (m : ℕ) (A B : Type) := (Fin m → B) × (Fin m → A)
abbrev Packet (m : ℕ) (A B : Type) := A ×ₗ (Fin (m+1) ×ₗ B)

def mark (x : PairArray m A B) (i : Fin m) : Packet m A B :=
  toLex (x.2 i,toLex (i.castSucc,x.1 i))

def label (x : PairArray m A B) (n : ℕ) : Packet m A B :=
  if h : n < m then mark x ⟨n,h⟩ else default

def item (x : PairArray m A B) := Primitives.pad m (label x)

def arrange (x : PairArray m A B) :=
  ((x.1 ∘ Tuple.sort x.2,x.2 ∘ Tuple.sort x.2),
    fun i => (Tuple.sort x.2 i).castSucc)

omit [Encoding A] [Encoding B] in
theorem sorted (hm : 0 < m) (x : PairArray m A B) (i : Fin m) :
    (network m).run (item x) i.val = ↑(mark x (Tuple.sort x.2 i)) := by
  by_cases hm' : 1 < m
  case neg =>
    have hm₁ : m = 1 := by omega
    subst m
    have hi : Tuple.sort x.2 i = i := Subsingleton.elim _ _
    have h (k : ℕ) (hk : k = 0) :
        (Primitives.sorter k).run (item x) i.val = item x i.val := by
      subst k
      rfl
    rw [hi]
    refine (h _ (Nat.clog_one_right 2)).trans ?_
    rw [item,Primitives.pad,if_pos i.isLt,label,dif_pos i.isLt]
  have ht : Function.Injective (fun i : Fin m => label x i.val) := by
    intro i j he
    simp only [label,dif_pos i.isLt,dif_pos j.isLt] at he
    exact Fin.ext (congrArg (fun z : Packet m A B => (ofLex (ofLex z).2).1.val) he)
  obtain ⟨σ,he⟩ := permutation (label x) hm' ht
  have h (j k : Fin m) (hjk : j ≤ k) :
      x.2 (σ j) < x.2 (σ k) ∨ x.2 (σ j) = x.2 (σ k) ∧ σ j ≤ σ k := by
    have hs := Primitives.sorter_ordered (Nat.clog 2 m) (item x) j.val k.val hjk
      (k.isLt.trans_le (Primitives.width_clog m))
    unfold item at hs
    rw [he j,he k,WithTop.coe_le_coe] at hs
    simp only [label,dif_pos (σ j).isLt,dif_pos (σ k).isLt,mark,Prod.Lex.toLex_le_toLex] at hs
    rcases hs with h|⟨h,h'|⟨h',_⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,le_of_lt (show σ j < σ k from h')⟩
    · exact Or.inr ⟨h,le_of_eq (Fin.ext (congrArg (@Fin.val (m+1)) h'))⟩
  have hσ : σ = Tuple.sort x.2 := by
    apply Tuple.eq_sort_iff.mpr
    exact ⟨fun j k hj => (h j k hj).elim le_of_lt (fun h => h.1.le), fun j k hj e =>
      ((h j k hj.le).resolve_left e.not_lt).2.lt_of_ne (σ.injective.ne hj.ne)⟩
  unfold item network
  rw [he i,hσ,label,dif_pos (Tuple.sort x.2 i).isLt]

omit [LinearOrder A] [LinearOrder B] in
theorem pad (m : ℕ) : From (fun x : PairArray m A B => x)
    (fun x => take (count m) (item x)) (count m*4) := by
  apply From.tab
  intro j
  by_cases hj : j.val < m
  · let i : Fin m := ⟨j.val,hj⟩
    let E := PairArray m A B
    have k := (HasCost.snd (Fin m → B) (Fin m → A)).get i
    have b := (HasCost.fst (Fin m → B) (Fin m → A)).get i
    have l := (asLex _ _).comp ((HasCost.const E i.castSucc).pair b)
    refine ⟨_,(withTop_cost _).comp ((asLex _ _).comp (k.pair l)),?_⟩
    intro x
    simp only [take,item,Primitives.pad,if_pos hj,label,dif_pos hj]
    rfl
  · refine ⟨_,(HasCost.const (PairArray m A B) (⊤ : WithTop (Packet m A B))).mono
      (by decide : 2 ≤ 4),?_⟩
    intro x
    simp only [take,item,Primitives.pad,if_neg hj]

def sortBill (m p q a b : ℕ) :=
  count m*4 + (network m).cost *
    (5*((2*1+(2*p+(2*(4*Nat.clog 2 (m+1)+5)+q+2)+2)+2)+(1+(a+(Nat.clog 2 (m+1)+b)))*3))

abbrev Sorted (m : ℕ) (A B : Type) :=
  (Fin (count m) → WithTop (Packet m A B)) × Primitives.LogBits (network m).cost

def records (x : PairArray m A B) : Sorted m A B :=
  (take (count m) ((network m).run (item x)),(network m).trace (item x))

theorem readout (hm : 0<m) :
    From (records (m:=m) (A:=A) (B:=B)) arrange 0 := by
  have h (i : Fin m) :
      From (records (m:=m) (A:=A) (B:=B)) (fun x => mark x (Tuple.sort x.2 i)) 0 := by
    have t := ((From.self (records (m:=m) (A:=A) (B:=B))).fst.get
      ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩).map (unpack_cost _)
    have u := (t.map (asPair _ _)).snd
    obtain ⟨f,hf,he⟩ := u
    refine ⟨f,hf,fun x => (he x).trans ?_⟩
    change (ofLex (unpack ((network m).run (item x) i.val))).2 = _
    rw [sorted hm]
    rfl
  have k (i : Fin m) := (h i).map (asPair _ _)
  have d (i : Fin m) := (k i).snd.map (asPair _ _)
  have h₁ : From (records (m:=m) (A:=A) (B:=B)) (fun x => (arrange x).1.1) 0 :=
    From.wires (fun i => (d i).snd)
  have h₂ : From (records (m:=m) (A:=A) (B:=B)) (fun x => (arrange x).1.2) 0 :=
    From.wires (fun i => (k i).fst)
  have h₃ : From (records (m:=m) (A:=A) (B:=B)) (fun x => (arrange x).2) 0 :=
    From.wires (fun i => (d i).fst)
  exact (h₁.pair h₂).pair h₃

theorem route (hm : 0 < m) (ha : Compare A p) (hb : Compare B q) :
    From (fun x : PairArray m A B => x) arrange (sortBill m p q (width A) (width B)) := by
  have h := (RoutingNetwork.both (network m) (top_compare (lex_compare ha
    (lex_compare (fin_compare (m+1)) hb)))).1
  exact ((pad m).trans (h.restrict item)).trans (readout hm)

scoped instance wordOrder (q : ℕ) : LinearOrder (BitVec q) :=
  LinearOrder.lift' BitVec.toNat (fun _ _ h => BitVec.toNat_inj.mp h)

theorem wordCompare (q : ℕ) : Compare (BitVec q) (4*q+5) := by
  change HasCost (fun z : BitVec q × BitVec q => decide (z.2.toNat < z.1.toNat)) _
  simpa only [BitVec.ult_eq_decide] using unsigned q

theorem recover (σ : Equiv.Perm (Fin m)) :
    Tuple.sort (fun i => (σ i).castSucc) = σ.symm := by
  symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · intro i j hij
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact hij
  · intro i j hij e
    simp only [Equiv.apply_symm_apply] at e
    exact (hij.ne (Fin.ext (congrArg (@Fin.val (m+1)) e))).elim

abbrev Data (m b n : ℕ) := PairArray m (BitVec b) (BitVec n)
abbrev Target (m b n t : ℕ) := (((Fin m → BitVec n) × BitVec t) ×
  (Fin m → BitVec b)) × ((Fin m → BitVec b) × (Fin m → Fin (m+1)))

def sortedData (t : ℕ) (x : Data m p q) : Target m p q t :=
  ((((arrange x).1.1,0),(arrange x).1.2),(x.2,(arrange x).2))

def front (m b n : ℕ) := sortBill m (4*b+5) (4*n+5) b n
def back (m n : ℕ) := sortBill m (4*Nat.clog 2 (m+1)+5) (4*n+5) (Nat.clog 2 (m+1)) n

theorem forward (hm : 0 < m) (b n t : ℕ) :
    From (fun x : Data m b n => x) (sortedData t) (front m b n+2) := by
  have h := route hm (wordCompare b) (wordCompare n)
  let f := fun x : Data m b n => (arrange x,x.2)
  have u : From (fun x : Data m b n => x) f (front m b n) :=
    h.pair (From.self (fun x : Data m b n => x)).snd
  have s := From.self f
  have z : From f (fun _ => (0 : BitVec t)) 2 := ⟨_,HasCost.const _ 0,fun _ => rfl⟩
  exact u.trans (((s.fst.fst.fst.pair z).pair s.fst.fst.snd).pair (s.snd.pair s.fst.snd))

theorem backward (hm : 0 < m) (b n t : ℕ) :
    From (sortedData (m:=m) (p:=b) (q:=n) t) (fun x => x) (back m n) := by
  let f := fun x : Data m b n => ((arrange x).1.1,(arrange x).2)
  have h := From.self (sortedData (m:=m) (p:=b) (q:=n) t)
  have s : From (sortedData t) f 0 := h.fst.fst.fst.pair h.snd.snd
  have r := route hm (fin_compare (m+1)) (wordCompare n)
  have e : (fun x : Data m b n => (arrange (f x)).1.1) = fun x => x.1 := by
    funext x i
    simp only [arrange,f,Function.comp_apply,recover,Equiv.apply_symm_apply]
  have z := (s.trans (r.restrict f)).fst.fst
  change From (sortedData t) (fun x : Data m b n => (arrange (f x)).1.1) (0+back m n) at z
  rw [e,zero_add] at z
  exact z.pair h.snd.fst

def cost (m b n t : ℕ) :=
  192*(front m b n+2+back m n)+width (Data m b n)+width (Target m b n t)

theorem physical_pos (hm : 0 < m) (b n t : ℕ) :
    PhysicalRouting.Reversible (fun x : Data m b n => x) (sortedData t) (cost m b n t) :=
  PhysicalRouting.realize (forward hm b n t) (backward hm b n t) _ le_rfl

theorem bits_upper (hm : 1 < m) : 2^bits m ≤ 4*m := bits_upper_pos (by omega : 0 < m)

theorem budget (hm : 1 < m) : (∑ i : Fin m, 2^localBits i) ≤ (bits m + 1)*(8*m) :=
  budget_pos (by omega : 0 < m)

theorem physical (hm : 1 < m) (b n t : ℕ) :
    PhysicalRouting.Reversible (fun x : Data m b n => x) (sortedData t) (cost m b n t) :=
  physical_pos (by omega : 0 < m) b n t

end FourierSchur.LinearOccupationSort

end
end

-- Restore Routing
section

/-! A.5. The saved trace routes an arbitrary new payload from sorted
positions to the original input positions. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.RestoreRouting

variable {A B : Type} {a b m n : ℕ}

theorem source (t : Primitives.Net n) (w : Primitives.LogBits t.cost) (i : ℕ) (hi : i < n) :
    ∃ j, j < n ∧ ∀ (B : Type) (z : ℕ → B), t.undo w z i = z j := by
  induction t generalizing i with
  | one => exact ⟨i,hi,fun _ _ => rfl⟩
  | cmp =>
    by_cases h : w ⟨0,by exact Nat.zero_lt_one⟩ = true
    · exact ⟨1-i,by omega,fun _ _ => by simp [Primitives.Net.undo,h]⟩
    · exact ⟨i,hi,fun _ _ => by simp [Primitives.Net.undo,h]⟩
  | @halves n u v iu iv =>
    by_cases h : i < n
    · obtain ⟨j,hj,e⟩ := iu (Primitives.leftBits w) i h
      exact ⟨j,by omega,fun B z => by rw [Primitives.Net.undo,if_pos h,e]⟩
    · obtain ⟨j,hj,e⟩ := iv (Primitives.rightBits w) (i-n) (by omega)
      exact ⟨n+j,by omega,fun B z => by rw [Primitives.Net.undo,if_neg h,e]⟩
  | @lanes n u v iu iv =>
    by_cases h : i % 2 = 0
    · obtain ⟨j,hj,e⟩ := iu (Primitives.leftBits w) (i/2) (by omega)
      exact ⟨2*j,by omega,fun B z => by rw [Primitives.Net.undo,if_pos h,e]⟩
    · obtain ⟨j,hj,e⟩ := iv (Primitives.rightBits w) (i/2) (by omega)
      exact ⟨2*j+1,by omega,fun B z => by rw [Primitives.Net.undo,if_neg h,e]⟩
  | last n =>
    change Primitives.LogBits (n-1) at w
    simp only [Primitives.Net.undo,Primitives.undoLast]
    by_cases h : 0 < i ∧ i+1 < 2*n
    · simp only [dif_pos h]
      by_cases hh : w ⟨(i-1)/2,by change _ < n-1; omega⟩ = true
      · simp only [if_pos hh]
        by_cases hp : i%2 = 1
        · exact ⟨i+1,by omega,fun _ _ => by rw [if_pos hp]⟩
        · exact ⟨i-1,by omega,fun _ _ => by rw [if_neg hp]⟩
      · exact ⟨i,hi,fun _ _ => by rw [if_neg hh]⟩
    · exact ⟨i,hi,fun _ _ => by rw [dif_neg h]⟩
  | @seq n u v iu iv =>
    obtain ⟨j,hj,e⟩ := iu (Primitives.leftBits w) i hi
    obtain ⟨k,hk,f⟩ := iv (Primitives.rightBits w) j hj
    exact ⟨k,hk,fun B z => by rw [Primitives.Net.undo,e,f]⟩

def restore (x : Data a b m) (z : ℕ → B) : Fin m → B :=
  take m ((network m).undo (result x).2 z)

theorem restore_perm (x : Data a b m) (z : ℕ → B) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog m)⟩ =
      ↑(tag x (σ i).val)) (j : Fin m) :
    restore x z (σ j) = z j.val := by
  have hj := (σ j).isLt.trans_le (Primitives.width_clog m)
  obtain ⟨i,hi,e⟩ := source (network m) (result x).2 (σ j).val hj
  have h : (network m).run (padded x) i = ↑(tag x (σ j).val) := by
    rw [← e _ ((network m).run (padded x))]
    exact (Primitives.reverse_routing _ _ _ hj).trans (if_pos (σ j).isLt)
  have him : i < m := by
    have ht := (Primitives.sorter_prefix (Nat.clog 2 m) (padded x)
      (↑(tag x (σ j).val) : WithTop (Cell a b m)) i hi).mp h.le
    unfold padded at ht
    rw [Primitives.pad_count] at ht
    exact ht.trans_le (Primitives.lowCount_le _ _ _)
  have he := WithTop.coe_injective ((hσ ⟨i,him⟩).symm.trans h)
  have hv : σ ⟨i,him⟩ = σ j := by
    simp only [tag,dif_pos (σ ⟨i,him⟩).isLt,dif_pos (σ j).isLt] at he
    exact Fin.ext (congrArg (fun v : Cell a b m => (ofLex (ofLex v).2).1.val) he)
  exact (e B z).trans (congrArg z (congrArg Fin.val (σ.injective hv)))

theorem restore_cost [Encoding A] [Encoding B]
    (u : Data a b m → A) (z : Data a b m → ℕ → B)
    (hz : From u (fun x => take (count m) (z x)) 0)
    (ht : From u (fun x => (result x).2) 0) :
    From u (fun x => restore x (z x)) ((network m).cost * (4*(BitCircuit.width B*3))) := by
  have h := backward (network m) z (fun i hi => hz.get ⟨i,hi⟩) _ ht
  refine h.trans (t := 0) ?_
  exact From.wires (fun i => (From.self _).get (⟨i.val,i.isLt.trans_le
    (Primitives.width_clog m)⟩ : Fin (count m)))

end FourierSchur.RestoreRouting

end
end

-- Sign Post Read
section

/-! # Lemma 5.4. Reading a little-endian field of a Fourier register -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostRead
open Model GateBounds FourierCode RoutingCircuit
open BitCircuit (HasCost)

variable {n : ℕ} {X : Type}

/-- Read by fixed wiring, including for bit strings outside the code space. -/
def readAt (i : Fin (n*4+1)) (x : Bits ((n*4+1)*bits (n+1))) : BitVec (bits (n+1)) :=
  BitVec.ofFin ((Equiv.ofBijective _ (UniformDigitPhase.bits_bijective (bits (n+1)))).symm
    fun j => x (finProdFinEquiv (i,j)))

theorem readAt_bit (i : Fin (n*4+1)) (x : Bits ((n*4+1)*bits (n+1)))
    (j : Fin (bits (n+1))) :
    (readAt i x).getLsbD j.val = x (finProdFinEquiv (i,j)) := by
  rw [← BitVec.testBit_toNat]
  exact congrFun ((Equiv.ofBijective _ (UniformDigitPhase.bits_bijective (bits (n+1)))).apply_symm_apply
    (fun j => x (finProdFinEquiv (i,j)))) j

theorem readAt_cost (i : Fin (n*4+1)) : HasCost (readAt i) 0 := by
  refine (HasCost.ofBits (f := readAt i) (s := 0) ?_).mono (by simp)
  intro j
  simp only [readAt_bit]
  exact (HasCost.id _).get _

theorem read (v : X → FourierCode.Frame n) (i : Fin (n*4+1)) :
    From (fun x => pack n _ (fields (v x))) (fun x => toBits (fields (v x) i)) 0 := by
  refine ⟨readAt i,readAt_cost i,?_⟩
  intro x
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  refine (readAt_bit i _ ⟨j,hj⟩).trans ?_
  exact (at_bit (fields (v x)) i ⟨j,hj⟩ (finProdFinEquiv (i,⟨j,hj⟩)) (by
    change j + bits (n+1)*i.val = _
    rw [Nat.mul_comm])).trans (by
      change (fields (v x) i).val.testBit j = (toBits (fields (v x) i)).getLsbD j
      rw [← BitVec.testBit_toNat,toBits_val])

end FourierSchur.SignPostRead

end
end

-- Uniform Digit Core
section

/-! # Fixed-point amplification with a real success amplitude
A phase of π/3 amplifies success, but leaves an input-dependent phase.
Coherently averaging with the conjugate phase removes that dependence.
The exact clean-block recurrence is a real cubic. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitCore
open Model NandCompiler RoutingRecord UniformDigitPhase UniformDigitCoin
open scoped InnerProductSpace ComplexConjugate
variable {w m : ℕ}

abbrev Tag (w : ℕ) := Word w × Bits w
abbrev size (w m : ℕ) := w+w+w+m

def tag (x : Word w) : Tag w := (x,Fisher.widthFlag x)
def spot (t : Tag w) (y : Word w) (m : ℕ) : Bits (size w m) := key t.1 t.2 y (zeros m)
def input (t : Tag w) (m : ℕ) := ket (spot t 0 m)
def column (c : Circuit (size w m)) (t : Tag w) := run c (input t m)

theorem keys_surj (s : Bits (size w m)) : ∃ (t : Tag w) (y : Word w) (b : Bits m), key t.1 t.2 y b = s := by
  obtain ⟨a,b,rfl⟩ := join_surj s
  obtain ⟨p,q,rfl⟩ := join_surj a
  obtain ⟨x,f,rfl⟩ := join_surj p
  obtain ⟨y,rfl⟩ := (bits_bijective w).2 q
  obtain ⟨z,rfl⟩ := (bits_bijective w).2 x
  exact ⟨(z,f),y,b,rfl⟩

theorem key_eq (s t : Tag w) (x y : Word w) (b : Bits m) :
    key s.1 s.2 x b = spot t y m ↔ s = t ∧ x = y ∧ b = zeros m := by
  simp [spot,key,join_eq,(bits_bijective w).1.eq_iff,Prod.ext_iff,and_assoc]

theorem spot_succ (t : Tag w) (y : Word w) (m : ℕ) :
    spot t y (m+1) = join (spot t y m) (zeros 1) := pad_succ _ _

theorem ket_read {n : ℕ} (i : Bits n) (ψ : Space n) : ⟪ket i,ψ⟫_ℂ = ψ i := by
  rw [ket,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem read_ket {n : ℕ} (i : Bits n) (ψ : Space n) : ⟪ψ,ket i⟫_ℂ = conj (ψ i) := by
  rw [← ket_read i ψ,inner_conj_symm]

def CleanCols (c : Circuit (size w m)) : Prop :=
  ∀ (s t : Tag w), t ≠ s → ∀ y, y ≤ t.1 → column c s (spot t y m) = 0

def FlatCols (c : Circuit (size w m)) (a : Word w → ℝ) : Prop :=
  ∀ x y, y ≤ x → column c (tag x) (spot (tag x) y m) = (a x : ℂ)

def mark (w m : ℕ) (z : ℂ) (good : Bool) (c : Circuit (size w m)) : Prop :=
  ∀ (ψ : Space (size w m)) (s : Tag w) (y : Word w) (t : Bits m),
    run c ψ (key s.1 s.2 y t) = if (t = zeros m ∧ (if good then y ≤ s.1 else y.val = 0))
      then z * ψ (key s.1 s.2 y t) else ψ (key s.1 s.2 y t)

def marked (c : Circuit (size w m)) (s : Tag w) : Space (size w m) :=
  ∑ y ∈ Finset.Iic s.1, column c s (spot s y m) • ket (spot s y m)

theorem marked_at (c : Circuit (size w m)) (s t : Tag w) (x : Word w) (b : Bits m) :
    marked c s (key t.1 t.2 x b) =
      if t = s ∧ x ≤ s.1 ∧ b = zeros m then column c s (spot s x m) else 0 := by
  unfold marked
  rw [show (∑ y ∈ Finset.Iic s.1, column c s (spot s y m) • ket (spot s y m)) (key t.1 t.2 x b) =
      ∑ y ∈ Finset.Iic s.1, (column c s (spot s y m) • ket (spot s y m)) (key t.1 t.2 x b) from
      map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Bits (size w m) => ℂ) (key t.1 t.2 x b)) _ _]
  by_cases ht : t = s <;> by_cases hb : b = zeros m <;>
    simp [ket,PiLp.smul_apply,smul_eq_mul,key_eq,ht,hb,Finset.sum_ite_eq]

theorem apply_good {c f : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (s : Tag w) :
    run f (column c s) = column c s + (z-1) • marked c s := by
  apply PiLp.ext
  intro p
  obtain ⟨t,y,b,rfl⟩ := keys_surj p
  rw [hf,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,marked_at]
  by_cases ht : t = s
  · subst t
    by_cases hb : b = zeros m
    · subst b
      by_cases hy : y ≤ s.1 <;> simp [hy,spot]
      ring
    · simp [hb]
  · by_cases hb : b = zeros m
    · subst b
      by_cases hy : y ≤ t.1
      · have hh := h s t ht y hy
        unfold spot at hh
        simp [hh,ht]
      · simp [hy,ht]
    · simp [hb,ht]

def mass (c : Circuit (size w m)) (s : Tag w) : ℂ :=
  ∑ y ∈ Finset.Iic s.1, column c s (spot s y m) * conj (column c s (spot s y m))

theorem inner_marked {c : Circuit (size w m)} (h : CleanCols c) (s t : Tag w) :
    ⟪column c t, marked c s⟫_ℂ = if s = t then mass c s else 0 := by
  simp only [marked,inner_sum,inner_smul_right,read_ket]
  split
  · next he => subst t; rfl
  · next he =>
    exact Finset.sum_eq_zero fun y hy => by rw [h t s he y (Finset.mem_Iic.mp hy)]; simp

theorem inner_columns (c : Circuit (size w m)) (s t : Tag w) :
    ⟪column c t, column c s⟫_ℂ = if s = t then 1 else 0 := by
  rw [column,column,LinearIsometryEquiv.inner_map_map,input,input,ket_read]
  simp [ket,spot,key,join_eq,Prod.ext_iff,(bits_bijective w).1.eq_iff,eq_comm]

theorem phase_zero {f : Circuit (size w m)} {z : ℂ} (s : Tag w)
    (hf : mark w m z false f) (ψ : Space (size w m)) (a : ℂ)
    (he : ∀ t : Tag w, ψ (spot t 0 m) = if s = t then a else 0) :
    run f ψ = ψ + ((z-1)*a) • input s m := by
  apply PiLp.ext
  intro p
  obtain ⟨t,y,b,rfl⟩ := keys_surj p
  rw [hf,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,input,ket]
  have hy : y.val = 0 ↔ y = 0 := Fin.val_eq_zero_iff
  by_cases hb : b = zeros m
  · subst b
    by_cases hy' : y = 0
    · subst y
      have hh := he t
      unfold spot at hh
      by_cases ht : s = t
      · subst t; simp [key_eq,hh]; ring
      · simp [key_eq,hh,ht,Ne.symm ht]
    · simp [key_eq,hy,hy']
  · simp [key_eq,hb]

theorem back_at {c f : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (s t : Tag w) :
    run (dagger c) (run f (column c s)) (spot t 0 m) =
      if s = t then 1+(z-1)*mass c s else 0 := by
  rw [← ket_read, ← LinearIsometryEquiv.inner_map_map (run c), run_dagger,
    LinearIsometryEquiv.apply_symm_apply, apply_good h hf s]
  change ⟪column c t,_⟫_ℂ = _
  rw [inner_add_right,inner_smul_right,inner_columns,inner_marked h]
  split <;> simp

def branch (c f h b : Circuit (size w m)) : Circuit (size w m) :=
  c ++ f ++ dagger c ++ h ++ c ++ b

def factor (z p : ℂ) : ℂ := -z * (z + (z-1)*(1+(z-1)*p))

theorem branch_at {c f g b : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (hg : mark w m z false g) (hb : mark w m (-z) true b)
    (s t : Tag w) (y : Word w) (hy : y ≤ t.1) :
    column (branch c f g b) s (spot t y m) =
      factor z (mass c s) * column c s (spot t y m) := by
  simp only [column,branch,run_append]
  have hh := phase_zero s hg _ _ (back_at h hf s)
  unfold column at hh
  rw [hh,map_add,map_smul,run_dagger,LinearIsometryEquiv.apply_symm_apply]
  unfold spot
  rw [hb,if_pos (by simp [hy]),PiLp.add_apply,hf,if_pos (by simp [hy]),PiLp.smul_apply,
    smul_eq_mul,factor]
  ring

def root : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem root_sum : root + conj root = 1 := by
  norm_num [root,map_ofNat]
  ring

theorem root_norm : ‖root‖ = 1 := by
  have hsq : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : root * conj root = 1 := by
    norm_num [root,map_ofNat]
    linear_combination -((Real.sqrt 3 : ℂ)^2/4) * Complex.I_sq + hsq/4
  have h' := congrArg norm h
  rw [norm_mul,RCLike.norm_conj,norm_one] at h'
  nlinarith [norm_nonneg root]

theorem root_times : root * conj root = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm]
  simp

theorem factors (p : ℂ) : (factor root p + factor (conj root) p) / 2 = (3-p)/2 := by
  have he : conj root = 1-root := by linear_combination root_sum
  have hq : root^2 - root + 1 = 0 := by
    have ht := root_times
    rw [he] at ht
    linear_combination -ht
  rw [he,factor,factor]
  linear_combination ((p-4)/2) * hq

theorem mass_flat {c : Circuit (size w m)} {a : Word w → ℝ}
    (ha : FlatCols c a) (x : Word w) :
    mass c (tag x) = (((x.val:ℝ)+1) * a x ^ 2 : ℝ) := by
  unfold mass
  change (∑ y ∈ Finset.Iic x, column c (tag x) (spot (tag x) y m) *
    conj (column c (tag x) (spot (tag x) y m))) = _
  rw [Finset.sum_congr rfl (show ∀ y ∈ Finset.Iic x,
      column c (tag x) (spot (tag x) y m) *
        conj (column c (tag x) (spot (tag x) y m)) = (a x : ℂ)^2 from
    fun y hy => by rw [ha _ _ (Finset.mem_Iic.mp hy),Complex.conj_ofReal,sq])]
  simp

def HasMarks (w m : ℕ) : Prop :=
  ∀ (z : ℂ), ‖z‖ = 1 → ∀ good : Bool, ∃ f : Circuit (size w m),
    f.length ≤ 1000 * (w+m+1)^6 ∧ mark w m z good f

theorem one_branch {c : Circuit (size w m)} (h : CleanCols c) (hp : HasMarks w m)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ d : Circuit (size w m), d.length ≤ 3*c.length + 3000*(w+m+1)^6 ∧
      ∀ (s t : Tag w) y, y ≤ t.1 → column d s (spot t y m) =
        factor z (mass c s) * column c s (spot t y m) := by
  obtain ⟨f,hf,he⟩ := hp z hz true
  obtain ⟨g,hg,he'⟩ := hp z hz false
  obtain ⟨b,hb,he''⟩ := hp (-z) (by simpa using hz) true
  refine ⟨branch c f g b,?_,branch_at h he he' he''⟩
  simp only [branch,List.length_append,dagger_cost]
  omega

def raise (a : Word w → ℝ) (x : Word w) : ℝ :=
  (3-((x.val:ℝ)+1) * a x ^ 2)/2 * a x

theorem amplify {c : Circuit (size w m)} {a : Word w → ℝ} (h : CleanCols c)
    (ha : FlatCols c a) (hp : HasMarks w m) :
    ∃ d : Circuit (size w (m+1)), d.length ≤ 44*(3*c.length+3000*(w+m+1)^6)+2 ∧
      CleanCols d ∧ FlatCols d (raise a) := by
  obtain ⟨f,hf,ef⟩ := one_branch h hp root root_norm
  obtain ⟨g,hg,eg⟩ := one_branch h hp (conj root) (by simp [root_norm])
  obtain ⟨d,hd,ed⟩ := average f g hf hg
  have he (s t : Tag w) (y : Word w) (hy : y ≤ t.1) :
      column d s (spot t y (m+1)) =
        (3-mass c s)/2 * column c s (spot t y m) := by
    rw [column,input,spot_succ,spot_succ,ed]
    change (column f s _ + column g s _) / 2 = _
    rw [ef s t y hy,eg s t y hy,← add_mul,← factors]
    ring
  refine ⟨d,hd,?_,?_⟩
  · intro s t hs y hy
    rw [he _ _ _ hy,h _ _ hs _ hy,mul_zero]
  · intro x y hy
    rw [he _ _ _ hy,ha _ _ hy,mass_flat ha,raise]
    push_cast <;> rfl

end FourierSchur.UniformDigitCore

end
end

-- Uniform Digit Start
section

/-! # Width-controlled Hadamards for an inclusive binary bound
For the retained upper bound x, only the low ⌈log₂(x+1)⌉ qubits receive
a Hadamard. All branches use the same circuit. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.UniformDigitStart
open Model NandCompiler RoutingRecord UniformDigitPhase UniformDigitCoin Control
open BinaryQFT (hadamard hAct hAct_at oneBit)
variable {w n a : ℕ}

theorem set_at (e : Layout n 1 a) (u : Bits 1) (x : Bits n) :
    pack e (splitBits e x).1 u = Function.update x (e (.inl 0)) (u 0) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => rw [Subsingleton.elim j 0,pack_left,Function.update_self]
  | inr j =>
    rw [pack_right,splitBits_inactive,Function.update_of_ne (e.injective.ne (by simp))]

theorem controlledH (i j : Fin n) (hij : i ≠ j) :
    ∃ c : Circuit n, c.length = 1 ∧
      ∀ ψ : Space n, (∀ x : Bits n, x i = true → ψ x = 0) →
        ∀ x : Bits n, run c ψ x =
          if x j then ψ (Function.update x i false) / (Real.sqrt 2 : ℂ) else ψ x := by
  let e := bitLayout i
  have hi : e (.inl 0) = i := bitLayout_index i
  obtain ⟨k,hk⟩ := e.surjective j
  cases k with
  | inl k =>
    rw [Subsingleton.elim k 0, hi] at hk
    exact (hij hk).elim
  | inr k =>
    refine ⟨digitGate e k hadamard,rfl,?_⟩
    intro ψ h x
    have he (φ : Space n) :
        φ x = split e φ (splitBits e x).1 (splitBits e x).2 :=
      by rw [split_apply,Equiv.symm_apply_apply]
    rw [he (run _ _),digitGate_run,splitBits_inactive,hk]
    split
    · change hAct _ _ = _
      rw [hAct_at,split_pack,split_pack,set_at,set_at,hi]
      have hz : ψ (Function.update x i true) = 0 := h _ (by simp)
      simp [oneBit,hz]
    · exact (he ψ).symm

def raw (x f y : Bits w) := join (join x f) y
def dst (j : Fin w) := right (w+w) w j
def ctl (j : Fin w) := left (w+w) w (right w w j)

theorem raw_surj (s : Bits (w+w+w)) : ∃ x f y : Bits w, raw x f y = s := by
  obtain ⟨p,y,rfl⟩ := join_surj s
  obtain ⟨x,f,rfl⟩ := join_surj p
  exact ⟨x,f,y,rfl⟩

theorem raw_up (x f y : Bits w) (j : Fin w) :
    Function.update (raw x f y) (dst j) false = raw x f (Function.update y j false) := by
  unfold dst
  apply bits_ext
  · intro i
    rw [Function.update_of_ne (separate _ _ i j)]
    simp [raw,join_left]
  · intro i
    by_cases he : i = j
    · subst i
      simp [raw,join_right]
    · rw [Function.update_of_ne ((right_inj _ _).ne he)]
      simp [raw,join_right,he]

def Allowed (L : Finset (Fin w)) (f y : Bits w) : Prop :=
  ∀ i, y i = true → i ∈ L ∧ f i = true

theorem on_bit (L : Finset (Fin w)) (j : Fin w) (f y : Bits w) (hj : f j = true) :
    Allowed L f (Function.update y j false) ↔ Allowed (insert j L) f y := by
  constructor
  · intro h i hi
    by_cases he : i = j
    · subst i; exact ⟨Finset.mem_insert_self _ _,hj⟩
    obtain ⟨hl,hf⟩ := h i (by rw [Function.update_of_ne he,hi])
    exact ⟨Finset.mem_insert_of_mem hl,hf⟩
  · intro h i hi
    by_cases he : i = j
    · subst i; simp at hi
    rw [Function.update_of_ne he] at hi
    obtain ⟨hl,hf⟩ := h i hi
    exact ⟨(Finset.mem_insert.mp hl).resolve_left he,hf⟩

theorem off_bit (L : Finset (Fin w)) (j : Fin w) (f y : Bits w) (hj : f j = false) :
    Allowed (insert j L) f y ↔ Allowed L f y := by
  constructor
  · intro h i hi
    obtain ⟨hl,hf⟩ := h i hi
    have hne : i ≠ j := by rintro rfl; simp [hj] at hf
    exact ⟨(Finset.mem_insert.mp hl).resolve_left hne,hf⟩
  · intro h i hi
    exact ⟨Finset.mem_insert_of_mem (h i hi).1,(h i hi).2⟩

def count (L : Finset (Fin w)) (f : Bits w) := (L.filter fun i => f i = true).card

theorem controlled_layer (L : Finset (Fin w)) :
    ∃ c : Circuit (w+w+w), c.length = L.card ∧
      ∀ x f u v y : Bits w, run c (ket (raw x f (zeros w))) (raw u v y) =
        if u = x ∧ v = f ∧ Allowed L f y then (Real.sqrt 2 : ℂ)⁻¹ ^ count L f else 0 := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨[],rfl,?_⟩
    intro x f u v y
    have h : Allowed ∅ f y ↔ y = zeros w := by
      simp [Allowed,funext_iff,zeros]
    change ket _ _ = _
    simp [h,ket,raw,join_eq,count,and_assoc]
  | @insert j L hj ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,h⟩ := controlledH (dst j) (ctl j) (Ne.symm (separate _ _ _ _))
    refine ⟨c ++ d,by rw [List.length_append,hc,hd,Finset.card_insert_of_notMem hj],?_⟩
    intro x f u v y
    have hz : ∀ b, b (dst j) = true → run c (ket (raw x f (zeros w))) b = 0 := by
      intro b hb
      obtain ⟨a,b,y,rfl⟩ := raw_surj b
      rw [he,if_neg]
      intro h'
      rw [raw,dst,join_right] at hb
      exact hj (h'.2.2 j hb).1
    rw [run_append,h _ hz,raw_up,he,he]
    have hv : raw u v y (ctl j) = v j := by simp [raw,ctl,join_left,join_right]
    rw [hv]
    by_cases hf : v = f
    · subst v
      cases e : f j with
      | false => simp [off_bit _ _ _ _ e,count,Finset.filter_insert,e]
      | true =>
        have heq : count (insert j L) f = count L f + 1 := by
          simp [count,Finset.filter_insert,e,hj]
        simp [on_bit _ _ _ _ e,heq,pow_succ,div_eq_mul_inv]
    · simp [hf]

def depth (x : Word w) : ℕ := Nat.clog 2 (x.val+1)
def scale (x : Word w) : ℝ := (Real.sqrt 2)⁻¹ ^ depth x

theorem depth_le (x : Word w) : depth x ≤ w :=
  Nat.clog_le_of_le_pow x.isLt

theorem count_flags (x : Word w) :
    count Finset.univ (Fisher.widthFlag x) = depth x := by
  have hh : (Finset.univ.filter fun i => Fisher.widthFlag x i = true) =
      (Finset.univ : Finset (Fin (depth x))).map (Fin.castLEEmb (depth_le x)) := by
    ext i
    rw [Finset.mem_map,Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      Fisher.widthFlag,decide_eq_true_eq,← Nat.lt_succ_iff,
      ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    exact ⟨fun h => ⟨⟨_,h⟩,Finset.mem_univ _,rfl⟩,
      fun ⟨j,_,e⟩ => e ▸ (show ((Fin.castLEEmb (depth_le x)) j).val < depth x from j.isLt)⟩
  rw [count,hh,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem allowed_le {x y : Word w} (hy : y ≤ x) :
    Allowed Finset.univ (Fisher.widthFlag x) (bits y) := by
  intro i hi
  refine ⟨Finset.mem_univ _,decide_eq_true ?_⟩
  by_contra! he
  have hy' : y.val < 2 ^ i.val := lt_of_le_of_lt hy he
  rw [bits,Nat.testBit_lt_two_pow hy'] at hi
  contradiction

theorem scale_sq (x : Word w) :
    scale x ^ 2 = ((2 : ℝ)^depth x)⁻¹ := by
  rw [scale,← pow_mul,mul_comm,pow_mul,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    inv_pow]

theorem depth_bound (x : Word w) : 2^depth x ≤ 2 * (x.val+1) := by
  by_cases h : depth x = 0
  · rw [h,pow_zero]; omega
  have e : depth x-1 < depth x := by omega
  have h' := Nat.pow_lt_of_lt_clog e
  conv_lhs => rw [show depth x = depth x-1+1 by omega,pow_succ]
  omega

theorem scale_bound (x : Word w) :
    0 ≤ scale x ∧ 0 ≤ 1 - ((x.val:ℝ)+1) * scale x ^ 2 ∧
    1 - ((x.val:ℝ)+1) * scale x ^ 2 ≤ 1/2 := by
  refine ⟨by unfold scale; positivity,?_⟩
  rw [scale_sq,← div_eq_mul_inv]
  have hl : (x.val:ℝ)+1 ≤ 2^depth x := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (x.val+1)
  have hu : (2 : ℝ)^depth x ≤ 2 * ((x.val:ℝ)+1) := by exact_mod_cast depth_bound x
  constructor
  · rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact hl
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith

theorem start (w : ℕ) :
    ∃ c : Circuit (w+w+w+0), c.length = w ∧
      (∀ (x u : Word w) (f v : Bits w), (u,v) ≠ (x,f) → ∀ y : Word w,
        run c (ket (key x f 0 (zeros 0))) (key u v y (zeros 0)) = 0) ∧
      ∀ x y : Word w, y ≤ x →
        run c (ket (key x (Fisher.widthFlag x) 0 (zeros 0)))
          (key x (Fisher.widthFlag x) y (zeros 0)) = (scale x : ℂ) := by
  obtain ⟨c,hc,he⟩ := controlled_layer (Finset.univ : Finset (Fin w))
  have hh (x f : Bits w) (y : Word w) :
      join (join (join x f) (bits y)) (zeros 0) = raw x f (bits y) := by
    funext i
    rw [pad_at,dif_pos (show i.val < w+w+w from i.isLt)]
    rfl
  have hz : bits (0 : Word w) = zeros w := by funext i; simp [bits,zeros]
  refine ⟨c,by simpa using hc,?_,?_⟩
  · intro x u f v h y
    rw [key,key,hh,hh,hz,he,if_neg]
    exact fun h' => h (Prod.ext ((bits_bijective w).1 h'.1) h'.2.1)
  · intro x y hy
    rw [key,key,hh,hh,hz,he,if_pos ⟨rfl,rfl,allowed_le hy⟩,count_flags,scale]
    push_cast <;> rfl

end FourierSchur.UniformDigitStart

end
end

-- Uniform Pattern
section

/-! Ancilla-free phases on a partial assignment. An arbitrary family
of disjoint partial assignments can be combined by concatenation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformPattern
open Model NandCompiler RoutingRecord UniformDigitPhase
open scoped Classical

variable {w m n : ℕ}

def Realizes (p : Bits n → Prop) (z : ℂ) (b : ℕ) : Prop :=
  ∃ c : Circuit n, c.length ≤ b ∧
    ∀ (ψ : Space n) (s : Bits n), run c ψ s = if p s then z * ψ s else ψ s

theorem pattern (A : Fin n → Prop) (ha : ∃ i, A i) (v : Bits n)
    (p : Bits n → Prop) (hp : ∀ s, p s ↔ ∀ i, A i → s i = v i)
    (z : ℂ) (hz : ‖z‖ = 1) : Realizes p z (4*n^4) := by
  let k := Fintype.card {i : Fin n // A i}
  let e := (Fintype.equivFin {i : Fin n // A i}).symm
  let w : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hk : 0 < k := Fintype.card_pos_iff.mpr (nonempty_subtype.mpr ha)
  have hn : k ≤ n := by simpa using Fintype.card_le_of_embedding w
  obtain ⟨c,hc,h⟩ := MultiPhase.point_phase k hk (v ∘ w) z hz
  let l := BinaryQFT.localLayout w
  refine ⟨Control.place l c,by rw [Control.place_length]; exact hc.trans (by gcongr),?_⟩
  intro ψ s
  have ea : (splitBits l s).2 = s ∘ w := by
    funext i
    rw [splitBits_active]
    exact congrArg s (BinaryQFT.layout_active w i)
  have eh : s ∘ w = v ∘ w ↔ p s := by
    rw [hp]
    constructor
    · intro h i hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have he : w j = i := congrArg Subtype.val hj
      exact he ▸ (show s (w j) = v (w j) from congrFun h j)
    · exact fun h => funext (fun j => h _ (e j).property)
  rw [Control.run_place,extend_apply,ea,h]
  simp only [eh]
  change (if p s then z * BinaryQFT.slice w ψ s (s ∘ w)
      else BinaryQFT.slice w ψ s (s ∘ w)) = _
  rw [BinaryQFT.slice_self]

theorem union {ι : Type} (p : ι → Bits n → Prop) (z : ℂ) (b : ℕ)
    (hd : ∀ i j s, p i s → p j s → i = j)
    (h : ∀ i, Realizes (p i) z b) (S : Finset ι) :
    Realizes (fun s => ∃ i ∈ S, p i s) z (S.card*b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun ψ s => by simp [run]⟩
  | @insert i S hi ih =>
    obtain ⟨c,hc,ec⟩ := h i
    obtain ⟨d,hd',ed⟩ := ih
    refine ⟨d ++ c, by rw [List.length_append,Finset.card_insert_of_notMem hi,Nat.succ_mul]; omega,?_⟩
    intro ψ s
    rw [run_append,ec,ed]
    by_cases he : p i s
    · have hn : ¬∃ j ∈ S, p j s := by
        rintro ⟨j,hj,h⟩
        exact hi ((hd j i s h he) ▸ hj)
      simp [he,hn]
    · simp [he]

theorem reindex {c : Circuit n} {s y : Bits n} (h : run c (ket s) = ket y)
    (ψ : Space n) : run c ψ y = ψ s := by
  have e := (run c).inner_map_map (ket s) ψ
  rw [h,ket,ket,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,
    map_one,one_mul,one_mul] at e
  exact e

theorem conjugate {P Q : Bits n → Prop} (c : Circuit n)
    (h : ∀ s, ∃ y, run c (ket s) = ket y ∧ (P y ↔ Q s)) {z : ℂ} {b : ℕ}
    (hp : Realizes P z b) : Realizes Q z (b+2*c.length) := by
  obtain ⟨d,hd,e⟩ := hp
  refine ⟨c ++ d ++ dagger c,by rw [List.length_append,List.length_append,dagger_cost]; omega,?_⟩
  intro ψ s
  obtain ⟨y,h₁,h₂⟩ := h s
  have e' : run (dagger c) (ket y) = ket s := by
    rw [run_dagger,← h₁,LinearIsometryEquiv.symm_apply_apply]
  rw [run_append,run_append,reindex e',e,h₂,reindex h₁]

def higher (x y : Bits w) (i : Fin w) : Prop :=
  x i = true ∧ y i = false ∧ ∀ j : Fin w, i < j → x j = y j

theorem higher_lt {x y : Word w} {i : Fin w} (h : higher (bits x) (bits y) i) : y < x := by
  apply Nat.lt_of_testBit i.val h.2.1 h.1
  intro j hj
  by_cases hw : j < w
  · exact (h.2.2 ⟨j,hw⟩ hj).symm
  · have e : 2^w ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le e),Nat.testBit_lt_two_pow (y.isLt.trans_le e)]

theorem higher_iff (x y : Word w) : (∃ i, higher (bits x) (bits y) i) ↔ y < x := by
  constructor
  · rintro ⟨_,h⟩
    exact higher_lt h
  intro h
  let S := Finset.univ.filter (fun i => bits x i ≠ bits y i)
  have hs : S.Nonempty := by
    by_contra he
    have heq : bits x = bits y := by
      funext i
      by_contra h'
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩
    exact h.ne' ((bits_bijective w).injective heq)
  let i := S.max' hs
  have hi : bits x i ≠ bits y i := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hu : ∀ j, i < j → bits x j = bits y j := by
    intro j hj
    by_contra he
    exact hj.not_ge (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  cases hx : bits x i <;> cases hy : bits y i
  · exact (hi (hx.trans hy.symm)).elim
  · have e : higher (bits y) (bits x) i := ⟨hy,hx,fun j hj => (hu j hj).symm⟩
    exact (h.asymm (higher_lt e)).elim
  · exact ⟨i,hx,hy,hu⟩
  · exact (hi (hx.trans hy.symm)).elim

end FourierSchur.UniformPattern

end
end

-- SK Flagged
section

/-! # Reindexing the target matrix to add the initialized flag -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKFlagged
open Model Generation FlagPhase Toffoli

variable {k p : ℕ}

def table (A : Numerators k) : Numerators (k+1) := fun i j =>
  let u := splitBits (layout k) i
  let v := splitBits (layout k) j
  if u.1 = v.1 then
    if u.1 0 then adjoint A u.2 v.2 else A u.2 v.2
  else (0,0)

theorem flagged_entry (U : UnitaryOn k) (i j : Bits (k+1)) :
    entry (k+1) (flagged U) i j =
      let u := splitBits (layout k) i
      let v := splitBits (layout k) j
      if u.1 = v.1 then
        if u.1 0 then entry k U.symm u.2 v.2 else entry k U u.2 v.2
      else 0 := by
  let u := splitBits (layout k) i
  have he (x : Space (k+1)) : x i = split (layout k) x u.1 u.2 := by
    simp [split_apply,u]
  rw [entry,← show basis j = EuclideanSpace.single j (1:ℂ) from rfl]
  rw [he,flagged_blocks,split_basis]
  dsimp only [u]
  split_ifs <;> simp [entry,basis]

theorem accurate {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (flagged U) (table A) p := by
  intro i j
  rw [flagged_entry]
  simp only [table]
  split_ifs
  · exact h.symm _ _
  · exact h _ _
  · simp [AccurateReal]

end FourierSchur.SKFlagged

end
end

-- SK Padding
section

/-! A harmless pair of inverse words gives a lower bound on the output length.
This keeps the cost of reading the original T-gate description polynomial
in the length of the output. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKPadding
open Library LibrarySynthesis Model SpecialNormalize EffectiveLibrary

variable {G : Alphabet} {n : ℕ}

theorem letter (hu : Universal G) : ∃ g : Gate (n+1), g.U ∈ G g.active := by
  let x : Space 1 := Toffoli.basis (fun _ => false)
  let i : Bits 1 := fun _ => false
  have hx : ‖x‖ = 1 := by simp [x, Toffoli.basis]
  obtain ⟨w,hw,e⟩ := hu 1 le_rfl (by decide) (normalized Flip.bitFlip)
    (normalized_det _) (1/2) (by norm_num)
  cases w with
  | nil =>
    have h := (PiLp.norm_apply_le _ i).trans (e x hx)
    have hne : i ≠ (fun _ => true) := by
      intro h'
      exact Bool.false_ne_true (congrFun h' 0)
    change ‖x i - normalized Flip.bitFlip x i‖ ≤ (1:ℝ)/2 at h
    rw [normalized_apply, PiLp.smul_apply, show Flip.bitFlip x =
      Toffoli.basis (fun _ => true) from Flip.flip_zero,
      Toffoli.basis_at, Toffoli.basis_at, if_neg hne, smul_zero, sub_zero] at h
    norm_num [i] at h
  | cons g gs =>
    exact ⟨Control.placeGate (lastFlag n) g, hw g List.mem_cons_self⟩

theorem padding (hu : Universal G) (hc : Closed G) (T : ℕ) :
    ∃ P : Circuit (n+1), Allowed G P ∧ P.length = T * 2 ∧ ∀ x, run P x = x := by
  obtain ⟨g,hg⟩ := letter (n := n) hu
  let w := List.replicate T g
  have hw : Allowed G w := by
    intro v hv
    rw [(List.mem_replicate.mp hv).2]
    exact hg
  refine ⟨w ++ dagger w, DensePhysical.allowed_append hw (SpecialLibrary.allowed_dagger hc hw),
    by rw [List.length_append,dagger_cost,List.length_replicate,Nat.mul_two],?_⟩
  intro x
  rw [run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem pad {c d r : ℕ} (hu : Universal G) (hc : Closed G)
    (C : Circuit n) (D : Circuit (n+1)) (ha : Allowed G D)
    (hl : D.length ≤ C.length * (c * (1 + Nat.log 2 (C.length * (r+3)))^d))
    (he : Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry)
      (1 / ((r:ℝ)+3))) :
    ∃ D' : Circuit (n+1), Witness G (c+2) d r C D' := by
  obtain ⟨P,hP,hpl,hpe⟩ := padding (n := n) hu hc C.length
  refine ⟨D ++ P, DensePhysical.allowed_append ha hP,?_,?_,?_⟩
  · rw [List.length_append, hpl]
    omega
  · rw [List.length_append,hpl,Nat.add_mul c, Nat.mul_add]
    exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))
  · intro x hx
    rw [run_append,hpe]
    exact he x hx

end FourierSchur.SKPadding

end
end

-- SK Precision
section

/-!
# Precision schedule for finite synthesis

Two successive commutator steps at radii R(2m) and R(3m) double m.
This integer schedule uses no real rounding and does not assume any
effective rate in the density hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKPrecision
open Library LibrarySynthesis

def radius (m : ℕ) : ℝ := 1 / (2000 * 2^m)
def depth (N : ℕ) := Nat.log 2 (1 + Nat.log 2 N)
def tol (j : ℕ) := radius (2 * 2^j) ^ 2

theorem pos (m : ℕ) : 0 < radius m := by
  unfold radius
  positivity

theorem small (m : ℕ) : radius m ≤ 1 := by
  have h : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  unfold radius
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem step_le {m k : ℕ} (h : 2*k ≤ 3*m) :
    2000 * radius m ^ 3 ≤ radius k ^ 2 := by
  have h' : (2:ℝ)^(k*2) ≤ 2^(m*3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_mul, pow_mul] at h'
  unfold radius
  rw [div_pow,div_pow]
  field_simp
  linarith

theorem first (j : ℕ) :
    2000 * radius (2 * 2^j) ^ 3 ≤ radius (3 * 2^j) ^ 2 :=
  step_le (by omega)

theorem second (j : ℕ) :
    2000 * radius (3 * 2^j) ^ 3 ≤ tol (j+1) := by
  unfold tol
  apply step_le
  rw [pow_succ]
  omega

theorem counts (N : ℕ) : 1089^depth N ≤ (1 + Nat.log 2 N)^11 := by
  have h := Nat.pow_log_le_self 2 (show 1 + Nat.log 2 N ≠ 0 by omega)
  calc
    _ ≤ ((2:ℕ)^11)^depth N := Nat.pow_le_pow_left (by decide) _
    _ = (2^depth N)^11 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h _

theorem bits (N : ℕ) : N ≤ 2^(2 * 2^depth N) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (1 + Nat.log 2 N)
  rw [pow_succ] at h
  exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by unfold depth; omega)).le

theorem enough {N : ℕ} (hN : 0 < N) : tol (depth N) ≤ (1 / (N:ℝ)) / 4 := by
  have h : (N:ℝ) ≤ 2^(2 * 2^depth N) := by exact_mod_cast bits N
  unfold tol
  rw [sq]
  refine (mul_le_of_le_one_right (pos _).le (small _)).trans ?_
  unfold radius
  field_simp
  linarith

theorem relax {G : Alphabet} {n b : ℕ} {ε η : ℝ} (h : Budget G n ε b)
    (he : ε ≤ η) : Budget G n η b := by
  intro U hU
  obtain ⟨C,hC,hb,hA⟩ := h U hU
  exact ⟨C,hC,hb,fun x hx => (hA x hx).trans he⟩

end FourierSchur.SKPrecision

end
end

-- SK Step Core
section

/-! # A.6. Refining a circuit by a list of balanced commutators

The circuit for one commutator reuses the very same words to implement
both inverses. Errors from distinct commutators are added on the unit
sphere. The residual acts after the original approximation.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKStepCore
open Model Library LibrarySynthesis SpecialLibrary

variable {G : Alphabet} {n b : ℕ} {δ : ℝ}

theorem residual_det (hs : Special G) {C : Circuit n} (hC : Allowed G C)
    (U : UnitaryOn n) (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det ((run C).symm.trans U).toLinearEquiv.toLinearMap = 1 := by
  have hi := LinearEquiv.det_mul_det_symm (run C).toLinearEquiv
  rw [SpecialGates.run_special hs hC, one_mul] at hi
  change LinearMap.det (U.toLinearEquiv.toLinearMap.comp
    (run C).symm.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, hU, one_mul]
  exact hi

theorem residual_error {U V : UnitaryOn n} (h : Near V U δ) (x : Space n) (hx : ‖x‖ = 1) :
    ‖(V.symm.trans U) x - x‖ ≤ δ := by
  have e := h (V.symm x) ((V.symm.norm_map x).trans hx)
  rw [LinearIsometryEquiv.apply_symm_apply, norm_sub_rev] at e
  exact e

theorem compile_pair (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) (p : UnitaryOn n × UnitaryOn n)
    (ha : LinearMap.det p.1.toLinearEquiv.toLinearMap = 1)
    (hb : LinearMap.det p.2.toLinearEquiv.toLinearMap = 1)
    (ea : ∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4 * δ)
    (eb : ∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4 * δ) :
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ 4 * b ∧
      Near (run C) (SKDecompose.comm p) (20 * δ ^ 3) := by
  obtain ⟨A, hA, la, eA⟩ := h p.1 ha
  obtain ⟨B, hB, lb, eB⟩ := h p.2 hb
  refine ⟨circuitComm A B, allowed_comm hG hA hB, ?_, ?_⟩
  · rw [SKTransfer.comm_length]
    omega
  · rw [run_comm]
    exact SKStability.stability p.1 p.2 (run A) (run B) hδ hδ' ea eb eA eB

theorem compile_list (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) (l : List (UnitaryOn n × UnitaryOn n))
    (hl : ∀ p ∈ l, SKDecompose.Good δ p) :
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ l.length * (4 * b) ∧
      Near (run C) (SKDecompose.run l) (l.length * (20 * δ ^ 3)) := by
  induction l with
  | nil =>
    refine ⟨[], fun _ hg => (List.not_mem_nil hg).elim, Nat.zero_le _, ?_⟩
    intro x _
    simp [run, SKDecompose.run]
  | cons p l ih =>
    obtain ⟨ha, hb, ea, eb⟩ := hl p List.mem_cons_self
    obtain ⟨A, hA, la, eA⟩ := compile_pair hG hδ hδ' h p ha hb ea eb
    obtain ⟨B, hB, lb, eB⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    refine ⟨A ++ B, DensePhysical.allowed_append hA hB, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro x hx
      rw [run_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact near_comp eA eB x hx

/-- Append the compiled correction, including both the decomposition
error and the error from approximating all of its factors. -/
theorem postcorrect (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) {C : Circuit n} (hC : Allowed G C) (lc : C.length ≤ b)
    (U : UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n))
    (hl : ∀ p ∈ l, SKDecompose.Good δ p)
    (he : Near ((run C).symm.trans U) (SKDecompose.run l) (l.length * (100 * δ ^ 3))) :
    ∃ D : Circuit n, Allowed G (C ++ D) ∧ (C ++ D).length ≤ (1 + 4 * l.length) * b ∧
      Near (run (C ++ D)) U (l.length * (120 * δ ^ 3)) := by
  obtain ⟨D, hD, ld, eD⟩ := compile_list hG hδ hδ' h l hl
  refine ⟨D, DensePhysical.allowed_append hC hD, ?_, ?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add lc ld).trans_eq (by ring)
  · intro x hx
    have hy := ((run C).norm_map x).trans hx
    have hy' := he (run C x) hy
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      norm_sub_rev] at hy'
    rw [run_append]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (SKDecompose.run l (run C x)) _).trans ?_
    exact (add_le_add (eD _ hy) hy').trans_eq (by ring)

/-- Uniform constants for all three small register sizes. -/
theorem small_registers (hn : 1 ≤ n) (hn' : n ≤ 3) (hδ : 0 < δ)
    (h : Budget G n ((↑(2 ^ n - 1 : ℕ) : ℝ) * (120 * δ ^ 3)) ((1 + 4 * (2 ^ n - 1)) * b)) :
    Budget G n (2000 * δ ^ 3) (33 * b) := by
  have hn'' : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have hl : (1 + 4 * (2 ^ n - 1) : ℕ) ≤ 33 := by
    rcases hn'' with rfl|rfl|rfl <;> norm_num
  have he : (↑(2 ^ n - 1 : ℕ) : ℝ) * 120 ≤ 2000 := by
    rcases hn'' with rfl|rfl|rfl <;> norm_num
  rw [← mul_assoc] at h
  intro U hU
  obtain ⟨C, hC, lc, eC⟩ := h U hU
  exact ⟨C, hC, lc.trans (Nat.mul_le_mul_right b hl), fun x hx =>
    (eC x hx).trans (mul_le_mul_of_nonneg_right he (pow_nonneg hδ.le 3))⟩

end FourierSchur.SKStepCore

end
end

-- Fock Schrodinger
section

/-! # The polynomial times Gaussian domain in the position representation
The coordinate map is an inner-product preserving linear equivalence
onto the full algebraic span of polynomial times Gaussian functions.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockSchrodinger

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockPolynomial FourierSchur.FockCoordinate FourierSchur.FockFaithful
open FourierSchur.FockInner FourierSchur.FockWords FourierSchur.FockCoupling
open FourierSchur.FockInteraction FourierSchur.FockReadout FourierSchur.Collective
open MeasureTheory
open scoped Classical

variable {X M : Type*} [Fintype M]

def operator (a : Op (Joint X M)) : Module.End ℂ (domain X M) :=
  (coordinateEquiv X M).conj (act a)

theorem operator_apply (a : Op (Joint X M)) (v : Vec (Joint X M)) :
    operator a (coordinateEquiv X M v) = coordinateEquiv X M (act a v) := by
  simp only [operator, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem product (a b : Op (Joint X M)) :
    operator (a * b) = operator a * operator b := by
  apply LinearMap.ext
  intro f
  obtain ⟨v,rfl⟩ := (coordinateEquiv X M).surjective f
  rw [Module.End.mul_apply, operator_apply, operator_apply, operator_apply, act_mul]

theorem coordinate_star [Fintype X] (a : Op (Joint X M)) (f h : domain X M) :
    (∑ x, ∫ q, star ((operator a f).val x q) * h.val x q) =
      ∑ x, ∫ q, star (f.val x q) * (operator (star a) h).val x q := by
  obtain ⟨v,rfl⟩ := (coordinateEquiv X M).surjective f
  obtain ⟨w,rfl⟩ := (coordinateEquiv X M).surjective h
  rw [operator_apply, operator_apply]
  exact coordinate_adjoint a v w

theorem isometric [Fintype X] (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star ((coordinateEquiv X M v).val x q) * (coordinateEquiv X M w).val x q) =
      inner ℂ (FourierSchur.FockDomain.inclusion _ v) (FourierSchur.FockDomain.inclusion _ w) :=
  coordinate_isometry v w

section Real
variable [DecidableEq M]

theorem multiplication (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    (operator (position m) f).val x q = (q m : ℂ) * f.val x q := by
  obtain ⟨v,rfl⟩ := (coordinateEquiv X M).surjective f
  rw [operator_apply]
  exact position_action x q v m

theorem differentiation (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    (operator (momentum m) f).val x q =
      -Complex.I * deriv (fun t => f.val x (Function.update q m t)) (q m) := by
  obtain ⟨v,rfl⟩ := (coordinateEquiv X M).surjective f
  rw [operator_apply]
  exact momentum_action x q v m

theorem differentiable (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    DifferentiableAt ℝ (fun t => f.val x (Function.update q m t)) (q m) := by
  obtain ⟨v,rfl⟩ := (coordinateEquiv X M).surjective f
  exact (partial_derivative x q v m).differentiableAt

end Real

variable {S : Type*} {g r : ℕ}

def dataVacuum (v : WordSpace S (Letters g r)) : domain (Data S g r) (Entry g r × Bool) :=
  coordinateEquiv _ _ (embed (0 : Occupation g r) v)

theorem initial_function (v : WordSpace S (Letters g r)) (x : S → Letters g r)
    (q : Entry g r × Bool → ℝ) :
    (dataVacuum v).val (Sum.inl ∘ x) q = v x * vacuumFunction q :=
  with_vacuum v x q

theorem support_initial (v : WordSpace S (Letters g r)) (x : Data S g r)
    (hx : ¬clean x) (q : Entry g r × Bool → ℝ) : (dataVacuum v).val x q = 0 :=
  off_sector v x hx q

/-- Equation (7.5) on the polynomial times Gaussian domain. -/
theorem lemma_7_2_coordinates [DecidableEq S] (hr : r ≠ 0)
    (s t : Finset S) (hst : Disjoint s t) (d : Bool) (v : WordSpace S (Letters g r)) :
    operator (coupling g r s t d) (dataVacuum v) = dataVacuum (target s t d v) := by
  rw [dataVacuum, operator_apply, action hr s t hst]
  rfl

end FourierSchur.FockSchrodinger

end
end

-- Phase Taylor Hecke
section

/-!
# The real reference columns in Lemma 6.4

Complex conjugation commutes with the Hecke realization because both generator
families are real. This fixes every tableau matrix unit. The positive square
root in the normalization fixes its sign continuously through t = 1.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.PhaseTaylorHecke

open Tableaux HeckeTensor HeckeEncoding Matrix

variable {k d : ℕ} {s : Shape k} {t : ℝ}

theorem generator_real (t : ℝ) (k d i : ℕ) :
    (starRingEnd ℂ).mapMatrix (family t k d i) = family t k d i := by
  by_cases hi : i+1 < k
  · ext x y
    change conj (family t k d i x y) = _
    simp [family,hi,LinearMap.toMatrix'_apply,Hecke.tensor_apply,Hecke.diagonal,
      Pi.single_apply,apply_ite conj]
  · simp [family, hi]

theorem form_real (t : ℝ) (k i : ℕ) (s : Shape k) :
    (starRingEnd ℂ).mapMatrix (HeckeForm.family t k i s) = HeckeForm.family t k i s := by
  by_cases hi : i+1 < k
  · ext x y
    change conj (HeckeForm.family t k i s x y) = _
    simp [HeckeForm.family, hi]
  · simp [HeckeForm.family, hi]

theorem realization_conj (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    (starRingEnd ℂ).mapMatrix (T.L t A) = T.L t (fun s => (starRingEnd ℂ).mapMatrix (A s)) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    T.generated t ht ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    simp only [T.generator t ht, generator_real, form_real]
  | algebraMap r =>
    have he : (fun s => (starRingEnd ℂ).mapMatrix ((algebraMap ℂ (Blocks k) r) s)) =
        algebraMap ℂ (Blocks k) (conj r) := by
      funext s
      ext x y
      simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,apply_ite conj]
    rw [he, AlgHom.commutes, AlgHom.commutes]
    ext x y
    simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,apply_ite conj]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, ha, hb, ← map_add]
    congr 1
    funext s
    rw [Pi.add_apply, Pi.add_apply, map_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, ha, hb, ← map_mul]
    congr 1
    funext s
    rw [Pi.mul_apply, Pi.mul_apply, map_mul]

theorem unit_real (T : Realization k d) (ht : 0 < t) (P Q : SYT s) (x y : Word k d) :
    conj (T.L t (unit P Q) x y) = T.L t (unit P Q) x y := by
  have h : (fun a => (starRingEnd ℂ).mapMatrix (unit P Q a)) = unit P Q := by
    funext a
    by_cases ha : a = s
    · subst a
      ext i j
      simp [unit_self,Matrix.single_apply,apply_ite conj]
    · simp [unit_other P Q ha]
  have he := realization_conj T ht (unit P Q)
  rw [h] at he
  exact congrArg (fun m => m x y) he

theorem W_entry (T : Realization k d) (t : ℝ) (v : Fin d → ℝ)
    (i : Word k d × Word k d) (x : Labels k d) :
    W T t v i x = (↑(Real.sqrt (Z x.1.val v)) : ℂ)⁻¹ *
      (T.L t (unit x.2.1 x.2.2) i.1 i.2 * ∏ j, (v (i.2 j) : ℂ)) := by
  simp [W, Hecke.vec, Hecke.weighted, half, D, Hecke.weight, Matrix.mul_diagonal]

theorem W_real (T : Realization k d) (ht : 0 < t) (x : Labels k d) :
    star (fun i => W T t (principal t d) i x) = (fun i => W T t (principal t d) i x) := by
  funext i
  simp [W_entry, unit_real T ht]

theorem principal_cont (d : ℕ) (u : Fin d) :
    ContinuousOn (fun t : ℝ => principal t d u) (Set.Ioi 0) := by
  exact (continuousOn_id.inv₀ (fun _ ht => (Set.mem_Ioi.mp ht).ne')).pow _

theorem normalization_cont (s : Shape k) (d : ℕ) :
    ContinuousOn (fun t : ℝ => Z s (principal t d)) (Set.Ioi 0) := by
  unfold Z
  refine continuousOn_finsetSum _ fun G _ => continuousOn_finsetProd _ fun c _ => ?_
  exact (principal_cont d _).pow 2

theorem W_continuous_pos (T : Realization k d) (x : Labels k d) :
    ContinuousOn (fun t : ℝ => fun i => W T t (principal t d) i x) (Set.Ioi 0) := by
  apply continuousOn_pi.mpr
  intro i
  simp only [W_entry]
  have hZ := Complex.continuous_ofReal.comp_continuousOn
    (normalization_cont x.1.val d).sqrt
  apply ContinuousOn.mul (hZ.inv₀ ?_)
  · apply ContinuousOn.mul (T.continuous _ _ _)
    exact continuousOn_finsetProd _ fun j _ =>
      Complex.continuous_ofReal.comp_continuousOn (principal_cont d _)
  · intro t ht
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
      (Z_pos x.1.val x.1.property _ (principal_pos ht d))).ne'

theorem W_continuous (T : Realization k d) (x : Labels k d) :
    ContinuousOn (fun h : ℝ => fun i => W T (Real.exp (-Real.pi*h))
      (principal (Real.exp (-Real.pi*h)) d) i x) (Set.Icc (-1:ℝ) 0) := by
  exact (W_continuous_pos T x).comp
    (show ContinuousOn (fun h : ℝ => Real.exp (-Real.pi*h)) (Set.Icc (-1:ℝ) 0)
      by fun_prop) (fun h _ => Real.exp_pos _)

theorem W_norm (T : Realization k d) (ht : 0 < t) (x : Labels k d) :
    (∑ i, ‖W T t (principal t d) i x‖ ^ 2) = 1 := by
  have he := congrArg (fun U => U x x) (principal_iso T ht)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Matrix.one_apply_eq, Complex.ofReal_eq_one] using he

theorem columns_error {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) {ε : ℝ}
    (he : ∀ j : κ, ∃ z : ℂ, (fun i => U i j) = z • (fun i => V i j) ∧ ‖z - 1‖ ≤ ε)
    (x : κ → ℂ) :
    (∑ i, ‖(U *ᵥ x - V *ᵥ x) i‖ ^ 2) ≤ ε^2 * ∑ j, ‖x j‖^2 := by
  choose z hz he' using he
  let y := fun j => (z j - 1) * x j
  have hw : U *ᵥ x - V *ᵥ x = V *ᵥ y := by
    funext i
    rw [Pi.sub_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec]
    unfold dotProduct
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hh : U i j = z j * V i j := congrFun (hz j) i
    dsimp only [y]
    rw [hh]
    ring
  have hnorm := congrArg (fun s : ℝ => s^2) (Orthogonality.norm_mulVec V hV y)
  simp only [EuclideanSpace.norm_sq_eq] at hnorm
  rw [hw, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show y j = (z j-1)*x j from rfl, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he' j) 2) (sq_nonneg _)

end FourierSchur.PhaseTaylorHecke

end
end

-- Integral Highest
section

/-! Integral torus weights, dominance, and distinctness of the determinant
twists used in the exterior-power rule. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open FourierSchur.Tableaux FourierSchur.LaurentCharacter FourierSchur.HighestWeight
open FourierSchur.IntegralWeight
namespace FourierSchur.IntegralHighest

variable {d : ℕ}

def WeightSpace {l : Fin d → ℤ} {hl : Antitone l} (a : Fin d → ℤ) (w : Label l hl → ℂ) : Prop :=
  ∀ (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1),
    rep l hl ⟨Matrix.diagonal v,diagonal_unitary v hv⟩ w = (∏ i, v i ^ a i) • w

theorem nonzero (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) (i : Fin d) : x i ≠ 0 := by
  intro h
  have := hx i
  simp [h] at this

theorem characters (a b : Fin d → ℤ)
    (h : ∀ (x : Fin d → ℂ), (∀ i, ‖x i‖ = 1) →
      ∏ i, x i ^ a i = ∏ i, x i ^ b i) : a = b := by
  let z := fun i => |a i| + |b i|
  have trans (c : Fin d → ℤ) (hc : ∀ i, 0 ≤ c i + z i)
      (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
      ∏ i, x i ^ (c i + z i).toNat = (∏ i, x i ^ c i) * ∏ i, x i ^ z i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_add₀ (nonzero x hx i), ← zpow_natCast, Int.toNat_of_nonneg (hc i)]
  have ha (i) : 0 ≤ a i + z i := by unfold z; linarith [neg_le_abs (a i), neg_le_abs (b i), abs_nonneg (a i), abs_nonneg (b i)]
  have hb (i) : 0 ≤ b i + z i := by unfold z; linarith [neg_le_abs (a i), neg_le_abs (b i), abs_nonneg (a i), abs_nonneg (b i)]
  have he : (fun i => (a i + z i).toNat) = fun i => (b i + z i).toNat := by
    apply character_separation
    intro x hx
    rw [trans a ha x hx,trans b hb x hx,h x hx]
  funext i
  have hi := congrFun he i
  have h₁ := ha i
  have h₂ := hb i
  omega

def basisWeight {l : Fin d → ℤ} {hl : Antitone l} (G : Label l hl) (i : Fin d) :=
  (weight G i : ℤ) - shift l

theorem diagonal_action {l : Fin d → ℤ} {hl : Antitone l}
    (w : Label l hl → ℂ) (G : Label l hl) (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    rep l hl ⟨Matrix.diagonal x,diagonal_unitary x hx⟩ w G =
      (∏ i, x i ^ basisWeight G i) * w G := by
  change ((Matrix.diagonal x).det ^ (-shift l)) *
    ((LetterAction.matrix (shape l hl) (Matrix.diagonal x) *ᵥ w) G) = _
  rw [matrix_diagonal, Matrix.mulVec_diagonal, Matrix.det_diagonal, ← mul_assoc,
    ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    rw [← zpow_natCast, ← zpow_add₀ (nonzero x hx i), add_comm, basisWeight, sub_eq_add_neg]

theorem basis_has_weight {l : Fin d → ℤ} {hl : Antitone l} (G : Label l hl) :
    WeightSpace (basisWeight G) (e G) := by
  intro x hx
  funext H
  rw [diagonal_action _ _ x hx,Pi.smul_apply,smul_eq_mul]
  by_cases h : H = G
  · rw [h]
  · simp [e,h]

theorem highest_weight_space (l : Fin d → ℤ) (hl : Antitone l) :
    WeightSpace l (e (highest _ (height_bound l hl))) := by
  have he : basisWeight (l := l) (hl := hl) (highest _ (height_bound l hl)) = l := by
    funext i
    rw [basisWeight,highest_weight,weight_eq,partition_cast]
    omega
  have hw := basis_has_weight (l := l) (hl := hl) (highest _ (height_bound l hl))
  rwa [he] at hw

theorem support {l a : Fin d → ℤ} {hl : Antitone l} {w : Label l hl → ℂ}
    (hw : WeightSpace a w) (G : Label l hl) (hG : w G ≠ 0) : basisWeight G = a := by
  apply characters
  intro x hx
  apply mul_right_cancel₀ hG
  rw [← diagonal_action w G x hx, hw x hx, Pi.smul_apply, smul_eq_mul]

theorem dominance {l a : Fin d → ℤ} {hl : Antitone l} {w : Label l hl → ℂ}
    (hw : WeightSpace a w) (hne : w ≠ 0) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, l i := by
  obtain ⟨G,hG⟩ := Function.ne_iff.mp hne
  rw [← support hw G hG]
  have h := weight_dominance G j
  rw [weight_eq] at h
  have h' : ∑ i ∈ Finset.Iic j, (weight G i : ℤ) ≤
      ∑ i ∈ Finset.Iic j, (partition l i : ℤ) := by exact_mod_cast h
  simp only [basisWeight,Finset.sum_sub_distrib,sub_le_iff_le_add]
  simpa only [partition_cast,add_comm (shift l),Finset.sum_add_distrib] using h'

theorem equiv_dominance {a b : Fin d → ℤ} {ha : Antitone a} {hb : Antitone b}
    (f : (rep a ha).Equiv (rep b hb)) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, b i := by
  let v := e (highest _ (height_bound a ha))
  have hw : WeightSpace (l := b) (hl := hb) a (f v) := by
    intro x hx
    have he : ∀ U w, f (rep a ha U w) = rep b hb U (f w) :=
      Representation.IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap
    rw [← he]
    change f (rep a ha _ (e (highest _ (height_bound a ha)))) = _
    rw [highest_weight_space a ha x hx, map_smul]
  have hn : f v ≠ 0 := fun h => e_ne_zero _ (f.injective (h.trans (map_zero f).symm))
  exact dominance hw hn j

theorem weight_unique {a b : Fin d → ℤ} {ha : Antitone a} {hb : Antitone b}
    (f : (rep a ha).Equiv (rep b hb)) : a = b := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h := le_antisymm (equiv_dominance f j) (equiv_dominance f.symm j)
    have hm : j ∈ Finset.Iic j := Finset.mem_Iic.mpr le_rfl
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase (Finset.Iic j) b hm] at h
    have he : ∑ i ∈ (Finset.Iic j).erase j, a i = ∑ i ∈ (Finset.Iic j).erase j, b i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hne,hij⟩ := Finset.mem_erase.mp hi
      exact ih i (lt_of_le_of_ne (Finset.mem_Iic.mp hij) hne)
    rw [he] at h
    exact add_right_cancel h

end FourierSchur.IntegralHighest

end
end

-- Design Walk Lipschitz
section

/-! # Lemma 7.3. Approximation modulo scalar gives a balanced-moment net -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn Bits difference)
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {t d b : ℕ}

theorem rotate_diff {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) {A B R D : G} (h : A*R=B*R*D) (x : E) :
    ‖ρ A (ρ R x) - ρ B (ρ R x)‖ = ‖ρ D x - x‖ := by
  rw [← act,← act,h,act ρ (B*R),← map_sub,LinearIsometryEquiv.norm_map]

theorem relative_diag (A B : Haar.Group d) :
    ∃ (R D : Haar.Group d) (z : Fin d → ℂ),
      (∀ j, ‖z j‖ = 1) ∧ D.val = Matrix.diagonal z ∧ A*R = B*R*D := by
  obtain ⟨R,z,hz,he⟩ := UnitarySpectral.diagonalize_norm (B⁻¹*A)
  refine ⟨R,R⁻¹*(B⁻¹*A)*R,z,hz,?_,?_⟩
  · rw [Submonoid.coe_mul,Submonoid.coe_mul,he]
    have hs : (R⁻¹).val = R.valᴴ := rfl
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show R.valᴴ * R.val = 1 from R.property.1,Matrix.one_mul,Matrix.mul_assoc,
      show R.valᴴ * R.val = 1 from R.property.1,Matrix.mul_one]
  · group

theorem matrix_distance (U V : UnitaryOn b) (x : EuclideanSpace ℂ (Fin (2^b))) :
    ‖matrixEquiv _ (asMatrix b U) x - matrixEquiv _ (asMatrix b V) x‖ ≤
      ‖difference U V‖ * ‖x‖ := by
  obtain ⟨x,rfl⟩ := (coordinate b).surjective x
  rw [coordinate_action,coordinate_action,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,← Model.difference_apply]
  exact (difference U V).le_opNorm _

theorem diagonal_distance (D : Haar.Group d) (z : Fin d → ℂ)
    (hD : D.val = Matrix.diagonal z) (j : Fin d) :
    ‖matrixEquiv _ D (EuclideanSpace.single j 1) - EuclideanSpace.single j 1‖ =
      ‖z j - 1‖ := by
  have h : matrixEquiv _ D (EuclideanSpace.single j 1) =
      z j • EuclideanSpace.single j (1:ℂ) := by
    apply PiLp.ext
    intro i
    change (D.val *ᵥ (EuclideanSpace.single j (1:ℂ)).ofLp) i = _
    rw [hD,Matrix.mulVec_diagonal,PiLp.smul_apply]
    by_cases hi : i = j
    · subst i
      rfl
    · simp [hi]
  rw [h,show z j • EuclideanSpace.single j (1:ℂ) - EuclideanSpace.single j (1:ℂ) =
      (z j - 1) • EuclideanSpace.single j (1:ℂ) by rw [sub_smul,one_smul],norm_smul]
  simp

theorem rep_lipschitz (t : ℕ) (U V : UnitaryOn b) (x : Space t (2^b)) :
    ‖rep t _ (asMatrix b U) x - rep t _ (asMatrix b V) x‖ ≤
      2*(t:ℝ)*‖difference U V‖*‖x‖ := by
  obtain ⟨R,D,z,hz,hD,he⟩ := relative_diag (asMatrix b U) (asMatrix b V)
  have h (i : Fin (2^b)) : ‖z i - 1‖ ≤ ‖difference U V‖ := by
    have hm := matrix_distance U V (matrixEquiv _ R (EuclideanSpace.single i 1))
    rw [← diagonal_distance D z hD]
    refine (rotate_diff (matrixEquiv (Fin (2^b))).toMonoidHom he
      (EuclideanSpace.single i 1)).symm.le.trans ?_
    rw [LinearIsometryEquiv.norm_map] at hm
    simpa using! hm
  obtain ⟨x,rfl⟩ := (rep t _ R).surjective x
  rw [rotate_diff (rep t (2^b)) he,LinearIsometryEquiv.norm_map]
  exact diag_bound D hD hz (norm_nonneg _) h x

theorem rep_phase (t : ℕ) (U V : UnitaryOn b) (z : ℂ) (hz : ‖z‖ = 1)
    (he : ∀ x, V x = z • U x) : rep t _ (asMatrix b V) = rep t _ (asMatrix b U) := by
  have hh (i j : Fin (2^b)) : (asMatrix b V).val i j = z * (asMatrix b U).val i j := by
    obtain ⟨i,rfl⟩ := (MPSCoordinates.index b).surjective i
    obtain ⟨j,rfl⟩ := (MPSCoordinates.index b).surjective j
    rw [entry,entry,he,PiLp.smul_apply,smul_eq_mul]
  have hn : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro i
  rw [rep_apply,rep_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold Haar.balanced
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hh,hh,star_mul]
  calc
    _ = (z * star z) * ((asMatrix b U).val (i.1 k) (j.1 k) *
        star ((asMatrix b U).val (i.2 k) (j.2 k))) := by ring
    _ = _ := by rw [hn,one_mul]

end FourierSchur.DesignWalk

end
end

-- Small Fourier Grow
section

/-! Lemma A.7. Extend a standard tableau by an arbitrary addable box.
The old entries are unchanged, and deletion of the maximum inverts extension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

def old (h : Covers μ s) (c : Cell μ) : Cell s :=
  ⟨YoungPrefix.liftPos (Nat.le_succ k) c.val, h _ c.property⟩

theorem old_injective (h : Covers μ s) : Function.Injective (old h) := by
  intro a b e
  exact Subtype.ext (YoungPrefix.liftPos_injective (Nat.le_succ k) (congrArg Subtype.val e))

theorem old_lt (h : Covers μ s) {a b : Cell μ} : old h a < old h b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
  rfl

theorem exists_extra (h : Covers μ s) :
    ∃ x : Cell s, ∀ y : Cell s, y = x ↔ ¬ ∃ c, old h c = y := by
  have hc : (univ \ univ.image (old h)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (old_injective h),
      card_univ, card_univ, Fintype.card_coe, Fintype.card_coe, s.property.1, μ.property.1]
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  exact ⟨x, fun y => by
    have e := Finset.ext_iff.mp hx y
    simpa only [mem_sdiff, mem_univ, true_and, mem_image, mem_singleton] using e.symm⟩

def extra (h : Covers μ s) : Cell s := (exists_extra h).choose

theorem old_ne_extra (h : Covers μ s) (c : Cell μ) : old h c ≠ extra h :=
  fun e => ((exists_extra h).choose_spec _).mp e ⟨c,rfl⟩

theorem extra_new (h : Covers μ s) : ∀ p ∈ μ.val,
    YoungPrefix.liftPos (Nat.le_succ k) p ≠ (extra h).val :=
  fun p hp e => old_ne_extra h ⟨p,hp⟩ (Subtype.ext e)

theorem cell_cases (h : Covers μ s) (y : Cell s) : (∃ c, old h c = y) ∨ y = extra h :=
  or_iff_not_imp_left.mpr ((exists_extra h).choose_spec y).mpr

theorem extra_not_le (h : Covers μ s) (b : Cell μ) : ¬ extra h ≤ old h b := by
  intro e
  have hr : (row (extra h)).val ≤ (row b).val := e.1
  have hc : (col (extra h)).val ≤ (col b).val := e.2
  let i : Fin k := ⟨_,lt_of_le_of_lt hr (row b).isLt⟩
  let j : Fin k := ⟨_,lt_of_le_of_lt hc (col b).isLt⟩
  exact extra_new h (i,j) (μ.property.2 (show (i,j) ≤ b.val from ⟨hr,hc⟩) b.property) rfl

def number (h : Covers μ s) (P : SYT μ) : Fin (k+1) → Cell s :=
  Fin.lastCases (extra h) (fun i => old h (P.val.symm i))

theorem number_cast (h : Covers μ s) (P : SYT μ) (i : Fin k) :
    number h P i.castSucc = old h (P.val.symm i) := by simp [number]

theorem number_last (h : Covers μ s) (P : SYT μ) :
    number h P (Fin.last k) = extra h := by simp [number]

def order (h : Covers μ s) (P : SYT μ) : Fin (k+1) ≃ Cell s :=
  Equiv.ofBijective (number h P) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin, Fintype.card_coe, s.property.1]⟩
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · rw [number_last, number_cast]
      exact fun e => False.elim (old_ne_extra h _ e.symm)
    · rw [number_last, number_cast]
      exact fun e => False.elim (old_ne_extra h _ e)
    · rw [number_cast, number_cast]
      exact fun e => congrArg Fin.castSucc (P.val.symm.injective (old_injective h e)))

theorem order_old (h : Covers μ s) (P : SYT μ) (b : Cell μ) :
    (order h P).symm (old h b) = (P.val b).castSucc := by
  apply (order h P).symm_apply_eq.mpr
  rw [show order h P (P.val b).castSucc = _ from number_cast h P _, Equiv.symm_apply_apply]

theorem order_extra (h : Covers μ s) (P : SYT μ) :
    (order h P).symm (extra h) = Fin.last k :=
  (order h P).symm_apply_eq.mpr (number_last h P).symm

def grow (h : Covers μ s) (P : SYT μ) : SYT s := by
  refine ⟨(order h P).symm, ?_⟩
  intro a b hab
  rcases cell_cases h a with ⟨a,rfl⟩|rfl <;> rcases cell_cases h b with ⟨b,rfl⟩|rfl
  · rw [order_old, order_old]
    exact P.property ((old_lt h).mp hab)
  · rw [order_old, order_extra]
    exact (P.val a).isLt
  · exact False.elim (extra_not_le h b hab.le)
  · exact False.elim (lt_irrefl _ hab)

theorem grow_old (h : Covers μ s) (P : SYT μ) (b : Cell μ) :
    (grow h P).val (old h b) = (P.val b).castSucc := order_old h P b

theorem grow_extra (h : Covers μ s) (P : SYT μ) :
    (grow h P).val (extra h) = Fin.last k := order_extra h P

theorem grow_inv (h : Covers μ s) (P : SYT μ) (i : Fin k) :
    (grow h P).val.symm i.castSucc = old h (P.val.symm i) := number_cast h P i

theorem grow_inv_last (h : Covers μ s) (P : SYT μ) :
    (grow h P).val.symm (Fin.last k) = extra h := number_last h P

theorem grow_last_new (h : Covers μ s) (P : SYT μ) : ∀ p ∈ μ.val,
    YoungPrefix.liftPos (Nat.le_succ k) p ≠ ((grow h P).val.symm (Fin.last k)).val := by
  rw [grow_inv_last]
  exact extra_new h

theorem grow_injective (h : Covers μ s) : Function.Injective (grow h) := by
  intro P Q e
  refine Subtype.ext (Equiv.ext fun b => Fin.castSucc_injective k ?_)
  rw [← grow_old h, ← grow_old h, e]

theorem prefix_grow (h : Covers μ s) (P : SYT μ) :
    YoungPrefix.shape (Nat.le_succ k) (grow h P) = μ := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have e := YoungPrefix.lift_pos (Nat.le_succ k) (grow h P) i
    rw [show Fin.castLE (Nat.le_succ k) i = i.castSucc from rfl, grow_inv] at e
    rw [YoungPrefix.liftPos_injective _ (show _ = YoungPrefix.liftPos (Nat.le_succ k)
      (P.val.symm i).val from e)]
    exact (P.val.symm i).property
  · rw [μ.property.1,(YoungPrefix.shape _ _).property.1]

theorem pred_cover (T : SYT s) : Covers (YoungPrefix.shape (Nat.le_succ k) T) s := by
  intro p hp
  have he := YoungPrefix.embed_val (Nat.le_succ k) T ⟨p,hp⟩
  rw [← he]
  exact (YoungPrefix.embed _ _ _).property

theorem grow_preceding (T : SYT s) :
    grow (pred_cover T) (YoungPrefix.path (Nat.le_succ k) T) = T := by
  let h := pred_cover T
  let P := YoungPrefix.path (Nat.le_succ k) T
  have hold (b : Cell (YoungPrefix.shape (Nat.le_succ k) T)) :
      T.val (old h b) = (P.val b).castSucc := by
    have e : old h b = YoungPrefix.embed (Nat.le_succ k) T b :=
      Subtype.ext (YoungPrefix.embed_val _ _ _).symm
    rw [e, YoungPrefix.embed, Equiv.apply_symm_apply]
    rfl
  refine Subtype.ext (Equiv.ext fun c => ?_)
  change (grow h P).val c = T.val c
  rcases cell_cases h c with ⟨b,rfl⟩|rfl
  · rw [grow_old, hold]
  rw [grow_extra]
  generalize e : T.val (extra h) = i
  cases i using Fin.lastCases with
  | last => rfl
  | cast i =>
    have ex := hold (P.val.symm i)
    rw [Equiv.apply_symm_apply, ← e] at ex
    exact False.elim (old_ne_extra h _ (T.val.injective ex))

end FourierSchur.SmallFourier

end
end

-- Grid Amplification
section

/-! # Appendix E.1. Success-angle bounds and accuracy of amplitude amplification -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Real
open scoped InnerProductSpace
namespace FourierSchur.GridAmplification
open FourierSchur.GridSampling FourierSchur.Errors

def angle (p : ℕ) : ℝ := π / (4*p + 2)

theorem angle_bounds {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ angle p ∧ angle p ≤ π/6 ∧ (2*p+1)*angle p = π/2 := by
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  unfold angle
  refine ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith), ?_⟩
  field_simp
  ring

theorem sin_bounds {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ sin (angle p) ∧ sin (angle p) ≤ (p:ℝ)⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := angle_bounds hp
  refine ⟨sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith [pi_pos]), (sin_le h₁).trans ?_⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [← one_div, angle, div_le_div_iff₀ (by positivity) hp']
  nlinarith [pi_le_four]

theorem success_modulus {p : ℕ} (hp : 1 ≤ p) {V : ℝ} (hV : V ≤ (p:ℝ)^2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((√V * sin (angle p):ℝ):ℂ) * z‖ ≤ 1 := by
  have hv : √V ≤ p := by simpa using Real.sqrt_le_sqrt hV
  obtain ⟨h₁,h₂⟩ := sin_bounds hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine (mul_le_mul (mul_le_mul hv h₂ h₁ (by positivity)) hz (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_inv_cancel₀ hp'.ne', mul_one]

theorem window_volume {κ J : ℕ} (hκ : 2 ≤ κ) (hJ : 1 ≤ J)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    let L := 2 * (width κ J h:ℝ) * h
    let p := 4*κ*J
    L ≤ (p:ℝ)^2 ∧ L^2 ≤ (p:ℝ)^2 := by
  intro L p
  have h₁ : (2:ℝ) ≤ κ := by exact_mod_cast hκ
  have h₂ : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (1:ℝ) ≤ p := by
    unfold p
    push_cast
    nlinarith [mul_le_mul h₁ h₂ zero_le_one (by positivity)]
  have hL : L ≤ p := by
    unfold L p
    push_cast
    nlinarith [(radius κ J hh).2, mul_le_mul h₁ h₂ zero_le_one (by positivity)]
  exact ⟨hL.trans (by nlinarith), pow_le_pow_left₀ (by unfold L; positivity) hL 2⟩

theorem inverse_sin_error {a θ : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (π/2))
    (hθ : θ ∈ Set.Icc (0:ℝ) (π/6)) :
    |a - θ| ≤ 4 * |sin a - sin θ| := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨ht₀,ht₁⟩ := hθ
  have hc : 1/2 ≤ cos ((a+θ)/2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hs := Real.mul_abs_le_abs_sin (x := (a-θ)/2)
    (abs_le.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ)), div_mul_eq_mul_div,
    div_le_iff₀ pi_pos] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left pi_le_four (abs_nonneg _))
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)),
    abs_of_nonneg (show 0 ≤ cos ((a+θ)/2) by linarith)]
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (sin ((a-θ)/2)))]

theorem angle_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r) :
    |a - angle p| ≤ 4 * sin (angle p) * |1-r| := by
  obtain ⟨h₁,h₂,_⟩ := angle_bounds hp
  refine (inverse_sin_error ha ⟨h₁,h₂⟩).trans_eq ?_
  rw [hs, abs_sub_comm, ← mul_one_sub, abs_mul, abs_of_nonneg (sin_bounds hp).1, mul_assoc]

theorem final_angle_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r) :
    |(2*(p:ℝ)+1)*a - π/2| ≤ 2*π * |1-r| := by
  have h := (angle_bounds hp).2.2
  rw [← h, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(p:ℝ)+1)]
  refine (mul_le_mul_of_nonneg_left (angle_error hp ha hs) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (Real.sin_le (angle_bounds hp).1)
    (show 0 ≤ 2*(p:ℝ)+1 by positivity)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem signal_error {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (b : ℝ) :
    ‖superposition x y b - x‖ ≤ 2 * |b - π/2| := by
  have he : superposition x y b - x = ((sin b - 1:ℝ):ℂ) • x + (cos b:ℂ) • y := by
    rw [superposition, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hs := Real.abs_sin_sub_sin_le b (π/2)
  have hc := Real.abs_cos_sub_cos_le b (π/2)
  rw [sin_pi_div_two] at hs
  rw [cos_pi_div_two, sub_zero] at hc
  linarith

theorem amplification_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (s : H →ₗ[ℂ] H) (h₁ : s x = -x) (h₂ : s y = y) :
    ‖(amplificationRound x y a s)^[p] (superposition x y a) - x‖ ≤
      4*π * |1-r| := by
  rw [amplitude_amplification x y a s hx hy hxy h₁ h₂]
  exact (signal_error hx hy _).trans ((mul_le_mul_of_nonneg_left
    (final_angle_error hp ha hs) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem amplification_to_target {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r)
    {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (s : H →ₗ[ℂ] H) (h₁ : s x = -x) (h₂ : s y = y)
    {δ : ℝ} (hr : 0 ≤ r) (hδ : ‖(r:ℂ) • x - z‖ ≤ δ) :
    ‖(amplificationRound x y a s)^[p] (superposition x y a) - z‖ ≤
      (4*π+1) * (δ + |1 - ‖z‖|) + δ := by
  have hc := abs_norm_sub_norm_le ((r:ℂ) • x) z
  rw [norm_smul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hc
  have h₃ : |1-r| ≤ δ + |1 - ‖z‖| := by
    rw [add_comm]
    refine (abs_sub_le 1 ‖z‖ r).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm]
    exact hc.trans hδ
  have h₄ : ‖x - z‖ ≤ |1-r| + δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub x ((r:ℂ) • x) z).trans (add_le_add ?_ hδ)
    rw [← one_smul ℂ x, smul_smul, mul_one, ← sub_smul, norm_smul, hx, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ x z).trans
    ((add_le_add (amplification_error hp ha hs hx hy hxy s h₁ h₂) h₄).trans ?_)
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*π+1 by positivity)]

end FourierSchur.GridAmplification

end
end

-- Grid Quantized
section

/-! # Appendix E.1. Explicit dyadic rounding of polar inputs -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Real
namespace FourierSchur.GridQuantized
open FourierSchur.Shears FourierSchur.GridGaussian FourierSchur.GridPolar
open FourierSchur.GridPrecision FourierSchur.GridCenters

def word (n : ℕ) (x : ℝ) : ℤ := ⌊x*2^n⌋

def quantize (n : ℕ) (x : ℝ) : ℝ := (word n x:ℝ) / 2^n

theorem quantize_error (n : ℕ) (x : ℝ) : |quantize n x - x| ≤ tolerance n := by
  have hl : quantize n x ≤ x := (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub, sub_le_iff_le_add, quantize,
    tolerance, ← one_div, ← add_div, le_div_iff₀ (by positivity)]
  unfold word
  linarith [Int.lt_floor_add_one (x*2^n)]

theorem word_bits {n k : ℕ} {x : ℝ} (hx : |x| ≤ 2^k) :
    |word n x| ≤ (2:ℤ)^(n+k+1) := by
  have h₀ : (1:ℝ) ≤ 2^(n+k) := one_le_pow₀ (by norm_num)
  have he : |x*2^n| ≤ 2^(n+k) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^n), pow_add, mul_comm ((2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hu : |(word n x:ℝ)| ≤ 2^(n+k+1) := by
    unfold word
    rw [pow_succ, abs_le]
    constructor <;> linarith [Int.floor_le (x*2^n), Int.lt_floor_add_one (x*2^n),
      (abs_le.mp he).1, (abs_le.mp he).2]
  exact_mod_cast hu

def approx (b a u : ℕ) (z : ℂ) : ℂ :=
  let q := quantize (2*b+a+2)
  rounded b a u (q (log ‖z‖)) (q (‖z‖^2/2 + log π/2)) (q z.arg)
    (fun i => q (log ((i:ℝ)+1)))

theorem approx_flag (b : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a) {z : ℂ} (hz : z ≠ 0)
    {d : ℝ} (hd : |d| ≤ 1) :
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*approx b a u z
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by
  exact flag_error hu hz hd (quantize_error _ _) (quantize_error _ _) (quantize_error _ _)
    (fun _ _ => quantize_error _ _)

theorem midpoint_min {h : ℝ} (hh : 0 < h) (i : ℤ) : h/2 ≤ |mid h i| := by
  rcases le_or_gt 0 i with hi | hi
  · have ht : (0:ℝ) ≤ i := by exact_mod_cast hi
    refine le_trans ?_ (le_abs_self _)
    unfold mid
    linarith [mul_nonneg ht hh.le]
  · have ht : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    refine le_trans ?_ (neg_le_abs _)
    unfold mid
    linarith [mul_le_mul_of_nonneg_right ht hh.le]

theorem grid_flag (b : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a)
    {h : ℝ} (hh : 0 < h) (i j : ℤ) {d : ℝ} (hd : |d| ≤ 1) :
    let z := Complex.mk (mid h i) (mid h j)
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*approx b a u z
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by
  intro z v w
  have hz : z ≠ 0 := by
    intro he
    have hx : mid h i = 0 := congrArg Complex.re he
    have ht := midpoint_min hh i
    rw [hx, abs_zero] at ht
    linarith
  exact approx_flag b hu hz hd

theorem log_norm_bits {κ n : ℕ} {z : ℂ} (hl : (tolerance κ)/2 ≤ ‖z‖)
    (hr : ‖z‖ ≤ 8*2^κ) :
    |word n (log ‖z‖)| ≤ (2:ℤ)^(n+(κ+3)+1) := by
  apply word_bits
  rw [pow_add, abs_le]
  constructor
  · rw [neg_le, ← log_inv]
    refine (log_le_self (by positivity : 0 ≤ ‖z‖⁻¹)).trans ?_
    rw [← one_div]
    refine (one_div_le_one_div_of_le (half_pos (tolerance_pos κ)) hl).trans ?_
    unfold tolerance
    field_simp
    norm_num
  · nlinarith [log_le_self (norm_nonneg z)]

theorem radial_bits {κ n : ℕ} {z : ℂ} (hr : ‖z‖ ≤ 8*2^κ) :
    |word n (‖z‖^2/2 + log π/2)| ≤ (2:ℤ)^(n+(2*κ+6)+1) := by
  apply word_bits
  have hp : 0 ≤ log π := log_nonneg (by linarith [two_le_pi])
  rw [abs_of_nonneg (by positivity), pow_add, Nat.mul_comm 2 κ, pow_mul]
  have h₁ : (1:ℝ) ≤ 2^κ := one_le_pow₀ (by norm_num)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hr 2
  nlinarith [log_le_self pi_pos.le, pi_le_four]

theorem argument_bits (n : ℕ) (z : ℂ) :
    |word n z.arg| ≤ (2:ℤ)^(n+2+1) := by
  exact word_bits ((Complex.abs_arg_le_pi z).trans (by nlinarith [pi_le_four]))

theorem factorial_bits (n : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a) {i : ℕ} (hi : i < u) :
    |word n (log ((i:ℝ)+1))| ≤ (2:ℤ)^(n+a+1) := by
  apply word_bits
  rw [abs_of_nonneg (log_nonneg (by simp))]
  refine (log_le_self (by positivity)).trans ?_
  exact_mod_cast (show i+1 ≤ 2^a by omega)

theorem center_range {κ m : ℕ} {h : ℝ} (hh : 0 < h) (hstep : tolerance κ ≤ h)
    (hπ : (m:ℝ)*h = π/h) (i j : Fin (2*m)) :
    let z := Complex.mk (mid h (GridWindow.index m i)) (mid h (GridWindow.index m j))
    tolerance κ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 8*2^κ := by
  intro z
  have h₁ : (m:ℝ)*h ≤ 4 * 2^κ := by
    rw [hπ]
    have hp := (div_le_div_of_nonneg_left pi_pos.le (tolerance_pos κ) hstep)
    unfold tolerance at hp
    rw [div_inv_eq_mul] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right pi_le_four (by positivity))
  have hb (k : Fin (2*m)) : |mid h (GridWindow.index m k)| ≤ 4*2^κ := by
    have hk : kept m m k := by unfold kept; omega
    have he := cell_kept hh (mid_mem hh (GridWindow.index m k)) hk
    exact (abs_le.mpr ⟨by linarith [he.1], he.2⟩).trans h₁
  constructor
  · have ht := Complex.abs_re_le_norm z
    exact (div_le_div_of_nonneg_right hstep (by norm_num : (0:ℝ) ≤ 2)).trans
      ((midpoint_min hh (GridWindow.index m i)).trans ht)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    unfold z
    rw [complex_radius]
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
    have hy := pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
    rw [sq_abs] at hx hy
    nlinarith [sq_nonneg ((2:ℝ)^κ)]

end FourierSchur.GridQuantized

end
end

-- C One Rotation Bits
section

/-! # Rotations controlled by a Boolean circuit with clean workspace

The same auxiliary register is used for all bits of a fixed-point angle.
Every compute-rotate-uncompute step is exact, including the phase.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit

variable {n s u : ℕ}

def plain (u : ℕ) (x : BitVec n) (b : Bool) : Bits (n+1+u) :=
  join (join (code x) (fun _ : Fin 1 => b)) (zeros u)

theorem plain_at (x : BitVec n) (b : Bool) :
    plain u x b (left (n+1) u (right n 1 0)) = b := by
  rw [plain,join_left,join_right]

theorem plain_off (x : BitVec n) (b : Bool) (t : Fin (n+1+u))
    (ht : t ≠ left (n+1) u (right n 1 0)) : plain u x b t = plain u x false t := by
  obtain ⟨j,rfl⟩ := (Control.flat (n+1) u).surjective t
  cases j with
  | inr j =>
    change plain u x b (right (n+1) u j) = plain u x false (right (n+1) u j)
    rw [plain,plain,join_right,join_right]
  | inl j =>
    obtain ⟨k,rfl⟩ := (Control.flat n 1).surjective j
    cases k with
    | inr k =>
      rw [Subsingleton.elim k 0] at ht
      exact (ht rfl).elim
    | inl k =>
      change plain u x b (left _ _ (left _ _ k)) = plain u x false (left _ _ (left _ _ k))
      simp only [plain,join_left]

theorem boolean (f : BitVec n → Bool) (hf : HasCost f s) (φ : ℝ) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ 384*s+3 ∧ ∀ (x : BitVec n) (θ : ℝ),
      run c (line (plain u x) θ) = line (plain u x) (θ + if f x then φ else 0) := by
  obtain ⟨v,hv,d,hd⟩ := hf
  obtain ⟨t,ht,p,hp⟩ := FanInTwo.lower d
  have ht' : t ≤ 16*s := ht.trans (Nat.mul_le_mul_left _ hv)
  let a : Wires n (n+1+u) := left (n+1) u ∘ left n 1
  let i := left (n+1) u (right n 1 0)
  let z : Wires 1 (n+1+u) := fun _ => right (n+1) u ⟨0,by omega⟩
  let w : Wires t (n+1+u) := fun j => right (n+1) u ⟨j.val+1,by omega⟩
  have hz : Function.Injective z := fun _ _ _ => Subsingleton.elim _ _
  have hw : Function.Injective w := by
    intro j k h
    have e : j.val + 1 = k.val + 1 := congrArg Fin.val (right_inj (n+1) u h)
    exact Fin.ext (by omega)
  have hzw : Apart z w := by
    intro j k h
    have e : 0 = k.val + 1 := congrArg Fin.val (right_inj (n+1) u h)
    omega
  obtain ⟨c,hc,ec⟩ := Bennett.compile_at p a z w hz hw
    (fun j _ => separate _ _ (left n 1 j) _) (fun j _ => separate _ _ (left n 1 j) _) hzw

  have hiz : i ≠ z 0 := separate _ _ _ _
  obtain ⟨r,hr,er⟩ := controlled i (z 0) hiz φ
  refine ⟨c ++ r ++ dagger c,?_,fun x θ => ?_⟩
  · rw [List.length_append,List.length_append,dagger_cost]
    change c.length ≤ 12*t+1 at hc
    omega
  have h (b : Bool) : ∃ y, run c (ket (plain u x b)) = ket y ∧
      y (z 0) = f x ∧ Frame z (plain u x b) y := by
    have hw₀ : ZeroOn w (plain u x b) := fun _ => join_right _ _ _
    have ha : plain u x b ∘ a = code x := by
      funext j
      simp only [Function.comp_apply,a,plain,join_left]
    have hz₀ : plain u x b (z 0) = false := join_right _ _ _
    obtain ⟨y,hy,ey,fy⟩ := ec _ hw₀
    refine ⟨y,hy,?_,fy⟩
    have hb := ey 0
    rw [hz₀,ha,hp,hd,Bool.false_xor] at hb
    exact hb
  choose y hy ey fy using h
  have h₁ (b : Bool) : y b i = b := (fy b i (fun _ => hiz.symm)).trans (plain_at x b)
  have h₂ (b : Bool) (t : Fin (n+1+u)) (ht : t ≠ i) : y b t = y false t := by
    by_cases he : z 0 = t
    · rw [←he,ey,ey]
    rw [fy _ _ (fun _ => he),fy _ _ (fun _ => he),plain_off x b t ht]

  have hc' (v : ℝ) : run c (line (plain u x) v) = line y v := by
    simp only [line,map_add,map_smul,hy]
  rw [run_append,run_append,hc',er y h₁ h₂,ey,←hc',run_dagger,
    LinearIsometryEquiv.symm_apply_apply]

theorem boolean_sum {I : Type} (S : Finset I) (f : I → BitVec n → Bool)
    (hf : ∀ i, HasCost (f i) s) (φ : I → ℝ) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ S.card*(384*s+3) ∧ ∀ (x : BitVec n) (θ : ℝ),
      run c (line (plain u x) θ) =
        line (plain u x) (θ + ∑ i ∈ S, if f i x then φ i else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,fun x θ => ?_⟩
    rw [Finset.sum_empty,add_zero]
    rfl
  | @insert i S hi ih =>
    obtain ⟨c,hc,ec⟩ := ih
    obtain ⟨r,hr,er⟩ := boolean (f i) (hf i) (φ i) hu
    refine ⟨r ++ c,?_,fun x θ => ?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi,add_mul,one_mul]
      omega
    rw [run_append,er,ec,Finset.sum_insert hi,add_assoc θ]

end FourierSchur.COneRotation
/-! # Two's-complement fixed-point angle control -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit ElementaryFixed
open GridFlagAux (bitvec_toNat bitvec_code)
variable {n k s u p : ℕ}

theorem signed_real (y : BitVec k) :
    (y.toInt : ℝ) = (y.toNat:ℝ) - if y.msb then 2^k else 0 := by
  have he : y.toInt = (y.toNat:ℤ) - if y.msb then ((2^k:ℕ):ℤ) else 0 := by
    simp only [BitVec.toInt_eq_toNat_cond,BitVec.msb_eq_true_iff_two_mul_ge]
    split <;> split <;> omega
  rw [he]
  split <;> simp

theorem nat_angle (y : BitVec k) (p : ℕ) :
    (∑ i : Fin k, if y.getLsbD i.val then 2*(2:ℝ)^i.val/2^p else 0) =
      2*(y.toNat:ℝ)/2^p := by
  have h := bitvec_toNat (b:=k) (code y)
  rw [bitvec_code,MPSCoordinates.number_sum] at h
  rw [h,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi : code y i = y.getLsbD i.val := rfl
  rw [hi]
  cases y.getLsbD i.val <;> simp

theorem fixed (f : BitVec n → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ (2*p+4+1)*(384*s+3) ∧ ∀ x : BitVec n,
      run c (ket (plain u x false)) = line (plain u x) (2*val (f x)) := by
  let k := 2*p+4
  have hm : HasCost (fun x => (f x).msb) s := by
    simp only [BitVec.msb_eq_getLsbD_last]
    exact hf.bit ⟨_,by omega⟩
  obtain ⟨c,hc,ec⟩ := boolean_sum (Finset.univ : Finset (Fin k))
    (fun i x => (f x).getLsbD i.val) hf.bit (fun i => 2*(2:ℝ)^i.val/2^p) hu
  obtain ⟨d,hd,ed⟩ := boolean _ hm (-(2*(2:ℝ)^k/2^p)) hu
  refine ⟨c ++ d,?_,fun x => ?_⟩
  · rw [List.length_append,add_mul,one_mul]
    rw [Finset.card_univ,Fintype.card_fin] at hc
    exact Nat.add_le_add hc hd
  have h₀ : ket (plain u x false) = line (plain u x) 0 := by simp [line]
  rw [h₀,run_append,ec,ed,zero_add,nat_angle,val,signed_real]
  congr 1
  unfold k
  split <;> ring

end FourierSchur.COneRotation

end
end
