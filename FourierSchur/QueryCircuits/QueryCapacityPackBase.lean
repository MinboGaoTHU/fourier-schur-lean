import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.Fourier.CosetCircuits

-- Query Capacity Pack Base
section

/-! # Section 6.1. Pair the two lists before capacity routing

Each site is tagged with row, side, rank within its side, maximum of
the side lengths, and a bit selecting the longer side (ties go left).
The site of rank p on the longer side hosts the pair at rank p.
Keeping the marks allows recovery even when a pulse changed all letters. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Capacity RoutingRecord RectMark LabelRankJoin

variable {n b : ℕ}

abbrev Marks (n : ℕ) := Fin n → Index n × Bool × Index n × Index n × Bool
abbrev Letters (n b : ℕ) := Fin n → Word b
abbrev CellPair (b : ℕ) := (Bool × Word b) × (Bool × Word b)
abbrev Key (n : ℕ) := Index n × Index n × Bool
abbrev bits (b : ℕ) := width (CellPair b)
abbrev Raw (n b : ℕ) := Fin n → CapacityInput.Record n (bits b)

def row (m : Marks n) (i : Fin n) := (m i).1
def face (m : Marks n) (i : Fin n) := (m i).2.1
def pos (m : Marks n) (i : Fin n) := (m i).2.2.1
def len (m : Marks n) (i : Fin n) := (m i).2.2.2.1
def host (m : Marks n) (i : Fin n) := (m i).2.2.2.2

structure Valid (m : Marks n) : Prop where
  small : ∀ i, (row m i).val < n
  rep : ∀ i j : Fin n, (row m i).val = j.val → row m j = row m i
  same : ∀ i j, row m i = row m j → len m i = len m j
  bound : ∀ i, (pos m i).val < (len m i).val
  inj : ∀ i j, row m i = row m j → pos m i = pos m j → face m i = face m j → i = j
  uniq : ∀ i j, row m i = row m j → pos m i = pos m j →
    host m i = true → host m j = true → i = j
  full : ∀ i, ∀ p < (len m i).val,
    ∃ j, row m j = row m i ∧ (pos m j).val = p ∧ host m j = true

theorem bits_eq (b : ℕ) : bits b = (1+b)+(1+b) := by
  simp only [bits,CellPair,width_product,SortedJoin.width_word]
  rfl

def pairCode (b : ℕ) : CellPair b ≃ Word (bits b) :=
  Equiv.ofBijective addr ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨addr_inj,by rw [bits_eq]; simp [CellPair, Word, pow_add]⟩)

def tag (m : Marks n) (i : Fin n) (c : Bool) : Word (width (Key n)) :=
  addr (row m i, pos m i, c)

theorem tag_iff (m : Marks n) (i j : Fin n) (c d : Bool) :
    tag m i c = tag m j d ↔ row m i = row m j ∧ pos m i = pos m j ∧ c = d := by
  simp only [tag,addr_inj.eq_iff,Prod.mk.injEq]

def source (m : Marks n) (x : Letters n b) (c : Bool) : Source (width (Key n)) b n n :=
  (fun i => (tag m i (face m i),x i), fun i => tag m i c)

def read (m : Marks n) (x : Letters n b) (c : Bool) := lookup (source m x c)

def column (m : Marks n) (x : Letters n b) (i : Fin n) : CellPair b :=
  (read m x false i, read m x true i)

def output (m : Marks n) (x : Letters n b) (i : Fin n) : CapacityInput.Record n (bits b) :=
  if host m i then (row m i,len m i,pos m i,pairCode b (column m x i)) else (0,0,0,0)

def returnTable (m : Marks n) (r : Raw n b) : Source (width (Key n)) (bits b) n n :=
  (fun i => (tag m i (host m i),(r i).2.2.2), fun i => tag m i true)

def pull (m : Marks n) (r : Raw n b) (i : Fin n) :=
  (pairCode b).symm (lookup (returnTable m r) i).2

def unpack (m : Marks n) (r : Raw n b) (i : Fin n) : Word b :=
  if face m i then (pull m r i).2.2 else (pull m r i).1.2

variable {m : Marks n}

theorem read_hit (hm : Valid m) (x : Letters n b) {i j : Fin n} {c : Bool}
    (hr : row m j = row m i) (hp : pos m j = pos m i) (hc : face m j = c) :
    read m x c i = (true,x j) := by
  rcases spec (source m x c) i with ⟨_,hn⟩|⟨k,hk,he⟩
  · exact (hn j ((tag_iff m j i _ _).mpr ⟨hr,hp,hc⟩)).elim
  obtain ⟨u,v,w⟩ := (tag_iff m k i (face m k) c).mp hk
  have := hm.inj k j (u.trans hr.symm) (v.trans hp.symm) (w.trans hc.symm)
  subst k
  exact he

theorem read_miss (x : Letters n b) (i : Fin n) (c : Bool)
    (hn : ∀ j, row m j = row m i → pos m j = pos m i → face m j ≠ c) :
    read m x c i = (false,0) := by
  rcases spec (source m x c) i with ⟨he,_⟩|⟨k,hk,_⟩
  · exact he
  obtain ⟨u,v,w⟩ := (tag_iff m k i (face m k) c).mp hk
  exact (hn k u v w).elim

theorem unpack_output (hm : Valid m) (x : Letters n b) :
    unpack m (output m x) = x := by
  funext i
  rcases spec (returnTable m (output m x)) i with ⟨_,hn⟩|⟨k,hk,he⟩
  · obtain ⟨j,hj,hp,hu⟩ := hm.full i _ (hm.bound i)
    exact (hn j ((tag_iff m j i _ _).mpr ⟨hj,Fin.ext hp,hu⟩)).elim
  obtain ⟨u,v,w⟩ := (tag_iff m k i (host m k) true).mp hk
  have hl : pull m (output m x) i = column m x k := by
    unfold pull
    rw [he]
    simp only [returnTable,output,w,if_true,Equiv.symm_apply_apply]
  unfold unpack
  rw [hl]
  cases h : face m i <;>
    simp only [column,Bool.false_eq_true,if_false,if_true,read_hit hm x u.symm v.symm h]

end FourierSchur.QueryCapacityPack

end
end

-- Coset Sort
section

/-! Lemma 4.1. Stable sorting and routing with attached addresses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetSort
open Coset CosetCode BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {k d a b : ℕ} {X A : Type} [Encoding A] {u : X → A}

theorem bill (k d a b : ℕ) (hk : 2 ≤ k) (he : w a+w b ≤ w d+2*w k) :
    count k*2+(network k).cost*(5*(2*1+(2*(4*w a+5)+(4*w b+5)+2)+2+
      (1+(w a+w b))*3)) ≤ sortCost k d := by
  have hn := width_clog_lt k hk
  have hq : (network k).cost ≤ 2*k*(w k)^2 := (sorting_network (α:=ℕ) k hk).1
  have h₁ := Nat.mul_le_mul (hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show w k ≤ w k+1 by omega) 2))) (show 5*(2*1+(2*(4*w a+5)+(4*w b+5)+2)+2+
    (1+(w a+w b))*3) ≤ 500*(w d+w k+1) by omega)
  have h₂ : k ≤ k*(w d+w k+1)*(w k+1)^2 :=
    le_trans (Nat.le_mul_of_pos_right k (by omega : 0 < w d+w k+1))
      (Nat.le_mul_of_pos_right _ (by positivity))
  change count k < 2*k at hn
  unfold sortCost
  nlinarith only [hn,h₁,h₂,Nat.zero_le k]

abbrev Row (a b : ℕ) := Fin a ×ₗ Fin b

def data [NeZero a] [NeZero b] (x : Fin k → Row a b) (j : ℕ) :=
  if h : j < k then x ⟨j,h⟩ else default

theorem sorted_entry [NeZero a] [NeZero b] (hk : 2 ≤ k) (x : Fin k → Row a b)
    (σ : Coset.Perm k) (hσ : StrictMono (x ∘ σ)) (i : Fin k) :
    (network k).run (pad k (data x)) i.val = ↑(x (σ i)) := by
  have hi : Function.Injective x := by
    intro i j he
    have h : σ.symm i = σ.symm j := hσ.injective (by simp [he])
    exact σ.symm.injective h
  have e (j : Fin k) : data x j.val = x j := dif_pos j.isLt
  obtain ⟨τ,hτ⟩ := permutation (data x) hk (by simpa only [e] using hi)
  have ht : Monotone (x ∘ τ) := by
    intro l r h
    have hr := sorter_ordered (Nat.clog 2 k) (pad k (data x)) l.val r.val h
      (r.isLt.trans_le (width_clog k))
    change (network k).run _ _ ≤ (network k).run _ _ at hr
    rw [hτ,hτ,e,e,WithTop.coe_le_coe] at hr
    exact hr
  rw [hτ,e]
  exact congrArg (fun r : Row a b => (r : WithTop (Row a b)))
    (congrFun (Tuple.unique_monotone ht hσ.monotone) i)

theorem order [NeZero a] [NeZero b] (hk : 2 ≤ k) (he : w a+w b ≤ w d+2*w k)
    (x : X → Fin k → Row a b) (hx : From u x 0)
    (σ : X → Coset.Perm k) (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From u (fun z i => x z (σ z i)) (sortCost k d) := by
  let t := fun z => pad k (data (x z))
  have hp : From u (fun z => RoutingNetwork.take (count k) (t z)) (count k*2) := by
    apply From.tab
    intro i
    by_cases h : i.val < k
    · simp only [RoutingNetwork.take,t,pad,if_pos h,data,dif_pos h]
      exact ((hx.get ⟨i.val,h⟩).map (withTop_cost _)).weaken (by decide)
    · simp only [RoutingNetwork.take,t,pad,if_neg h]
      exact ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hj := top_compare (lex_compare (fin_compare a) (fin_compare b))
  have hc := (RoutingNetwork.both (network k) hj).1
  have hr := hp.trans ((hc.restrict t).fst)
  refine (hr.weaken (bill k d a b hk he)).trans (t:=0) ?_
  apply From.wires
  intro i
  have h := (From.self (fun z => RoutingNetwork.take (count k) ((network k).run (t z)))).get
    ⟨i.val,i.isLt.trans_le (width_clog k)⟩
  have g := ((h.map (unpack_cost _)).map (asPair _ _)).snd
  apply SparseLookup.from_eq g
  intro z
  change (ofLex (unpack ((network k).run (pad k (data (x z))) i.val))).2 = _
  rw [sorted_entry hk _ _ (hσ z)]
  rfl

theorem sort_pair (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x)
      (fun x => ((Coset.sort x).val,fun i => address (Tuple.sort x i))) (2+sortCost k d) := by
  let _ : NeZero d := ⟨by omega⟩
  let p := fun (x : Letters k d) (i : Fin k) => toLex (x i,address i)
  have hi : From (fun x : Letters k d => x) (fun x => (x,address (k:=k))) 2 :=
    (From.self _).pair ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have h := From.self (fun x : Letters k d => (x,address (k:=k)))
  have hp : From (fun x : Letters k d => (x,address (k:=k))) p 0 :=
    From.wires (fun i => ((h.fst.get i).pair (h.snd.get i)).map (asLex _ _))
  have hs (x : Letters k d) : StrictMono (p x ∘ Tuple.sort x) := by
    intro i j hij
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (Tuple.monotone_sort x hij.le).eq_or_lt with he | hl
    · exact Or.inr ⟨he,(Tuple.eq_sort_iff.mp (rfl : Tuple.sort x = _)).2 i j hij he⟩
    · exact Or.inl hl
  have hq := order (d:=d) hk (by rw [show w (2^w k) = w k from Nat.clog_pow 2 _ (by decide)]; omega)
    p hp Tuple.sort hs
  refine (hi.trans hq).trans (t:=0) ?_
  have h' := From.self (fun x : Letters k d => p x ∘ Tuple.sort x)
  exact (From.wires (fun i => ((h'.get i).map (asPair _ _)).fst)).pair
    (From.wires (fun i => ((h'.get i).map (asPair _ _)).snd))

theorem sort_from (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x) (fun x => (Coset.sort x).val) (2+sortCost k d) :=
  (sort_pair k d hk hd).fst

end FourierSchur.CosetSort

/-! The retained list boundary is the first equal letter in the sorted
word. All dummy slots are singleton intervals. -/

namespace FourierSchur.CosetBoundary
open Coset CosetCode BitCircuit RoutingCircuit
open scoped Classical

variable {k d : ℕ} (μ : Sorted k (Fin d))

def first (i : Fin k) : Fin k :=
  (Finset.univ.filter (fun j => μ.val j = μ.val i)).min' ⟨i,by simp⟩

theorem first_mem (i : Fin k) : μ.val (first μ i) = μ.val i :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j => μ.val j = μ.val i)) ⟨i,by simp⟩)).2

theorem first_le (i : Fin k) : first μ i ≤ i :=
  Finset.min'_le _ _ (by simp)

theorem first_eq (i j : Fin k) : first μ i = first μ j ↔ μ.val i = μ.val j := by
  constructor
  · intro he
    rw [← first_mem μ i,he,first_mem]
  intro he
  unfold first
  simp only [he]

def starts (i : Addr k) : Addr k :=
  if h : i.val < k then address (first μ ⟨i.val,h⟩) else i

theorem on_address (i : Fin k) : starts μ (address i) = address (first μ i) :=
  dif_pos i.isLt

theorem live (i : Addr k) : (starts μ i).val < k ↔ i.val < k := by
  unfold starts
  split
  · exact iff_of_true (first μ ⟨i.val,‹_›⟩).isLt ‹_›
  · rfl

theorem equal (i j : Fin k) :
    starts μ (address i) = starts μ (address j) ↔ μ.val i = μ.val j := by
  rw [on_address,on_address,← first_eq μ i j]
  exact ⟨fun h => Fin.ext (congrArg (@Fin.val (2^w k)) h),congrArg address⟩

theorem valid : Fisher.Boundaries (starts μ) := by
  constructor
  · intro i
    unfold starts
    split
    · exact first_le μ _
    · exact le_rfl
  intro i j h₁ h₂
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val,hi⟩
    let b : Fin k := ⟨j.val,lt_of_le_of_lt h₂ hi⟩
    change starts μ (address b) = starts μ (address a)
    apply (equal μ b a).mpr
    apply contiguous μ _ (show b ≤ a from h₂) (first_mem μ a)
    change starts μ (address a) ≤ j at h₁
    rw [on_address] at h₁
    exact h₁
  · have h : starts μ i = i := dif_neg hi
    rw [h] at h₁
    rw [le_antisymm h₂ h₁]

def label : {s : Fisher.Vec (w k) // Fisher.Boundaries s} := ⟨starts μ,valid μ⟩

def extend (g : Stabilizer μ) : Fisher.Orders (starts μ) :=
  ⟨imagePerm g.val,by
    intro i
    change starts μ (images g.val i) = _
    by_cases h : i.val < k
    · let j : Fin k := ⟨i.val,h⟩
      change starts μ (images g.val (address j)) = starts μ (address j)
      rw [images_address,equal]
      have e := congrFun g.property (g.val j)
      simpa [move] using e.symm
    · simp [images,h]⟩

theorem extend_bijective : Function.Bijective (extend μ) := by
  constructor
  · intro g h e
    exact Subtype.ext (images_injective k (funext (fun i => congrArg
      (fun p : Fisher.Orders (starts μ) => p.val i) e)))
  intro p
  have hp (i : Addr k) : (p.val i).val < k ↔ i.val < k := by
    rw [← live μ (p.val i),p.property,live]
  let f : Fin k → Fin k := fun i => ⟨(p.val (address i)).val,(hp _).mpr i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact congrArg (@Fin.val (2^w k)) (p.val.injective (congrArg address h))
  let g : Perm k := Equiv.ofBijective f hf.bijective_of_finite
  have he (i : Fin k) : address (g i) = p.val (address i) := rfl
  have hg (i : Fin k) : μ.val (g i) = μ.val i := by
    rw [← equal,on_address μ i,he,p.property,on_address]
  have hs : move g μ.val = μ.val := by
    funext i
    exact (hg (g.symm i)).symm.trans (congrArg μ.val (g.apply_symm_apply i))
  refine ⟨⟨g,hs⟩,Subtype.ext (Equiv.ext ?_)⟩
  intro i
  change images g i = p.val i
  by_cases hi : i.val < k
  · exact (images_address g ⟨i.val,hi⟩).trans (he _)
  · have e := p.property i
    have hi' := mt (hp i).mp hi
    simpa only [starts,dif_neg hi,dif_neg hi',images] using e.symm

def equiv : Stabilizer μ ≃ Fisher.Orders (starts μ) :=
  Equiv.ofBijective _ (extend_bijective μ)

theorem start_step (i : ℕ) (hi : i+1 < k) :
    let a : Fin k := ⟨i,by omega⟩
    let b : Fin k := ⟨i+1,hi⟩
    starts μ (address b) =
      if decide (μ.val a < μ.val b) then address b else starts μ (address a) := by
  intro a b
  simp only [decide_eq_true_eq]
  split
  · rw [on_address]
    apply congrArg address
    apply le_antisymm (first_le μ b)
    by_contra! h
    have hl : first μ b ≤ a := by
      change (first μ b).val < i+1 at h
      exact Nat.le_of_lt_succ h
    exact (ne_of_lt ‹μ.val a < μ.val b›) (contiguous μ hl (by exact Nat.le_succ _) (first_mem μ b))
  · exact (equal μ b a).mpr (le_antisymm (le_of_not_gt ‹_›) (μ.property (Nat.le_succ _)))

def value (j : ℕ) : Addr k :=
  if h : 0 < j ∧ j ≤ 2^w k then starts μ ⟨j-1,by omega⟩ else 0

theorem value_at (i : ℕ) (hi : i < 2^w k) :
    value μ (i+1) = starts μ ⟨i,hi⟩ := by
  rw [value,dif_pos (by omega)]
  rfl

def cost (k d : ℕ) := 2+2^w k*(4*w d+7+w k*3)

theorem compute (k d : ℕ) :
    From (fun μ : Sorted k (Fin d) => μ.val) starts (cost k d) := by
  let src := fun μ : Sorted k (Fin d) => μ.val
  have sc : From src (fun μ => RoutingNetwork.take (2^w k+1) (value μ)) (cost k d) := by
    refine PrefixCircuit.scan (n:=2^w k) (s:=2) (t:=4*w d+7+w k*3) value
      ⟨_,HasCost.const _ 0,fun μ => by simp [value]⟩ ?_
    intro i hi
    simp only [value_at _ i hi]
    by_cases h : i < k
    · cases i with
      | zero =>
        have he (μ : Sorted k (Fin d)) : starts μ ⟨0,hi⟩ = 0 :=
          le_antisymm ((valid μ).1 _) (Fin.zero_le _)
        simp only [he]
        exact ⟨_,(HasCost.const _ _).mono (by omega),fun _ => rfl⟩
      | succ i =>
        let a : Fin k := ⟨i,by omega⟩
        let b : Fin k := ⟨i+1,h⟩
        have hc := From.self (fun μ : Sorted k (Fin d) => (src μ,value μ (i+1)))
        have h₁ := (hc.fst.get b).compare (hc.fst.get a) (fin_compare _)
        have h₂ := (hc.fst.map (HasCost.const _ (address b))).pair hc.snd
        apply SparseLookup.from_eq (((h₁.pair h₂).map (select _)).weaken
          (t:=4*w d+7+w k*3) (by rw [SortedJoin.width_word]))
        intro μ
        rw [value_at _ i (by omega)]
        exact (start_step μ i h).symm
    · simp only [starts,dif_neg h]
      exact ⟨_,(HasCost.const _ _).mono (by omega),fun _ => rfl⟩
  refine sc.trans (t:=0) ?_
  apply From.wires
  intro i
  apply SparseLookup.from_eq ((From.self _).get (⟨i.val+1,by omega⟩ : Fin (2^w k+1)))
  intro μ
  exact value_at μ i.val i.isLt

end FourierSchur.CosetBoundary

/-! The classical bijection (x,h) ↔ (sort x,h sorter(x)) on the
promised domain, including computation and removal of all list starts. -/

namespace FourierSchur.CosetRoute
open Coset CosetCode BitCircuit RoutingCircuit CosetSort
open CosetBoundary (starts)
open scoped Classical

variable {k d a : ℕ} {X A : Type} [Encoding A] {u : X → A}

abbrev V (k : ℕ) := Fisher.Vec (w k)

def small (g : Perm k) := fun i => address (g i)

theorem read {g : X → Perm k} (h : From u (fun z => images (g z)) 0) :
    From u (fun z => small (g z)) 0 := by
  apply From.wires
  intro i
  exact SparseLookup.from_eq (h.get (address i)) (fun z => images_address (g z) i)

theorem full {g : X → Perm k} (h : From u (fun z => small (g z)) 0) :
    From u (fun z => images (g z)) (2^w k*2) := by
  apply From.tab
  intro i
  by_cases hi : i.val < k
  · simp only [images,dif_pos hi]
    exact (h.get ⟨i.val,hi⟩).weaken (by decide)
  · simp only [images,dif_neg hi]
    exact ⟨_,HasCost.const _ i,fun _ => rfl⟩

theorem route_on [NeZero a] (hk : 2 ≤ k) (ha : w a ≤ w d+w k)
    (g : X → Perm k) (y : X → Fin k → Fin a)
    (hg : From u (fun z => small (g z)) 0) (hy : From u y 0) :
    From u (fun z => move (g z) (y z)) (sortCost k d) := by
  let f := fun z i => toLex (small (g z) i,y z i)
  have hf : From u f 0 := From.wires fun i =>
    ((hg.get i).pair (hy.get i)).map (RoutingRecord.asLex _ _)
  have he : w (2^w k)+w a ≤ w d+2*w k := by
    rw [show w (2^w k) = w k from Nat.clog_pow 2 _ (by decide)]
    omega
  have hs (z : X) : StrictMono (f z ∘ ((g z)⁻¹ : Perm k)) := by
    intro i j hij
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change address (g z ((g z)⁻¹ i)) < address (g z ((g z)⁻¹ j))
    simpa using (show address i < address j from hij)
  refine (order hk he f hf (fun z => (g z)⁻¹) hs).trans (t:=0) ?_
  apply From.wires
  intro i
  exact (((From.self _).get i).map (RoutingRecord.asPair _ _)).snd

theorem inverse (d : ℕ) (hk : 2 ≤ k) (g : X → Perm k)
    (hg : From u (fun z => small (g z)) 0) :
    From u (fun z => small (g z)⁻¹) (2+sortCost k d) := by
  have hi := hg.pair ((From.self u).map (HasCost.const A (address (k:=k))))
  have h := From.self (fun z => (small (g z),address (k:=k)))
  have hw : w (2^w k) ≤ w d+w k := by
    rw [show w (2^w k) = w k from Nat.clog_pow 2 _ (by decide)]
    omega
  exact hi.trans (route_on hk hw g (fun _ => address) h.fst h.snd)

theorem product (d : ℕ) (hk : 2 ≤ k) (g h : X → Perm k)
    (hg : From u (fun z => small (g z)) 0) (hh : From u (fun z => images (h z)) 0) :
    From u (fun z => images (h z * (g z)⁻¹)) (sortCost k d+2^w k*2) := by
  have hw : w (2^w k) ≤ w d+w k := by
    rw [show w (2^w k) = w k from Nat.clog_pow 2 _ (by decide)]
    omega
  have hs : From u (fun z => small (h z * (g z)⁻¹)) (sortCost k d) :=
    route_on hk hw g _ hg (read hh)
  exact hs.trans (full (From.self _))

abbrev In (k d : ℕ) := Letters k d × V k
abbrev Mid (k d : ℕ) := Letters k d × V k × V k

def input (x : Letters k d) : In k d := (x,fun _ => 0)
def mid (x : Letters k d) (v : V k) : Mid k d := (x,starts (Coset.sort x),v)
def start (x : Letters k d) : Mid k d := mid x (fun _ => 0)

abbrev Index (k d : ℕ) := Σ x : Letters k d, Stabilizer (Coset.sort x)

def finish (z : Index k d) : Mid k d := mid z.1 (images z.2.val)
def output (z : Index k d) : In k d :=
  ((Coset.sort z.1).val,images (z.2.val * (Tuple.sort z.1)⁻¹))

def fee (k d : ℕ) :=
  5*(2+sortCost k d)+CosetBoundary.cost k d+2^w k*2

theorem init_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (input (k:=k) (d:=d)) start (fee k d) ∧ From (start (k:=k) (d:=d)) input 0 := by
  have h := From.self (input (k:=k) (d:=d))
  have s := (h.fst.trans (sort_from k d hk hd)).trans
    ((CosetBoundary.compute k d).restrict Coset.sort)
  have t := From.self (start (k:=k) (d:=d))
  exact ⟨(h.fst.pair (s.pair h.snd)).weaken (by unfold fee; omega),t.fst.pair t.snd.snd⟩

theorem out_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (finish (k:=k) (d:=d)) output (fee k d) := by
  have h := From.self (finish (k:=k) (d:=d))
  have s := h.fst.trans ((sort_pair k d hk hd).restrict (fun z : Index k d => z.1))
  have b := From.self (fun z : Index k d =>
    (((Coset.sort z.1).val,small (Tuple.sort z.1)),images z.2.val))
  have p := product d hk (fun z : Index k d => Tuple.sort z.1) (fun z => z.2.val) b.fst.snd b.snd
  exact ((s.pair h.snd.snd).trans (b.fst.fst.pair p)).weaken (by unfold fee; omega)

theorem recover_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (output (k:=k) (d:=d)) finish (fee k d) := by
  let _ : NeZero d := ⟨by omega⟩
  let X := Index k d
  let g := fun z : X => z.2.val * (Tuple.sort z.1)⁻¹
  let y := fun z : X => (Coset.sort z.1).val
  let s := fun z : X => Tuple.sort z.1
  have h := From.self (output (k:=k) (d:=d))
  have h₀ := inverse d hk g (read h.snd)
  have h₁ := From.self (fun z : X => (small (g z)⁻¹,y z))
  have hx : From (output (k:=k) (d:=d)) (fun z => z.1) (2+sortCost k d+sortCost k d) := by
    apply SparseLookup.from_eq ((h₀.pair h.fst).trans
      (route_on hk (Nat.le_add_right _ (w k)) (fun z => (g z)⁻¹) y h₁.fst h₁.snd))
    intro z
    have e : move (g z) z.1 = y z := by
      change move (z.2.val * sorter z.1) z.1 = _
      rw [move_mul,sorter_spec,z.2.property]
    rw [← e,move_cancel]
  have hs := ((sort_pair k d hk hd).restrict (fun z : X => z.1)).snd
  have ht := hs.trans (inverse d hk s (From.self _))
  have hp := From.self (fun z : X => (z.1,images (g z)))
  have hq := From.self (fun z : X => (small (s z)⁻¹,images (g z)))
  have hr : From (fun z : X => (z.1,images (g z))) (fun z => images z.2.val)
      (2+sortCost k d+(2+sortCost k d)+(sortCost k d+2^w k*2)) := by
    have tmp := (hp.fst.trans ht).pair hp.snd |>.trans
      (product d hk (fun z => (s z)⁻¹) g hq.fst hq.snd)
    simp only [Nat.zero_add] at tmp
    apply SparseLookup.from_eq tmp
    intro z
    simp [g,s]
  have hw := h.fst.trans ((CosetBoundary.compute k d).restrict (fun z : X => Coset.sort z.1))
  have hr' := ((hx.pair h.snd).trans (hp.fst.pair hr))
  have hh := From.self (fun z : X => (starts (Coset.sort z.1),(z.1,images z.2.val)))
  exact ((hw.pair hr').trans (hh.snd.fst.pair (hh.fst.pair hh.snd.snd))).weaken
    (by unfold fee; omega)

end FourierSchur.CosetRoute

end
end

-- Schur Wiring Base
section

/-! # Section 3.1. Registers with a coherent length and zero-padded word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit
open Tableaux (Word)
open scoped Classical

variable {n d : ℕ}

abbrev VariableInput (n d : ℕ) :=
  {a : ∀ k : Fin (n+1), Word k.val d → ℂ // ∑ k, ∑ x, ‖a k x‖^2 = 1}

abbrev VarWord (n d : ℕ) := Σ k : Fin (n+1), Word k.val d

def zeroWord (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) : Word n d :=
  fun i => if h : i.val < k.val then x ⟨i,h⟩ else ⟨0,by omega⟩

def variableWord (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) :
    Bits (width (Fin (n+1)) + CosetCode.n n d) :=
  join (code k) (code (zeroWord hd k x))

def variableSource (hd : 2 ≤ d) (a : VariableInput n d) :=
  ∑ k, ∑ x, a.val k x • ket (variableWord hd k x)

def variableFrame (k : Fin (n+1)) (μ : Word n (d+n)) (g : Coset.Perm k.val) :=
  join (code k) (join (code μ) ((FourierCode.code n).input ⟨k,g⟩))

end FourierSchur.SchurFront

end
end

-- Shuffle Order
section

/-! # A single active list and fixed padding for Lemma 4.4 -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.Fisher (Boundaries Orders Vec)
namespace FourierSchur.ShuffleOrder
variable {k : ℕ}

def start (k : ℕ) (i : Addr k) : Addr k := if i.val < k then 0 else i

theorem boundaries (k : ℕ) : Boundaries (start k) := by
  constructor
  · intro i
    unfold start
    split
    · exact Fin.zero_le _
    · exact le_rfl
  · intro i j hj hji
    by_cases hi : i.val < k
    · simp [start,hi,show j.val < k from lt_of_le_of_lt hji hi]
    · rw [start,if_neg hi] at hj
      exact congrArg _ (le_antisymm hji hj)

def order (p : Perm k) : Orders (start k) :=
  ⟨imagePerm p,fun i => by
    change start k (images p i) = start k i
    by_cases hi : i.val < k
    · rw [images,dif_pos hi,start,if_pos (show (address (p ⟨i.val,hi⟩)).val < k from (p ⟨i.val,hi⟩).isLt),start,if_pos hi]
    · rw [images,dif_neg hi]⟩

theorem fixed (hk : 0 < k) (p : Orders (start k)) (i : Addr k) (hi : k ≤ i.val) :
    p.val i = i := by
  have h := p.property i
  simp only [start,if_neg (not_lt.mpr hi)] at h
  split at h
  · have hv := congrArg Fin.val h
    rw [Fin.val_zero] at hv
    omega
  · exact h

theorem inside (hk : 0 < k) (p : Orders (start k)) (i : Fin k) :
    (p.val (address i)).val < k := by
  by_contra! h
  have he := p.val.injective (fixed hk p _ h)
  rw [he] at h
  exact i.isLt.not_ge h

theorem order_inj (k : ℕ) : Function.Injective (order (k := k)) := by
  intro p q he
  apply images_injective
  exact funext fun i => DFunLike.congr_fun (congrArg Subtype.val he) i

theorem order_surj (hk : 0 < k) : Function.Surjective (order (k := k)) := by
  intro p
  let g : Fin k → Fin k := fun i => ⟨(p.val (address i)).val,inside hk p i⟩
  have hg : Function.Injective g := by
    intro i j he
    have ht : p.val (address i) = p.val (address j) := Fin.ext (congrArg (@Fin.val k) he)
    exact Fin.ext (congrArg (@Fin.val (2^w k)) (p.val.injective ht))
  let q : Perm k := Equiv.ofBijective g hg.bijective_of_finite
  refine ⟨q,Subtype.ext ?_⟩
  apply Equiv.ext
  intro i
  change images q i = p.val i
  by_cases hi : i.val < k
  · rw [images,dif_pos hi]
    rfl
  · rw [images,dif_neg hi]
    exact (fixed hk p i (Nat.le_of_not_lt hi)).symm

def equiv (hk : 0 < k) : Perm k ≃ Orders (start k) :=
  Equiv.ofBijective order ⟨order_inj k,order_surj hk⟩

theorem split_sum (hk : 0 < k) {V : Type} [AddCommMonoid V] [Module ℂ V]
    (v : Vec (w k) → V) :
    amp (Orders (start k)) • (∑ p : Orders (start k), v (fun i => p.val i)) =
      amp (Perm k) • ∑ g : Perm k, v (images g) := by
  unfold amp
  rw [← Fintype.card_congr (equiv hk),← Equiv.sum_comp (equiv hk)]
  rfl

end FourierSchur.ShuffleOrder

end
end

-- Shuffle Row
section

/-! # Lemma 4.4. Physical row states and uncomputation by the inverse coset embedding -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
namespace FourierSchur.ShuffleRow

abbrev Contents (k d : ℕ) := Sorted k (Fin d)
abbrev Row (k d : ℕ) := State (Contents k d)
abbrev base (k d u : ℕ) := n k d + m k + u

variable {k d u : ℕ}

def initial (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ μ, ψ μ • ket (inCode u μ.val)

def result (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ x, symmetric k (Fin d) ψ x • ket (inCode u x)

def mixed (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ μ, ψ μ • amp (Perm k) • ∑ g, ket (outCode u μ g)

theorem in_inj (k d u : ℕ) : Function.Injective (inCode (k := k) (d := d) u) := by
  intro x y h
  apply Encoding.inj
  funext i
  have he := congrFun h (left _ u (left _ (m k) i))
  simpa only [inCode,join_left] using he

theorem initial_norm (u : ℕ) (ψ : Row k d) : ‖initial u ψ‖ = ‖ψ‖ :=
  ShuffleLift.norm_basis (fun μ : Contents k d => inCode u μ.val)
    ((in_inj k d u).comp Subtype.val_injective) (fun μ => ψ μ)

theorem result_norm (u : ℕ) (ψ : Row k d) : ‖result u ψ‖ = ‖ψ‖ :=
  (ShuffleLift.norm_basis _ (in_inj k d u) (fun x => symmetric k (Fin d) ψ x)).trans
    ((symmetric k (Fin d)).norm_map ψ)

def embedded (u : ℕ) (a : Letters k d → ℂ) : Space (base k d u) :=
  ∑ μ : Contents k d, ∑ g : Perm k,
    (amp (Stabilizer μ) * a (recover μ g).val) • ket (outCode u μ g)

theorem mixed_eq (u : ℕ) (ψ : Row k d) :
    embedded u (fun x => symmetric k (Fin d) ψ x) = mixed u ψ := by
  unfold embedded mixed
  simp only [Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun g _ => ?_
  have h : amp (Stabilizer μ) * symmetric k (Fin d) ψ (recover μ g).val =
      amp (Perm k) * ψ μ := uniform_apply ψ μ g
  rw [h,mul_comm]

def Emits (c : Circuit (base k d u)) (ε : ℝ) : Prop :=
  ∀ a : Letters k d → ℂ, Error c (∑ x, a x • ket (inCode u x))
    (embedded u a) (ε * ‖∑ x, a x • ket (inCode u x)‖)

theorem erase {c : Circuit (base k d u)} {ε : ℝ} (h : Emits c ε) (ψ : Row k d) :
    Error (dagger c) (mixed u ψ) (result u ψ) (ε * ‖ψ‖) := by
  have hh := h (fun x => symmetric k (Fin d) ψ x)
  change Error c (result u ψ) _ (ε * ‖result u ψ‖) at hh
  rw [mixed_eq,result_norm] at hh
  exact hh.reverse

theorem sort_small (hk : k ≤ 1) (x : Letters k d) : (sort x).val = x := by
  funext i
  change x (Tuple.sort x i) = x i
  apply congrArg x
  exact Fin.ext (by omega)

def small_equiv (d : ℕ) (hk : k ≤ 1) : Contents k d ≃ Letters k d where
  toFun := Subtype.val
  invFun := sort
  left_inv := sort_id
  right_inv := sort_small hk

theorem small_amp (hk : k ≤ 1) (μ : Contents k d) : amp (Orbit μ) = 1 := by
  have he : Fintype.card (Orbit μ) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨μ.val,sort_id μ⟩,?_⟩
    intro x
    exact Subtype.ext ((sort_small hk x.val).symm.trans (congrArg Subtype.val x.property))
  simp [amp,he]

theorem small (u : ℕ) (hk : k ≤ 1) (ψ : Row k d) : initial u ψ = result u ψ := by
  unfold initial result
  rw [← Equiv.sum_comp (small_equiv d hk)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  change _ = symmetric k (Fin d) ψ μ.val • ket (inCode u μ.val)
  rw [symmetric_apply,sort_id,small_amp hk,one_mul]

end FourierSchur.ShuffleRow

end
end

-- Fisher Overlap
section

/-!
# Lemma 4.3. Tensor-product success amplitude and error

Only the matrix elements from the prescribed input columns to the
target basis are needed. Unitarity accounts for all leakage, including
amplitudes on nonzero work registers.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.Model
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical ComplexConjugate

variable {w m u : ℕ}

def distanceRange (x : Word w) : {y : Word w // y ≤ x} ≃ Fin (x.val+1) where
  toFun y := ⟨y.val.val,Nat.lt_succ_of_le y.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le x.isLt⟩,Nat.le_of_lt_succ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem choices_count (s : Labels w) :
    Fintype.card (Orders s.val) = ∏ i, ((reflect s.val i).val + 1) := by
  rw [← Fintype.card_congr (permute s.val s.property)]
  unfold Distances
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _ =>
    (Fintype.card_congr (distanceRange (gap i (s.val i)))).trans (Fintype.card_fin _))

def weight (a : Word w → ℝ) (s : Labels w) : ℝ :=
  ∏ i, Real.sqrt (((reflect s.val i).val : ℝ)+1) * a (reflect s.val i)

theorem overlap (f : Labels w → Space (wires w m u)) (a : Word w → ℝ)
    (h : ∀ (s r : Labels w) (p : Orders r.val),
      f s (dest m u r p) = if r = s then ∏ i, (a (reflect r.val i) : ℂ) else 0)
    (r s : Labels w) :
    ⟪target m u r,f s⟫_ℂ = if r = s then (weight a r : ℂ) else 0 := by
  rw [target,inner_smul_left,sum_inner]
  simp only [UniformDigitCore.ket_read,h,map_inv₀,Complex.conj_ofReal]
  by_cases he : r = s
  · simp only [if_pos he]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    let N := Fintype.card (Orders r.val)
    have hp : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨1,fun _ => rfl⟩⟩
    have hsq : (Real.sqrt N : ℂ)^2 = (N:ℂ) :=
      by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    have hn : (Real.sqrt N : ℂ) ≠ 0 := by norm_cast; positivity
    have ha : (Real.sqrt N : ℂ)⁻¹ * N = (Real.sqrt N : ℂ) := by
      conv_lhs => rhs; rw [← hsq]
      rw [sq,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    rw [ha,weight,Finset.prod_mul_distrib]
    unfold N
    rw [choices_count r,Nat.cast_prod,Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]
    simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_mul,Complex.ofReal_prod]
  · simp [he]

theorem product_bound {I : Type} [Fintype I] (v : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hv : ∀ i, 0 ≤ v i ∧ 1-ε ≤ v i) :
    1 - Fintype.card I * ε ≤ ∏ i, v i := by
  suffices h : ∀ t : Finset I, 1 - t.card * ε ≤ ∏ i ∈ t, v i by exact h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have h₁ := mul_le_mul_of_nonneg_left ih (hv i).1
    have h₂ : 0 ≤ (t.card:ℝ)*ε := by positivity
    rcases le_total 1 (v i) with hl|hl
    · have h₃ : 0 ≤ ∏ j ∈ t, v j := Finset.prod_nonneg (fun j _ => (hv j).1)
      nlinarith [mul_le_mul_of_nonneg_right hl h₃]
    · nlinarith [(hv i).2,mul_le_mul_of_nonneg_right hl h₂]

theorem padded_power {n : ℕ} (hn : 2 ≤ n) : 2^Nat.clog 2 n ≤ 2*n := by
  have h := Primitives.width_clog_lt n hn
  rw [Primitives.width_pow] at h
  exact h.le

theorem weight_bound (n b : ℕ) (hn : 2 ≤ n) (a : Word (Nat.clog 2 n) → ℝ)
    (ha : ∀ x, 0 ≤ a x ∧ 1 - ((2:ℝ)^b)⁻¹ ^ 16 / 2 ≤ Real.sqrt ((x.val:ℝ)+1) * a x)
    (s : Labels (Nat.clog 2 n)) :
    1 - (2*(n:ℝ)/((2:ℝ)^b)^2)^2/2 ≤ weight a s := by
  have hr : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2:ℝ)^Nat.clog 2 n ≤ 2*n := by exact_mod_cast padded_power hn
  have h₁ : ((2:ℝ)^b)⁻¹ ^ 16 ≤ ((2:ℝ)^b)⁻¹ ^ 4 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hr) (by decide)
  unfold weight
  refine le_trans ?_ (product_bound _ (((2:ℝ)^b)⁻¹ ^ 16 / 2) (by positivity)
    (fun i => And.intro (mul_nonneg (Real.sqrt_nonneg _) (ha (reflect s.val i)).1)
      (ha (reflect s.val i)).2))
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have h₂ := mul_le_mul hp h₁ (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show 2*(n:ℝ) ≤ (2*n)^2 by nlinarith) (show 0 ≤ ((2:ℝ)^b)⁻¹ ^ 4 by positivity)
  have e : (2*(n:ℝ)/((2:ℝ)^b)^2)^2 = (2*n)^2 * ((2:ℝ)^b)⁻¹ ^ 4 := by
    rw [div_pow,div_eq_mul_inv,← pow_mul ((2:ℝ)^b) 2 2,inv_pow]
  rw [e]
  linarith only [h₂,h₃]

end FourierSchur.Fisher

end
end

-- Fisher Padding
section

/-!
# Lemma 4.3. Padding arbitrary contiguous list labels

A monotone label on n positions describes any collection of contiguous
lists. Labels skipped by the monotone function represent empty lists.
Every padded position receives a separate singleton list.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
namespace FourierSchur.Fisher

variable {n q w : ℕ} (c : Fin n → Fin q) (h : n ≤ 2^w)

def least (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j => c j = c i)).min' ⟨i,by simp⟩

theorem least_label (i : Fin n) : c (least c i) = c i := by
  have he := Finset.min'_mem (Finset.univ.filter (fun j => c j = c i)) ⟨i,by simp⟩
  exact (Finset.mem_filter.mp he).2

theorem least_le (i j : Fin n) (he : c j = c i) : least c i ≤ j := by
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

theorem least_iff (i j : Fin n) : least c i = least c j ↔ c i = c j := by
  constructor
  · intro e
    exact (least_label c i).symm.trans ((congrArg c e).trans (least_label c j))
  · intro e
    exact le_antisymm (least_le _ _ _ ((least_label c j).trans e.symm))
      (least_le _ _ _ ((least_label c i).trans e))

def startAt (i : Word w) : Word w :=
  if hi : i.val < n then Fin.castLE h (least c ⟨i.val,hi⟩) else i

theorem start_valid (hc : Monotone c) : Boundaries (startAt c h) := by
  constructor
  · intro i
    rw [startAt]
    split
    · rename_i hi
      exact least_le c ⟨i.val,hi⟩ ⟨i.val,hi⟩ rfl
    · exact le_rfl
  · intro i j hl hu
    by_cases hi : i.val < n
    · have hj : j.val < n := lt_of_le_of_lt (show j.val ≤ i.val from hu) hi
      rw [startAt,dif_pos hi] at hl
      rw [startAt,dif_pos hj,startAt,dif_pos hi]
      apply congrArg (Fin.castLE h)
      apply (least_iff _ _ _).mpr
      have hup : (⟨j.val,hj⟩ : Fin n) ≤ ⟨i.val,hi⟩ := hu
      have hlo : least c ⟨i.val,hi⟩ ≤ ⟨j.val,hj⟩ := hl
      exact le_antisymm (hc hup) ((least_label c ⟨i.val,hi⟩).symm.le.trans (hc hlo))
    · rw [startAt,dif_neg hi] at hl
      exact congrArg _ (le_antisymm hu hl)

theorem start_class (i j : Fin n) :
    startAt c h (Fin.castLE h i) = startAt c h (Fin.castLE h j) ↔ c i = c j := by
  simp only [startAt,Fin.val_castLE,dif_pos i.isLt,dif_pos j.isLt,Fin.eta]
  rw [Fin.castLE_inj,least_iff]

theorem padding_fixed (p : Orders (startAt c h)) (i : Word w) (hi : n ≤ i.val) :
    p.val i = i := by
  have e := p.property i
  rw [startAt,startAt,dif_neg (Nat.not_lt.mpr hi)] at e
  split at e
  · have he := congrArg Fin.val e
    rw [Fin.val_castLE] at he
    have hi' : i.val < n := by rw [← he]; exact Fin.isLt _
    exact (hi.not_gt hi').elim
  · exact e

theorem padding_active (p : Orders (startAt c h)) (i : Fin n) :
    (p.val (Fin.castLE h i)).val < n := by
  by_contra! he
  have h' := p.val.injective (padding_fixed c h p _ he)
  rw [h'] at he
  exact i.isLt.not_ge he

end FourierSchur.Fisher

end
end

-- Shuffle Stage
section

/-! # Initialization and erasure of the fixed list boundary in Lemma 4.4 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
open FourierSchur.ShuffleWire FourierSchur.ShuffleCopy
namespace FourierSchur.ShuffleStage

variable {I J : Type} {n k m : ℕ}

def zeroed (z : Bits m → Bits k) (x : Bits m) : Bits k :=
  fun j => z x j ^^ z (zeros m) j

theorem zeroed_zero (z : Bits m → Bits k) : zeroed z (zeros m) = zeros k := by
  funext i
  simp [zeroed,zeros]

theorem window_zero {p : Fin m ↪ Fin k} {z : Bits m → Bits k} (h : Reads p z) :
    Reads p (zeroed z) := by
  constructor
  · intro x i
    simp [zeroed,h.1,zeros]
  · intro x i hi
    unfold zeroed
    rw [h.2 x i hi]

theorem unlabel (z : Bits m → Bits k) :
    ∃ c : Circuit k, c.length ≤ k ∧
      ∀ x, run c (ket (z x)) = ket (zeroed z x) := by
  obtain ⟨c,hc,h⟩ := Fisher.xor_partial (z (zeros m)) Finset.univ
  refine ⟨c,by simpa using hc,fun x => ?_⟩
  rw [h]
  apply congrArg ket
  funext i
  simp [Fisher.xorSelected,zeroed]

variable [Fintype I] [Fintype J]

theorem compile (f : I → Bits m → Bits n) (z : Bits m → Bits k)
    (hf : Window f) (hi : Function.Injective (fun i => f i (zeros m)))
    (hz : Window (fun _ : Unit => z)) (g : J → Bits m)
    (v : ℂ) (δ : ℝ) (c : Circuit k)
    (hc : Error c (ket (z (zeros m))) (v • ∑ j, ket (z (g j))) δ) :
    ∃ d : Circuit (n+k), d.length ≤ c.length + 2*k ∧
      ∀ β : I → ℂ,
        Error d (∑ i, β i • ket (join (f i (zeros m)) (zeros k)))
          (∑ i, β i • v • ∑ j, ket (join (f i (g j)) (zeros k)))
          (δ * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖) := by
  obtain ⟨a,ha,h⟩ := unlabel z
  let d := dagger a ++ c ++ a
  have h₀ : run (dagger a) (ket (zeros k)) = ket (z (zeros m)) := by
    rw [run_dagger,← zeroed_zero z,← h,LinearIsometryEquiv.symm_apply_apply]
  have he : ‖run d (ket (zeros k)) - v • ∑ j, ket (zeroed z (g j))‖ ≤ δ := by
    simp only [d,run_append,h₀,← h]
    rw [← map_sum,← map_smul,← map_sub,LinearIsometryEquiv.norm_map]
    exact hc
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hf
  obtain ⟨t,e,r,hr,heq⟩ := layout p q (zeroed z) f (window_zero (hp ())) (zeroed_zero z) hq hi
  refine ⟨place e d,?_,fun β => ?_⟩
  · simp only [place_length,d,List.length_append,dagger_cost]
    omega
  have h' := ShuffleLift.lift e r hr d (zeroed z (zeros m))
    (fun j => zeroed z (g j)) v δ (by rw [zeroed_zero]; exact he) β
  simp only [heq] at h'
  exact h'

end FourierSchur.ShuffleStage

end
end

-- Label Conversion Cost
section

/-!
# Lemma 4.5. Cost bounds for the joins

Only the two alphabet routines see a wide letter payload. The joins
using R² records have key and payload width O(log n).
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

variable {n d R m u v : ℕ}

def work (n d : ℕ) : ℕ := (min n d * min n d + n * Nat.clog 2 d) * digits n ^ 4

def budget (n d : ℕ) : ℕ := 10^12 * work n d

theorem dig_pos (hn : 2 ≤ n) : 1 ≤ digits n := Nat.clog_pos (by decide) (by omega)

theorem bit_pos (hd : 2 ≤ d) : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd

theorem work_small (hn : 2 ≤ n) (hd : 2 ≤ d) {p : ℕ} (hp : p ≤ 4) :
    (min n d * min n d + n) * digits n ^ p ≤ work n d :=
  Nat.mul_le_mul (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (bit_pos hd)) _)
    (Nat.pow_le_pow_right (dig_pos hn) hp)

theorem work_base (hn : 2 ≤ n) (hd : 2 ≤ d) :
    min n d * min n d + n ≤ work n d := by
  simpa using work_small hn hd (p := 0) (by decide)

theorem log_join (hn : 2 ≤ n) (hm : m ≤ 2 * (min n d * min n d+n)) :
    Nat.clog 2 (2*m) ≤ 4*digits n := by
  have ha := dig_pos hn
  refine le_trans (b := 2 + digits n * 2) (Nat.clog_le_of_le_pow ?_) (by omega)
  rw [pow_add, pow_mul]
  have hr : min n d * min n d ≤ n*n := Nat.mul_self_le_mul_self (min_le_left _ _)
  have hs : (n+1)^2 ≤ (2^digits n)^2 := Nat.pow_le_pow_left (fits n) _
  nlinarith only [hm,hr,hs,Nat.zero_le n]

theorem join_bound (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 0 < m)
    (hm' : m ≤ 2 * (min n d * min n d+n)) (hw : u+v ≤ 3*digits n) :
    m*4 + SortedJoin.nodes u v m ≤ 30000000 * work n d := by
  have hj : SortedJoin.nodes u v m ≤ SortedJoin.budget u v m := by
    have h := SortedJoin.budget_bound u v m hm
    omega
  have hl := log_join hn hm'
  have hw' : u+v+Nat.clog 2 (2*m) ≤ 7 * digits n := by omega
  have hs : SortedJoin.budget u v m ≤ 29120000 * work n d := by
    unfold SortedJoin.budget
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm') hw')
      (Nat.pow_le_pow_left hl 2)).trans ?_
    convert! Nat.mul_le_mul_left 29120000 (work_small hn hd (p := 3) (by decide)) using 1
    ring
  have h := work_base hn hd
  omega

theorem work_letters (hn : 2 ≤ n) (hd : 2 ≤ d) :
    n*Nat.clog 2 d ≤ work n d :=
  (Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_right _ (show 0 < digits n ^ 4 from pow_pos (dig_pos hn) _))

theorem rank_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    LabelRank.budget n d ≤ 200000000 * work n d := by
  have hx : n * digits n ^ 4 ≤ work n d :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (work_small hn hd (p := 4) le_rfl)
  have hy : n*Nat.clog 2 d * digits n ^ 3 ≤ work n d :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (dig_pos hn) (by decide))
  change 100000000*n*(digits n + Nat.clog 2 d)*digits n^3 ≤ _
  linarith only [hx,hy]

theorem split_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    splitNodes n + fuseNodes n ≤ 28 * work n d := by
  have hx : n * digits n ≤ work n d := by
    simpa using (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans
      (work_small hn hd (p := 1) (by decide))
  have hy : n * digits n ^ 2 ≤ work n d :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (work_small hn hd (p := 2) (by decide))
  unfold splitNodes fuseNodes
  linarith only [hx,hy]

theorem work_linear (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hm : m ≤ 2 * (min n d * min n d+n)) {p c : ℕ} (hp : p ≤ c*digits n) :
    m*p ≤ 2*c*work n d := by
  calc
    _ ≤ 2 * (min n d * min n d+n) * (c*digits n) := Nat.mul_le_mul hm hp
    _ = 2*c * ((min n d * min n d+n) * digits n ^ 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (work_small hn hd (by decide))

end FourierSchur.LabelConversion

end
end

-- Small Corners Bits Base
section

/-! # A.7. Paired lists of addable and removable contents

Every record includes a validity bit, a positive term, and a negative
term. The two terms have values through k. Lists run in row order.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCornersBits
open Tableaux SmallCorner SmallFourier
open AlphabetRestriction (lengths lengths_mono)
open BitCircuit RoutingCircuit
open LabelConversion (digits idx Index idx_val idx_le fixed)
open Finset
variable {k : ℕ} {s : Shape k}

abbrev Input (k : ℕ) := Σ s : Shape k, SYT s

def source (x : Input k) : SmallValid.Path k := SmallValid.path x.2

def cap (k : ℕ) := Nat.sqrt (2*k) + 1
instance cap_neZero (k : ℕ) : NeZero (cap k) := ⟨Nat.succ_ne_zero _⟩

abbrev Item (k : ℕ) := Bool × Fin (k+1) × Fin (k+1)
abbrev Line (k : ℕ) := Fin (cap k) → Item k
abbrev Data (k : ℕ) := Line k × Line k

def value (z : Item k) : ℤ := (z.2.1.val:ℤ) - z.2.2.val

def rows (s : Shape k) (i : Fin (k+1)) : Fin (k+1) :=
  ⟨lengths s i.val,Nat.lt_succ_of_le (length_le s _)⟩

def count (s : Shape k) := (SmallDimension.corners s).card

def ordered (s : Shape k) : Fin (count s) ≃ Down s :=
  ((SmallDimension.corners s).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [SmallDimension.corners]))

theorem count_lt (s : Shape k) : count s < cap k :=
  Nat.lt_succ_of_le (SmallDimension.corners_sqrt s)

theorem ordered_strict (s : Shape k) : StrictMono (fun i => (ordered s i).val) :=
  ((SmallDimension.corners s).orderIsoOfFin rfl).strictMono

def down (s : Shape k) : Down s ↪ Fin (cap k) where
  toFun j := ⟨((ordered s).symm j).val,((ordered s).symm j).isLt.trans (count_lt s)⟩
  inj' := fun _ _ h => (ordered s).symm.injective (Fin.ext (congrArg (@Fin.val (cap k)) h))

def chain (s : Shape k) : Option (Down s) ≃ Up s :=
  (Equiv.ofBijective nextRow (nextRow_bijective s)).trans (SmallCorner.rows s)

def offset (s : Shape k) : Option (Down s) → Fin (cap k)
  | none => ⟨0,Nat.succ_pos _⟩
  | some j => ⟨((ordered s).symm j).val+1,
      (Nat.succ_le_of_lt ((ordered s).symm j).isLt).trans_lt (count_lt s)⟩

theorem offset_injective (s : Shape k) : Function.Injective (offset s) := by
  rintro (_|a) (_|b) h
  · rfl
  · simp [offset,Fin.ext_iff] at h
  · simp [offset,Fin.ext_iff] at h
  · exact congrArg some ((ordered s).symm.injective (Fin.ext
      (Nat.succ.inj (congrArg Fin.val h))))

def up (s : Shape k) : Up s ↪ Fin (cap k) :=
  (chain s).symm.toEmbedding.trans ⟨offset s,offset_injective s⟩

def blank (k : ℕ) : Item k := (false,0,0)

def entry (s : Shape k) (b : Bool) (i : ℕ) : Item k :=
  if h : i < count s then
    let j := (ordered s ⟨i,h⟩).val
    (true, rows s (if b then j.succ else j.castSucc), j.succ)
  else blank k

def book (s : Shape k) : Data k :=
  (fun i => if i.val = 0 then (true,rows s 0,0) else entry s true (i.val-1),
   fun i => entry s false i.val)

theorem count_eq (s : Shape k) : count s = Fintype.card (Down s) :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (ordered s))

theorem entry_valid (s : Shape k) (b : Bool) (i : ℕ) :
    (entry s b i).1 = true ↔ i < count s := by
  unfold entry
  split <;> simp_all [blank]

theorem down_range (s : Shape k) (i : Fin (cap k)) :
    i ∈ Set.range (down s) ↔ i.val < count s := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ((ordered s).symm j).isLt
  · intro h
    exact ⟨ordered s ⟨i.val,h⟩,by apply Fin.ext; change ((ordered s).symm (ordered s _)).val = _; simp⟩

theorem up_chain (s : Shape k) (j : Option (Down s)) :
    up s (chain s j) = offset s j := by
  simp [up]

theorem up_range (s : Shape k) (i : Fin (cap k)) :
    i ∈ Set.range (up s) ↔ i.val < count s + 1 := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨_|l,rfl⟩ := (chain s).surjective j
    · rw [up_chain]; exact Nat.succ_pos _
    · rw [up_chain]
      exact Nat.succ_lt_succ ((ordered s).symm l).isLt
  · intro h
    by_cases hz : i.val = 0
    · exact ⟨chain s none,by rw [up_chain]; exact Fin.ext hz.symm⟩
    let j : Fin (count s) := ⟨i.val-1,by omega⟩
    refine ⟨chain s (some (ordered s j)),?_⟩
    apply Fin.ext
    rw [up_chain,offset]
    simp [j,Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

theorem down_valid (s : Shape k) (i : Fin (cap k)) :
    ((book s).2 i).1 = true ↔ i ∈ Set.range (down s) := by
  rw [down_range]
  exact entry_valid s false i.val

theorem up_valid (s : Shape k) (i : Fin (cap k)) :
    ((book s).1 i).1 = true ↔ i ∈ Set.range (up s) := by
  rw [up_range]
  by_cases hi : i.val = 0
  · simp [book,hi,show i = 0 from Fin.ext hi]
  · simp only [book,if_neg hi,entry_valid]
    omega

theorem row_chain (s : Shape k) (j : Option (Down s)) :
    (SmallCorner.rows s).symm (chain s j) = nextRow j :=
  (SmallCorner.rows s).symm_apply_apply _

theorem down_value (i : Down s) : value ((book s).2 (down s i)) = yZ i := by
  change value (entry s false ((ordered s).symm i).val) = _
  simp [entry,((ordered s).symm i).isLt,value,rows,yZ]
  ring

theorem up_value (i : Up s) : value ((book s).1 (up s i)) = xZ i := by
  obtain ⟨_|j,rfl⟩ := (chain s).surjective i
  · simp [book,up_chain,offset,value,rows,xZ,row_chain,nextRow]
  · simp [book,up_chain,offset,entry,((ordered s).symm j).isLt,value,rows,xZ,row_chain,nextRow]

theorem order_down (i j : Down s) : down s i < down s j ↔ i.val < j.val := by
  have h := (ordered_strict s).lt_iff_lt (a:=(ordered s).symm i) (b:=(ordered s).symm j)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

theorem row_cross (i : Up s) (j : Down s) :
    up s i ≤ down s j ↔ ((SmallCorner.rows s).symm i).val.val ≤ j.val.val := by
  obtain ⟨_|l,rfl⟩ := (chain s).surjective i
  · rw [up_chain,row_chain]
    exact iff_of_true (Fin.zero_le _) (Nat.zero_le _)
  · rw [up_chain,row_chain]
    exact order_down l j

theorem row_order (i j : Up s) :
    up s i < up s j ↔
      ((SmallCorner.rows s).symm i).val.val < ((SmallCorner.rows s).symm j).val.val := by
  obtain ⟨_|l,rfl⟩ := (chain s).surjective j
  · rw [up_chain,row_chain]
    exact iff_of_false (Fin.zero_le _).not_gt (Nat.not_lt_zero _)
  · rw [up_chain,row_chain]
    change (up s i).val < (down s l).val + 1 ↔ _ < l.val.val+1
    rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
    exact row_cross i l

theorem up_order (i j : Up s) (h : up s i < up s j) : x j < x i := by
  have h₁ := (row_order i j).mp h
  have h₂ := lengths_mono s h₁.le
  rw [← x_int,← x_int,Int.cast_lt]
  simp only [xZ]
  omega

theorem left_order (i : Up s) (j : Down s) (h : up s i ≤ down s j) : y j < x i := by
  have h₁ := (row_cross i j).mp h
  have h₂ := lengths_mono s h₁
  rw [← x_int,← y_int,Int.cast_lt]
  simp only [xZ,yZ]
  omega

theorem right_order (i : Up s) (j : Down s) (h : down s j < up s i) : x i < y j := by
  have h₁ := lt_of_not_ge (mt (row_cross i j).mpr h.not_ge)
  have h₂ := ((SmallCorner.rows s).symm i).property _ h₁
  rw [← x_int,← y_int,Int.cast_lt]
  simp only [xZ,yZ]
  omega

theorem cap_le (k : ℕ) : cap k ≤ 2*Nat.sqrt k + 1 := by
  unfold cap
  have h := Nat.sqrt_le (2*k)
  have h' := Nat.lt_succ_sqrt k
  nlinarith

end FourierSchur.SmallCornersBits

end
end

-- Label Conversion Rows
section

/-!
# Lemma 4.5. Cumulative row lengths by one sorted join

A row has an initial zero-length update followed by one update for
each of its cells. The key is the concatenation of its row and letter
rank. Every level queries that key. Sorted predecessor tie-breaking
chooses the final column among repeated letters.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord Finset

variable {n R : ℕ}

abbrev Cols (n : ℕ) := Fin n → Index n
abbrev Ranked (n : ℕ) := (Cols n × Cols n) × Cols n
abbrev Grid (n R : ℕ) := Fin (R*R) → Index n

def rowKey (n : ℕ) (r k : Fin R) : Word (digits n + digits n) :=
  combine (idx n r.val,idx n k.val)

theorem rowKey_le (hR : R ≤ n) (r k s l : Fin R) :
    rowKey n r k ≤ rowKey n s l ↔ slot r k ≤ slot s l := by
  rw [rowKey, rowKey, combine_le, slot_le]
  simp only [Fin.lt_def, Fin.ext_iff, Fin.le_def, idx_val (r.isLt.le.trans hR),
    idx_val (s.isLt.le.trans hR), idx_val (k.isLt.le.trans hR), idx_val (l.isLt.le.trans hR)]

def first (r : Fin R) : Fin R := ⟨0,by have := r.isLt; omega⟩

theorem first_le (r k : Fin R) : slot r (first r) ≤ slot r k :=
  slot_le.mpr (Or.inr ⟨rfl,Nat.zero_le _⟩)

theorem row_interval (hR : R ≤ n) {p j r k : Fin R}
    (h₀ : rowKey n r (first r) ≤ rowKey n p j)
    (h₁ : rowKey n p j ≤ rowKey n r k) : p = r := by
  rw [rowKey_le hR, slot_le] at h₀ h₁
  omega

def queries (n R : ℕ) : Queries (digits n + digits n) (R*R) :=
  fun j => rowKey n (coord j).1 (coord j).2

namespace Layout

def rows (t : Layout n R) : Cols n := fun i => idx n (t.row i).val
def columns (t : Layout n R) : Cols n := fun i => idx n (t.column i)
def ranks (t : Layout n R) : Cols n := fun i => idx n (t.level i).val
def ranked (t : Layout n R) : Ranked n := ((t.rows,t.columns),t.ranks)
def grid (t : Layout n R) : Grid n R :=
  fun j => idx n (t.length (coord j).1 (coord j).2)

theorem grid_slot (t : Layout n R) (r k : Fin R) :
    t.grid (slot r k) = idx n (t.length r k) := by simp [grid]

def updates (t : Layout n R) : Updates (digits n + digits n) (digits n) (R+n) :=
  Fin.append (fun r => (rowKey n r (first r),idx n 0))
    (fun i => (rowKey n (t.row i) (t.level i),idx n (t.column i+1)))

theorem read_slot (t : Layout n R) (hR : R ≤ n) (r k : Fin R) :
    lookup t.updates (queries n R) (slot r k) = t.grid (slot r k) := by
  have hq : queries n R (slot r k) = rowKey n r k := by simp [queries]
  have hr : (t.updates (Fin.castAdd n r)).1 ≤ queries n R (slot r k) := by
    rw [hq,updates,Fin.append_left]
    exact (rowKey_le hR ..).mpr (first_le _ _)
  obtain ⟨j,hj,out,hm⟩ := lookup_spec t.updates _ _ ⟨_,hr⟩
  have hlo : (t.updates (Fin.castAdd n r)).1 ≤ (t.updates j).1 :=
    (hm _ hr).elim le_of_lt (fun h => h.1.le)
  rw [out,grid_slot]
  rw [hq] at hj hm
  have ht (i : Fin n) (hi : t.address i ≤ slot r k) :
      rowKey n (t.row i) (t.level i) < (t.updates j).1 ∨
        rowKey n (t.row i) (t.level i) = (t.updates j).1 ∧ Fin.natAdd R i ≤ j := by
    have he : t.updates (Fin.natAdd R i) =
        (rowKey n (t.row i) (t.level i),idx n (t.column i+1)) := by
      rw [updates,Fin.append_right]
    simpa only [he] using hm (Fin.natAdd R i) (by rw [he]; exact (rowKey_le hR ..).mpr hi)
  cases j using Fin.addCases with
  | left p =>
    simp only [updates, Fin.append_left] at hj hlo ht ⊢
    have hp := row_interval hR hlo hj
    subst p
    have hem : t.length r k = 0 := by
      rw [length, card_eq_zero, filter_eq_empty_iff]
      intro i _ hi
      have ha : t.address i ≤ slot r k := slot_le.mpr (Or.inr hi)
      have hb : rowKey n r (first r) ≤ rowKey n (t.row i) (t.level i) := by
        rw [hi.1,rowKey_le hR]
        exact first_le _ _
      rcases ht i ha with he|⟨_,he⟩
      · exact he.not_ge hb
      · simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd] at he
        omega
    rw [hem]
  | right i =>
    simp only [updates, Fin.append_left, Fin.append_right] at hj hlo ht ⊢
    have hrow := row_interval hR hlo hj
    have hle : t.address i ≤ slot r k := (rowKey_le hR ..).mp hj
    rw [t.upper_last r k i hrow hle]
    intro l hl
    rcases ht l hl with hlt|⟨_,hi⟩
    · apply le_of_not_gt
      intro h
      exact hlt.not_ge ((rowKey_le hR ..).mpr (t.monotone h.le))
    · simpa only [Fin.le_def,Fin.val_natAdd,Nat.add_le_add_iff_left] using hi

theorem read_grid (t : Layout n R) (hR : R ≤ n) :
    lookup t.updates (queries n R) = t.grid := by
  funext j
  simpa using t.read_slot hR (coord j).1 (coord j).2

theorem updates_cost (n R : ℕ) :
    From (@ranked n R) (@updates n R) ((R+n)*(6*digits n+4)) := by
  apply From.tab
  intro j
  cases j using Fin.addCases with
  | left r =>
    simp only [updates,Fin.append_left]
    exact (fixed _ _).weaken (by omega)
  | right i =>
    simp only [updates,Fin.append_right]
    have e (t : Layout n R) : idx n (t.column i+1) = plus (t.columns i,idx n 1) := by
      exact (plus_idx (Nat.succ_le_of_lt ((t.column_le i).trans_lt i.isLt))).symm
    simp_rw [e]
    have h := From.self (@ranked n R)
    have hkey := ((h.fst.fst.get i).pair (h.snd.get i)).map (combine_cost _ _)
    have hp := ((h.fst.snd.get i).pair (fixed _ (idx n 1))).map (plus_cost _)
    exact (hkey.pair hp).weaken (by omega)

def forwardNodes (n R : ℕ) :=
  (R+n)*(6*digits n+4) + 2 + joinNodes (digits n+digits n) (digits n) (R+n) (R*R)

theorem forward (n R : ℕ) (hR : R ≤ n) :
    From (@ranked n R) (@grid n R) (forwardNodes n R) := by
  have h := ((updates_cost n R).pair (fixed _ (queries n R))).trans
    (lookup_cost (@updates n R) (fun _ => queries n R))
  simp only [read_grid _ hR] at h
  exact h

end Layout
end FourierSchur.LabelConversion

/-!
# Lemma 4.5. Recovering the cells by interval assignment

One prefix loop on the terminal row lengths determines the global
offsets. Within each row the previous level supplies the relative
offset of an interval. The last eligible update at index i determines
its row and level even for a run of repeated endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion.Layout

open BitCircuit RoutingCircuit RoutingRecord RoutingNetwork PrefixCircuit

variable {n R : ℕ}

/-- Payload selected by each cell index in the sorted interval join. -/
def scatter (t : Layout n R) (p : Grid n R) : Cols n :=
  lookup (fun j => (idx n (t.start j), p j)) (fun i => idx n i.val)

theorem scatter_eq (t : Layout n R) (p : Grid n R) (i : Fin n) :
    t.scatter p i = p (t.address i) := by
  let u : Updates (digits n) (digits n) (R*R) := fun j => (idx n (t.start j), p j)
  let q : Queries (digits n) n := fun i => idx n i.val
  have ok (j : Fin (R*R)) : (u j).1 ≤ q i ↔ j ≤ t.address i :=
    (idx_le (t.start_le j) i.isLt.le).trans (t.start_le_iff j i)
  have he := (ok _).mpr (le_refl (t.address i))
  obtain ⟨j,hj,hout,hm⟩ := lookup_spec u q i ⟨_,he⟩
  have hle := (ok j).mp hj
  have hk : (u j).1 ≤ (u (t.address i)).1 :=
    (idx_le (t.start_le j) (t.start_le _)).mpr (t.start_mono hle)
  have hje := le_antisymm hle ((hm _ he).elim (fun h => (h.not_ge hk).elim) And.right)
  subst j
  exact hout

def traceRows (t : Layout n R) : Fin (R+1) → Index n := fun r => idx n (t.offset r.val)

def traced (t : Layout n R) := (t.grid,t.traceRows)

def traceNodes (n R : ℕ) := 2 + R*(6*digits n+2)

theorem trace_cost (n R : ℕ) : From (@grid n R) (@traceRows n R) (traceNodes n R) := by
  refine scan (n := R) (fun (t : Layout n R) r => idx n (t.offset r)) ?_ ?_
  · simp only [offset_zero]
    exact fixed _ _
  · intro i hi
    let r : Fin R := ⟨i,hi⟩
    let k : Fin R := ⟨R-1,by omega⟩
    have e (t : Layout n R) : idx n (t.offset (i+1)) =
        plus (idx n (t.offset i),t.grid (slot r k)) := by
      rw [grid_slot]
      have he : t.offset (i+1) = t.offset i + t.length r k := t.offset_succ r
      rw [he,plus_idx (by rw [← he]; exact t.offset_le _)]
    simp_rw [e]
    have h := From.self (fun t : Layout n R => (t.grid,idx n (t.offset i)))
    exact ((h.snd.pair (h.fst.get (slot r k))).map (plus_cost _)).weaken (by omega)

def starts (t : Layout n R) : Grid n R := fun j => idx n (t.start j)

theorem starts_cost (n R : ℕ) :
    From (@traced n R) (@starts n R) (R*R*(6*digits n+4)) := by
  apply From.tab
  intro j
  let r := (coord j).1
  let k := (coord j).2
  have h := From.self (@traced n R)
  have hrow : From (@traced n R) (fun t => idx n (t.offset r.val)) 0 :=
    h.snd.get ⟨r.val,by omega⟩
  let previous (t : Layout n R) := if h : 0 < k.val then t.length r ⟨k.val-1, by omega⟩ else 0
  have hprev : From (@traced n R) (fun t => idx n (previous t)) 2 := by
    by_cases hk : 0 < k.val
    · simp only [previous,dif_pos hk]
      have hp := h.fst.get (slot r ⟨k.val-1,by omega⟩)
      simp only [traced,grid_slot] at hp
      exact hp.weaken (by decide)
    · simp only [previous,dif_neg hk]
      exact fixed _ _
  have he (t : Layout n R) : t.starts j = plus (idx n (t.offset r.val),idx n (previous t)) := by
    have hj : t.start j = t.offset r.val + previous t := by
      simpa only [r,k,previous,slot_coord] using t.start_formula r k
    rw [starts, plus_idx (by rw [← hj]; exact t.start_le _), hj]
  simp_rw [he]
  exact ((hrow.pair hprev).map (plus_cost _)).weaken (by omega)

def scatterNodes (n R : ℕ) :=
  (R*R*(6*digits n+4) + 2) + 2 + joinNodes (digits n) (digits n) (R*R) n

theorem scatter_cost (p : Layout n R → Grid n R) (hp : From (@traced n R) p 2) :
    From (@traced n R) (fun t => t.scatter (p t)) (scatterNodes n R) := by
  let u := fun t : Layout n R => fun j => (t.starts j, p t j)
  have hu : From (@traced n R) u (R*R*(6*digits n+4) + 2) := by
    refine (((starts_cost n R).pair hp).trans (t := 0) ?_).weaken (by omega)
    apply From.wires
    intro j
    have h := From.self (fun t : Layout n R => (t.starts,p t))
    exact (h.fst.get j).pair (h.snd.get j)
  let q : Queries (digits n) n := fun i => idx n i.val
  exact (hu.pair (fixed _ q)).trans (lookup_cost u (fun _ => q))

theorem rows_cost (n R : ℕ) :
    From (@traced n R) (@rows n R) (scatterNodes n R) := by
  let p : Grid n R := fun j => idx n (coord j).1.val
  have h := scatter_cost (fun _ : Layout n R => p) (fixed _ p)
  have he (t : Layout n R) : t.scatter p = t.rows := by
    funext i
    rw [scatter_eq]
    simp [p,address,rows]
  simpa only [he] using h

theorem ranks_cost (n R : ℕ) :
    From (@traced n R) (@ranks n R) (scatterNodes n R) := by
  let p : Grid n R := fun j => idx n (coord j).2.val
  have h := scatter_cost (fun _ : Layout n R => p) (fixed _ p)
  have he (t : Layout n R) : t.scatter p = t.ranks := by
    funext i
    rw [scatter_eq]
    simp [p,address,ranks]
  simpa only [he] using h

theorem columns_cost (n R : ℕ) :
    From (@traced n R) (@columns n R) (scatterNodes n R + n*(20*digits n+17)) := by
  let p (t : Layout n R) : Grid n R := fun j => idx n (t.offset (coord j).1.val)
  have hp : From (@traced n R) p 0 := by
    apply From.wires
    intro j
    exact (From.self (@traced n R)).snd.get ⟨(coord j).1.val, by omega⟩
  refine (scatter_cost p (hp.weaken (by decide))).trans ?_
  apply From.tab
  intro i
  have he (t : Layout n R) : t.columns i = Fisher.gap (idx n i.val) (t.scatter (p t) i) := by
    rw [scatter_eq]
    simp only [p,address,coord_slot]
    apply Fin.ext
    rw [columns, idx_val ((t.column_le i).trans i.isLt.le), Fisher.gap_val, idx_val i.isLt.le,
      idx_val (t.offset_le _)]
    rfl
  simp_rw [he]
  exact (((From.self (fun t : Layout n R => t.scatter (p t))).get i).map
    (Fisher.gap_cost _)).weaken (by omega)

def backwardNodes (n R : ℕ) :=
  traceNodes n R + (3*scatterNodes n R + n*(20*digits n+17))

theorem backward (n R : ℕ) :
    From (@grid n R) (@ranked n R) (backwardNodes n R) := by
  have h := ((rows_cost n R).pair (columns_cost n R)).pair (ranks_cost n R)
  have tr := (From.self (@grid n R)).pair (trace_cost n R)
  exact (tr.trans h).weaken (by unfold backwardNodes; omega)

end FourierSchur.LabelConversion.Layout

end
end
end

-- Label Conversion Tableau
section

/-!
# Lemma 4.5. Ranked layouts of semistandard tableaux

Identify the row-major list with the sorted interval layout, using
strictness down columns for the row bound and monotonicity across each
row for the order of occupied levels.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open Tableaux Finset

variable {n d : ℕ}

def actualRow (t : Tableau n d) (i : Fin n) : Fin (min n d) :=
  ⟨(raw t i).1.1.val,lt_min (raw t i).1.1.isLt
    ((row_le_letter t.2 (SchurCode.rowMajor t.1 i)).trans_lt (symbols t i).isLt)⟩

def actualLevel (t : Tableau n d) (i : Fin n) : Fin (min n d) :=
  ⟨(LabelRank.rank (symbols t) i).val, LabelRank.rank_lt _ _⟩

def actual (t : Tableau n d) : Layout n (min n d) where
  row := actualRow t
  level := actualLevel t
  sorted := by
    intro i j hij
    apply slot_le.mpr
    have h := (SchurCode.rowMajor_order t.1).monotone hij
    rcases Prod.Lex.le_iff.mp h with h|⟨hr,hc⟩
    · exact Or.inl h
    · refine Or.inr ⟨Fin.ext (congrArg (fun z : Fin n => z.val) hr),?_⟩
      exact LabelRank.rank_mono (symbols t) i j (t.2.property.1
        (show SchurCode.rowMajor t.1 i ≤ SchurCode.rowMajor t.1 j from ⟨hr.le,hc⟩))

theorem actual_row_eq (t : Tableau n d) (i j : Fin n) :
    (actual t).row i = (actual t).row j ↔
      row (SchurCode.rowMajor t.1 i) = row (SchurCode.rowMajor t.1 j) := by
  rw [Fin.ext_iff, Fin.ext_iff]
  rfl

theorem actual_column (t : Tableau n d) (i : Fin n) :
    (actual t).column i = (raw t i).1.2.val := by
  let v := actual t
  have h := v.split (v.row i) (fun j => j < i)
  have hu : (univ.filter fun j => v.row j < v.row i ∨ v.row j = v.row i ∧ j < i) =
      Iio i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    constructor
    · rintro (h|h)
      · exact lt_of_not_ge fun hij => h.not_ge (v.row_mono hij)
      · exact h.2
    · intro hj
      exact (v.row_mono hj.le).lt_or_eq.imp_right (fun h => ⟨h,hj⟩)
  have he : (univ.filter fun j => v.row j = v.row i ∧ j < i).card =
      (raw t i).1.2.val := by
    change _ = (col (SchurCode.rowMajor t.1 i)).val
    rw [← row_earlier]
    congr 1
    ext j
    simp only [mem_filter,v,actual_row_eq,and_comm]
  rw [hu,Fin.card_Iio,he] at h
  change i.val - v.offset (v.row i).val = _
  omega

theorem actual_ranks (t : Tableau n d) (i : Fin n) :
    idx n ((actual t).level i).val = LabelRank.rank (symbols t) i := by
  exact Fin.ext (idx_val (((actual t).level i).isLt.le.trans (min_le_left _ _)))

/-- Reindex each counted row by the actual cells of the diagram. -/
theorem actual_length (t : Tableau n d) (r k : Fin (min n d))
    (p : Cell t.1 → Prop) [DecidablePred p]
    (hp : ∀ i, (actual t).level i ≤ k ↔ p (SchurCode.rowMajor t.1 i)) :
    (actual t).length r k = #{c | (row c).val = r.val ∧ p c} := by
  let f := SchurCode.rowMajor t.1
  have e (i : Fin n) : (actual t).row i = r ↔ (row (f i)).val = r.val := Fin.ext_iff
  unfold Layout.length
  refine card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (e i).mp h₁, (hp i).mp h₂⟩
  · exact fun _ _ _ _ h => f.injective h
  · intro c hc
    obtain ⟨i,rfl⟩ := f.surjective c
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hc).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(e i).mpr h₁,(hp i).mpr h₂⟩,rfl⟩

/-- On an occupied level, this is the length in the corresponding GT shape. -/
theorem occupied_length (t : Tableau n d) (r k : Fin (min n d))
    (hk : k.val < (LabelRank.letters (symbols t)).card) :
    (actual t).length r k =
      ((gt t.2 ((LabelRank.alphabet (symbols t) k).2.val+1)).filter
        fun c => (row c).val = r.val).card := by
  let x := symbols t
  obtain ⟨j,hj⟩ := LabelRank.rank_surj x k.val hk
  have he : (LabelRank.alphabet x k).2.val = (x j).val := by
    have hl := (LabelRank.alphabet_spec x j).2
    rw [show k = ⟨(LabelRank.rank x j).val,LabelRank.rank_lt x j⟩ from Fin.ext hj.symm]
    exact hl
  rw [actual_length t r k (fun c => (t.2.val c).val ≤ (x j).val)]
  · congr 1
    ext c
    simp only [mem_filter,mem_univ,true_and,gt_mem,Nat.lt_succ_iff]
    rw [show (LabelRank.alphabet (symbols t) k).2.val = (x j).val from he, and_comm]
  · intro i
    change (LabelRank.rank x i).val ≤ k.val ↔ (x i).val ≤ (x j).val
    rw [← hj]
    change LabelRank.rank x i ≤ LabelRank.rank x j ↔ x i ≤ x j
    rw [← not_lt,← not_lt, LabelRank.rank_lt_iff]

theorem unused_level (t : Tableau n d) (r k : Fin (min n d))
    (hk : (LabelRank.letters (symbols t)).card ≤ k.val) :
    (actual t).length r k = #{c : Cell t.1 | (row c).val = r.val} := by
  rw [actual_length t r k (fun _ => True)]
  · simp
  · intro i
    exact iff_true_intro ((LabelRank.position (symbols t) i).isLt.le.trans hk)

theorem unused_row (t : Tableau n d) (r k : Fin (min n d))
    (hr : height t.1 ≤ r.val) : (actual t).length r k = 0 := by
  rw [Layout.length,card_eq_zero,filter_eq_empty_iff]
  intro i _ hi
  let c := SchurCode.rowMajor t.1 i
  have h : ((actual t).row i).val + 1 ≤ height t.1 :=
    Finset.le_sup (f := fun x => x.1.val + 1) c.property
  rw [hi.1] at h
  omega

end FourierSchur.LabelConversion

end
end

-- Tensor Rows Base
section

/-! Section 8. Physical row data and letter-by-row occupation numbers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion Finset

abbrev Source (l a : ℕ) := Fin (l+1) × (Fin l → Fin a) × (Fin l → Fin a)
abbrev bits (m : ℕ) := Nat.clog 2 (2*m)
abbrev Counts (a : ℕ) := Fin a → Fin a → BitVec (bits (a*a))

def budget (a : ℕ) := 1000000000000*(a*a)*(Nat.clog 2 (a*a+1)+1)^6

variable {l a : ℕ}

def Valid (y : Source l a) : Prop :=
  (∀ i : Fin l, y.1.val ≤ i.val → (y.2.1 i).val = 0 ∧ (y.2.2 i).val = 0) ∧
  ∀ i j : Fin l, i ≤ j → j.val < y.1.val →
    slot (y.2.1 i) (y.2.2 i) ≤ slot (y.2.1 j) (y.2.2 j)

def count (y : Source l a) (j r : Fin a) :=
  #{i : Fin l | i.val < y.1.val ∧ y.2.1 i = r ∧ y.2.2 i = j}

def counts (y : Source l a) : Counts a := fun j r => BitVec.ofNat _ (count y j r)

theorem fits (m : ℕ) (hm : 0 < m) : m < 2^bits m :=
  lt_of_lt_of_le (show m < 2*m by omega) (Nat.le_pow_clog (by decide) _)

theorem count_le (y : Source l a) (j r : Fin a) : count y j r ≤ l := by
  simpa only [Fintype.card_fin,count] using card_le_univ
    (univ.filter fun i : Fin l => i.val < y.1.val ∧ y.2.1 i = r ∧ y.2.2 i = j)

theorem counts_nat (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) (j r : Fin a) :
    (counts y j r).toNat = count y j r := by
  rw [sq] at hl
  exact Nat.mod_eq_of_lt (((count_le y j r).trans hl).trans_lt (fits _ (by positivity)))

theorem count_total (y : Source l a) : ∑ j, ∑ r, count y j r = y.1.val := by
  let f := fun i : Fin l => (y.2.2 i,y.2.1 i)
  let s := univ.filter (fun i : Fin l => i.val < y.1.val)
  have he : ∑ j, ∑ r, count y j r = ∑ p : Fin a × Fin a, #{i ∈ s | f i = p} := by
    rw [Fintype.sum_prod_type]
    simp only [s,f,count,filter_filter,Prod.mk.injEq,and_comm]
  rw [he,sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  have hcard : s.card = y.1.val := by
    apply Eq.trans (b:= (univ : Finset (Fin y.1.val)).card)
    · exact Finset.card_bij' (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin y.1.val))
        (fun j _ => (⟨j.val,by have := j.isLt; omega⟩ : Fin l))
        (fun _ _ => mem_univ _) (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
    simp
  exact hcard

end FourierSchur.TensorRows

end
end

-- Tensor Rows Lookup
section

/-! Section 8. Prefix endpoints of an ordered stream with an inert last
symbol. Two stable predecessor joins convert between the stream and
the array of multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion RoutingRecord Finset
variable {l m w : ℕ}

abbrev Stream (l m : ℕ) := Fin l → Fin (m+1)
abbrev Tape (n w : ℕ) := Fin n → Word w

def cut (x : Stream l m) (r : ℕ) := #{i | (x i).val < r}
def freq (x : Stream l m) (r : Fin m) := #{i | x i = r.castSucc}

theorem cut_le (x : Stream l m) (r : ℕ) : cut x r ≤ l := by
  simpa only [Fintype.card_fin,cut] using card_le_univ (univ.filter fun i => (x i).val < r)

theorem cut_zero (x : Stream l m) : cut x 0 = 0 := by simp [cut]

theorem cut_add (x : Stream l m) (r : Fin m) : cut x r.val + freq x r = cut x (r.val+1) := by
  have hd : Disjoint (univ.filter fun i => (x i).val < r.val)
      (univ.filter fun i => x i = r.castSucc) := by
    rw [disjoint_left]
    intro i hi hj
    have h := (mem_filter.mp hi).2
    rw [(mem_filter.mp hj).2] at h
    exact lt_irrefl _ h
  rw [cut,freq,← card_union_of_disjoint hd,cut]
  congr 1
  ext i
  simp only [mem_union,mem_filter,mem_univ,true_and,Fin.ext_iff,Fin.val_castSucc]
  omega

theorem cut_mono (x : Stream l m) : Monotone (cut x) := by
  intro i j h
  refine card_le_card ?_
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hu).2 h⟩

theorem cut_iff {x : Stream l m} (hx : Monotone x) (i : Fin l) (j : Fin (m+1)) :
    cut x j.val ≤ i.val ↔ j ≤ x i := by
  constructor
  · intro h
    by_contra! he
    have hh : Iic i ⊆ univ.filter (fun u => (x u).val < j.val) := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,(hx (mem_Iic.mp hu)).trans_lt he⟩
    exact (Nat.not_succ_le_self i.val) ((Fin.card_Iic i).symm.le.trans ((card_le_card hh).trans h))
  · intro h
    have hh : univ.filter (fun u => (x u).val < j.val) ⊆ Iio i := by
      intro u hu
      exact mem_Iio.mpr (lt_of_not_ge fun hi =>
        (show x u < j from (mem_filter.mp hu).2).not_ge (h.trans (hx hi)))
    exact (card_le_card hh).trans (Fin.card_Iio i).le

def num (w i : ℕ) : Word w := (BitVec.ofNat w i).toFin

theorem num_val {i : ℕ} (hi : i < 2^w) : (num w i).val = i := Nat.mod_eq_of_lt hi

theorem num_le {i j : ℕ} (hi : i < 2^w) (hj : j < 2^w) :
    num w i ≤ num w j ↔ i ≤ j := by rw [Fin.le_def,num_val hi,num_val hj]

def updates (w : ℕ) (x : Stream l m) : Updates w w (l+1) :=
  Fin.cons (num w 0,num w 0) (fun i => (num w (x i).val,num w (i.val+1)))

def ask (w n : ℕ) : Queries w n := fun i => num w i.val

def ends (w : ℕ) (x : Stream l m) : Tape m w :=
  fun j => num w (cut x (j.val+1))

theorem collect {x : Stream l m} (hx : Monotone x) (hm : m < 2^w) :
    lookup (updates w x) (ask w m) = ends w x := by
  funext j
  have h₀ : (updates w x 0).1 ≤ ask w m j := by
    simp only [updates,Fin.cons_zero,ask]
    exact (num_le (by positivity) (j.isLt.trans hm)).mpr (Nat.zero_le _)
  have he (i : Fin l) : (updates w x i.succ).1 ≤ ask w m j ↔ (x i).val ≤ j.val := by
    simp only [updates,Fin.cons_succ,ask]
    exact num_le ((Nat.le_of_lt_succ (x i).isLt).trans_lt hm) (j.isLt.trans hm)
  obtain ⟨r,hr,hout,hmax⟩ := lookup_spec (updates w x) _ _ ⟨_,h₀⟩
  have hu (i : Fin l) (hi : (x i).val < j.val+1) : i.succ ≤ r := by
    rcases hmax i.succ ((he i).mpr (Nat.le_of_lt_succ hi)) with h|h
    · by_contra! hu
      apply h.not_ge
      cases r using Fin.cases with
      | zero =>
        simp only [updates,Fin.cons_succ,Fin.cons_zero]
        exact (num_le (by positivity) ((Nat.le_of_lt_succ (x i).isLt).trans_lt hm)).mpr
          (Nat.zero_le _)
      | succ t =>
        simp only [updates,Fin.cons_succ]
        exact (num_le ((Nat.le_of_lt_succ (x t).isLt).trans_lt hm)
          ((Nat.le_of_lt_succ (x i).isLt).trans_lt hm)).mpr (hx (Fin.succ_lt_succ_iff.mp hu).le)
    · exact h.2
  rw [hout,ends]
  cases r using Fin.cases with
  | zero =>
    have hg : cut x (j.val+1) = 0 := by
      rw [cut,card_eq_zero,filter_eq_empty_iff]
      exact fun i _ hi => (Fin.succ_pos i).not_ge (hu i hi)
    simp [updates,hg]
  | succ t =>
    have hh : univ.filter (fun i => (x i).val < j.val+1) = Iic t := by
      ext i
      rw [mem_filter,mem_Iic]
      exact ⟨fun h => Fin.succ_le_succ_iff.mp (hu i h.2),fun h =>
        ⟨mem_univ _,Nat.lt_succ_of_le ((show (x i).val ≤ (x t).val from hx h).trans ((he t).mp hr))⟩⟩
    rw [cut,hh,Fin.card_Iic,updates,Fin.cons_succ]

def starts (w : ℕ) (x : Stream l m) : Tape (m+1) w := fun j => num w (cut x j.val)

def boundaries (w : ℕ) (p : Tape (m+1) w) (x : Stream l m) : Updates w w (m+1) :=
  fun j => (starts w x j,p j)

theorem expand {x : Stream l m} (hx : Monotone x) (hl : l < 2^w) (p : Tape (m+1) w) :
    lookup (boundaries w p x) (ask w l) = p ∘ x := by
  funext i
  let u := boundaries w p x
  have ok (j : Fin (m+1)) : (u j).1 ≤ ask w l i ↔ j ≤ x i :=
    (num_le ((cut_le x _).trans_lt hl) (i.isLt.trans hl)).trans (cut_iff hx i j)
  have he := (ok _).mpr (le_refl (x i))
  obtain ⟨j,hj,hout,hm⟩ := lookup_spec u _ _ ⟨_,he⟩
  have hle := (ok j).mp hj
  have hk : (u j).1 ≤ (u (x i)).1 :=
    (num_le ((cut_le x _).trans_lt hl) ((cut_le x _).trans_lt hl)).mpr (cut_mono x hle)
  have hje := le_antisymm hle ((hm _ he).elim (fun h => (h.not_ge hk).elim) And.right)
  subst j
  exact hout

end FourierSchur.TensorRows

end
end

-- Sign Complete
section

/-! # The physical height-to-width conversion at every capacity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignComplete
open SignRoom Model GateBounds

def cost (n : ℕ) := 200000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3

theorem circuits (n : ℕ) : Pair (FourierCode.code n) (cost n) := by
  obtain ⟨a,ha,A,B,hl,hA,hB⟩ :=
    compose (E := FourierCode.code n) (SignSort.pre n) (SignPost.post n)
  have h : SignSort.preCost n + SignPost.cost n ≤ cost n := by
    apply (Nat.add_le_add_left (SignPost.cost_le n) _).trans
    unfold SignSort.preCost cost
    exact le_of_eq (by ring)
  exact ⟨a,ha.trans h,A,B,hl.trans h,hA,hB⟩

theorem height {n w : ℕ} {g ε : ℝ} (h : (narrow Main.data n w).has g ε) :
    (short Main.data n w).both (g + cost n) ε :=
  transfer (D := Main.data) (circuits n) h

end FourierSchur.SignComplete

end
end

-- Label Rank Forward
section

/-! # Physical equivalence between the cell letters and the alphabet with ranks

The circuit count includes both deterministic sweeps for uncomputation
and the register transfer. All ancillary registers finish in zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord PhysicalRouting
variable {n d : ℕ}
open LabelRankCost (mass mass_ge scan_bound budget_eq small logpos)

theorem forward (n d : ℕ) (hn : 2 ≤ n) (_hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x)) (budget n d) := by
  have hs := (From.self (fun x : Fin n → Fin d => x)).pair (rank_cost n d)
  refine (hs.trans (alphabet_cost n d hn)).weaken ?_
  rw [budget_eq]
  have hm := mass_ge d hn
  have h := scan_bound hn d
  unfold rankCost
  omega

theorem physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x))
      (400*budget n d) := by
  refine realize (forward n d hn hd) (backward n d hn hd) _ ?_
  have hz : width Bool = 1 := rfl
  have hw : width (Fin d) = Nat.clog 2 d := rfl
  simp only [width_product,width_function,Fintype.card_fin,SortedJoin.width_word,hz,hw]
  have ha := logpos hn
  have hm₁ := small (d:=d) (m:=n) (k:=1) (x:=Nat.clog 2 d) hn (by omega) (by omega)
  have hm₂ := small (d:=d) (m:=min n d) (k:=1) (x:=1+Nat.clog 2 d) hn (by omega) (by omega)
  have hm₃ := small (d:=d) (m:=n) (k:=1) (x:=Nat.clog 2 (n+1)) hn (by omega) (by omega)
  rw [budget_eq]
  omega

theorem occupied (x : Fin n → Fin d) (j : Fin (min n d)) :
    (alphabet x j).1 = true ↔ j.val < (letters x).card := by
  by_cases h : j.val < (letters x).card
  · rw [alphabet_used x j h]
    exact iff_of_true rfl h
  rw [alphabet_unused x j (le_of_not_gt h)]
  exact iff_of_false (by simp) h

theorem strict_alphabet (x : Fin n → Fin d) (i j : Fin (min n d))
    (h : i < j) (hj : (alphabet x j).1 = true) : (alphabet x i).2 < (alphabet x j).2 := by
  have hv := (occupied x j).mp hj
  have hi := lt_trans (show i.val < j.val from h) hv
  rw [alphabet_used x i hi,alphabet_used x j hv]
  exact ((letters x).orderEmbOfFin rfl).strictMono
    (show (⟨i.val,hi⟩ : Fin (letters x).card) < ⟨j.val,hv⟩ from h)

theorem budget_linear (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    budget n d ≤ 200000000 * (n*Nat.clog 2 d) * (Nat.clog 2 (n+1))^4 := by
  let a := Nat.clog 2 (n+1)
  let b := Nat.clog 2 d
  have ha : 0 < a := logpos hn
  have hb : 0 < b := Nat.clog_pos (by decide) hd
  have he : a+b ≤ 2*a*b := by
    have h₁ : a ≤ a*b := Nat.le_mul_of_pos_right a hb
    have h₂ : b ≤ a*b := Nat.le_mul_of_pos_left b ha
    rw [mul_assoc]
    omega
  calc
    _ ≤ 100000000*n*(2*a*b)*a^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = 200000000*(n*b)*a^4 := by ring

theorem physical_linear (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x))
      (80000000000 * (n*Nat.clog 2 d) * (Nat.clog 2 (n+1))^4) := by
  obtain ⟨u,hu,c,hc,hc',e⟩ := physical n d hn hd
  have h : 400*budget n d ≤ 80000000000 * (n*Nat.clog 2 d) * (Nat.clog 2 (n+1))^4 := by
    refine (Nat.mul_le_mul_left 400 (budget_linear n d hn hd)).trans ?_
    exact le_of_eq (by ring)
  exact ⟨u,hu.trans h,c,hc.trans h,hc'.trans h,e⟩

end FourierSchur.LabelRank

end
end

-- Pulse Sparse Cost
section

/-!
# Boolean circuits for the sparse table operations in Appendix H.1

The bounds count fan-in-two gates. Neither the universe of addresses nor
the set of possible mode words is enumerated in these circuits.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.PulseSparse

variable {p b m K r s t : ℕ}
variable {X A B : Type} [Encoding A] [Encoding B] {u : X → A}

theorem constant (u : X → A) (v : B) : From u (fun _ => v) 2 :=
  ⟨_,HasCost.const _ v,fun _ => rfl⟩

theorem mux {flag : X → Bool} {a d : X → B} (h : From u flag r)
    (hx : From u a s) (hy : From u d t) :
    From u (fun x => if flag x then a x else d x) (r+(s+t)+width B*3) :=
  (h.pair (hx.pair hy)).map (RoutingCircuit.select B)

theorem cmp {a d : X → Word p} (ha : From u a s) (hd : From u d t) :
    From u (fun x => decide (d x < a x)) (s+t+(4*p+5)) := by
  have h := fin_compare (2^p)
  rw [Nat.clog_pow 2 p (by decide)] at h
  exact (ha.pair hd).map (show HasCost _ _ from h)

theorem row_width (p b : ℕ) : width (Row p b) = p+1+b := by
  rw [width_product,SortedJoin.width_word,SortedJoin.width_word]

theorem sort_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) sort (SortedJoin.sortNodes p b m) := by
  refine (SortedJoin.sort_cost p b m).trans (t := 0) ?_
  apply From.wires
  intro i
  let j : Fin (count m) := ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩
  have h := (From.self (fun x : Table p b m => result x)).fst.get j
  have r := (((h.map (unpack_cost _)).map (asPair _ _)).snd).map (asPair _ _)
  exact r.fst.pair ((r.snd.map (asPair _ _)).snd)

def rowCost (p b : ℕ) := 10*(p+1+b)+12

theorem clean_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) clean (m*rowCost p b) := by
  apply From.tab
  intro i
  let u := fun x : Table p b m => x
  have a := (From.self u).get i
  have f : From u (fun x => fresh x i) (4*(p+1)+5) := by
    by_cases hi : i.val = 0
    · simp only [fresh,dif_pos hi]
      exact (constant u true).weaken (by omega)
    · simp only [fresh,dif_neg hi]
      simpa only [Nat.zero_add] using cmp a.fst (((From.self u).get ⟨i.val-1,by omega⟩).fst)
  have h := mux f a (constant u (blank p b))
  rw [row_width] at h
  exact h.weaken (by unfold rowCost; omega)

theorem drop_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) dropZero (m*rowCost p b) := by
  apply From.tab
  intro i
  let u := fun x : Table p b m => x
  have a := (From.self u).get i
  have f := cmp a.snd (constant u (0 : Word b))
  have h := mux f a (constant u (blank p b))
  rw [row_width] at h
  exact h.weaken (by unfold rowCost; omega)

def codeQ (q : Requests p K) (i : Fin K) := addr (q i)

theorem join_cost (p b m K : ℕ) :
    From (fun x : Table p b m × Requests p K => (x.1,codeQ x.2))
      (fun x => join x.1 x.2) (K*2) := by
  let u := fun x : Table p b m × Requests p K => (x.1,codeQ x.2)
  have h : From u (fun x => seeds x.2 b) (K*2) := by
    apply From.tab
    intro i
    exact ((From.self u).snd.get i).pair (constant u (0 : Word b))
  exact (SparseLookup.append (From.self u).fst h).weaken (by omega)

def expandCost (p b m K : ℕ) :=
  K*2 + SortedJoin.sortNodes p b (m+K) + (m+K)*rowCost p b + SortedJoin.sortNodes p b (m+K)

theorem expand_cost (p b m K : ℕ) :
    From (fun x : Table p b m × Requests p K => (x.1,codeQ x.2))
      (fun x => expand x.1 x.2) (expandCost p b m K) := by
  have h := (join_cost p b m K).trans
    ((sort_cost p b (m+K)).restrict (fun x : Table p b m × Requests p K => join x.1 x.2))
  have h' := h.trans ((clean_cost p b (m+K)).restrict (fun x : Table p b m × Requests p K => sort (join x.1 x.2)))
  exact h'.trans ((sort_cost p b (m+K)).restrict (fun x : Table p b m × Requests p K => clean (sort (join x.1 x.2))))

def compressCost (p b m : ℕ) := m*rowCost p b + SortedJoin.sortNodes p b m

theorem compress_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) compress (compressCost p b m) :=
  (drop_cost p b m).trans ((sort_cost p b m).restrict dropZero)

theorem clip_cost (p b m K : ℕ) :
    From (fun x : Table p b (m+K) => x) (clip (m := m) (K := K)) 0 := by
  apply From.wires
  intro i
  exact (From.self _).get (Fin.castAdd K i)

theorem overflow_cost (p b m K : ℕ) :
    From (fun x : Table p b (m+K) => x) (overflow m K) (4*(p+1)+7) := by
  let u := fun x : Table p b (m+K) => x
  by_cases hk : 0 < K
  · have h := cmp (constant u (stop p)) (((From.self u).get ⟨m,by omega⟩).fst)
    exact SparseLookup.from_eq (h.weaken (by omega)) (fun x => by rw [overflow,dif_pos hk])
  · exact SparseLookup.from_eq ((constant u false).weaken (by omega))
      (fun x => by rw [overflow,dif_neg hk])

end FourierSchur.PulseSparse

end
end

-- Small Valid Chunk
section

/-! A.7. One table lookup checks a whole pair of chunks. Only the result
bits need be retained between calls, not the routing history. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord SparseLookup
open scoped Classical
variable {k r m : ℕ} (c : Chunks k r m)

abbrev Reports (k m : ℕ) := Fin m → Bool × Tag (bits k)

def lookupPrice (k m : ℕ) :=
  m * (6 * bits k + 6) + (m+m)*rate (depth (bits k))

def flagPrice (k m : ℕ) :=
  lookupPrice k m + m * (24*(bits k+1))

variable {p q : Raw k → RawPath k}

theorem lookup_cost (hp : HasCost p 0) (hq : HasCost q 0)
    (hm : 0 < m) (hm' : m ≤ k) (u : Rule) (b a : Fin r) :
    HasCost (fun z => report c u (decode (p z)) (decode (q z)) b a)
      (lookupPrice k m) := by
  have h₀ : m+m ≤ 8*2^depth (bits k) := by
    have h : m ≤ 2^depth (bits k) := by
      rw [depth_eq]
      exact hm'.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    omega
  have ht : HasCost (fun z => table c u (decode (q z)) a) (m*(6*bits k + 6)) := by
    have h := HasCost.tabulate (fun i : Fin m =>
      ((update_cost (bits k) u).comp ((decode_cost (c a i)).comp hq)).pair
        (HasCost.const (Raw k) (stamp (c a i))))
    simp only [Fintype.card_fin,Nat.zero_add,Nat.add_assoc] at h
    exact h
  have hx : HasCost (fun z => query c (decode (p z)) b) 0 := by
    have h := HasCost.tabulate (fun i : Fin m =>
      (key_cost (bits k)).comp ((decode_cost (c b i)).comp hp))
    simp only [Nat.add_zero,Nat.mul_zero] at h
    exact h
  have h := (fetch_cost _ _ _ hm h₀).comp (ht.pair hx)
  simp only [Nat.add_zero] at h
  exact h

theorem flag_cost (hp : HasCost p 0) (hq : HasCost q 0)
    (hm : 0 < m) (hm' : m ≤ k) (u : Rule) (b a : Fin r) :
    HasCost (fun z => result c u (decode (p z)) (decode (q z)) b a)
      (flagPrice k m) := by
  have h := HasCost.tabulate (fun i : Fin m => (accept_cost u (stamp (c b i))).comp
    ((((decode_cost (c b i)).comp hp).comp (HasCost.fst (Raw k) (Reports k m))).pair
      ((HasCost.snd (Raw k) (Reports k m)).get i)))
  simp only [Fintype.card_fin,Nat.zero_add] at h
  exact (lookup_cost c hp hq hm hm' u b a).bind h

end FourierSchur.SmallValid

end
end

-- Small Valid Fold
section

/-! A.7. A linear number of Boolean gates combines a batch of answers
even when all entries of the rectangular padded batch are used. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit
open scoped Classical
variable {A I : Type} [Encoding A] {s r m : ℕ}

def reduce (b : Bool) (S : Finset I) (f : I → Bool) : Bool :=
  if b then decide (∀ i ∈ S, f i = true) else decide (∃ i ∈ S, f i = true)

theorem reduce_insert (b : Bool) (i : I) (S : Finset I) (f : I → Bool) :
    reduce b (insert i S) f =
    (if b then (· && ·) else (· || ·)) (f i) (reduce b S f) := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [reduce]

theorem reduce_cost {f : I → A → Bool} (hf : ∀ i, HasCost (f i) s) (b : Bool)
    (S : Finset I) :
    HasCost (fun a => reduce b S (fun i => f i a)) (S.card*(s+1)+2) := by
  induction S using Finset.induction_on with
  | empty =>
    cases b
    · simpa [reduce] using HasCost.const A false
    · simpa [reduce] using HasCost.const A true
  | @insert i S hi ih =>
    simp only [reduce_insert,Finset.card_insert_of_notMem hi]
    exact ((HasCost.binary _).comp ((hf i).pair ih)).mono (by rw [Nat.add_mul]; omega)

def combine (u : Rule) (f : Fin r → Fin m → Bool) : Bool :=
  decide (∀ i, Comb u (fun j => f j i))

theorem combine_cost (u : Rule) (r m : ℕ) :
    HasCost (combine (r:=r) (m:=m) u) (m*(r+3)+2) := by
  let b := match u with
    | .unique => true
    | _ => false
  have hc (i : Fin m) : HasCost
      (fun v : Fin r → Fin m → Bool => decide (Comb u (fun j => v j i))) (r+2) := by
    have h := reduce_cost (fun j : Fin r =>
      ((HasCost.id (Fin r → Fin m → Bool)).get j).get i) b Finset.univ
    simp only [Finset.card_univ,Fintype.card_fin,Nat.zero_add,Nat.mul_one] at h
    convert h using 1
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases u <;> simp [reduce,b,Comb]
  have h := reduce_cost hc true Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin,Nat.add_assoc] at h
  convert h using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [reduce,combine]

def checkAll (f : Fin r → Bool) := decide (∀ i, f i = true)

theorem checkAll_cost (r : ℕ) : HasCost (checkAll (r:=r)) (r+2) := by
  have h := reduce_cost (fun i : Fin r => (HasCost.id (Fin r → Bool)).get i)
    true Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin,Nat.zero_add,Nat.mul_one] at h
  convert h using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [checkAll,reduce]

end FourierSchur.SmallValid

end
end

-- Small Valid Pattern
section

/-! A.7. Two injectivity tests, four predecessor tests and one comparison
of the two sets of cells characterize the full Fourier label code. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux BitCircuit
open scoped Classical

abbrev Test := Option (Bool × Option Bool)
variable {k r m : ℕ} (c : Chunks k r m)

def mode : Test → Rule
  | none => .cover
  | some (_,none) => .unique
  | some (_,some b) => .prev b

def read (a : Bool) (z : Raw k) := if a then z.2 else z.1
def side (b : Bool) : Test → Bool
  | none => b
  | some (a,_) => a

def tests (z : Raw k) (t : Test) : Prop :=
  Pass c (mode t) (decode (read (side false t) z)) (decode (read (side true t) z))

theorem tests_one (hc : Covers c) (z : Raw k) (a : Bool) :
    (∀ o : Option Bool, tests c z (some (a,o))) ↔ Valid (decode (read a z)) := by
  constructor
  · intro h
    have hi := (pass_unique c hc _).mp (h none)
    exact ⟨hi,fun i b => (pass_prev c hc _ hi b).mp (h (some b)) i⟩
  · intro h o
    cases o with
    | none => exact (pass_unique c hc _).mpr h.1
    | some b => exact (pass_prev c hc _ h.1 b).mpr (fun i => h.2 i b)

def accepted (z : Raw k) := decide (PairValid (decode z.1) (decode z.2))

theorem tests_iff (hc : Covers c) (z : Raw k) :
    (∀ t, tests c z t) ↔ accepted z = true := by
  rw [accepted,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(tests_one c hc z false).mp (fun o => h _),
      (tests_one c hc z true).mp (fun o => h _),
      (pass_cover c hc _ _).mp (h none)⟩
  · rintro ⟨hx,hy,he⟩ (_|⟨a,o⟩)
    · exact (pass_cover c hc _ _).mpr he
    · apply (tests_one c hc z a).mpr _ o
      cases a
      · exact hx
      · exact hy

theorem accepted_iff (z : Raw k) :
    accepted z = true ↔ ∃ L : FourierLabel k, code (label L) = code z := by
  rw [accepted,decide_eq_true_eq,raw_valid]
  exact exists_congr (fun _ => eq_comm)

def groups (r : ℕ) : Fin (7*r) ≃ Test × Fin r :=
  Fintype.equivOfCardEq (by simp [Test])

end FourierSchur.SmallValid

end
end

-- Small Valid Size
section

/-! A.7. The number of chunks absorbs the logarithmic workspace cost
of one sorting network. A short final chunk repeats the last cell. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallValid
variable {k : ℕ}

def blocks (k : ℕ) := (bits k + 1)^3
def spanSize (k : ℕ) := (k-1) / blocks k + 1

theorem blocks_pos (k : ℕ) : 0 < blocks k := by unfold blocks; positivity
theorem span_pos (k : ℕ) : 0 < spanSize k := Nat.succ_pos _
theorem span_le (h : 0 < k) : spanSize k ≤ k := by
  unfold spanSize
  have := Nat.div_le_self (k-1) (blocks k)
  omega

theorem fits (k : ℕ) : k ≤ blocks k * spanSize k := by
  have h := (Nat.div_lt_iff_lt_mul (blocks_pos k)).mp
    (Nat.lt_succ_self ((k-1)/blocks k))
  rw [Nat.mul_comm] at h
  change k-1 < blocks k * spanSize k at h
  omega

theorem total (k : ℕ) : blocks k * spanSize k ≤ k + blocks k := by
  rw [spanSize,Nat.mul_add,Nat.mul_one,Nat.mul_comm]
  have := Nat.div_mul_le_self (k-1) (blocks k)
  omega

def chunks (h : 0 < k) : Chunks k (blocks k) (spanSize k) :=
  fun a j => ⟨min (j.val + spanSize k * a.val) (k-1),
    (min_le_right ..).trans_lt (by omega)⟩

theorem covering (h : 0 < k) : Covers (chunks h) := by
  intro i
  have ha := (Nat.div_lt_iff_lt_mul (span_pos k)).mpr (i.isLt.trans_le (fits k))
  refine ⟨⟨_,ha⟩,⟨_,Nat.mod_lt i.val (span_pos k)⟩,Fin.ext ?_⟩
  change min (i.val % spanSize k + spanSize k * (i.val / spanSize k)) (k-1) = i.val
  rw [Nat.mod_add_div,min_eq_left (by omega)]

end FourierSchur.SmallValid

end
end

-- Sparse Fisher
section

/-! # Lemma 4.3. Reversible product of Fisher–Yates transpositions

Both Boolean circuits work simultaneously on all allowed parameter values.
The physical circuit clears the digit register, all table entries, and
all comparison bits. Only the permutation image list remains.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.PhysicalRouting
namespace FourierSchur.SparseFisher

variable {X : Type} {w : ℕ}

def budget (w : ℕ) := 100000000 * 2^w * (w+1)^5

theorem forward_bound (w : ℕ) : SparseForward.charge w w ≤ budget w := by
  unfold SparseForward.charge SparseLookup.rate budget
  have h : (w+1)^4 ≤ (w+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu := Nat.mul_le_mul_left (2^w) h
  nlinarith only [hu,Nat.zero_le (2^w*(w+1)^5)]

theorem inverse_bound (w : ℕ) : SparseInverse.charge w w ≤ budget w := by
  unfold SparseInverse.charge SparseLookup.rate budget
  nlinarith only [Nat.zero_le (2^w*(w+1)^5)]

theorem forward (t : X → Word w → Word w) :
    From t (fun x i => block (t x) 0 (2^w) i) (budget w) :=
  (SparseForward.forward t).weaken (forward_bound w)

theorem inverse (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    From (fun x i => block (t x) 0 (2^w) i) t (budget w) :=
  (SparseInverse.inverse t ht).weaken (inverse_bound w)

theorem register_width (w : ℕ) : width (Word w → Word w) = 2^w*w := by
  rw [width_function,SortedJoin.width_word]
  simp [Word]

theorem physical (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    Reversible t (fun x i => block (t x) 0 (2^w) i) (384*budget w + 2*(2^w*w)) := by
  refine realize (forward t) (inverse t ht) _ ?_
  rw [register_width]
  omega

theorem padded_bound (n : ℕ) (hn : 0 < n) :
    let w := Nat.clog 2 n
    384*budget w + 2*(2^w*w) ≤ 77000000000*n*(w+1)^5 := by
  intro w
  have h : 2^w ≤ 2*n := by
    by_cases hn' : 1 < n
    · have h' := Primitives.width_clog_lt n hn'
      rw [Primitives.width_pow] at h'
      exact h'.le
    · simp [w,show n = 1 by omega]
  have hp : w ≤ (w+1)^5 := (Nat.le_succ w).trans (Nat.le_self_pow (by decide) _)
  have h₁ := Nat.mul_le_mul h hp
  have h₂ := Nat.mul_le_mul_right ((w+1)^5) h
  unfold budget
  nlinarith only [h₁,h₂,Nat.zero_le (n*(w+1)^5)]

theorem padded (n : ℕ) (hn : 0 < n) (t : X → Word (Nat.clog 2 n) → Word (Nat.clog 2 n))
    (ht : ∀ x, Valid (t x)) :
    Reversible t (fun x i => block (t x) 0 (2^(Nat.clog 2 n)) i)
      (77000000000*n*(Nat.clog 2 n+1)^5) := by
  refine realize (forward t) (inverse t ht) _ ?_
  rw [register_width]
  exact le_trans (by omega) (padded_bound n hn)

end FourierSchur.SparseFisher

end
end

-- Design Local Net
section

/-! # Lemma 7.3. An even net at moment order t on a short interval -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model (UnitaryOn difference)
open DesignWalk (rep asMatrix EvenNet)
variable {I : Type*} {b t K : ℕ}

theorem inverse (S : I → UnitaryOn 2) (hinv : ∀ i, ∃ j, S j = (S i)⁻¹) (b : ℕ) :
    DesignWalk.InverseClosed (letter S b) := by
  rintro ⟨q,i⟩
  obtain ⟨j,hj⟩ := hinv i
  exact ⟨(q,j),by simp only [letter,hj,map_inv]⟩

theorem local_net (S : I → UnitaryOn 2) (hb : 2 ≤ b) (ht : 1 ≤ t)
    (h : EvenCover S K (tolerance b t)) :
    EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom)
      (letter S b) (256^b*K+1) := by
  intro U
  obtain ⟨c,hc,V,z,hz,he,hd⟩ := lift_even S hb (tolerance_pos b ht).le h U
  let W := (c.map (fun p => letter S b p.1 * letter S b p.2)).prod
  refine ⟨c,hc.trans (Nat.le_succ _),?_⟩
  intro x
  change ‖rep t _ (asMatrix b U) x - rep t _ (asMatrix b W) x‖ ≤ ‖x‖ / 4
  rw [← DesignWalk.rep_phase t U V z hz he]
  refine (DesignWalk.rep_lipschitz t V W x).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2*t)) (norm_nonneg x)).trans ?_
  rw [tolerance_error b ht]
  exact le_of_eq (by ring)

theorem net (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t →
      ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ C*(256:ℝ)^(7*b)*(t:ℝ)^6 ∧
        EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom) (letter S b) K := by
  obtain ⟨C,hC,h⟩ := DesignSK.cover S hdet hinv hdense
  refine ⟨C*8^6+1,by positivity,?_⟩
  intro b t hb ht
  obtain ⟨K,hK,hS⟩ := h _ (tolerance_pos b ht) (tolerance_le b ht)
  exact ⟨_,Nat.succ_pos _,word_cost hK ht,local_net S hb ht hS⟩

/-- For fixed r, the word length on any interval of at most r times the
binary length of t is bounded by a polynomial in t. Each step is a pair
of adjacent-gate choices and both factors retain their edge labels. -/
theorem short_net (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → b ≤ r*Nat.clog 2 (t+1) →
      ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ C*(t:ℝ)^(56*r+6) ∧
        EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom) (letter S b) K := by
  obtain ⟨C,hC,h⟩ := net S hdet hinv hdense
  refine ⟨C*2^(56*r),by positivity,?_⟩
  intro b t hb ht hr
  obtain ⟨K,hK,hL,hS⟩ := h b t hb ht
  exact ⟨K,hK,hL.trans (polynomial_cost hr ht hC.le),hS⟩

theorem fixed_qubit (b t : ℕ) :
    DesignWalk.fixed ((rep t (2^b)).comp (asMatrix b).toMonoidHom) =
      DesignWalk.fixed (rep t (2^b)) := by
  ext x
  constructor
  · intro h V
    obtain ⟨U,rfl⟩ := (asMatrix b).surjective V
    exact h U
  · exact fun h U => h (asMatrix b U)

theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M N : Submodule ℂ E} [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (h : M = N) : M.starProjection = N.starProjection := by
  subst N
  rfl

/-- Uniform comparison constant on all short intervals, including a free
second endpoint y for the lower spectral edge of the walk. -/
theorem comparison [Fintype I] (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → b ≤ r*Nat.clog 2 (t+1) →
      ∀ x y : DesignWalk.Space t (2^b),
        ‖x - (DesignWalk.fixed (rep t (2^b))).starProjection x‖^2 ≤
          C*(t:ℝ)^(112*r+12) * ∑ i, ‖rep t _ (asMatrix b (letter S b i)) x - y‖^2 := by
  obtain ⟨C,hC,h⟩ := short_net S hdet hinv hdense r
  refine ⟨16*C^2,by positivity,?_⟩
  intro b t hb ht hr x y
  obtain ⟨K,_,hK,hw⟩ := h b t hb ht hr
  have e := DesignWalk.compare_even _ _ hw (inverse S hinv b) x y
  rw [projection_eq (fixed_qubit b t)] at e
  apply e.trans
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2
  refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 16)).trans (le_of_eq ?_)
  rw [mul_pow,← pow_mul,show (56*r+6)*2 = 112*r+12 by omega,mul_assoc]

end FourierSchur.DesignLocal

end
end

-- Effective Library Bits
section

/-!
# Typed binary data on the polynomial-time TM2 interface

A product escapes each symbol of its first field by a zero bit. A comma
then separates it from the second field. Both projections therefore
work also for nested tuples and embedded tape delimiters.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.EffectiveLibraryBits
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

class Data (α : Type) where
  code : α → Tape

export Data (code)

def size {α : Type} [Data α] (a : α) := (code a).length

def tag (a : Γ') : Tape := [.bit false,a]
def pack (x y : Tape) : Tape := x.flatMap tag ++ Γ'.comma :: y

instance : Data Bool := ⟨fun b => [.bit b]⟩
instance : Data (List Bool) := ⟨fun xs => xs.map Γ'.bit⟩
instance : Data Tape := ⟨id⟩
instance : Data ℕ := ⟨fun n => code (encodeNat n)⟩
instance : Data ℤ := ⟨fun z => Γ'.bit (decide (z < 0)) :: code z.natAbs⟩
instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨fun a => pack (code a.1) (code a.2)⟩

variable {α β γ : Type} [Data α] [Data β] [Data γ]

theorem size_pair (a : α) (b : β) : size (a,b) = 2*size a + 1 + size b := by
  have ht (xs : Tape) : (xs.flatMap tag).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih]; simp [tag]; omega
  change (pack (code a) (code b)).length = _
  rw [pack,List.length_append,List.length_cons,ht]; unfold size; omega

theorem size_bool (b : Bool) : size b = 1 := by rfl
theorem size_list (l : List Bool) : size l = l.length := by exact List.length_map _

def Fast (f : α → β) : Prop :=
  Writes size code (fun a => code (f a))

theorem fast_id : Fast (fun a : α => a) := by
  exact Poly.apply poly_id (Q := X) (fun a => by rw [eval_X]; exact le_rfl)

theorem fast_const (v : β) : Fast (fun _ : α => v) := by
  exact Poly.apply (Poly.const (code v)) (Q := X) (fun a => by rw [eval_X]; exact le_rfl)

theorem Fast.apply {ι : Type} {w : ι → ℕ} {x : ι → Tape} {u : ι → α}
    {f : α → β} (hf : Fast f) (h : Writes w x (fun i => code (u i))) :
    Writes w x (fun i => code (f (u i))) := by
  obtain ⟨Q,hQ⟩ := h.output_bound
  exact h.trans (Writes.reindex hf u Q hQ)

theorem Fast.comp {f : α → β} {g : β → γ} (hg : Fast g) (hf : Fast f) :
    Fast (fun a => g (f a)) := by
  exact hg.apply hf

def field (second : Bool) : Reader (Option Bool) where
  initial := some false
  next s c := match s with
    | none => none
    | some true => some false
    | some false => if c = .comma then none else some true
  emit s c := match s with
    | none => if second then [c] else []
    | some false => []
    | some true => if second then [] else [c]
  finish _ := []

theorem field_pack (b : Bool) (x y : Tape) :
    read (field b) (pack x y) = if b then y else x := by
  have he (t : Tape) : scan (field b) none t = if b then t else [] := by
    induction t with
    | nil => cases b <;> rfl
    | cons a t ih =>
      cases b
      · exact ih
      · exact congrArg (List.cons a) ih
  induction x with
  | nil => exact he y
  | cons a x ih =>
    cases b
    · exact congrArg (List.cons a) ih
    · exact ih

theorem Fast.pair {f : α → β} {g : α → γ} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => (f a,g a)) := by
  have ht := Writes.then_apply hf (poly_flatMap tag)
  have hs := Writes.then_apply hf (Poly.const [.comma])
  exact ht.append (hs.append hg)

theorem Fast.fst {f : α → β × γ} (hf : Fast f) : Fast (fun a => (f a).1) := by
  have h := Writes.then_apply hf (poly_read (field false))
  have he (a : α) : read (field false) (code (f a)) = code (f a).1 :=
    field_pack false _ _
  simp only [he] at h
  exact h

theorem Fast.snd {f : α → β × γ} (hf : Fast f) : Fast (fun a => (f a).2) := by
  have h := Writes.then_apply hf (poly_read (field true))
  have he (a : α) : read (field true) (code (f a)) = code (f a).2 :=
    field_pack true _ _
  simp only [he] at h
  exact h

def keep (b : Bool) : Reader (Option Bool) where
  initial := none
  next s a := some (s.getD (decide (a = .bit b)))
  emit s a := if s = some true then [a] else []
  finish _ := []

theorem keep_if (b t : Bool) (x : Tape) :
    read (keep b) (.bit t :: x) = if t = b then x else [] := by
  have he (u : Bool) (x : Tape) : scan (keep b) (some u) x = if u then x else [] := by
    induction x with
    | nil => cases u <;> rfl
    | cons a xs ih =>
      cases u
      · exact ih
      · exact congrArg (List.cons a) ih
  cases b <;> cases t <;> first | exact he true x | exact he false x

theorem Fast.branch {p : α → Bool} {f g : α → β}
    (hp : Fast p) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by
  have hy := (Writes.append hp hf).then_apply (poly_read (keep true))
  have hn := (Writes.append hp hg).then_apply (poly_read (keep false))
  have hs := hy.append hn
  have he : (fun a => code (if p a then f a else g a)) =
      (fun a => read (keep true) (code (p a) ++ code (f a)) ++
        read (keep false) (code (p a) ++ code (g a))) := by
    funext a
    change _ = read (keep true) (Γ'.bit (p a) :: _) ++ read (keep false) (Γ'.bit (p a) :: _)
    rw [keep_if,keep_if]; cases p a <;> simp
  unfold Fast; rw [he]; exact hs

theorem Fast.not {f : α → Bool} (hf : Fast f) : Fast (fun a => !(f a)) := by
  have he : (fun a => !(f a)) = (fun a => if f a then false else true) := by
    funext a; cases f a <;> rfl
  rw [he]; exact hf.branch (fast_const _) (fast_const _)

theorem Fast.or {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a || g a) := by
  have he : (fun a => f a || g a) = (fun a => if f a then true else g a) := by
    funext a; cases f a <;> rfl
  rw [he]; exact hf.branch (fast_const _) hg

theorem Fast.and {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a && g a) := by
  have he : (fun a => f a && g a) = (fun a => if f a then g a else false) := by
    funext a; cases f a <;> rfl
  rw [he]; exact hf.branch hg (fast_const _)

theorem Fast.xor {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a ^^ g a) := by
  have he : (fun a => f a ^^ g a) = (fun a => if f a then !g a else g a) := by
    funext a; cases f a <;> cases g a <;> rfl
  rw [he]; exact hf.branch hg.not hg

theorem Fast.append {f g : α → List Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a ++ g a) := by
  change Writes size code (fun a => (f a ++ g a).map Γ'.bit)
  simp only [List.map_append]
  exact Writes.append hf hg

theorem Fast.singleton {f : α → Bool} (hf : Fast f) :
    Fast (fun a => [f a]) := by exact hf

theorem Fast.cons {f : α → Bool} {g : α → List Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a :: g a) := by
  exact hf.singleton.append hg

def head (s : List Bool) : Bool := s.head?.getD false

def first : Reader Bool where
  initial := true
  next _ _ := false
  emit b a := if b then [a] else []
  finish b := if b then [.bit false] else []

theorem first_head (s : List Bool) : read first (code s) = code (head s) := by
  have h (x : Tape) : scan first false x = [] := by
    induction x with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases s with
  | nil => rfl
  | cons b bs => exact congrArg (List.cons (Γ'.bit b)) (h _)

theorem Fast.head {f : α → List Bool} (hf : Fast f) :
    Fast (fun a => EffectiveLibraryBits.head (f a)) := by
  have h := Writes.then_apply hf (poly_read first)
  simp only [first_head] at h
  exact h

theorem Fast.tail {f : α → List Bool} (hf : Fast f) : Fast (fun a => (f a).tail) := by
  have h := Writes.then_apply hf (poly_read EffectiveLibraryArithmetic.peel)
  have he (l : List Bool) :
      read EffectiveLibraryArithmetic.peel (code l) = code l.tail := by
    rw [EffectiveLibraryArithmetic.peel_tail]; cases l <;> rfl
  simp only [he] at h
  exact h

theorem Fast.nonempty {f : α → List Bool} (hf : Fast f) :
    Fast (fun a => !(f a).isEmpty) := by
  have h := Writes.then_apply hf (poly_read EffectiveLibrarySigned.nonemptyReader)
  have he (l : List Bool) :
      read EffectiveLibrarySigned.nonemptyReader (code l) = code (!l.isEmpty) := by
    have hw (x : Tape) : scan EffectiveLibrarySigned.nonemptyReader true x = [.bit true] := by
      induction x with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases l with
    | nil => rfl
    | cons _ _ => exact hw _
  simp only [he] at h
  exact h

/-- The loop counter is the length of an already produced bit string. -/
theorem count {f : α → List Bool} (hf : Fast f) :
    Writes (size : α → ℕ) code (fun a => unary (f a).length) := by
  have he (l : List Bool) :
      (code l).map (fun _ => Γ'.bit false) = unary l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih =>
      rw [List.length_cons,unary_succ]
      exact congrArg (List.cons _) ih
  have h := Writes.then_apply hf (poly_map (fun _ => Γ'.bit false))
  simp only [he] at h
  exact h

/-- Iteration over typed data. The intermediate tape bound ensures that
every invocation runs in polynomial time in the original input size. -/
theorem iterate {f : α → List Bool} {g : α → β} {u : β → β}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (P : Polynomial ℕ)
    (hb : ∀ a j, j ≤ (f a).length → size (u^[j] (g a)) ≤ P.eval (size a)) :
    Fast (fun a => u^[(f a).length] (g a)) := by
  classical
  obtain ⟨M,T,hM,ht⟩ := hu
  let R : Tape → Tape :=
    fun t => if h : ∃ b : β, code b = t then code (u h.choose) else []
  have hr (b : β) : R (code b) = code (u b) := by
    have h : ∃ a : β, code a = code b := ⟨b,rfl⟩
    dsimp only [R]
    rw [dif_pos h]
    have h₁ : MachineCount.Runs M (code h.choose) (code (u h.choose)) :=
      MachineCount.of_time (ht h.choose).2
    rw [h.choose_spec] at h₁
    exact MachineCount.single_valued h₁ (MachineCount.of_time (ht b).2)
  have he (j : ℕ) (b : β) : R^[j] (code b) = code (u^[j] b) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,hr,Function.iterate_succ_apply']
  have hk := count hf
  obtain ⟨Q,hQ⟩ := hk.output_bound
  have hp := hk.append ((hk.then_apply (Poly.const [.comma])).append hg)
  let N := EffectiveLibraryOutput.printer []
  have hn : ∀ i, Finite (N.tm.Γ i) := fun _ => inferInstanceAs (Finite Γ')
  apply hp.trans
  let B := Q+1+(Q*(T.comp P+4*P+5)+1)
  refine ⟨repeater M N,B + (Q + 1 + P),EffectiveLibraryLoop.finite M N hM hn,?_⟩
  intro a
  have h₁ := hQ a
  rw [unary_length] at h₁
  have h₂ : (code (g a)).length ≤ P.eval (size a) := hb a 0 (Nat.zero_le _)
  rw [eval_add]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [List.length_append,List.length_singleton,unary_length,eval_add,eval_one]
    omega
  · change Prints _ _ (code (u^[(f a).length] (g a))) _
    rw [← he]
    refine extend_time (EffectiveLibraryLoop.evaluate M N (f a).length R (code (g a))
      (P.eval (size a)) (T.eval (P.eval (size a))) ?_ ?_) (le_trans ?_ (Nat.le_add_right _ _))
    · intro j hj
      rw [he,he,Function.iterate_succ_apply']
      exact extend_time (ht _).2 (poly_mono T (hb a j hj.le))
    · intro j hj; rw [he]; exact hb a j hj
    · simp only [B,eval_add,eval_one,eval_mul,eval_comp,eval_ofNat]
      exact Nat.add_le_add (Nat.add_le_add_right h₁ _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _)

abbrev Digits := List Bool
abbrev Fold := Digits × Bool → Digits
def shift (p : Fold) (x : Digits × Digits) : Digits × Digits :=
  (x.1.tail,p (x.2,head x.1))

theorem shift_eval (p : Fold) (xs ys : Digits) :
    (shift p)^[xs.length] (xs,ys) = ([],xs.foldl (Function.curry p) ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih _

theorem shift_bound {p : Fold} (hp : ∀ (xs : Digits) (b : Bool), (p (xs,b)).length ≤ xs.length+1)
    (s : Digits × Digits) (j : ℕ) : size ((shift p)^[j] s) ≤ size s + j := by
  have step (x : Digits × Digits) : size (shift p x) ≤ size x + 1 := by
    obtain ⟨a,b⟩ := x
    have h := hp b (head a)
    simp only [shift,size_pair,size_list,List.length_tail]
    omega
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (step _).trans (Nat.succ_le_succ ih)

theorem fast_fold {p : Fold} (hp : Fast p)
    (h : ∀ (xs : Digits) (b : Bool), (p (xs,b)).length ≤ xs.length+1) :
    Fast (fun xs : Digits => xs.foldl (Function.curry p) []) := by
  have hs : Fast (shift p) := by
    have hd : Fast (fun v : Digits × Digits => v) := fast_id
    exact hd.fst.tail.pair (hp.comp (hd.snd.pair hd.fst.head))
  have hi : Fast (fun x : Digits => (x, ([] : Digits))) := fast_id.pair (fast_const _)
  have hi' := iterate (fast_id (α:=Digits)) hi hs (3*X+1) (by
    intro x j hj
    refine (shift_bound h _ _).trans ?_
    simp only [size_pair,size_list,List.length_nil,eval_add,eval_one,eval_mul,eval_X,eval_ofNat]
    omega)
  have hh := hi'.snd
  simp only [shift_eval] at hh
  exact hh

theorem fast_reverse : Fast (fun xs : Digits => xs.reverse) := by
  let p : Fold := fun x => x.2 :: x.1
  have h : Fast (fun x : Digits × Bool => x) := fast_id
  have hp : Fast p := h.snd.cons h.fst
  have he (xs ys : Digits) : xs.foldl (Function.curry p) ys = xs.reverse ++ ys := by
    induction xs generalizing ys with
    | nil => rfl
    | cons a xs ih =>
      rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]; rfl
  simpa only [he,List.append_nil] using fast_fold hp (fun _ _ => le_rfl)

/-- Prepend a low digit, dropping a redundant zero if the high part is empty. -/
def prepend (x : Digits × Bool) : Digits :=
  if x.2 || !x.1.isEmpty then x.2 :: x.1 else []

theorem fast_prepend : Fast prepend := by
  have h : Fast (fun x : Digits × Bool => x) := fast_id
  exact (h.snd.or h.fst.nonempty).branch (h.snd.cons h.fst) (fast_const [])

theorem prepend_length (xs : Digits) (b : Bool) : (prepend (xs,b)).length ≤ xs.length+1 := by
  unfold prepend
  split_ifs <;> simp

open FlipTM (value)

theorem value_cons (b : Bool) (xs : Digits) :
    value (b::xs) = 2 * value xs + b.toNat := by
  cases b <;> rfl

theorem prepend_encode (n : ℕ) (b : Bool) :
    prepend (encodeNat n,b) = encodeNat (2*n + b.toNat) := by
  have hu : ((2*n + b.toNat : ℕ) : Num) = (n : Num).bit b := by
    apply Num.toNat_injective
    rw [Num.to_of_nat,Num.bit_to_nat,Num.to_of_nat]
    cases b <;> simp [Nat.bit,two_mul]
  unfold encodeNat
  rw [hu]
  cases (n:Num) with
  | zero => cases b <;> rfl
  | pos a =>
    have hn : (encodePosNum a).isEmpty = false := by
      cases a <;> rfl
    cases b <;> simp [prepend,encodeNum,hn,Num.bit,Num.bit0,Num.bit1,encodePosNum]

theorem normalize_eq (xs : Digits) :
    xs.reverse.foldl (Function.curry prepend) [] = encodeNat (value xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,value_cons]
    exact prepend_encode _ _

theorem fast_normalize : Fast (fun xs : Digits => encodeNat (value xs)) := by
  have h := (fast_fold fast_prepend prepend_length).comp fast_reverse
  simpa only [normalize_eq] using h

end FourierSchur.EffectiveLibraryBits

end

/-! # Binary addition, borrow and comparison -/
noncomputable section
namespace FourierSchur.EffectiveLibraryCarry
open EffectiveLibraryBits
open FlipTM (value)
open Computability
open Polynomial

def digit (a b c : Bool) : Bool := a ^^ b ^^ c

def carry (sub a b c : Bool) : Bool :=
  ((if sub then !a else a) && (b || c)) || (b && c)

theorem add_step (a b c : Bool) : a.toNat + b.toNat + c.toNat =
    (digit a b c).toNat + 2 * (carry false a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sub_step (a b c : Bool) : a.toNat + 2 * (carry true a b c).toNat =
    b.toNat + c.toNat + (digit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem split_digit (a : Digits) : value a = 2 * value a.tail + (head a).toNat := by
  cases a with
  | nil => rfl
  | cons b bs => exact value_cons _ _

theorem max_value (a : Digits) : value a < 2^a.length := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    rw [value_cons,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem append_digit (a : Digits) (b : Bool) :
    value (a ++ [b]) = value a + 2^a.length * b.toNat := by
  induction a with
  | nil => cases b <;> rfl
  | cons c cs ih =>
    rw [List.cons_append,value_cons,value_cons,ih,List.length_cons,pow_succ]; ring

/-- The carry or borrow and the low n digits. -/
def process (sub : Bool) : ℕ → Digits → Digits → Bool → Bool × Digits
  | 0, _, _, c => (c,[])
  | n+1, a, b, c =>
    let d := process sub n a.tail b.tail (carry sub (head a) (head b) c)
    (d.1,digit (head a) (head b) c :: d.2)

theorem process_length (sub : Bool) (n : ℕ) (a b : Digits) (c : Bool) :
    (process sub n a b c).2.length = n := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih => simp only [process,List.length_cons,ih]

theorem add_spec (n : ℕ) (a b : Digits) (c : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value a + value b + c.toNat =
      value (process false n a b c).2 + 2^n * (process false n a b c).1.toNat := by
  induction n generalizing a b c with
  | zero =>
    have ha' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
    have hb' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
    subst a b
    cases c <;> rfl
  | succ n ih =>
    have ht := ih a.tail b.tail (carry false (head a) (head b) c)
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    simp only [process,value_cons,pow_succ]
    linarith only [ht,add_step (head a) (head b) c,split_digit a,split_digit b]

theorem sub_spec (n : ℕ) (a b : Digits) (c : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value a + 2^n * (process true n a b c).1.toNat =
      value b + c.toNat + value (process true n a b c).2 := by
  induction n generalizing a b c with
  | zero =>
    have ha' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
    have hb' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
    subst a b
    cases c <;> rfl
  | succ n ih =>
    have ht := ih a.tail b.tail (carry true (head a) (head b) c)
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    simp only [process,value_cons,pow_succ]
    linarith only [ht,sub_step (head a) (head b) c,split_digit a,split_digit b]

abbrev Work := Digits × Digits × Bool × Digits

def advance (s : Bool) (w : Work) : Work :=
  (w.1.tail,w.2.1.tail,carry s (head w.1) (head w.2.1) w.2.2.1,
    w.2.2.2 ++ [digit (head w.1) (head w.2.1) w.2.2.1])

theorem advance_fast (s : Bool) : Fast (advance s) := by
  have h : Fast (fun w : Work => w) := fast_id
  have x := h.fst.head
  have y := h.snd.fst.head
  have z := h.snd.snd.fst
  have hu := (((fast_const s).branch x.not x).and (y.or z)).or (y.and z)
  have hv := h.snd.snd.snd.append ((x.xor y).xor z).singleton
  exact h.fst.tail.pair (h.snd.fst.tail.pair (hu.pair hv))

theorem advance_bound (s : Bool) (w : Work) (n : ℕ) :
    size ((advance s)^[n] w) ≤ size w + n := by
  have h (t : Work) : size (advance s t) ≤ size t + 1 := by
    obtain ⟨a,b,c,z⟩ := t
    simp only [advance,size_pair,size_bool,size_list,List.length_append,List.length_singleton,
      List.length_tail]
    omega
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans (Nat.succ_le_succ ih)

theorem advance_spec (s : Bool) (n : ℕ) (a b : Digits) (c : Bool) (z : Digits) :
    ((advance s)^[n] (a,b,c,z)).2.2 =
    ((process s n a b c).1,z ++ (process s n a b c).2) := by
  induction n generalizing a b c z with
  | zero => simp [process]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [advance] at *
    rw [ih]
    simp only [process,List.append_assoc,List.singleton_append]

def result (s : Bool) (v : Digits × Digits) : Bool × Digits :=
  process s (v.1.length+v.2.length) v.1 v.2 false

theorem result_fast (s : Bool) : Fast (result s) := by
  have h : Fast (fun t : Digits × Digits => t) := fast_id
  have hi := h.fst.pair (h.snd.pair ((fast_const false).pair (fast_const ([] : Digits))))
  have hk := h.fst.append h.snd
  have hm := EffectiveLibraryBits.iterate hk hi (advance_fast s) (3*X+5) (by
    intro a j hj
    refine (advance_bound _ _ _).trans ?_
    obtain ⟨x,y⟩ := a
    simp only [size_pair,size_bool,size_list,List.length_nil,List.length_append,eval_add,
      eval_mul,eval_ofNat,eval_X] at hj ⊢
    omega)
  have hw := hm.snd.snd
  unfold result
  simpa only [List.length_append,advance_spec,List.nil_append,Prod.mk.eta] using hw

def plus (v : Digits × Digits) : Digits :=
  (result false v).2 ++ [(result false v).1]

def less (v : Digits × Digits) := (result true v).1

def minus (v : Digits × Digits) : Digits :=
  if less v then [] else (result true v).2

theorem plus_fast : Fast plus := by
  exact (result_fast false).snd.append (result_fast false).fst.singleton

theorem less_fast : Fast less := by exact (result_fast true).fst

theorem minus_fast : Fast minus := by
  exact less_fast.branch (fast_const []) (result_fast true).snd

theorem plus_size (a b : Digits) : (plus (a,b)).length = a.length + b.length + 1 := by
  simp only [plus,result,List.length_append,List.length_singleton,process_length]

theorem plus_value (a b : Digits) : value (plus (a,b)) = value a + value b := by
  unfold plus
  rw [append_digit]
  simpa only [result,process_length,Bool.toNat_false,add_zero] using
    (add_spec (a.length+b.length) a b false (by omega) (by omega)).symm

theorem less_eq (a b : Digits) : less (a,b) = decide (value a < value b) := by
  have h := sub_spec (a.length+b.length) a b false (by omega) (by omega)
  have hb := max_value (process true (a.length+b.length) a b false).2
  rw [process_length] at hb
  change (process true (a.length+b.length) a b false).1 = _
  cases hs : (process true (a.length+b.length) a b false).1
  · rw [hs,Bool.toNat_false,mul_zero] at h
    exact (decide_eq_false (by omega)).symm
  · rw [hs,Bool.toNat_true,Bool.toNat_false,mul_one] at h
    exact (decide_eq_true (by omega)).symm

theorem minus_value (a b : Digits) : value (minus (a,b)) = value a - value b := by
  have h := sub_spec (a.length+b.length) a b false (by omega) (by omega)
  unfold minus
  split_ifs with hs
  · rw [less_eq,decide_eq_true_iff] at hs
    rw [Nat.sub_eq_zero_of_le hs.le]; rfl
  · have hf := Bool.eq_false_iff.mpr hs
    change (process true (a.length+b.length) a b false).1 = false at hf
    rw [hf,Bool.toNat_false,mul_zero] at h
    change value (process true (a.length+b.length) a b false).2 = _
    omega

end FourierSchur.EffectiveLibraryCarry

end

end

-- TM Loop
section

/-! # Polynomial-time iteration of a partial procedure on a specified family -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.TMLoop
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryJoin
open EffectiveLibraryTime EffectiveLibraryLoop
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

variable (A B : Machine) (r : ℕ)

theorem run_steps (f : ℕ → Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f i) (f (i+1)) p)
    (hb : ∀ i ≤ r, (f i).length ≤ b) :
    steps A B (r * (p + 4*b + 5) + 1)
      (stage A B r .finish (f 0) []) (stop A B (f r)) := by
  induction r generalizing f with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact exit A B (f 0)
  | succ r ih =>
    have h₀ := hp 0 (by omega)
    have h₁ := cycle A B r h₀
    have h₂ := ih (fun i => f (i+1)) (fun i hi => hp (i+1) (by omega)) (fun i hi => hb (i+1) (by omega))
    have ha := hb 0 (by omega)
    have hc := hb 1 (by omega)
    apply (h₁.trans h₂).mono
    rw [show (r+1)*(p+4*b+5) = r*(p+4*b+5) + (p+4*b+5) by ring]
    change (f (0+1)).length ≤ b at hc
    omega

theorem execute (f : ℕ → Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f i) (f (i+1)) p)
    (hb : ∀ i ≤ r, (f i).length ≤ b) :
    Prints (repeater A B) (unary r ++ .comma :: f 0) (f r)
      (r+1+(r * (p+4*b+5)+1)) := by
  let input := unary r ++ Γ'.comma :: f 0
  let out := f r
  have hi : (initList (main A B) input : Cfg A B) = stage A B 0 .start input [] := by
    rw [stage,countBank,show unary 0 = [] from rfl,ins_nil]
    exact initial A B 0 0 [] input
  have he : (haltList (main A B) out : Cfg A B) = stop A B out := by
    have h : (haltList (main A B) out : Cfg A B).stk = banks A B (blank _) (blank _) out [] := by
      funext i
      rcases i with i|i|(_|_) <;> rfl
    exact congrArg (fun s => (⟨none,idle A B,s⟩ : Cfg A B)) h
  change steps A B _ (initList (main A B) (input.map (id : Γ' → Γ')))
    (haltList (main A B) (out.map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,hi,he]
  exact (load A B 0 r (f 0)).trans (run_steps A B r f b p hp hb)

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {k : ι → ℕ}

theorem iterate (hk : Writes w x (fun i => unary (k i))) (f : ι → ℕ → Tape)
    (hy : Writes w x (fun i => f i 0))
    (hf : Writes (fun t : {t : ι × ℕ // t.2 < k t.1} => w t.val.1)
      (fun t => f t.val.1 t.val.2) (fun t => f t.val.1 (t.val.2+1))) :
    Writes w x (fun i => f i (k i)) := by
  obtain ⟨R₀,h₀⟩ := hy.output_bound
  obtain ⟨R₁,h₁⟩ := hf.output_bound
  let P := R₀ + R₁
  have hb (i : ι) (j : ℕ) (hj : j ≤ k i) : (f i j).length ≤ P.eval (w i) := by
    rw [show P = R₀+R₁ from rfl, eval_add]
    cases j with
    | zero => exact (h₀ i).trans (Nat.le_add_right _ _)
    | succ j => exact (h₁ ⟨(i,j),hj⟩).trans (Nat.le_add_left _ _)
  obtain ⟨Q,hQ⟩ := hk.output_bound
  have hc := hk.then_apply (Poly.const [.comma])
  have hp := hk.append (hc.append hy)
  obtain ⟨M,T,hM,ht⟩ := hf
  let N := EffectiveLibraryOutput.printer []
  have hn : ∀ i, Finite (N.tm.Γ i) := fun _ => inferInstanceAs (Finite Γ')
  apply hp.trans
  let R := Q+1+(Q*(T+4*P+5)+1)
  refine ⟨repeater M N,R + (Q + 1 + P),EffectiveLibraryLoop.finite M N hM hn,?_⟩
  intro i
  have h₁ := hQ i
  rw [unary_length] at h₁
  have h₂ : (f i 0).length ≤ P.eval (w i) := hb i 0 (Nat.zero_le _)
  rw [eval_add]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [List.length_append,List.length_singleton,unary_length,eval_add,eval_one]
    omega
  · refine extend_time (execute M N (k i) (f i) (P.eval (w i))
        (T.eval (w i)) ?_ (hb i)) (le_trans ?_ (Nat.le_add_right _ _))
    · intro j hj
      exact (ht ⟨(i,j),hj⟩).2
    · simp only [R,eval_add,eval_one,eval_mul,eval_comp,eval_ofNat]
      exact Nat.add_le_add (Nat.add_le_add_right h₁ _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _)

end FourierSchur.TMLoop

end
end

-- Phase Log Clean
section

/-!
# Clean inverse schedule for Lemma 6.1

Every connection product query may be compiled separately on its
promised inputs. An explicit exponent for the required local accuracy
absorbs the quadratic number of queries, in both directions. The
inverse starts on the ideal output and uses the same clean workspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogClean
open Matrix Set Transport PhaseLogCalls PhaseLogRetained PhaseLogResult PhaseLogHecke
open PhaseLogComplete PhaseLogOrder PhaseLogInverse

variable {κ α ι : Type*} [Fintype κ] [Fintype α] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

def reverseGate (V : Query → Matrix κ κ ℂ) (q : Query) := (V (PhaseLogInverse.flip q))ᴴ

theorem circuit_append (V : Query → Matrix κ κ ℂ) (l r : List Query) :
    circuit V (l ++ r) = circuit V r * circuit V l := by
  induction l with
  | nil => simp [circuit]
  | cons q l ih => rw [List.cons_append,circuit,ih,circuit,Matrix.mul_assoc]

theorem circuit_reverse (V : Query → Matrix κ κ ℂ) (l : List Query) :
    circuit (reverseGate V) (backwards l) = (circuit V l)ᴴ := by
  induction l with
  | nil => simp [backwards,circuit]
  | cons q l ih =>
    have h : reverseGate V (PhaseLogInverse.flip q) = (V q)ᴴ := by
      simp [reverseGate,PhaseLogInverse.flip]
    rw [show backwards (q::l) = backwards l ++ [PhaseLogInverse.flip q] by simp [backwards],
      circuit_append,ih,circuit,circuit,one_mul,h,circuit,Matrix.conjTranspose_mul]

theorem absorb {L B A : ℝ} (hl : 1 ≤ L) (hb : 0 ≤ B) (m : ℕ) (hm : (m:ℝ) ≤ B*L^2) :
    m * Real.exp (-(A+B+3)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hb' : B ≤ Real.exp (B*L) := by nlinarith [Real.add_one_le_exp (B*L)]
  have hl' : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have he : (m:ℝ) ≤ Real.exp (B*L) * (Real.exp L)^2 := by
    exact hm.trans (mul_le_mul hb' (pow_le_pow_left₀ (by linarith) hl' 2)
      (sq_nonneg _) (Real.exp_pos _).le)
  have h : m * Real.exp (-(A+B+3)*L) ≤ Real.exp (-(A+1)*L) := by
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hh : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 2 * Real.exp (-(A+1)*L) := by linarith
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem clean {S : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ} {V : Query → Matrix κ κ ℂ}
    {l : List Query} {X Y : Matrix ι α ℂ} {L B A : ℝ}
    (hl : 1 ≤ L) (hb : 0 ≤ B) (hm : (l.length:ℝ) ≤ B*L^2)
    (hj : Jᴴ * J = 1) (hc : Local S J V (Real.exp (-(A+B+3)*L)) l X)
    (he : ‖(Matrix.toEuclideanLin (run S l * X - Y)).toContinuousLinearMap‖ ≤
      Real.exp (-(A+1)*L)) :
    ‖(Matrix.toEuclideanLin (circuit V l * (J * X) - J * Y)).toContinuousLinearMap‖ ≤
      Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * (J * Y) - J * X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  rw [circuit_reverse]
  have hu := both_directions (Y := Y) (ε := Real.exp (-(A+1)*L)) hj hc he
  exact ⟨hu.1.trans (absorb hl hb _ hm),hu.2.trans (absorb hl hb _ hm)⟩

def countFactor (A C : ℝ) (r : ℕ) := 2 * budget C r * (2 * factor (A+1) C r + 3) + 1

def schedule (A C : ℝ) (r : ℕ) (L h : ℝ) :=
  program (depth C L) (degree (A+1) C r L) h

theorem schedule_bounds {A C L h : ℝ} (r : ℕ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L)
    (hh : h ∈ Icc (-1:ℝ) 0) :
    let l := schedule A C r L h
    (backwards l).length = l.length ∧ Inside h l ∧ Inside h (backwards l) ∧
    backwards l = (backwards (schedule A C r L (-1))).map (scale (-h)) ∧
    (l.length:ℝ) ≤ countFactor A C r * L^2 := by
  have hi := parameters hh.2 (depth C L) (degree (A+1) C r L)
  exact ⟨reverse_length _,hi,reverse_inside hi,reverse_retained _ _ _,
    PhaseLogOrder.queries_bound (by linarith : 0 ≤ A+1) hc hl r h⟩

theorem basis_change {A C K L h : ℝ} {r k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1) (hg : CarriesLines T S)
    (hj : Jᴴ * J = 1)
    (hp : Local (fun a : ℝ => S a) J V (Real.exp (-(A+countFactor A C r+3)*L))
      (schedule A C r L h) (atParameter T 0)) :
    let l := schedule A C r L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  have ha' : 0 ≤ A+1 := by linarith
  have hf : 0 ≤ countFactor A C r := by unfold countFactor factor budget; positivity
  have he := accurate ha' hc hl hk hk' hh hs hb hu hz hg
  exact clean hl hf (schedule_bounds r ha hc hl hh).2.2.2.2 hj hp
    (PhaseLogCoherent.op_error (Real.exp_pos _).le he)

end FourierSchur.PhaseLogClean

end
end
