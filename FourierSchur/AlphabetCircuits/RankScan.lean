import FourierSchur.Uniformity.RankTM
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.AlphabetCircuits.Generators

-- Original Alphabet Rank Scan
section

/-! The segmented count for the actual group-routing bank. Keys have
p bits and ranks have ceil(log₂(m+1)) bits. The count resets on each
strict key increase, so an appended group request receives its length. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

def unit (p m : ℕ) := 1+7*p + (incrementCost (widthN m)+4*widthN m)
def base (n m p i : ℕ) := n+2+unit p m*i
def flag (n m p i : ℕ) := base n m p i+7*p
def plus (n m p i : ℕ) := base n m p i+(1+7*p)
def gate (n m p i : ℕ) := plus n m p i+incrementCost (widthN m)
def out (n m p i : ℕ) :=
  if i = 0 then fixedWord n 0 else moved (gate n m p (i-1))
def body (n m p : ℕ) (X : DataBank) (i : ℕ) :=
  concatAt (1+7*p) (compareRows (base n m p i) (X i) (X (i+1)))
    (concatAt (incrementCost (widthN m)) (incrementRows (plus n m p i) (out n m p i))
      (moveRows (gate n m p i) (flag n m p i) (fixedWord n 0) (incrementAddr (plus n m p i))))
def cost (m p : ℕ) := 2+unit p m*(m-1)
def scan (n m p : ℕ) (X : DataBank) := concatAt 2 firstPair (tile (unit p m) (body n m p X))

theorem next_base (n m p i : ℕ) : base n m p (i+1) = gate n m p i+4*widthN m := by
  simp only [gate,plus,base,Nat.mul_succ,unit,Nat.add_assoc]

theorem out_ready (n m p i : ℕ) : Accepts (base n m p i) (widthN m) (out n m p i) := by
  cases i with
  | zero => simpa only [out,base,if_true,Nat.mul_zero,Nat.add_zero] using
      fixedWord_safe n 0 (widthN m)
  | succ i =>
    rw [next_base,out,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact moved_before _ _

theorem ready (n m p : ℕ) : Available (n+cost m p) m (widthN m) (out n m p) := by
  intro i hi
  apply (out_ready n m p i).weaken
  rw [cost,← Nat.add_assoc,base]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem safe (h : Available n m p X) : Live n (cost m p) (scan n m p X) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  have hh : n+2 ≤ base n m p i := Nat.le_add_right _ _
  have hn : n ≤ base n m p i := (Nat.le_add_right _ _).trans hh
  apply concat_safe (compare_safe ((h i (by omega)).weaken hn) ((h (i+1) (by omega)).weaken hn))
  apply concat_safe (increment_safe ((out_ready n m p i).weaken (Nat.le_add_right _ _)))
  exact move_safe ((fixedWord_safe n 0 _).weaken
    (hh.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
    (increment_before _ _) (by unfold flag; omega)

def values (v : ℕ → Bool) (X : DataBank) (x : Fin m → Word p) :=
  ∀ i : Fin m, Encodes v p (X i.val) (x i).val

theorem part (h : Runs n (cost m p) (scan n m p X) v) (hi : i < m-1) :
    Runs (base n m p i) (unit p m) (body n m p X i) v :=
  tile_run (concat_run h).2 i hi

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Run
section

/-! Exact ordinal at every input location, including the first record,
singletons, and the zero input size. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

theorem update (hx : Monotone x) (i j : Fin m) (he : i.val+1 = j.val) :
    (rank x j).val = if decide ((x i).val < (x j).val) then 0
      else (SmallValid.incr (rank x i)).val := by
  have h := rank_step x hx i j he
  split
  next h₀ =>
    have h₁ : x i < x j := of_decide_eq_true h₀
    rwa [if_pos h₁] at h
  next h₀ =>
    have h₁ : ¬ x i < x j := fun hl => h₀ (decide_eq_true hl)
    rw [if_neg h₁] at h
    have ht := (rank x j).isLt
    rw [h] at ht
    exact h.trans (Nat.mod_eq_of_lt ht).symm

theorem compute (hx : Monotone x) (hv : values v X x) (h : Runs n (cost m p) (scan n m p X) v) :
    values v (out n m p) (rank x) := by
  have hz := firstPair_run (concat_run h).1
  rintro ⟨i,hi⟩
  induction i with
  | zero =>
    rw [out,if_pos rfl,rank_start x _ rfl]
    exact fixedWord_run hz _ _
  | succ i ih =>
    let a : Fin m := ⟨i,by omega⟩
    let b : Fin m := ⟨i+1,hi⟩
    have ha := part h (i:=i) (by omega)
    obtain ⟨h₁,h₂⟩ := concat_run ha
    obtain ⟨h₃,h₄⟩ := concat_run h₂
    have hc : v (flag n m p i) = decide ((x a).val < (x b).val) :=
      compare_result h₁ (hv a) (hv b) (x a).isLt (x b).isLt
    have he := move_result h₄ (fixedWord_run hz 0 _)
      (increment_action (r:=rank x a) (ih (by omega)) h₃)
    rw [hc,← update hx a b rfl] at he
    change Encodes v (widthN m) (out n m p (i+1)) (rank x b).val
    rw [out,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact he

theorem permuted (σ : Equiv.Perm (Fin m)) (ho : Monotone (x ∘ σ))
    (hs : ∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j)
    (hv : values v X (x ∘ σ)) (h : Runs n (cost m p) (scan n m p X) v) :
    values v (out n m p) (rank x ∘ σ) := by
  intro i
  rw [Function.comp_apply,rank_perm x σ hs]
  exact compute ho hv h i

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank TM
section

/-! Binary queries to every gate and every returned position in the
segmented count. Both the key and count widths can vary. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

variable {A : ℕ → DataBank} {L M P I : ℕ → ℕ}

theorem width_fast (hm : Fast M) : Fast (fun q => widthN (M q)) :=
  small_index.binary.comp (succ_fast.comp hm)

theorem unit_fast (hp : Fast P) (hm : Fast M) : Fast (fun q => unit (P q) (M q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) hp))
    (nplus (incrementCost_fast (width_fast hm)) (nprod (fast_const 4) (width_fast hm)))

theorem base_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => base (L q) (M q) (P q) (I q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (unit_fast hp hm) hi)

theorem flag_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => flag (L q) (M q) (P q) (I q)) :=
  nplus (base_fast hl hm hp hi) (nprod (fast_const 7) hp)

theorem plus_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => plus (L q) (M q) (P q) (I q)) :=
  nplus (base_fast hl hm hp hi) (nplus (fast_const 1) (nprod (fast_const 7) hp))

theorem gate_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => gate (L q) (M q) (P q) (I q)) :=
  nplus (plus_fast hl hm hp hi) (incrementCost_fast (width_fast hm))

theorem out_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun q => out (L q) (M q) (P q)) := by
  intro i hi j hj
  simp only [out,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hl (fast_const 0) hj)
    (moved_fast (gate_fast hl hm hp (nat_sub.comp (hi.pair (fast_const 1)))) hj)

theorem body_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) (hi : Fast I) :
    TableRows (fun q => body (L q) (M q) (P q) (A q) (I q)) := by
  intro j hj
  have hx := plus_fast hl hm hp hi
  apply concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hp))
    (compare_fast (base_fast hl hm hp hi) (ha hi) (ha (succ_fast.comp hi))) _ hj
  intro k hk
  exact concat_fast (incrementCost_fast (width_fast hm))
    (incrementRows_fast hx (out_fast hl hm hp hi))
    (move_fast (gate_fast hl hm hp hi) (flag_fast hl hm hp hi)
      (fixedWord_fast hl (fast_const 0)) (incrementAddr_fast hx)) hk

theorem cost_fast (hm : Fast M) (hp : Fast P) :
    Fast (fun q => cost (M q) (P q)) :=
  nplus (fast_const 2) (nprod (unit_fast hp hm) (nat_sub.comp (hm.pair (fast_const 1))))

theorem scan_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    TableRows (fun q => scan (L q) (M q) (P q) (A q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro i hi
  apply tile_fast (unit_fast hp hm) hi
  exact fun {_ _} ht hu => body_fast hl hm hp ha ht hu

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Stable
section

/-! Extract sorted keys and original positions. Restore a bank of
payloads to physical input order with the same stable sorter. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

variable {a b : ℕ} {Y : DataBank} {σ : Equiv.Perm (Fin m)}

def tag (i : Fin m) : Word (widthN m) := ⟨i.val,i.isLt.trans (PulseRoute.room m)⟩
def zero (x : Fin m → Word p) : RoutingRecord.Data p 0 m := fun i => (x i,0)
def restore (σ : Equiv.Perm (Fin m)) (y : Fin m → Word b) :
    RoutingRecord.Data (widthN m) b m := fun i => (tag (σ i), y (σ i))

theorem bare (h : Available n m p X) : ReadyRows n p 0 m X X :=
  ⟨h,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem keys (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m a (keyBank b m (stableBank n m a b X Y)) := by
  intro i hi j hj
  apply stable_before h i hi
  unfold packedSize
  omega

theorem positions (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m (widthN m) (placeBank b (stableBank n m a b X Y)) := by
  intro i hi j hj
  apply stable_before h i hi
  unfold packedSize
  unfold widthN at hj
  change j < SmallValid.bits (m+1) at hj
  omega

theorem payloads (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m b (stableBank n m a b X Y) := by
  intro i hi j hj
  exact stable_before h i hi j (hj.trans (by unfold packedSize; omega))

theorem sorted (hv : values v X x) (h : Runs n (stableCost m p 0) (stableRows n m p 0 X X) v) :
    ∃ σ : Equiv.Perm (Fin m), Monotone (x ∘ σ) ∧
      (∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j) ∧
      values v (keyBank 0 m (stableBank n m p 0 X X)) (x ∘ σ) ∧
      values v (placeBank 0 (stableBank n m p 0 X X)) (tag ∘ σ) := by
  have hx : RecordInputs v (zero x) X X := fun i =>
    ⟨hv i,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨σ,_,hs,ho,he⟩ := stable_output hx h
  exact ⟨σ,fun _ _ hij => ho _ _ hij,he,fun i => (hs i).2.2,fun i => (hs i).2.1⟩

theorem unsorted {y : Fin m → Word b} (hi : values v X (tag ∘ σ))
    (hy : values v Y (y ∘ σ))
    (h : Runs n (stableCost m (widthN m) b) (stableRows n m (widthN m) b X Y) v) :
    values v (stableBank n m (widthN m) b X Y) y := by
  have hx : RecordInputs v (restore σ y) X Y := fun i => ⟨hi i,hy i⟩
  obtain ⟨τ,_,hs,ho,_⟩ := stable_output hx h
  have he : Monotone (id ∘ τ.trans σ) := fun i j hij => ho i j hij
  have ht := Tuple.unique_monotone (f:=id) (σ:=τ.trans σ) (τ:=Equiv.refl _) he monotone_id
  intro i
  have hh := (hs i).1
  change Encodes v b _ (y (σ (τ i))).val at hh
  rwa [show σ (τ i) = i from congrFun ht i] at hh

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Tape
section

/-! One stable key sort, the segmented scan, and a second stable sort
on the original positions. The result is exactly PulseRoute.rank. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

def start (n m p : ℕ) := n+stableCost m p 0
def finish (n m p : ℕ) := start n m p+cost m p
def labels (n m p : ℕ) (X : DataBank) := keyBank 0 m (stableBank n m p 0 X X)
def ids (n m p : ℕ) (X : DataBank) := placeBank 0 (stableBank n m p 0 X X)
def fee (m p : ℕ) := stableCost m p 0 + (cost m p + stableCost m (widthN m) (widthN m))
def tape (n m p : ℕ) (X : DataBank) :=
  concatAt (stableCost m p 0) (stableRows n m p 0 X X)
    (concatAt (cost m p) (scan (start n m p) m p (labels n m p X))
      (stableRows (finish n m p) m (widthN m) (widthN m)
        (ids n m p X) (out (start n m p) m p)))
def ports (n m p : ℕ) (X : DataBank) :=
  stableBank (finish n m p) m (widthN m) (widthN m)
    (ids n m p X) (out (start n m p) m p)

theorem prepared (h : Available n m p X) :
    ReadyRows (finish n m p) (widthN m) (widthN m) m
      (ids n m p X) (out (start n m p) m p) :=
  ⟨fun i hi => ((positions (bare h)) i hi).weaken (Nat.le_add_right _ _),ready _ _ _⟩

theorem live (h : Available n m p X) : Live n (fee m p) (tape n m p X) :=
  concat_safe (stable_safe (bare h))
    (concat_safe (safe (keys (bare h))) (stable_safe (prepared h)))

theorem legible (h : Available n m p X) :
    Available (n+fee m p) m (widthN m) (ports n m p X) := by
  rw [fee,← Nat.add_assoc,← Nat.add_assoc]
  exact payloads (prepared h)

theorem read (hv : values v X x) (h : Runs n (fee m p) (tape n m p X) v) :
    values v (ports n m p X) (rank x) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨h₃,h₄⟩ := concat_run h₂
  obtain ⟨σ,ho,hs,hx,hi⟩ := sorted hv h₁
  exact unsorted hi (permuted σ ho hs hx h₃) h₄

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Tape TM
section

/-! All wire and instruction addresses for the complete ordinal tape,
including both stable sorters, are polynomial-time functions of the
binary dimensions and position. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

variable {A : ℕ → DataBank} {L M P I : ℕ → ℕ}

theorem start_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) :
    Fast (fun q => start (L q) (M q) (P q)) :=
  nplus hl (stableCost_fast hm hp (fast_const 0))

theorem finish_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) :
    Fast (fun q => finish (L q) (M q) (P q)) :=
  nplus (start_fast hl hm hp) (cost_fast hm hp)

theorem labels_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => labels (L q) (M q) (P q) (A q)) :=
  fun {_} hi => beyond_fast (width_fast hm) (beyond_fast (fast_const 0)
    (stableBank_fast hl hm hp (fast_const 0) ha ha hi))

theorem ids_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => ids (L q) (M q) (P q) (A q)) :=
  fun {_} hi => beyond_fast (fast_const 0) (stableBank_fast hl hm hp (fast_const 0) ha ha hi)

theorem fee_fast (hm : Fast M) (hp : Fast P) : Fast (fun q => fee (M q) (P q)) :=
  nplus (stableCost_fast hm hp (fast_const 0)) (nplus (cost_fast hm hp)
    (stableCost_fast hm (width_fast hm) (width_fast hm)))

theorem tape_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    TableRows (fun q => tape (L q) (M q) (P q) (A q)) := by
  intro j hj
  apply concat_fast (stableCost_fast hm hp (fast_const 0))
    (stableRows_fast hl hm hp (fast_const 0) ha ha) _ hj
  intro i hi
  exact concat_fast (cost_fast hm hp)
    (scan_fast (start_fast hl hm hp) hm hp (labels_fast hl hm hp ha))
    (stableRows_fast (finish_fast hl hm hp) hm (width_fast hm) (width_fast hm)
      (ids_fast hl hm hp ha) (out_fast (start_fast hl hm hp) hm hp)) hi

theorem ports_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => ports (L q) (M q) (P q) (A q)) :=
  fun {_} hi => stableBank_fast (finish_fast hl hm hp) hm (width_fast hm) (width_fast hm)
    (ids_fast hl hm hp ha) (out_fast (start_fast hl hm hp) hm hp) hi

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Query
section

/-! Batched lookup for the routing layout. Key width and payload width
vary independently. Query payloads are zero, exactly as in PulseRoute.merge. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupQuery
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

open PulseRoute (lookup merge tap)
open RoutingRecord (Data)
variable {a b k : ℕ} {Y A : DataBank}
variable {d : RoutingRecord.Data a b k} {q : Fin m → Word a}

def empty (n : ℕ) : DataBank := fun _ => fixedWord n 0
def recordBits (n k : ℕ) (Y : DataBank) := mixBanks k Y (empty n)
def Valid (n a b k m : ℕ) (X Y A : DataBank) :=
  ReadyRows n a b k X Y ∧ Available n m a A
def Read (v : ℕ → Bool) (d : RoutingRecord.Data a b k) (q : Fin m → Word a)
    (X Y A : DataBank) := RecordInputs v d X Y ∧ RankScan.values v A q

theorem ready (h : Valid n a b k m X Y A) :
    ReadyRows (n+2) (a+1) b (k+m) (mixKeys n k X A) (recordBits n k Y) := by
  constructor
  · intro i hi
    rw [Nat.add_comm a 1]
    exact join_safe (fixedWord_safe _ _ _)
      ((mixBanks_ready h.1.1 h.2 i hi).weaken (Nat.le_add_right _ _))
  apply mixBanks_ready (m:=k) (k:=m)
  · exact fun i hi => (h.1.2 i hi).weaken (Nat.le_add_right _ _)
  exact fun _ _ => fixedWord_safe _ _ _

theorem read (h : Read v d q X Y A) (hz : FixedPair v n) :
    RecordInputs v (merge d q) (mixKeys n k X A) (recordBits n k Y) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [PulseRoute.merge_left,mixKeys,recordBits,mixBanks,Fin.val_castAdd,if_pos i.isLt]
    exact ⟨pack_value false hz (h.1 i).1,(h.1 i).2⟩
  | right i =>
    simp only [PulseRoute.merge_right,mixKeys,recordBits,mixBanks,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right k i.val)),Nat.add_sub_cancel_left]
    exact ⟨pack_value true hz (h.2 i),fixedWord_run hz 0 b⟩

def fee (k m a b : ℕ) := 2+answerCost (k+m) a b
def records (n k m a b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair
    (answerRows (n+2) (k+m) a b (mixKeys n k X A) (recordBits n k Y))
def hit (n k m a b i : ℕ) := answerAddr (n+2) (k+m) a b (k+i)
def data (n k m a b : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (k+m) a b (mixKeys n k X A) (recordBits n k Y) (k+i)

theorem safe (h : Valid n a b k m X Y A) :
    Live n (fee k m a b) (records n k m a b X Y A) :=
  concat_safe (firstPair_safe _) (answer_safe (ready h))

theorem accessible (h : Valid n a b k m X Y A) :
    Accepts (n+fee k m a b) m (hit n k m a b) ∧
    Available (n+fee k m a b) m b (data n k m a b X Y A) := by
  rw [fee,← Nat.add_assoc]
  have he := answer_before (ready h)
  exact ⟨fun i hi => he.1 (k+i) (by omega),fun i hi => he.2 (k+i) (by omega)⟩

theorem result (hx : Read v d q X Y A) (h : Runs n (fee k m a b) (records n k m a b X Y A) v)
    (i : Fin m) :
    v (hit n k m a b i.val) = (lookup d q i).1 ∧
      Encodes v b (data n k m a b X Y A i.val)
        (SortedJoin.answer (merge d q) (Fin.natAdd k i)).2.2.2.val :=
  answer_action (read hx (firstPair_run (concat_run h).1)) (concat_run h).2 (Fin.natAdd k i)

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Query TM
section

/-! The two sorter addresses for physical key-value joins, including
the matched flag and every recovered bit. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupQuery
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

open PulseRoute (lookup merge tap)
open RoutingRecord (Data)
variable {a b k : ℕ} {Y A : DataBank}
variable {d : RoutingRecord.Data a b k} {q : Fin m → Word a}

variable {L K M P W : ℕ → ℕ} {U V B : ℕ → DataBank}

theorem empty_fast (hl : Fast L) : BinaryBank (fun z => empty (L z)) :=
  fun {_} _ => fixedWord_fast hl (fast_const 0)

theorem data_source_fast (hl : Fast L) (hk : Fast K) (hy : BinaryBank V) :
    BinaryBank (fun z => recordBits (L z) (K z) (V z)) :=
  fun {_} hi => mixBanks_fast hk hy (empty_fast hl) hi

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => fee (K z) (M z) (P z) (W z)) :=
  nplus (fast_const 2) (answerCost_fast (nplus hk hm) hp hw)

theorem records_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    TableRows (fun z => records (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (answerRows_fast (nplus hl (fast_const 2)) (nplus hk hm) hp hw
      (mixKeys_fast hl hk hx ha) (data_source_fast hl hk hy)) hi

theorem hit_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    TableBits (fun z => hit (L z) (K z) (M z) (P z) (W z)) :=
  fun {_} hi => answerAddr_fast (nplus hl (fast_const 2)) (nplus hk hm) hp hw (nplus hk hi)

theorem data_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    BinaryBank (fun z => data (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) :=
  fun {_} hi => historyBank_fast (nplus hl (fast_const 2)) (nplus hk hm) hp hw
    (mixKeys_fast hl hk hx ha) (data_source_fast hl hk hy) (nplus hk hi)

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Mask
section

/-! The query returns zero on a miss. The conditional move is present
on every row, including an absent or unused request. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupQuery
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

open PulseRoute (lookup merge tap)
open RoutingRecord (Data)
variable {a b k : ℕ} {Y A : DataBank}
variable {d : RoutingRecord.Data a b k} {q : Fin m → Word a}

variable {L K M P W : ℕ → ℕ} {U V B : ℕ → DataBank}

def transfer (n _m b : ℕ) (C : ℕ → ℕ) (X Y : DataBank) :=
  tile (4*b) (fun i => moveRows (n+4*b*i) (C i) (X i) (Y i))
def sent (n b i : ℕ) := moved (n+4*b*i)
def select (C : ℕ → Bool) (x y : Fin m → Word b) :=
  fun i : Fin m => if C i.val then x i else y i

theorem transfer_live {C : ℕ → ℕ} (hc : Accepts n m C)
    (hx : Available n m b X) (hy : Available n m b Y) :
    Live n (4*b*m) (transfer n m b C X Y) := by
  apply tile_safe
  intro i hi
  have hh := Nat.le_add_right n (4*b*i)
  exact move_safe ((hx _ hi).weaken hh) ((hy _ hi).weaken hh) ((hc i hi).trans_le hh)

theorem transfer_ready (n m b : ℕ) : Available (n+4*b*m) m b (sent n b) := by
  intro i hi
  apply (moved_before _ _).weaken
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ hi)) _

theorem transfer_runs {C : ℕ → ℕ} {x y : Fin m → Word b}
    (hx : RankScan.values v X x) (hy : RankScan.values v Y y)
    (h : Runs n (4*b*m) (transfer n m b C X Y) v) :
    RankScan.values v (sent n b) (select (v ∘ C) x y) := by
  intro i
  have he := move_result (tile_run h i.val i.isLt) (hx i) (hy i)
  unfold select
  simp only [Function.comp_apply]
  by_cases e : v (C i.val) <;> simp only [e,↓reduceIte,Bool.false_eq_true] at he ⊢ <;> exact he

theorem transfer_fast {C : ℕ → ℕ → ℕ} (hl : Fast L) (hw : Fast W)
    (hc : TableBits C) (hx : BinaryBank U) (hy : BinaryBank V) :
    TableRows (fun z => transfer (L z) (M z) (W z) (C z) (U z) (V z)) := by
  intro j hj
  apply tile_fast (nprod (fast_const 4) hw) hj
  intro i t hi ht
  exact move_fast (nplus hl (nprod (nprod (fast_const 4) hw) hi)) (hc hi) (hx hi) (hy hi) ht

theorem sent_fast (hl : Fast L) (hw : Fast W) :
    BinaryBank (fun z => sent (L z) (W z)) :=
  fun {_} hi {_} hj => moved_fast (nplus hl (nprod (nprod (fast_const 4) hw) hi)) hj

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Gather
section

/-! Exact values and match bits of PulseRoute.lookup, including misses
where the most recent key was unrelated. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupQuery
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

open PulseRoute (lookup merge tap)
open RoutingRecord (Data)
variable {a b k : ℕ} {Y A : DataBank}
variable {d : RoutingRecord.Data a b k} {q : Fin m → Word a}

variable {L K M P W : ℕ → ℕ} {U V B : ℕ → DataBank}

def total (k m a b : ℕ) := fee k m a b + 4*b*m
def rows (n k m a b : ℕ) (X Y A : DataBank) :=
  concatAt (fee k m a b) (records n k m a b X Y A)
    (transfer (n+fee k m a b) m b (hit n k m a b) (data n k m a b X Y A) (empty n))
def resultBank (n k m a b : ℕ) := sent (n+fee k m a b) b

theorem live (h : Valid n a b k m X Y A) :
    Live n (total k m a b) (rows n k m a b X Y A) := by
  apply concat_safe (safe h)
  apply transfer_live (accessible h).1 (accessible h).2
  exact fun _ _ => (fixedWord_safe _ _ _).weaken (by unfold fee; omega)

theorem room (h : Valid n a b k m X Y A) :
    Accepts (n+total k m a b) m (hit n k m a b) ∧
    Available (n+total k m a b) m b (resultBank n k m a b) := by
  rw [total,← Nat.add_assoc]
  exact ⟨(accessible h).1.weaken (Nat.le_add_right _ _),transfer_ready _ _ _⟩

theorem action (hx : Read v d q X Y A)
    (h : Runs n (total k m a b) (rows n k m a b X Y A) v) :
    (∀ i : Fin m, v (hit n k m a b i.val) = (lookup d q i).1) ∧
    RankScan.values v (resultBank n k m a b) (fun i => (lookup d q i).2) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hf := firstPair_run (concat_run h₁).1
  let y := fun i : Fin m => (SortedJoin.answer (merge d q) (Fin.natAdd k i)).2.2.2
  have hy : RankScan.values v (data n k m a b X Y A) y := fun i => (result hx h₁ i).2
  have hz : RankScan.values v (empty n) (fun _ : Fin m => (0 : Word b)) :=
    fun _ => fixedWord_run hf 0 b
  have he := transfer_runs hy hz h₂
  refine ⟨fun i => (result hx h₁ i).1,?_⟩
  intro i
  have hh := he i
  rw [select,Function.comp_apply,(result hx h₁ i).1] at hh
  exact hh

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Gather TM
section

/-! Uniform gate and output indices for all physical lookup rows. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupQuery
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

open PulseRoute (lookup merge tap)
open RoutingRecord (Data)
variable {a b k : ℕ} {Y A : DataBank}
variable {d : RoutingRecord.Data a b k} {q : Fin m → Word a}

variable {L K M P W : ℕ → ℕ} {U V B : ℕ → DataBank}

theorem total_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => total (K z) (M z) (P z) (W z)) :=
  nplus (fee_fast hk hm hp hw) (nprod (nprod (fast_const 4) hw) hm)

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) :=
  fun {_} hi => concat_fast (fee_fast hk hm hp hw)
    (records_fast hl hk hm hp hw hx hy ha)
    (transfer_fast (M:=M) (nplus hl (fee_fast hk hm hp hw)) hw
      (hit_fast hl hk hm hp hw) (data_fast hl hk hm hp hw hx hy ha) (empty_fast hl)) hi

theorem result_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    BinaryBank (fun z => resultBank (L z) (K z) (M z) (P z) (W z)) :=
  fun {_} hi => sent_fast (nplus hl (fee_fast hk hm hp hw)) hw hi

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Group Keys
section

/-! The low field in a routing key is the group number (including
its inactive marker). The other field contains the stable ordinal. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

theorem zip_bit (u : Word a) (v : Word b) (j : ℕ) (hj : j < a+b) :
    (PulseRoute.zipKey (u,v)).val.testBit j =
      if j < a then u.val.testBit j else v.val.testBit (j-a) := by
  let i : Fin (width (Word (a+b))) :=
    ⟨j,hj.trans_eq (SortedJoin.width_word (a+b)).symm⟩
  have hh := PulseRoute.zip_code (u,v) i
  rw [SortedJoin.code_word] at hh
  let t := Fin.cast (PulseRoute.zip_width a b).symm i
  change (PulseRoute.zipKey (u,v)).val.testBit j =
    Fin.append (code u) (code v) t at hh
  rw [hh]
  split
  next h =>
    let l : Fin (width (Word a)) := ⟨j,h.trans_eq (SortedJoin.width_word a).symm⟩
    have h₁ : t = Fin.castAdd (width (Word b)) l := Fin.ext rfl
    rw [h₁,Fin.append_left,SortedJoin.code_word]
  next h =>
    let r : Fin (width (Word b)) := ⟨j-a,by rw [SortedJoin.width_word]; omega⟩
    have h₁ : t = Fin.natAdd (width (Word a)) r := by
      apply Fin.ext
      change j = width (Word a)+(j-a)
      rw [SortedJoin.width_word]
      omega
    rw [h₁,Fin.append_right,SortedJoin.code_word]

theorem zip {u : Word a} {z : Word b} {L R : ℕ → ℕ}
    (hl : Encodes v a L u.val) (hr : Encodes v b R z.val) :
    Encodes v (a+b) (joinAt a L R) (PulseRoute.zipKey (u,z)).val := by
  intro i hi
  rw [joinAt,zip_bit _ _ i hi]
  split
  · exact hl _ (by assumption)
  exact hr _ (by omega)

theorem absent (q : Requests p m) (i : Fin m) :
    (codeQ q i).val.testBit p = !decide (codeQ q i < stop p) := by
  cases h : q i with
  | none =>
    simp only [codeQ,h,PulseSparse.addr,Option.elim_none,lt_self_iff_false,
      decide_false,Bool.not_false]
    exact Nat.testBit_two_pow_self
  | some x =>
    rw [PulseRoute.key_of_some h,decide_eq_true (PulseSparse.key_lt x)]
    exact Nat.testBit_lt_two_pow x.isLt

theorem source_keys (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i))) :
    values v (mixBanks k X A) (PulseRoute.tape q x) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [PulseRoute.tape_left,Fin.val_castAdd,mixBanks,if_pos i.isLt]
    exact hx i
  | right i =>
    rw [PulseRoute.tape_right,Fin.val_natAdd,mixBanks,if_neg (by omega),Nat.add_sub_cancel_left]
    exact hq i

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Ranks
section

/-! Compute physical source keys and all group lengths in one scan.
Empty requests read zero, even if several empty rows are present. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

def ranks (k m p : ℕ) := RankScan.fee (k+m) (p+1)
def sorted (n k m p : ℕ) (X A : DataBank) :=
  RankScan.tape n (k+m) (p+1) (mixBanks k X A)
def positions (n k m p : ℕ) (X A : DataBank) :=
  RankScan.ports n (k+m) (p+1) (mixBanks k X A)
def full (n k m p : ℕ) (X A : DataBank) (i : ℕ) := positions n k m p X A (k+i)
def inactive (p : ℕ) (A : DataBank) (i : ℕ) := A i p
def keys (n k m p : ℕ) (X A : DataBank) (i : ℕ) :=
  joinAt (p+1) (X i) (positions n k m p X A i)
def lengths (n k m p : ℕ) := GroupQuery.sent (n+ranks k m p) (widthN (k+m))
def count (k m p : ℕ) := ranks k m p + 4*widthN (k+m)*m
def numbers (n k m p : ℕ) (X A : DataBank) :=
  concatAt (ranks k m p) (sorted n k m p X A)
    (GroupQuery.transfer (n+ranks k m p) m (widthN (k+m))
      (inactive p A) (GroupQuery.empty n) (full n k m p X A))

theorem ranked (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) :
    Available (n+ranks k m p) (k+m) (widthN (k+m)) (positions n k m p X A) :=
  RankScan.legible (mixBanks_ready hx ha)

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) :
    Live n (count k m p) (numbers n k m p X A) := by
  apply concat_safe (RankScan.live (mixBanks_ready hx ha))
  apply GroupQuery.transfer_live
  · exact fun i hi => (ha i hi p (Nat.lt_succ_self _)).trans_le (Nat.le_add_right _ _)
  · exact fun _ _ => (fixedWord_safe n 0 _).weaken
      (Nat.add_le_add_left (by unfold RankScan.fee stableCost; omega) _)
  exact fun i hi => ranked hx ha (k+i) (by omega)

theorem available (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) :
    Available (n+count k m p) k (p+1+widthN (k+m)) (keys n k m p X A) ∧
    Available (n+count k m p) m (widthN (k+m)) (lengths n k m p) := by
  rw [count,← Nat.add_assoc]
  exact ⟨fun i hi => (join_safe ((hx i hi).weaken (Nat.le_add_right _ _))
    (ranked hx ha i (hi.trans_le (Nat.le_add_right _ _)))).weaken (Nat.le_add_right _ _),
    GroupQuery.transfer_ready _ _ _⟩

theorem rank_zero (h : Runs n (ranks k m p) (sorted n k m p X A) v) : FixedPair v n := by
  obtain ⟨h₁,_⟩ := concat_run h
  exact firstPair_run (concat_run h₁).1

theorem counted (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (h : Runs n (count k m p) (numbers n k m p X A) v) :
    values v (keys n k m p X A) (index q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hv := RankScan.read (source_keys hq hx) h₁
  have hz := rank_zero h₁
  have hz' : values v (GroupQuery.empty n) (fun _ : Fin m => (0 : Word (widthN (k+m)))) :=
    fun _ => fixedWord_run hz 0 _
  have hy : values v (full n k m p X A)
      (fun i : Fin m => rank (PulseRoute.tape q x) (Fin.natAdd k i)) :=
    fun i => hv (Fin.natAdd k i)
  have he := GroupQuery.transfer_runs hz' hy h₂
  refine ⟨fun i => zip (hx i) (hv (Fin.castAdd m i)),?_⟩
  intro i
  have hi := he i
  have hh : v (inactive p A i.val) = !decide (codeQ q i < stop p) :=
    (hq i p (Nat.lt_succ_self _)).trans (absent q i)
  rw [GroupQuery.select,Function.comp_apply,hh] at hi
  rw [PulseRoute.length]
  split <;> rename_i e <;> simp only [e,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true]
    at hi <;> exact hi

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Ranks TM
section

/-! A common bit printer for masks, sparse requests, and dense groups. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

theorem ranks_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => ranks (K z) (M z) (P z)) :=
  RankScan.fee_fast (nplus hk hm) (succ_fast.comp hp)

theorem positions_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    BinaryBank (fun z => positions (L z) (K z) (M z) (P z) (U z) (V z)) :=
  fun {_} hi => RankScan.ports_fast hl (nplus hk hm) (succ_fast.comp hp)
    (mixBanks_fast hk hx ha) hi

theorem keys_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    BinaryBank (fun z => keys (L z) (K z) (M z) (P z) (U z) (V z)) :=
  fun {_} hi => joinAt_fast (succ_fast.comp hp) (hx hi) (positions_fast hl hk hm hp hx ha hi)

theorem lengths_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun z => lengths (L z) (K z) (M z) (P z)) :=
  fun {_} hi => GroupQuery.sent_fast (nplus hl (ranks_fast hk hm hp))
    (RankScan.width_fast (nplus hk hm)) hi

theorem count_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => count (K z) (M z) (P z)) :=
  nplus (ranks_fast hk hm hp)
    (nprod (nprod (fast_const 4) (RankScan.width_fast (nplus hk hm))) hm)

theorem numbers_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    TableRows (fun z => numbers (L z) (K z) (M z) (P z) (U z) (V z)) := by
  have hh := ranks_fast hk hm hp
  have hi : TableBits (fun z => inactive (P z) (V z)) := fun {_} h => ha h hp
  have hu : BinaryBank (fun z => full (L z) (K z) (M z) (P z) (U z) (V z)) :=
    fun {_} h => positions_fast hl hk hm hp hx ha (nplus hk h)
  intro j hj
  exact concat_fast hh (RankScan.tape_fast hl (nplus hk hm) (succ_fast.comp hp)
    (mixBanks_fast hk hx ha)) (GroupQuery.transfer_fast (M:=M) (nplus hl hh)
      (RankScan.width_fast (nplus hk hm)) hi (GroupQuery.empty_fast hl) hu) hj

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Check
section

/-! Compare each actual length with capacity. The high unused key is
synthesized by wire selection, with no arithmetic on the alphabet size. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

def marker (z p : ℕ) : DataBank := fun _ j => bitAddr z (decide (j=p))

theorem marker_ready (z p m : ℕ) : Available (z+2) m (p+1) (marker z p) := by
  intro i hi j hj
  unfold marker bitAddr
  split <;> omega

theorem marker_read {z : ℕ} (hz : FixedPair v z) (m p : ℕ) :
    values v (marker z p) (fun _ : Fin m => stop p) := by
  intro i j hj
  change v (bitAddr z (decide (j=p))) = (2^p).testBit j
  rw [bitAddr_run hz,Nat.testBit_two_pow]
  simp [eq_comm]

def effort (k m : ℕ) := (1+7*widthN (k+m))*m
def row (n k m i : ℕ) := n+2+(1+7*widthN (k+m))*i
def overflow (n k m i : ℕ) := row n k m i + 7*widthN (k+m)
def checks (n k m B : ℕ) (Y : DataBank) :=
  tile (1+7*widthN (k+m))
    (fun i => compareRows (row n k m i) (fixedWord n (min B (k+m))) (Y i))

theorem checks_safe (hy : Available n m (widthN (k+m)) Y) (B : ℕ) :
    Live (n+2) (effort k m) (checks n k m B Y) := by
  apply tile_safe
  intro i hi
  have hh := Nat.le_add_right (n+2) ((1+7*widthN (k+m))*i)
  exact compare_safe ((fixedWord_safe _ _ _).weaken hh)
    ((hy i hi).weaken ((Nat.le_add_right _ _).trans hh))

theorem check_ready (n k m : ℕ) : Accepts (n+2+effort k m) m (overflow n k m) := by
  intro i hi
  have h := Nat.mul_le_mul_left (1+7*widthN (k+m)) hi
  rw [Nat.mul_succ] at h
  unfold overflow row effort
  omega

theorem checked (hy : values v Y (PulseRoute.length q x)) (hz : FixedPair v n)
    (h : Runs (n+2) (effort k m) (checks n k m B Y) v) (i : Fin m) :
    v (overflow n k m i.val) = decide (num (k+m) B < PulseRoute.length q x i) :=
  compare_result (tile_run h i.val i.isLt) (fixedWord_run hz _ _) (hy i)
    (num (k+m) B).isLt (PulseRoute.length q x i).isLt

def price (k m p : ℕ) := 2+(effort k m + 4*(p+1)*m)
def select (n k m p B : ℕ) (A Y : DataBank) :=
  concatAt 2 firstPair (concatAt (effort k m) (checks n k m B Y)
    (GroupQuery.transfer (n+2+effort k m) m (p+1) (overflow n k m) (marker n p) A))
def allowed (n k m p : ℕ) := GroupQuery.sent (n+2+effort k m) (p+1)
def eligible (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin m) :=
  if PulseRoute.fit B q x i then codeQ q i else stop p

theorem select_safe (hy : Available n m (widthN (k+m)) Y)
    (ha : Available n m (p+1) A) (B : ℕ) :
    Live n (price k m p) (select n k m p B A Y) := by
  apply concat_safe (firstPair_safe _)
  apply concat_safe (checks_safe hy B)
  have hh := Nat.le_add_right (n+2) (effort k m)
  exact GroupQuery.transfer_live (check_ready _ _ _)
    (fun i hi => (marker_ready n p m i hi).weaken hh)
    (fun i hi => (ha i hi).weaken ((Nat.le_add_right _ _).trans hh))

theorem select_ready (n k m p : ℕ) :
    Available (n+price k m p) m (p+1) (allowed n k m p) := by
  rw [price,← Nat.add_assoc,← Nat.add_assoc]
  exact GroupQuery.transfer_ready _ _ _

theorem select_run (hy : values v Y (PulseRoute.length q x)) (ha : values v A (codeQ q))
    (h : Runs n (price k m p) (select n k m p B A Y) v) :
    values v (allowed n k m p) (eligible B q x) := by
  obtain ⟨hz,h'⟩ := concat_run h
  obtain ⟨hc,ht⟩ := concat_run h'
  have he := GroupQuery.transfer_runs (marker_read (firstPair_run hz) m p) ha ht
  intro i
  have hh := he i
  rw [GroupQuery.select,Function.comp_apply,checked hy (firstPair_run hz) hc i] at hh
  rw [eligible,PulseRoute.fit]
  cases hd : decide (num (k+m) B < PulseRoute.length q x i) <;>
    simp only [hd,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true] at hh ⊢ <;> exact hh

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Check TM
section

/-! Binary printer for thresholding addressed keys, including B greater
than the entire count range. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

theorem marker_fast (hl : Fast L) (hp : Fast P) :
    BinaryBank (fun z => marker (L z) (P z)) :=
  fun {_} _ {_} hj => bitAddr_fast hl (nat_eq.comp (hj.pair hp))

theorem clamp_fast (hl : Fast L) (hp : Fast P) :
    Fast (fun z => min (L z) (P z)) := by
  simp only [min_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hl.pair hp)) hl hp

theorem size_fast (hk : Fast K) (hm : Fast M) :
    Fast (fun z => 1+7*widthN (K z+M z)) :=
  nplus (fast_const 1) (nprod (fast_const 7) (RankScan.width_fast (nplus hk hm)))

theorem effort_fast (hk : Fast K) (hm : Fast M) :
    Fast (fun z => effort (K z) (M z)) :=
  nprod (size_fast hk hm) hm

theorem row_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) :
    TableBits (fun z => row (L z) (K z) (M z)) :=
  fun {_} hi => nplus (nplus hl (fast_const 2)) (nprod (size_fast hk hm) hi)

theorem overflow_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) :
    TableBits (fun z => overflow (L z) (K z) (M z)) :=
  fun {_} hi => nplus (row_fast hl hk hm hi)
    (nprod (fast_const 7) (RankScan.width_fast (nplus hk hm)))

theorem checks_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hr : Fast R)
    (hy : BinaryBank U) :
    TableRows (fun z => checks (L z) (K z) (M z) (R z) (U z)) := by
  intro i hi
  apply tile_fast (size_fast hk hm) hi
  intro a b ha hb
  exact compare_fast (row_fast hl hk hm ha)
    (fixedWord_fast hl (clamp_fast hr (nplus hk hm))) (hy ha) hb

theorem price_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => price (K z) (M z) (P z)) :=
  nplus (fast_const 2) (nplus (effort_fast hk hm)
    (nprod (nprod (fast_const 4) (succ_fast.comp hp)) hm))

theorem select_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R)
    (ha : BinaryBank V) (hy : BinaryBank U) :
    TableRows (fun z => select (L z) (K z) (M z) (P z) (R z) (V z) (U z)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  have he := effort_fast hk hm
  exact concat_fast he (checks_fast hl hk hm hr hy)
    (GroupQuery.transfer_fast (M:=M) (nplus (nplus hl (fast_const 2)) he)
      (succ_fast.comp hp) (overflow_fast hl hk hm) (marker_fast hl hp) ha) hj

theorem allowed_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun z => allowed (L z) (K z) (M z) (P z)) :=
  fun {_} hi => GroupQuery.sent_fast (nplus (nplus hl (fast_const 2)) (effort_fast hk hm))
    (succ_fast.comp hp) hi

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Target
section

/-! Addressing every target slot without wraparound when a local
position exceeds the source and request count. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

def target (n k m p B : ℕ) (i : ℕ) :=
  if i%B ≤ k+m then allowed n k m p (i/B) else marker n p i
def destinations (n k m p B : ℕ) (i : ℕ) :=
  joinAt (p+1) (target n k m p B i) (fixedWord n (min (i%B) (k+m)))

theorem target_ready (n k m p B : ℕ) :
    Available (n+price k m p) (m*B) (p+1+widthN (k+m)) (destinations n k m p B) := by
  have hz : n+2 ≤ n+price k m p := Nat.add_le_add_left (Nat.le_add_right _ _) _
  intro i hi
  have hb : 0 < B := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
  apply join_safe
  · unfold target
    split
    · exact select_ready n k m p _ ((Nat.div_lt_iff_lt_mul hb).mpr hi)
    exact (marker_ready n p (m*B) i hi).weaken hz
  exact (fixedWord_safe _ _ _).weaken hz

theorem targets (hy : values v Y (PulseRoute.length q x)) (ha : values v A (codeQ q))
    (h : Runs n (price k m p) (select n k m p B A Y) v) :
    values v (destinations n k m p B) (cells B q x) := by
  intro i
  let s := (finProdFinEquiv.symm i).1
  let j := (finProdFinEquiv.symm i).2
  have hz := firstPair_run (concat_run h).1
  have hh : Encodes v (p+1) (target n k m p B i.val)
      (if j.val ≤ k+m then eligible B q x s else stop p).val := by
    change Encodes v (p+1)
      (if j.val ≤ k+m then allowed n k m p s.val else marker n p i.val) _
    split
    · exact select_run hy ha h s
    exact marker_read hz (m*B) p i
  exact zip (z:=num (k+m) j.val) hh (fixedWord_run hz _ _)

theorem target_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => target (L z) (K z) (M z) (P z) (R z)) := by
  intro i hi j hj
  have h := TMDiv.nat_mod.comp (hi.pair hr)
  have he := EffectiveLibraryBinary.nat_le.comp (h.pair (nplus hk hm))
  have hf := A2TM.choose (p:=fun z => i z%R z ≤ K z+M z) he
    (allowed_fast hl hk hm hp (TMDiv.nat_div.comp (hi.pair hr)) hj)
    (marker_fast hl hp hi hj)
  simpa only [target,ite_apply] using hf

theorem destinations_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => destinations (L z) (K z) (M z) (P z) (R z)) :=
  fun {_} hi => joinAt_fast (succ_fast.comp hp) (target_fast hl hk hm hp hr hi)
    (fixedWord_fast hl (clamp_fast (TMDiv.nat_mod.comp (hi.pair hr)) (nplus hk hm)))

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Index
section

/-! The mask-only metadata common to gathering and scattering. It is
independent of the contents of the local words. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

def span (k m p : ℕ) := p+1+widthN (k+m)
def cost (k m p : ℕ) := count k m p + price k m p
def space (n k m p : ℕ) := n+cost k m p
def metadata (n k m p B : ℕ) (X A : DataBank) :=
  concatAt (count k m p) (numbers n k m p X A)
    (select (n+count k m p) k m p B A (lengths n k m p))
def queries (n k m p B : ℕ) := destinations (n+count k m p) k m p B

theorem metadata_safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) (B : ℕ) :
    Live n (cost k m p) (metadata n k m p B X A) :=
  concat_safe (safe hx ha) (select_safe (available hx ha).2
    (fun i hi => (ha i hi).weaken (Nat.le_add_right _ _)) B)

theorem metadata_ready (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) (B : ℕ) :
    Available (space n k m p) k (span k m p) (keys n k m p X A) ∧
    Available (space n k m p) (m*B) (span k m p) (queries n k m p B) ∧
    Available (space n k m p) m (widthN (k+m)) (lengths n k m p) := by
  rw [space,cost,← Nat.add_assoc]
  obtain ⟨h₁,h₂⟩ := available hx ha
  exact ⟨fun i hi => (h₁ i hi).weaken (Nat.le_add_right _ _),target_ready _ _ _ _ _,
    fun i hi => (h₂ i hi).weaken (Nat.le_add_right _ _)⟩

theorem metadata_read (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (h : Runs n (cost k m p) (metadata n k m p B X A) v) :
    values v (keys n k m p X A) (index q x) ∧
    values v (queries n k m p B) (cells B q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hr,hl⟩ := counted hq hx h₁
  exact ⟨hr,targets hl hq h₂,hl⟩

theorem span_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => span (K z) (M z) (P z)) :=
  nplus (succ_fast.comp hp) (RankScan.width_fast (nplus hk hm))

theorem cost_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => cost (K z) (M z) (P z)) :=
  nplus (count_fast hk hm hp) (price_fast hk hm hp)

theorem space_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => space (L z) (K z) (M z) (P z)) :=
  nplus hl (cost_fast hk hm hp)

theorem metadata_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    TableRows (fun z => metadata (L z) (K z) (M z) (P z) (R z) (U z) (V z)) :=
  fun {_} hi => concat_fast (count_fast hk hm hp) (numbers_fast hl hk hm hp hx ha)
    (select_fast (nplus hl (count_fast hk hm hp)) hk hm hp hr ha (lengths_fast hl hk hm hp)) hi

theorem queries_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => queries (L z) (K z) (M z) (P z) (R z)) :=
  fun {_} hi => destinations_fast (nplus hl (count_fast hk hm hp)) hk hm hp hr hi

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Read
section

/-! Collect all group payloads and lengths, inserting zero on every miss.
Exactly the same mask-dependent metadata is used in either direction. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

namespace Read

def fee (k m p w B : ℕ) :=
  cost k m p + GroupQuery.total k (m*B) (span k m p) (w+1)
def rows (n k m p w B : ℕ) (X A Y : DataBank) :=
  concatAt (cost k m p) (metadata n k m p B X A)
    (GroupQuery.rows (space n k m p) k (m*B) (span k m p) (w+1)
      (keys n k m p X A) Y (queries n k m p B))
def payload (n k m p w B : ℕ) :=
  GroupQuery.resultBank (space n k m p) k (m*B) (span k m p) (w+1)

theorem valid (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n k (w+1) Y) :
    GroupQuery.Valid (space n k m p) (span k m p) (w+1) k (m*B)
      (keys n k m p X A) Y (queries n k m p B) := by
  obtain ⟨hs,hd,_⟩ := metadata_ready hx ha B
  exact ⟨⟨hs,fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)⟩,hd⟩

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n k (w+1) Y) :
    Live n (fee k m p w B) (rows n k m p w B X A Y) :=
  concat_safe (metadata_safe hx ha B) (GroupQuery.live (valid (B:=B) hx ha hy))

theorem output (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n k (w+1) Y) :
    Available (n+fee k m p w B) (m*B) (w+1) (payload n k m p w B) ∧
    Available (n+fee k m p w B) m (widthN (k+m)) (lengths n k m p) := by
  rw [fee,← Nat.add_assoc]
  exact ⟨(GroupQuery.room (valid (B:=B) hx ha hy)).2,
    fun i hi => ((metadata_ready hx ha B).2.2 i hi).weaken (Nat.le_add_right _ _)⟩

theorem run (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (hy : values v Y (fun i => body (x i)))
    (h : Runs n (fee k m p w B) (rows n k m p w B X A Y) v) :
    values v (payload n k m p w B) (PulseRoute.payload B q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hs,hd,hl⟩ := metadata_read hq hx h₁
  have hj : GroupQuery.Read v (PulseRoute.original q x) (cells B q x)
      (keys n k m p X A) Y (queries n k m p B) := ⟨fun i => ⟨hs i,hy i⟩,hd⟩
  exact ⟨(GroupQuery.action hj h₂).2,hl⟩

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    Fast (fun z => fee (K z) (M z) (P z) (W z) (R z)) :=
  nplus (cost_fast hk hm hp)
    (GroupQuery.total_fast hk (nprod hm hr) (span_fast hk hm hp) (succ_fast.comp hw))

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) (hy : BinaryBank Z) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (R z) (U z) (V z) (Z z)) :=
  fun {_} hi => concat_fast (cost_fast hk hm hp) (metadata_fast hl hk hm hp hr hx ha)
    (GroupQuery.rows_fast (space_fast hl hk hm hp) hk (nprod hm hr) (span_fast hk hm hp)
      (succ_fast.comp hw) (keys_fast hl hk hm hp hx ha) hy (queries_fast hl hk hm hp hr)) hi

theorem payload_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    BinaryBank (fun z => payload (L z) (K z) (M z) (P z) (W z) (R z)) :=
  fun {_} hi => GroupQuery.result_fast (space_fast hl hk hm hp) hk (nprod hm hr)
    (span_fast hk hm hp) (succ_fast.comp hw) hi

end Read
end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Write
section

/-! Return the processed local values to their original physical addresses.
Exactly the same mask-dependent metadata is used in either direction. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupWire
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool}

open RankScan (values)
open PulseRoute (Source mask position num index cells body back spill)
open PulseSparse (Requests key codeQ stop)
open BitCircuit (code width)
variable {k w B a b : ℕ} {Y A : DataBank} {q : Requests p m} {x : Source p w k}
variable {L K M P W R : ℕ → ℕ} {U V Z : ℕ → DataBank}

namespace Write

def fee (k m p w B : ℕ) :=
  cost k m p + GroupQuery.total (m*B) k (span k m p) (w+1)
def rows (n k m p w B : ℕ) (X A Y : DataBank) :=
  concatAt (cost k m p) (metadata n k m p B X A)
    (GroupQuery.rows (space n k m p) (m*B) k (span k m p) (w+1)
      (queries n k m p B) Y (keys n k m p X A))
def payload (n k m p w B : ℕ) :=
  GroupQuery.resultBank (space n k m p) (m*B) k (span k m p) (w+1)

theorem valid (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n (m*B) (w+1) Y) :
    GroupQuery.Valid (space n k m p) (span k m p) (w+1) (m*B) k
      (queries n k m p B) Y (keys n k m p X A) := by
  obtain ⟨hs,hd,_⟩ := metadata_ready hx ha B
  exact ⟨⟨hd,fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)⟩,hs⟩

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n (m*B) (w+1) Y) :
    Live n (fee k m p w B) (rows n k m p w B X A Y) :=
  concat_safe (metadata_safe hx ha B) (GroupQuery.live (valid (B:=B) hx ha hy))

theorem output (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n (m*B) (w+1) Y) :
    Available (n+fee k m p w B) k (w+1) (payload n k m p w B) ∧
    Available (n+fee k m p w B) m (widthN (k+m)) (lengths n k m p) := by
  rw [fee,← Nat.add_assoc]
  exact ⟨(GroupQuery.room (valid (B:=B) hx ha hy)).2,
    fun i hi => ((metadata_ready hx ha B).2.2 i hi).weaken (Nat.le_add_right _ _)⟩

theorem run (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (hy : values v Y (PulseRoute.payload B q x))
    (h : Runs n (fee k m p w B) (rows n k m p w B X A Y) v) :
    values v (payload n k m p w B) (fun i => (back B q x i).2) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hs,hd,hl⟩ := metadata_read hq hx h₁
  have hj : GroupQuery.Read v (PulseRoute.placed B q x) (index q x)
      (queries n k m p B) Y (keys n k m p X A) := ⟨fun i => ⟨hd i,hy i⟩,hs⟩
  exact ⟨(GroupQuery.action hj h₂).2,hl⟩

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    Fast (fun z => fee (K z) (M z) (P z) (W z) (R z)) :=
  nplus (cost_fast hk hm hp)
    (GroupQuery.total_fast (nprod hm hr) hk (span_fast hk hm hp) (succ_fast.comp hw))

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) (hy : BinaryBank Z) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (R z) (U z) (V z) (Z z)) :=
  fun {_} hi => concat_fast (cost_fast hk hm hp) (metadata_fast hl hk hm hp hr hx ha)
    (GroupQuery.rows_fast (space_fast hl hk hm hp) (nprod hm hr) hk (span_fast hk hm hp)
      (succ_fast.comp hw) (queries_fast hl hk hm hp hr) hy (keys_fast hl hk hm hp hx ha)) hi

theorem payload_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    BinaryBank (fun z => payload (L z) (K z) (M z) (P z) (W z) (R z)) :=
  fun {_} hi => GroupQuery.result_fast (space_fast hl hk hm hp) (nprod hm hr) hk
    (span_fast hk hm hp) (succ_fast.comp hw) hi

end Write
end FourierSchur.OriginalAlphabet.GroupWire

end
end
