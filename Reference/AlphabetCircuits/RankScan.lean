import Reference.Uniformity.RankTM
import Reference.Interactions.NextTracePlan
import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.AlphabetCircuits.Generators

-- Original Alphabet Rank Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem next_base (n m p i : ℕ) : base n m p (i+1) = gate n m p i+4*widthN m := by sorry

theorem out_ready (n m p i : ℕ) : Accepts (base n m p i) (widthN m) (out n m p i) := by sorry

theorem ready (n m p : ℕ) : Available (n+cost m p) m (widthN m) (out n m p) := by sorry

theorem safe (h : Available n m p X) : Live n (cost m p) (scan n m p X) := by sorry

def values (v : ℕ → Bool) (X : DataBank) (x : Fin m → Word p) :=
  ∀ i : Fin m, Encodes v p (X i.val) (x i).val

theorem part (h : Runs n (cost m p) (scan n m p X) v) (hi : i < m-1) :
    Runs (base n m p i) (unit p m) (body n m p X i) v := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      else (SmallValid.incr (rank x i)).val := by sorry

theorem compute (hx : Monotone x) (hv : values v X x) (h : Runs n (cost m p) (scan n m p X) v) :
    values v (out n m p) (rank x) := by sorry

theorem permuted (σ : Equiv.Perm (Fin m)) (ho : Monotone (x ∘ σ))
    (hs : ∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j)
    (hv : values v X (x ∘ σ)) (h : Runs n (cost m p) (scan n m p X) v) :
    values v (out n m p) (rank x ∘ σ) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem width_fast (hm : Fast M) : Fast (fun q => widthN (M q)) := by sorry

theorem unit_fast (hp : Fast P) (hm : Fast M) : Fast (fun q => unit (P q) (M q)) := by sorry

theorem base_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => base (L q) (M q) (P q) (I q)) := by sorry

theorem flag_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => flag (L q) (M q) (P q) (I q)) := by sorry

theorem plus_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => plus (L q) (M q) (P q) (I q)) := by sorry

theorem gate_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (hi : Fast I) :
    Fast (fun q => gate (L q) (M q) (P q) (I q)) := by sorry

theorem out_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun q => out (L q) (M q) (P q)) := by sorry

theorem body_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) (hi : Fast I) :
    TableRows (fun q => body (L q) (M q) (P q) (A q) (I q)) := by sorry

theorem cost_fast (hm : Fast M) (hp : Fast P) :
    Fast (fun q => cost (M q) (P q)) := by sorry

theorem scan_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    TableRows (fun q => scan (L q) (M q) (P q) (A q)) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bare (h : Available n m p X) : ReadyRows n p 0 m X X := by sorry

theorem keys (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m a (keyBank b m (stableBank n m a b X Y)) := by sorry

theorem positions (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m (widthN m) (placeBank b (stableBank n m a b X Y)) := by sorry

theorem payloads (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m b (stableBank n m a b X Y) := by sorry

theorem sorted (hv : values v X x) (h : Runs n (stableCost m p 0) (stableRows n m p 0 X X) v) :
    ∃ σ : Equiv.Perm (Fin m), Monotone (x ∘ σ) ∧
      (∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j) ∧
      values v (keyBank 0 m (stableBank n m p 0 X X)) (x ∘ σ) ∧
      values v (placeBank 0 (stableBank n m p 0 X X)) (tag ∘ σ) := by sorry

theorem unsorted {y : Fin m → Word b} (hi : values v X (tag ∘ σ))
    (hy : values v Y (y ∘ σ))
    (h : Runs n (stableCost m (widthN m) b) (stableRows n m (widthN m) b X Y) v) :
    values v (stableBank n m (widthN m) b X Y) y := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (ids n m p X) (out (start n m p) m p) := by sorry

theorem live (h : Available n m p X) : Live n (fee m p) (tape n m p X) := by sorry

theorem legible (h : Available n m p X) :
    Available (n+fee m p) m (widthN m) (ports n m p X) := by sorry

theorem read (hv : values v X x) (h : Runs n (fee m p) (tape n m p X) v) :
    values v (ports n m p X) (rank x) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Tape TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => start (L q) (M q) (P q)) := by sorry

theorem finish_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) :
    Fast (fun q => finish (L q) (M q) (P q)) := by sorry

theorem labels_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => labels (L q) (M q) (P q) (A q)) := by sorry

theorem ids_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => ids (L q) (M q) (P q) (A q)) := by sorry

theorem fee_fast (hm : Fast M) (hp : Fast P) : Fast (fun q => fee (M q) (P q)) := by sorry

theorem tape_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    TableRows (fun q => tape (L q) (M q) (P q) (A q)) := by sorry

theorem ports_fast (hl : Fast L) (hm : Fast M) (hp : Fast P) (ha : BinaryBank A) :
    BinaryBank (fun q => ports (L q) (M q) (P q) (A q)) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReadyRows (n+2) (a+1) b (k+m) (mixKeys n k X A) (recordBits n k Y) := by sorry

theorem read (h : Read v d q X Y A) (hz : FixedPair v n) :
    RecordInputs v (merge d q) (mixKeys n k X A) (recordBits n k Y) := by sorry

def fee (k m a b : ℕ) := 2+answerCost (k+m) a b
def records (n k m a b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair
    (answerRows (n+2) (k+m) a b (mixKeys n k X A) (recordBits n k Y))
def hit (n k m a b i : ℕ) := answerAddr (n+2) (k+m) a b (k+i)
def data (n k m a b : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (k+m) a b (mixKeys n k X A) (recordBits n k Y) (k+i)

theorem safe (h : Valid n a b k m X Y A) :
    Live n (fee k m a b) (records n k m a b X Y A) := by sorry

theorem accessible (h : Valid n a b k m X Y A) :
    Accepts (n+fee k m a b) m (hit n k m a b) ∧
    Available (n+fee k m a b) m b (data n k m a b X Y A) := by sorry

theorem result (hx : Read v d q X Y A) (h : Runs n (fee k m a b) (records n k m a b X Y A) v)
    (i : Fin m) :
    v (hit n k m a b i.val) = (lookup d q i).1 ∧
      Encodes v b (data n k m a b X Y A i.val)
        (SortedJoin.answer (merge d q) (Fin.natAdd k i)).2.2.2.val := by sorry

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Query TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem empty_fast (hl : Fast L) : BinaryBank (fun z => empty (L z)) := by sorry

theorem data_source_fast (hl : Fast L) (hk : Fast K) (hy : BinaryBank V) :
    BinaryBank (fun z => recordBits (L z) (K z) (V z)) := by sorry

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => fee (K z) (M z) (P z) (W z)) := by sorry

theorem records_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    TableRows (fun z => records (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) := by sorry

theorem hit_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    TableBits (fun z => hit (L z) (K z) (M z) (P z) (W z)) := by sorry

theorem data_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    BinaryBank (fun z => data (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (4*b*m) (transfer n m b C X Y) := by sorry

theorem transfer_ready (n m b : ℕ) : Available (n+4*b*m) m b (sent n b) := by sorry

theorem transfer_runs {C : ℕ → ℕ} {x y : Fin m → Word b}
    (hx : RankScan.values v X x) (hy : RankScan.values v Y y)
    (h : Runs n (4*b*m) (transfer n m b C X Y) v) :
    RankScan.values v (sent n b) (select (v ∘ C) x y) := by sorry

theorem transfer_fast {C : ℕ → ℕ → ℕ} (hl : Fast L) (hw : Fast W)
    (hc : TableBits C) (hx : BinaryBank U) (hy : BinaryBank V) :
    TableRows (fun z => transfer (L z) (M z) (W z) (C z) (U z) (V z)) := by sorry

theorem sent_fast (hl : Fast L) (hw : Fast W) :
    BinaryBank (fun z => sent (L z) (W z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (total k m a b) (rows n k m a b X Y A) := by sorry

theorem room (h : Valid n a b k m X Y A) :
    Accepts (n+total k m a b) m (hit n k m a b) ∧
    Available (n+total k m a b) m b (resultBank n k m a b) := by sorry

theorem action (hx : Read v d q X Y A)
    (h : Runs n (total k m a b) (rows n k m a b X Y A) v) :
    (∀ i : Fin m, v (hit n k m a b i.val) = (lookup d q i).1) ∧
    RankScan.values v (resultBank n k m a b) (fun i => (lookup d q i).2) := by sorry

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Rank Gather TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => total (K z) (M z) (P z) (W z)) := by sorry

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hx : BinaryBank U) (hy : BinaryBank V) (ha : BinaryBank B) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (U z) (V z) (B z)) := by sorry

theorem result_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    BinaryBank (fun z => resultBank (L z) (K z) (M z) (P z) (W z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupQuery

end
end

-- Original Alphabet Group Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if j < a then u.val.testBit j else v.val.testBit (j-a) := by sorry

theorem zip {u : Word a} {z : Word b} {L R : ℕ → ℕ}
    (hl : Encodes v a L u.val) (hr : Encodes v b R z.val) :
    Encodes v (a+b) (joinAt a L R) (PulseRoute.zipKey (u,z)).val := by sorry

theorem absent (q : Requests p m) (i : Fin m) :
    (codeQ q i).val.testBit p = !decide (codeQ q i < stop p) := by sorry

theorem source_keys (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i))) :
    values v (mixBanks k X A) (PulseRoute.tape q x) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Ranks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (n+ranks k m p) (k+m) (widthN (k+m)) (positions n k m p X A) := by sorry

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) :
    Live n (count k m p) (numbers n k m p X A) := by sorry

theorem available (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) :
    Available (n+count k m p) k (p+1+widthN (k+m)) (keys n k m p X A) ∧
    Available (n+count k m p) m (widthN (k+m)) (lengths n k m p) := by sorry

theorem rank_zero (h : Runs n (ranks k m p) (sorted n k m p X A) v) : FixedPair v n := by sorry

theorem counted (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (h : Runs n (count k m p) (numbers n k m p X A) v) :
    values v (keys n k m p X A) (index q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Ranks TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => ranks (K z) (M z) (P z)) := by sorry

theorem positions_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    BinaryBank (fun z => positions (L z) (K z) (M z) (P z) (U z) (V z)) := by sorry

theorem keys_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    BinaryBank (fun z => keys (L z) (K z) (M z) (P z) (U z) (V z)) := by sorry

theorem lengths_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun z => lengths (L z) (K z) (M z) (P z)) := by sorry

theorem count_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => count (K z) (M z) (P z)) := by sorry

theorem numbers_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    TableRows (fun z => numbers (L z) (K z) (M z) (P z) (U z) (V z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem marker_ready (z p m : ℕ) : Available (z+2) m (p+1) (marker z p) := by sorry

theorem marker_read {z : ℕ} (hz : FixedPair v z) (m p : ℕ) :
    values v (marker z p) (fun _ : Fin m => stop p) := by sorry

def effort (k m : ℕ) := (1+7*widthN (k+m))*m
def row (n k m i : ℕ) := n+2+(1+7*widthN (k+m))*i
def overflow (n k m i : ℕ) := row n k m i + 7*widthN (k+m)
def checks (n k m B : ℕ) (Y : DataBank) :=
  tile (1+7*widthN (k+m))
    (fun i => compareRows (row n k m i) (fixedWord n (min B (k+m))) (Y i))

theorem checks_safe (hy : Available n m (widthN (k+m)) Y) (B : ℕ) :
    Live (n+2) (effort k m) (checks n k m B Y) := by sorry

theorem check_ready (n k m : ℕ) : Accepts (n+2+effort k m) m (overflow n k m) := by sorry

theorem checked (hy : values v Y (PulseRoute.length q x)) (hz : FixedPair v n)
    (h : Runs (n+2) (effort k m) (checks n k m B Y) v) (i : Fin m) :
    v (overflow n k m i.val) = decide (num (k+m) B < PulseRoute.length q x i) := by sorry

def price (k m p : ℕ) := 2+(effort k m + 4*(p+1)*m)
def select (n k m p B : ℕ) (A Y : DataBank) :=
  concatAt 2 firstPair (concatAt (effort k m) (checks n k m B Y)
    (GroupQuery.transfer (n+2+effort k m) m (p+1) (overflow n k m) (marker n p) A))
def allowed (n k m p : ℕ) := GroupQuery.sent (n+2+effort k m) (p+1)
def eligible (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin m) :=
  if PulseRoute.fit B q x i then codeQ q i else stop p

theorem select_safe (hy : Available n m (widthN (k+m)) Y)
    (ha : Available n m (p+1) A) (B : ℕ) :
    Live n (price k m p) (select n k m p B A Y) := by sorry

theorem select_ready (n k m p : ℕ) :
    Available (n+price k m p) m (p+1) (allowed n k m p) := by sorry

theorem select_run (hy : values v Y (PulseRoute.length q x)) (ha : values v A (codeQ q))
    (h : Runs n (price k m p) (select n k m p B A Y) v) :
    values v (allowed n k m p) (eligible B q x) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Check TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryBank (fun z => marker (L z) (P z)) := by sorry

theorem clamp_fast (hl : Fast L) (hp : Fast P) :
    Fast (fun z => min (L z) (P z)) := by sorry

theorem size_fast (hk : Fast K) (hm : Fast M) :
    Fast (fun z => 1+7*widthN (K z+M z)) := by sorry

theorem effort_fast (hk : Fast K) (hm : Fast M) :
    Fast (fun z => effort (K z) (M z)) := by sorry

theorem row_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) :
    TableBits (fun z => row (L z) (K z) (M z)) := by sorry

theorem overflow_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) :
    TableBits (fun z => overflow (L z) (K z) (M z)) := by sorry

theorem checks_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hr : Fast R)
    (hy : BinaryBank U) :
    TableRows (fun z => checks (L z) (K z) (M z) (R z) (U z)) := by sorry

theorem price_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => price (K z) (M z) (P z)) := by sorry

theorem select_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R)
    (ha : BinaryBank V) (hy : BinaryBank U) :
    TableRows (fun z => select (L z) (K z) (M z) (P z) (R z) (V z) (U z)) := by sorry

theorem allowed_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun z => allowed (L z) (K z) (M z) (P z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Target
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (n+price k m p) (m*B) (p+1+widthN (k+m)) (destinations n k m p B) := by sorry

theorem targets (hy : values v Y (PulseRoute.length q x)) (ha : values v A (codeQ q))
    (h : Runs n (price k m p) (select n k m p B A Y) v) :
    values v (destinations n k m p B) (cells B q x) := by sorry

theorem target_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => target (L z) (K z) (M z) (P z) (R z)) := by sorry

theorem destinations_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => destinations (L z) (K z) (M z) (P z) (R z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (cost k m p) (metadata n k m p B X A) := by sorry

theorem metadata_ready (hx : Available n k (p+1) X) (ha : Available n m (p+1) A) (B : ℕ) :
    Available (space n k m p) k (span k m p) (keys n k m p X A) ∧
    Available (space n k m p) (m*B) (span k m p) (queries n k m p B) ∧
    Available (space n k m p) m (widthN (k+m)) (lengths n k m p) := by sorry

theorem metadata_read (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (h : Runs n (cost k m p) (metadata n k m p B X A) v) :
    values v (keys n k m p X A) (index q x) ∧
    values v (queries n k m p B) (cells B q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by sorry

theorem span_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => span (K z) (M z) (P z)) := by sorry

theorem cost_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => cost (K z) (M z) (P z)) := by sorry

theorem space_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun z => space (L z) (K z) (M z) (P z)) := by sorry

theorem metadata_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) :
    TableRows (fun z => metadata (L z) (K z) (M z) (P z) (R z) (U z) (V z)) := by sorry

theorem queries_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hr : Fast R) :
    BinaryBank (fun z => queries (L z) (K z) (M z) (P z) (R z)) := by sorry

end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (keys n k m p X A) Y (queries n k m p B) := by sorry

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n k (w+1) Y) :
    Live n (fee k m p w B) (rows n k m p w B X A Y) := by sorry

theorem output (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n k (w+1) Y) :
    Available (n+fee k m p w B) (m*B) (w+1) (payload n k m p w B) ∧
    Available (n+fee k m p w B) m (widthN (k+m)) (lengths n k m p) := by sorry

theorem run (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (hy : values v Y (fun i => body (x i)))
    (h : Runs n (fee k m p w B) (rows n k m p w B X A Y) v) :
    values v (payload n k m p w B) (PulseRoute.payload B q x) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by sorry

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    Fast (fun z => fee (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) (hy : BinaryBank Z) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (R z) (U z) (V z) (Z z)) := by sorry

theorem payload_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    BinaryBank (fun z => payload (L z) (K z) (M z) (P z) (W z) (R z)) := by sorry

end Read
end FourierSchur.OriginalAlphabet.GroupWire

end
end

-- Original Alphabet Group Write
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (queries n k m p B) Y (keys n k m p X A) := by sorry

theorem safe (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n (m*B) (w+1) Y) :
    Live n (fee k m p w B) (rows n k m p w B X A Y) := by sorry

theorem output (hx : Available n k (p+1) X) (ha : Available n m (p+1) A)
    (hy : Available n (m*B) (w+1) Y) :
    Available (n+fee k m p w B) k (w+1) (payload n k m p w B) ∧
    Available (n+fee k m p w B) m (widthN (k+m)) (lengths n k m p) := by sorry

theorem run (hq : values v A (codeQ q)) (hx : values v X (fun i => key (mask x i)))
    (hy : values v Y (PulseRoute.payload B q x))
    (h : Runs n (fee k m p w B) (rows n k m p w B X A Y) v) :
    values v (payload n k m p w B) (fun i => (back B q x i).2) ∧
    values v (lengths n k m p) (PulseRoute.length q x) := by sorry

theorem fee_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    Fast (fun z => fee (K z) (M z) (P z) (W z) (R z)) := by sorry

theorem rows_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hx : BinaryBank U) (ha : BinaryBank V) (hy : BinaryBank Z) :
    TableRows (fun z => rows (L z) (K z) (M z) (P z) (W z) (R z) (U z) (V z) (Z z)) := by sorry

theorem payload_fast (hl : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R) :
    BinaryBank (fun z => payload (L z) (K z) (M z) (P z) (W z) (R z)) := by sorry

end Write
end FourierSchur.OriginalAlphabet.GroupWire

end
end
