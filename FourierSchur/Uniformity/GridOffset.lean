import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.SchurTransform.Padding
import FourierSchur.QueryCircuits.QueryKeyCost

-- Small Uniform Chronology Grid Offset
section

/-! # Recovering global row offsets by a prefix scan of the terminal GT level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem add_indices {P Q : ℕ → ℕ} (hi : i ≤ m) (hj : j ≤ m) (_hs : i+j ≤ m)
    (ha : Encodes v (digits m) P (idx m i).val)
    (hb : Encodes v (digits m) Q (idx m j).val)
    (hr : Runs n (sumFee (digits m)) (sumRows n P Q) v) :
    Encodes v (digits m) (sumWord n) (idx m (i+j)).val := by
  have ht := stores_nat.mp (sum_run (x:=BitVec.ofFin (idx m i))
    (y:=BitVec.ofFin (idx m j)) ha hb hr)
  rw [BitVec.toNat_add] at ht
  change Encodes v _ _ (((idx m i).val + (idx m j).val)%2^digits m) at ht
  rw [idx_val hi,idx_val hj] at ht
  exact ht

def gridRowBase (n m i : ℕ) := n+2+sumFee (digits m)*i
def offsetPort (n m i : ℕ) :=
  if i=0 then fixedWord n 0 else sumWord (gridRowBase n m (i-1))
def offsetPrice (m h : ℕ) := 2+sumFee (digits m)*h
def offsetProgram (n m h : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (sumFee (digits m)) (fun i =>
    sumRows (gridRowBase n m i) (offsetPort n m i) (A (h-1+h*i))))

theorem offset_before (n m i : ℕ) :
    Accepts (gridRowBase n m i) (digits m) (offsetPort n m i) := by
  cases i with
  | zero =>
    simpa only [gridRowBase,offsetPort,if_true,Nat.mul_zero,Nat.add_zero]
      using fixedWord_safe n 0 (digits m)
  | succ i =>
    rw [offsetPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    simpa only [gridRowBase,Nat.mul_succ,Nat.add_assoc] using
      sum_before (gridRowBase n m i) (digits m)

theorem offset_available (n m h : ℕ) :
    Available (n+offsetPrice m h) (h+1) (digits m) (offsetPort n m) := by
  intro i hi
  refine (offset_before n m i).weaken ?_
  rw [offsetPrice,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (show i≤h by omega)) _

theorem offset_safe (ha : Available n (h*h) (digits m) A) :
    Live n (offsetPrice m h) (offsetProgram n m h A) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  have ht : h-1+h*i < h*h := cell_limit hi (by omega)
  exact sum_safe (offset_before n m i) ((ha _ ht).weaken (by omega))

theorem offset_action (ha : WordBank v A G.grid)
    (hs : Runs n (offsetPrice m h) (offsetProgram n m h A) v) (i : ℕ) (hi : i≤h) :
    Encodes v (digits m) (offsetPort n m i) (idx m (G.offset i)).val := by
  induction i with
  | zero =>
    rw [offsetPort,if_pos rfl,G.offset_zero,idx_val (Nat.zero_le _)]
    exact fixedWord_run (firstPair_run (concat_run hs).1) _ _
  | succ i ih =>
    let p : Fin h := ⟨i,hi⟩
    let t : Fin h := ⟨h-1,by omega⟩
    have hg := ha (slot p t)
    rw [G.grid_slot] at hg
    have hu : G.offset (i+1) = G.offset i + G.length p t := G.offset_succ p
    rw [offsetPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,hu]
    exact add_indices (G.offset_le _) (G.length_le _ _) (by rw [← hu];exact G.offset_le _)
      (ih (by omega)) hg (tile_run (concat_run hs).2 i hi)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Intervals
section

/-! # Recovering all global interval starts from the previous level and the terminal prefix scan -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def oldLevel (z h : ℕ) (A : DataBank) (i : ℕ) :=
  if i%h=0 then fixedWord z 0 else A (i-1)
def intervalCount (m h : ℕ) := offsetPrice m h+sumFee (digits m)*(h*h)
def startBase (n m h i : ℕ) := n+offsetPrice m h+sumFee (digits m)*i
def intervalBank (n m h i : ℕ) := sumWord (startBase n m h i)
def intervalRows (n m h : ℕ) (A : DataBank) :=
  concatAt (offsetPrice m h) (offsetProgram n m h A)
    (tile (sumFee (digits m)) (fun i => sumRows (startBase n m h i)
      (offsetPort n m (i/h)) (oldLevel n h A i)))

theorem interval_safe (ha : Available n (h*h) (digits m) A) :
    Live n (intervalCount m h) (intervalRows n m h A) := by
  apply concat_safe (offset_safe ha)
  apply tile_safe
  intro i hi
  have hr : i/h < h := (Nat.div_lt_iff_lt_mul (by nlinarith : 0<h)).mpr hi
  apply sum_safe ((offset_available n m h (i/h) (by omega)).weaken (Nat.le_add_right ..))
  unfold oldLevel
  split
  · exact (fixedWord_safe n _ _).weaken (by unfold offsetPrice;omega)
  · exact (ha _ (by omega)).weaken (by omega)

theorem interval_before (n m h : ℕ) :
    Available (n+intervalCount m h) (h*h) (digits m) (intervalBank n m h) := by
  intro i hi
  refine (sum_before (startBase n m h i) (digits m)).weaken ?_
  rw [startBase,intervalCount,← Nat.add_assoc,Nat.add_assoc (n+offsetPrice m h),← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem interval_action (ha : WordBank v A G.grid)
    (hs : Runs n (intervalCount m h) (intervalRows n m h A) v) :
    WordBank v (intervalBank n m h) G.starts := by
  obtain ⟨hh,hj⟩ := concat_run hs
  have hz := firstPair_run (concat_run hh).1
  intro i
  obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  let j := slot r k
  let p := if hp : 0<k.val then G.length r ⟨k.val-1,by omega⟩ else 0
  have hp : G.start j = G.offset r.val + p := G.start_formula r k
  have h₁ : j.val/h=r.val := (grid_coord j).1.symm.trans (by simp [j])
  have h₂ : j.val%h=k.val := (grid_coord j).2.symm.trans (by simp [j])
  have ht : G.offset r.val + p ≤ m := hp ▸ G.start_le j
  have hq : Encodes v (digits m) (oldLevel n h A j.val) (idx m p).val := by
    rw [oldLevel,h₂]
    by_cases hk : k.val=0
    · rw [if_pos hk,show p=0 from dif_neg (by omega),idx_val (Nat.zero_le _)]
      exact fixedWord_run hz _ _
    · rw [if_neg hk]
      let l : Fin h := ⟨k.val-1,by omega⟩
      have he : j.val-1 = (slot r l).val := by
        change k.val+h*r.val-1 = k.val-1+h*r.val
        omega
      have hx := ha (slot r l)
      rw [G.grid_slot] at hx
      rw [he,show p=G.length r l from dif_pos (by omega)]
      exact hx
  have hb := tile_run hj j.val j.isLt
  rw [h₁] at hb
  change Encodes v _ (intervalBank n m h j.val) (idx m (G.start j)).val
  rw [hp]
  exact add_indices (G.offset_le r.val) (by omega) ht (offset_action ha hh _ r.isLt.le) hq hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Intervals TM
section

/-! # Random access to all row scans and interval-start adders -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem gridRowBase_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    Fast (fun q => gridRowBase (l q) (f q) (c q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (sumFee_fast (bits_small.binary.comp hf)) hc)

theorem offsetPort_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => offsetPort (l q) (f q)) := by
  intro i hi j hj
  simp only [offsetPort,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hl (fast_const 0) hj)
    (sumWord_fast (gridRowBase_fast hl hf (nat_sub.comp (hi.pair (fast_const 1)))) hj)

theorem offsetPrice_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => offsetPrice (f q) (c q)) :=
  nplus (fast_const 2) (nprod (sumFee_fast (bits_small.binary.comp hf)) hc)

theorem offsetProgram_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => offsetProgram (l q) (f q) (c q) (S q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (sumFee_fast (bits_small.binary.comp hf)) hj
  intro x y hx hy
  exact sumRows_fast (gridRowBase_fast hl hf hx) (offsetPort_fast hl hf hx)
    (hS (nplus (nat_sub.comp (hc.pair (fast_const 1))) (nprod hc hx))) hy

theorem oldLevel_fast (hl : Fast l) (hc : Fast c) (hS : BinaryBank S) :
    BinaryBank (fun q => oldLevel (l q) (c q) (S q)) := by
  intro i hi j hj
  simp only [oldLevel,ite_apply]
  exact fast_if_eq (z:=0) (TMDiv.nat_mod.comp (hi.pair hc)) (fixedWord_fast hl (fast_const 0) hj)
    (hS (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem intervalCount_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => intervalCount (f q) (c q)) :=
  nplus (offsetPrice_fast hf hc) (nprod (sumFee_fast (bits_small.binary.comp hf)) (nprod hc hc))

theorem startBase_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hg : Fast g) :
    Fast (fun q => startBase (l q) (f q) (c q) (g q)) :=
  nplus (nplus hl (offsetPrice_fast hf hc)) (nprod (sumFee_fast (bits_small.binary.comp hf)) hg)

theorem intervalBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => intervalBank (l q) (f q) (c q)) :=
  fun {_} hi {_} hj => sumWord_fast (startBase_fast hl hf hc hi) hj

theorem intervalRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => intervalRows (l q) (f q) (c q) (S q)) := by
  intro i hi
  apply concat_fast (offsetPrice_fast hf hc) (offsetProgram_fast hl hf hc hS) _ hi
  intro j hj
  apply tile_fast (sumFee_fast (bits_small.binary.comp hf)) hj
  intro x y hx hy
  exact sumRows_fast (startBase_fast hl hf hc hx)
    (offsetPort_fast hl hf (TMDiv.nat_div.comp (hx.pair hc))) (oldLevel_fast hl hc hS hx) hy

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Scatter
section

/-! # Returning row, rank and row offset in one stable interval join -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def nestWord (x : Word a) (y : Word b) : Word (b+a) :=
  ⟨field b x.val y.val,field_bound x.isLt y.isLt⟩

def tripleWidth (m : ℕ) := digits m+(digits m+digits m)
def tripleData (G : LabelConversion.Layout m h) (j : Fin (h*h)) : Word (tripleWidth m) :=
  nestWord (nestWord (idx m (G.offset (coord j).1.val)) (idx m (coord j).2.val))
    (idx m (coord j).1.val)

theorem scatter_wide (G : LabelConversion.Layout m h) (p : Fin (h*h) → Word b) (i : Fin m) :
    LabelConversion.lookup (fun j => (G.starts j,p j)) (fun i => idx m i.val) i =
      p (G.address i) := by
  let u : Updates (digits m) b (h*h) := fun j => (G.starts j,p j)
  let q : Queries (digits m) m := fun i => idx m i.val
  have ok (j : Fin (h*h)) : (u j).1 ≤ q i ↔ j ≤ G.address i :=
    (LabelConversion.idx_le (G.start_le j) i.isLt.le).trans (G.start_le_iff j i)
  have he := (ok _).mpr (le_refl (G.address i))
  obtain ⟨j,hj,hout,hm⟩ := LabelConversion.lookup_spec u q i ⟨_,he⟩
  have hle := (ok j).mp hj
  have hk : (u j).1 ≤ (u (G.address i)).1 :=
    (LabelConversion.idx_le (G.start_le j) (G.start_le _)).mpr (G.start_mono hle)
  have hje := le_antisymm hle ((hm _ he).elim (fun h => (h.not_ge hk).elim) And.right)
  subst j
  exact hout

def tripleWires (n m h i : ℕ) :=
  joinAt (digits m) (fixedWord n (i/h))
    (joinAt (digits m) (fixedWord n (i%h)) (offsetPort n m (i/h)))

theorem interval_head (n m h : ℕ) : n+2 ≤ n+intervalCount m h := by
  unfold intervalCount offsetPrice
  omega

theorem triples_ready (n m h : ℕ) :
    ReadyRows (n+intervalCount m h) (digits m) (tripleWidth m) (h*h)
      (intervalBank n m h) (tripleWires n m h) := by
  refine ⟨interval_before n m h,?_⟩
  intro i hi
  have hr : i/h < h := (Nat.div_lt_iff_lt_mul (by nlinarith : 0<h)).mpr hi
  have hh := interval_head n m h
  exact join_safe ((fixedWord_safe _ _ _).weaken hh)
    (join_safe ((fixedWord_safe _ _ _).weaken hh)
      ((offset_available n m h _ (by omega)).weaken (by unfold intervalCount;omega)))

theorem triples_read (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (intervalCount m h) (intervalRows n m h A) v) :
    RecordInputs v (fun j => (G.starts j,tripleData G j))
      (intervalBank n m h) (tripleWires n m h) := by
  have ht := (concat_run hs).1
  have hz := firstPair_run (concat_run ht).1
  intro j
  refine ⟨interval_action ha hs j,?_⟩
  simp only [tripleWires,← (grid_coord j).1,← (grid_coord j).2]
  exact join_value (idx m (coord j).1.val).isLt
    (read_index ((coord j).1.isLt.le.trans hh) (fixedWord_run hz _ _))
    (join_value (idx m (coord j).2.val).isLt
      (read_index ((coord j).2.isLt.le.trans hh) (fixedWord_run hz _ _))
      (offset_action ha ht _ (coord j).1.isLt.le))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Expand
section

/-! # Decoding all GT interval records into row, rank and offset banks -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def expandGTSize (m h : ℕ) :=
  intervalCount m h + ledgerJoinSize (h*h) m (digits m) (tripleWidth m)
def expandGTRows (n m h : ℕ) (A : DataBank) :=
  concatAt (intervalCount m h) (intervalRows n m h A)
    (ledgerJoinRows (n+intervalCount m h) (h*h) m (digits m) (tripleWidth m)
      (intervalBank n m h) (tripleWires n m h) (slotBank n))
def expandGTBank (n m h : ℕ) :=
  ledgerJoinBank (n+intervalCount m h) (h*h) m (digits m) (tripleWidth m)
    (intervalBank n m h) (tripleWires n m h) (slotBank n)

def rowRankPort (m : ℕ) (B : DataBank) := placeBank (digits m) B
def rowBasePort (m : ℕ) (B : DataBank) := placeBank (digits m) (rowRankPort m B)
def entryOffsets (G : LabelConversion.Layout m h) := fun i : Fin m => idx m (G.offset (G.row i).val)

theorem expandGT_ready (n m h : ℕ) :
    Available (n+intervalCount m h) m (digits m) (slotBank n) :=
  fun _ _ => (fixedWord_safe _ _ _).weaken (interval_head n m h)

theorem expandGT_safe (ha : Available n (h*h) (digits m) A) :
    Live n (expandGTSize m h) (expandGTRows n m h A) :=
  concat_safe (interval_safe ha)
    (ledgerJoin_safe (triples_ready n m h) (expandGT_ready n m h))

theorem expandGT_before (n m h : ℕ) :
    CellBanksReady (n+expandGTSize m h) m (expandGTBank n m h)
      (rowBasePort m (expandGTBank n m h)) (rowRankPort m (expandGTBank n m h)) := by
  rw [expandGTSize,← Nat.add_assoc]
  have hu := (ledgerJoin_before (triples_ready n m h) (expandGT_ready n m h)).2
  unfold tripleWidth at hu
  exact ⟨fun i hi => (split_safe (hu i hi)).1,
    fun i hi => (split_safe (split_safe (hu i hi)).2).2,
    fun i hi => (split_safe (split_safe (hu i hi)).2).1⟩

theorem tripleData_action {P : ℕ → ℕ} (i : Fin m)
    (ht : Encodes v (tripleWidth m) P (tripleData G (G.address i)).val) :
    Encodes v (digits m) P (G.rows i).val ∧
      Encodes v (digits m) (beyond (digits m) (beyond (digits m) P)) (entryOffsets G i).val ∧
      Encodes v (digits m) (beyond (digits m) P) (G.ranks i).val := by
  simp only [tripleData,LabelConversion.Layout.address,LabelConversion.coord_slot,
    nestWord,tripleWidth] at ht
  obtain ⟨hx,hy⟩ := split_value (idx m (G.row i).val).isLt ht
  obtain ⟨hu,hv⟩ := split_value (idx m (G.level i).val).isLt hy
  exact ⟨hx,hv,hu⟩

theorem expandGT_action (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (expandGTSize m h) (expandGTRows n m h A) v) :
    WordBank v (expandGTBank n m h) G.rows ∧
      WordBank v (rowBasePort m (expandGTBank n m h)) (entryOffsets G) ∧
      WordBank v (rowRankPort m (expandGTBank n m h)) G.ranks := by
  obtain ⟨ht,hu⟩ := concat_run hs
  have hz := firstPair_run (concat_run (concat_run ht).1).1
  have hq : WordBank v (slotBank n) (fun i : Fin m => idx m i.val) :=
    fun i => read_index i.isLt.le (fixedWord_run hz _ _)
  have hb := (ledgerJoin_action (triples_read hh ha ht) hq hu).1
  have hrt (i : Fin m) := hb i
  simp only [scatter_wide] at hrt
  exact ⟨fun i => (tripleData_action i (hrt i)).1,fun i => (tripleData_action i (hrt i)).2.1,
    fun i => (tripleData_action i (hrt i)).2.2⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Columns
section

/-! # Recovering cell columns by exact subtraction of row starts -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def columnSweepCost (m h : ℕ) := expandGTSize m h + diffFee (digits m)*m
def columnSweepBase (n m h i : ℕ) := n+expandGTSize m h+diffFee (digits m)*i
def columnSweepRows (n m h : ℕ) (A : DataBank) :=
  concatAt (expandGTSize m h) (expandGTRows n m h A)
    (tile (diffFee (digits m)) (fun i => diffRows (columnSweepBase n m h i) n (digits m)
      (fixedWord n i) (rowBasePort m (expandGTBank n m h) i)))
def columnSweepBank (n m h i : ℕ) := diffWord (columnSweepBase n m h i) (digits m)

theorem columnSweep_safe (ha : Available n (h*h) (digits m) A) :
    Live n (columnSweepCost m h) (columnSweepRows n m h A) := by
  apply concat_safe (expandGT_safe ha)
  apply tile_safe
  intro i hi
  have hp : n+2 ≤ n+expandGTSize m h+diffFee (digits m)*i := by
    have := interval_head n m h
    unfold expandGTSize
    omega
  exact diff_safe hp ((fixedWord_safe _ _ _).weaken hp)
    (((expandGT_before n m h).2.1 _ hi).weaken (Nat.le_add_right ..))

theorem columnSweep_before (n m h : ℕ) :
    CellBanksReady (n+columnSweepCost m h) m (expandGTBank n m h)
      (columnSweepBank n m h) (rowRankPort m (expandGTBank n m h)) := by
  have ht : n+expandGTSize m h ≤ n+columnSweepCost m h := by unfold columnSweepCost;omega
  obtain ⟨hx,_,hr⟩ := expandGT_before n m h
  refine ⟨lift_bank hx ht,?_,lift_bank hr ht⟩
  intro i hi
  refine (diff_before (columnSweepBase n m h i) (digits m)).weaken ?_
  rw [columnSweepBase,columnSweepCost,← Nat.add_assoc,Nat.add_assoc (n+expandGTSize m h),
    ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem column_difference (hz : FixedPair v n) (i : Fin m) {P : ℕ → ℕ}
    (hp : Encodes v (digits m) P (entryOffsets G i).val)
    (hr : Runs t (diffFee (digits m)) (diffRows t n (digits m) (fixedWord n i.val) P) v) :
    Encodes v (digits m) (diffWord t (digits m)) (G.columns i).val := by
  have hx := read_index i.isLt.le (fixedWord_run hz i.val (digits m))
  have ht := stores_nat.mp (diff_run (x:=BitVec.ofFin (idx m i.val))
    (y:=BitVec.ofFin (entryOffsets G i)) hz hx hp hr)
  have hle : BitVec.ofFin (entryOffsets G i) ≤ BitVec.ofFin (idx m i.val) := by
    change (entryOffsets G i).val ≤ (idx m i.val).val
    rw [entryOffsets,idx_val (G.offset_le _),idx_val i.isLt.le]
    exact G.offset_at i
  rw [BitVec.toNat_sub_of_le hle] at ht
  change Encodes v _ _ ((idx m i.val).val-(entryOffsets G i).val) at ht
  rw [entryOffsets,idx_val (G.offset_le _),idx_val i.isLt.le] at ht
  exact read_index ((G.column_le i).trans i.isLt.le) ht

theorem columnSweep_action (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (columnSweepCost m h) (columnSweepRows n m h A) v) :
    CellBanks v G (expandGTBank n m h) (columnSweepBank n m h)
      (rowRankPort m (expandGTBank n m h)) := by
  obtain ⟨ht,hu⟩ := concat_run hs
  have hz := firstPair_run (concat_run (concat_run (concat_run ht).1).1).1
  obtain ⟨hx,hb,hr⟩ := expandGT_action hh ha ht
  exact ⟨hx,fun i => column_difference hz i (hb i) (tile_run hu i.val i.isLt),hr⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Columns TM
section

/-! # Logarithmic-time local indexing for the entire inverse GT sweep -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem tripleWidth_fast (hf : Fast f) :
    Fast (fun q => tripleWidth (f q)) :=
  let he := bits_small.binary.comp hf
  nplus he (nplus he he)

theorem tripleWires_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => tripleWires (l q) (f q) (c q)) := by
  intro i hi j hj
  have he := bits_small.binary.comp hf
  have hx := TMDiv.nat_div.comp (hi.pair hc)
  have hy := TMDiv.nat_mod.comp (hi.pair hc)
  exact joinAt_fast he (fixedWord_fast hl hx)
    (joinAt_fast he (fixedWord_fast hl hy) (offsetPort_fast hl hf hx)) hj

theorem expandGTSize_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => expandGTSize (f q) (c q)) :=
  nplus (intervalCount_fast hf hc)
    (ledgerJoinSize_fast (nprod hc hc) hf (bits_small.binary.comp hf) (tripleWidth_fast hf))

theorem expandGTRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => expandGTRows (l q) (f q) (c q) (S q)) := by
  intro i hi
  have hu := intervalCount_fast hf hc
  exact concat_fast hu (intervalRows_fast hl hf hc hS)
    (ledgerJoinRows_fast (nplus hl hu) (nprod hc hc) hf (bits_small.binary.comp hf)
      (tripleWidth_fast hf) (intervalBank_fast hl hf hc) (tripleWires_fast hl hf hc)
      (slotBank_fast hl)) hi

theorem expandGTBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => expandGTBank (l q) (f q) (c q)) :=
  fun {_} hi => ledgerJoinBank_fast (nplus hl (intervalCount_fast hf hc)) (nprod hc hc) hf
    (bits_small.binary.comp hf) (tripleWidth_fast hf) (intervalBank_fast hl hf hc)
    (tripleWires_fast hl hf hc) (slotBank_fast hl) hi

theorem rowRankPort_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => rowRankPort (f q) (S q)) :=
  fun {_} hi => placeBank_fast (bits_small.binary.comp hf) hS hi

theorem columnSweepCost_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => columnSweepCost (f q) (c q)) :=
  nplus (expandGTSize_fast hf hc) (nprod (diffFee_fast (bits_small.binary.comp hf)) hf)

theorem columnSweepBase_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (he : Fast e) :
    Fast (fun q => columnSweepBase (l q) (f q) (c q) (e q)) :=
  nplus (nplus hl (expandGTSize_fast hf hc))
    (nprod (diffFee_fast (bits_small.binary.comp hf)) he)

theorem columnSweepBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => columnSweepBank (l q) (f q) (c q)) :=
  fun {_} hi {_} hj => diffWord_fast (columnSweepBase_fast hl hf hc hi)
    (bits_small.binary.comp hf) hj

theorem columnSweepRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => columnSweepRows (l q) (f q) (c q) (S q)) := by
  intro i hi
  apply concat_fast (expandGTSize_fast hf hc) (expandGTRows_fast hl hf hc hS) _ hi
  intro j hj
  have he := bits_small.binary.comp hf
  apply tile_fast (diffFee_fast he) hj
  intro x y hx hy
  exact diffRows_fast (columnSweepBase_fast hl hf hc hx) hl he (fixedWord_fast hl hx)
    (placeBank_fast he (rowRankPort_fast hf (expandGTBank_fast hl hf hc)) hx) hy

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Return
section

/-! # Writing the recovered row-major coordinates and alphabet symbols -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

def returnCells (m D : ℕ) (X Y B : DataBank) :=
  interleave (gridRecordWidth m D) (fun i =>
    joinAt (bits m+bits m) (joinAt (bits m) (X i) (Y i)) (B i))

theorem returnCells_safe (hx : Available n m (digits m) X) (hy : Available n m (digits m) Y)
    (hb : Available n m (bits D) B) :
    Accepts n (compactCellsSize m D) (returnCells m D X Y B) := by
  have hw : bits m ≤ digits m := Nat.clog_mono_right 2 (Nat.le_succ m)
  exact interleave_safe (fun i hi => join_safe
    (join_safe (shrink_bank hx hw i hi) (shrink_bank hy hw i hi)) (hb i hi))

theorem returnCoordinate {P : ℕ → ℕ} (i : Fin m)
    (hx : Encodes v (digits m) P (idx m i.val).val) :
    Reads v P (code i) := by
  have hw : width (Fin m) ≤ digits m := Nat.clog_mono_right 2 (Nat.le_succ m)
  exact (reads_word (fin_numbered i)).mpr (fun j hj => fetch_index i.isLt.le hx _ (hj.trans_le hw))

theorem returnCells_read (hu : CellBanks v (actual J) X Y A)
    (hb : storesLetters v B (symbols J)) :
    Reads v (returnCells m D X Y B) (code (cellInput J)) := by
  unfold returnCells
  apply reads_packed
  intro i
  have hy := hu.2.1 i
  rw [LabelConversion.Layout.columns,LabelConversion.actual_column] at hy
  exact ((returnCoordinate (raw J i).1.1 (hu.1 i)).paired
    (returnCoordinate (raw J i).1.2 hy)).paired
    ((reads_word (fin_numbered (symbols J i))).mpr (hb i))

def gtInputPorts (m D : ℕ) := wordAt (0+width (Ledger m D)) (digits m)
def gridRearSpace (m D : ℕ) := width (GT m D)+columnSweepCost m (min m D)
def gridRearRows (m D : ℕ) := expandGTBank (width (GT m D)) m (min m D)
def gridRearCols (m D : ℕ) := columnSweepBank (width (GT m D)) m (min m D)
def gridRearRanks (m D : ℕ) := rowRankPort m (gridRearRows m D)

theorem packedGT_width (m D : ℕ) :
    width (GT m D) = 0+width (Ledger m D)+min m D*min m D*digits m := by
  rw [LabelConversion.output_width,ledgerWidth,Nat.zero_add]

theorem gtInput_safe (m D : ℕ) :
    Available (width (GT m D)) (min m D*min m D) (digits m) (gtInputPorts m D) := by
  rw [packedGT_width]
  exact wordAt_before _ _ _

theorem gtInput_read (hu : AtBits v 0 (code (output J))) :
    storesLedger v (ledgerFlagAt 0 D) (ledgerPayloadAt 0 D) (symbols J) ∧
      WordBank v (gtInputPorts m D) (actual J).grid := by
  obtain ⟨ha,hb⟩ := at_pair.mp hu
  exact ⟨ledger_read ha,packed_words_in hb⟩

theorem gridRear_ready (m D : ℕ) :
    Available (gridRearSpace m D) (min m D) (bits D) (ledgerPayloadAt 0 D) ∧
      CellBanksReady (gridRearSpace m D) m (gridRearRows m D) (gridRearCols m D)
        (gridRearRanks m D) :=
  ⟨lift_bank (ledgerPayload_before 0 m D) (by unfold gridRearSpace;rw [packedGT_width];omega),
    columnSweep_before ..⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Reverse
section

/-! # A total NAND program reversing the GT and occupied-alphabet encoding -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

def gridReverseCount (m D : ℕ) := columnSweepCost m (min m D)+ledgerScatterSize m D
def gridReverseOut (m D : ℕ) :=
  returnCells m D (gridRearRows m D) (gridRearCols m D)
    (ledgerScatterBank (gridRearSpace m D) m D)

theorem gridReverse_ready (m D : ℕ) :
    Accepts (width (GT m D)+gridReverseCount m D) (compactCellsSize m D) (gridReverseOut m D) := by
  rw [gridReverseCount,← Nat.add_assoc]
  obtain ⟨_,hx,hy,_⟩ := gridRear_ready m D
  exact returnCells_safe (lift_bank hx (Nat.le_add_right ..))
    (lift_bank hy (Nat.le_add_right ..)) (ledgerScatter_before (gridRearSpace m D) m D)

theorem compactCellsPos (hm : 2≤m) (hd : 2≤D) : 0 < compactCellsSize m D := by
  have ht : 0<bits D := Nat.clog_pos (by decide) (by omega)
  unfold compactCellsSize gridRecordWidth
  positivity

def gridReverse (hm : 2≤m) (hd : 2≤D) : BinaryMap (width (GT m D)) (compactCellsSize m D) where
  count := gridReverseCount m D
  rows := concatAt (columnSweepCost m (min m D))
    (columnSweepRows (width (GT m D)) m (min m D) (gtInputPorts m D))
    (ledgerScatterRows (gridRearSpace m D) m D (ledgerPayloadAt 0 D) (gridRearRanks m D))
  out := gridReverseOut m D
  pos := compactCellsPos hm hd
  safe := concat_safe (columnSweep_safe (gtInput_safe m D))
    (ledgerScatter_safe (gridRear_ready m D).1 (gridRear_ready m D).2.2.2)
  ready := gridReverse_ready _ _

theorem gridReverse_action (hm : 2≤m) (hd : 2≤D) (J : Tableau m D) :
    ComputesBits (gridReverse hm hd) (code (output J)) (code (cellInput J)) := by
  intro v hv hs
  unfold gridReverse at hs
  dsimp only [gridReverseCount] at hs
  obtain ⟨ha,hb⟩ := concat_run hs
  obtain ⟨hl,hg⟩ := gtInput_read hv
  have hu := columnSweep_action (min_le_left m D) hg ha
  have hr : WordBank v (gridRearRanks m D) (LabelRank.rank (symbols J)) := by
    intro i
    rw [← LabelConversion.actual_ranks]
    exact hu.2.2 i
  exact returnCells_read hu (ledgerScatter_action hl hr hb)

theorem gridReverseCount_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridReverseCount (f q) (g q)) :=
  nplus (columnSweepCost_fast hf (min_binary hf hg)) (ledgerScatterSize_fast hf hg)

theorem gridRearSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridRearSpace (f q) (g q)) :=
  nplus (packedGT_width_fast hf hg) (columnSweepCost_fast hf (min_binary hf hg))

theorem gtInputPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => gtInputPorts (f q) (g q)) :=
  fun {_} hi {_} hj => wordAt_fast (nplus (fast_const 0) (ledgerWidth_fast hf hg))
    (bits_small.binary.comp hf) hi hj

theorem returnCells_fast (hf : Fast f) (hg : Fast g)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableBits (fun q => returnCells (f q) (g q) (S q) (T q) (R q)) := by
  intro i hi
  have he := index_fast.comp hf
  apply interleave_fast (nplus (nplus he he) (index_fast.comp hg)) _ hi
  intro x hx j hj
  exact joinAt_fast (nplus he he) (joinAt_fast he (hS hx) (hT hx)) (hR hx) hj

theorem gridReverseOut_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => gridReverseOut (f q) (g q)) :=
  fun {_} hi => returnCells_fast hf hg
    (expandGTBank_fast (packedGT_width_fast hf hg) hf (min_binary hf hg))
    (columnSweepBank_fast (packedGT_width_fast hf hg) hf (min_binary hf hg))
    (ledgerScatterBank_fast (gridRearSpace_fast hf hg) hf hg) hi

theorem gridReverse_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => gridReverse (hm q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  refine ⟨gridReverseCount_fast hf hg,?_,fun {_} hi => gridReverseOut_fast ht hu hi⟩
  intro i hi
  have hc := min_binary ht hu
  have hl := packedGT_width_fast ht hu
  exact concat_fast (columnSweepCost_fast ht hc)
    (columnSweepRows_fast hl ht hc (gtInputPorts_fast ht hu))
    (ledgerScatterRows_fast (gridRearSpace_fast ht hu) ht hu (ledgerPayloadAt_fast (fast_const 0) hu)
      (rowRankPort_fast ht (expandGTBank_fast hl ht hc))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Machine
section

/-! # Clean gate family converting compact semistandard labels into occupied GT patterns -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

def gridSpace (m D : ℕ) :=
  compactCellsSize m D + width (GT m D) + gridForwardCount m D + gridReverseCount m D + 3

def gridMachine (hm : 2≤m) (hd : 2≤D) : Circuit (gridSpace m D) :=
  codec (gridForward hm hd) (gridReverse hm hd)

theorem gridMachine_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => gridSpace (f q) (g q)) (fun q => gridMachine (hm q) (hd q)) :=
  codec_print (compactCellsSize_fast hf hg) (packedGT_width_fast hf hg)
    (gridForward_print hf hg hm hd) (gridReverse_print hf hg hm hd)

theorem gridSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridSpace (f q) (g q)) :=
  nplus (nplus (nplus (nplus (compactCellsSize_fast hf hg) (packedGT_width_fast hf hg))
    (gridForwardCount_fast hf hg)) (gridReverseCount_fast hf hg)) (fast_const 3)

theorem cellFits (m D : ℕ) : compactCellsSize m D ≤ gridSpace m D := by unfold gridSpace;omega
theorem gridFits (m D : ℕ) : width (GT m D) ≤ gridSpace m D := by unfold gridSpace;omega

theorem gridMachine_ket (hm : 2≤m) (hd : 2≤D) (J : Tableau m D) :
    run (gridMachine hm hd) (ReachPad (cellFits m D) (ket (code (cellInput J)))) =
      ReachPad (gridFits m D) (ket (code (output J))) :=
  codec_run (gridForward_action hm hd J) (gridReverse_action hm hd J)

theorem gridMachine_exact (hm : 2≤m) (hd : 2≤D) (α : Tableau m D → ℂ) :
    let x := ReachPad (cellFits m D) (∑ J, α J • ket (code (cellInput J)))
    let z := ReachPad (gridFits m D) (∑ J, α J • ket (code (output J)))
    run (gridMachine hm hd) x = z ∧ run (dagger (gridMachine hm hd)) z = x := by
  intro x z
  suffices h : run (gridMachine hm hd) x = z from ⟨h,undo_action h⟩
  simp only [x,z,map_sum,map_smul,gridMachine_ket]

def gridVolume (m D : ℕ) := (min m D*min m D+m*bits D)*digits m^4

theorem grid_volume_packet (m D : ℕ) : packetVolume m D ≤ gridVolume m D :=
  Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem grid_volume_covered (hd : 2≤D) :
    (min m D*min m D + m)*digits m^4 ≤ gridVolume m D :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right m
    (show 0<bits D from Nat.clog_pos (by decide) hd)) _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Size
section

/-! # Gate and wire counts in terms of occupied levels and input alphabet bits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem grid_mass (hm : 2≤m) (hd : 2≤D)
    (hk : k ≤ min m D*min m D+2*m) (ha : a+b ≤ 4*digits m) :
    joinMass k a b ≤ 56 * gridVolume m D := by
  have ht : min m D*min m D ≤ m*m := Nat.mul_le_mul (min_le_left ..) (min_le_left ..)
  have hl : bits (k+1) ≤ 2*digits m := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    rw [two_mul,pow_add]
    exact (show k+1 ≤ (m+1)*(m+1) by nlinarith).trans
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hs : 1 ≤ digits m := scanPos hm
  have hw : a+b+bits (k+1)+1 ≤ 7*digits m := by omega
  have hk' : k ≤ 2*(min m D*min m D+m) := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul hk' hw) (Nat.pow_le_pow_left hl 2)).trans
    (Eq.trans_le (b:=56*((min m D*min m D+m)*digits m^3)) (by ring)
      (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide : 3≤4))).trans
        (grid_volume_covered hd))))

theorem grid_dimensions (hm : 2≤m) (hd : 2≤D) :
    2 ≤ gridVolume m D ∧ compactCellsSize m D ≤ 3*gridVolume m D ∧
      width (GT m D) ≤ 3*gridVolume m D ∧
      (min m D*min m D+m)*digits m ≤ gridVolume m D := by
  have hp := grid_volume_packet m D
  obtain ⟨ha,hb,hc⟩ := packet_counts hm hd
  have hr : m*bits m ≤ packetVolume m D :=
    (Nat.mul_le_mul_left m (Nat.clog_mono_right 2 (Nat.le_succ m))).trans hb
  have hh := (packet_hardware hm hd).2.2.1
  have hg : (min m D*min m D+m)*digits m ≤ gridVolume m D := by
    have ht : digits m ≤ digits m^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (LabelConversion.dig_pos hm) (show 1≤4 by decide)
    exact (Nat.mul_le_mul_left _ ht).trans (grid_volume_covered hd)
  refine ⟨hm.trans (hc.trans hp),?_,?_,hg⟩
  · change m*bits D ≤ _ at ha
    rw [compactCellsSize,gridRecordWidth,Nat.mul_add,Nat.mul_add]
    omega
  · rw [packedGT_width]
    rw [Nat.add_mul] at hg
    omega

theorem grid_sweeps (hm : 2≤m) (hd : 2≤D) :
    endpointCost m + intervalCount m (min m D) + diffFee (digits m)*m ≤ 50*gridVolume m D := by
  obtain ⟨hp,_,_,hg⟩ := grid_dimensions hm hd
  have hs : 1 ≤ digits m := scanPos hm
  have hh : min m D ≤ m := min_le_left ..
  have ht := Nat.mul_le_mul_left (digits m) hh
  have hw := Nat.le_mul_of_pos_right (min m D*min m D+m) hs
  rw [Nat.mul_comm, Nat.mul_add] at hg
  rw [Nat.mul_comm (_+_), Nat.mul_add] at hw
  unfold endpointCost intervalCount offsetPrice incrementCost diffFee sumFee
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Conversion
section

/-! # Appendix J. Uniform exact conversion between compact SSYT and occupied GT arrays -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem gridBody_bound (hm : 2≤m) (hd : 2≤D) :
    gridForwardCount m D + gridReverseCount m D ≤ 30000*gridVolume m D := by
  have hh : min m D ≤ m := min_le_left ..
  have h₁ := (ledgerJoin_bound (show 2≤min m D+m+min m D*min m D by omega)
    (digits m+digits m) (digits m)).trans
      (Nat.mul_le_mul_left _ (grid_mass hm hd (by omega) (by omega)))
  have h₂ := (ledgerJoin_bound (show 2≤min m D*min m D+m by omega) (digits m)
    (tripleWidth m)).trans
      (Nat.mul_le_mul_left _ (grid_mass hm hd (by omega) (by unfold tripleWidth;omega)))
  have h₃ := (ledger_body_bound hm hd).trans (Nat.mul_le_mul_left _ (grid_volume_packet m D))
  have h₄ := grid_sweeps hm hd
  unfold gridForwardCount gridReverseCount loadGTSize columnSweepCost expandGTSize
  omega

theorem gridMachine_bound (hm : 2≤m) (hd : 2≤D) :
    (gridMachine hm hd).length ≤ 361000 * gridVolume m D ∧ gridSpace m D ≤ 31000*gridVolume m D := by
  have ht : (gridMachine hm hd).length ≤
      12*(gridForwardCount m D+gridReverseCount m D)+compactCellsSize m D+2*width (GT m D) :=
    codec_fee (gridForward hm hd) (gridReverse hm hd)
  obtain ⟨ha,hb,hc,_⟩ := grid_dimensions hm hd
  have h := gridBody_bound hm hd
  constructor
  · exact ht.trans (by omega)
  · unfold gridSpace
    omega

def gridFamilySize (q : ℕ) := gridSpace (degree q) (ledgerDimension q)
def gridFamily (q : ℕ) : Circuit (gridFamilySize q) :=
  gridMachine (degree_ge q) (ledgerDimension_ge q)

theorem gridFamily_print : Uniform parameters gridFamilySize gridFamily :=
  gridMachine_print degree_fast ledgerDimension_fast degree_ge ledgerDimension_ge

def GridPair (m D : ℕ) (U : Circuit (gridSpace m D)) : Prop :=
  ∀ α : Tableau m D → ℂ,
    let x := ReachPad (cellFits m D) (∑ J, α J • ket (code (cellInput J)))
    let z := ReachPad (gridFits m D) (∑ J, α J • ket (code (output J)))
    run U x = z ∧ run (dagger U) z = x

theorem grid_conversion :
    Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) ∧
    Fast gridFamilySize ∧ Uniform parameters gridFamilySize gridFamily ∧
    Uniform parameters gridFamilySize (fun q => dagger (gridFamily q)) ∧
    (∀ m D : ℕ, 2≤m → 2≤D →
      degree (ledgerRequest m D)=m ∧ ledgerDimension (ledgerRequest m D)=D) ∧
    ∀ q : ℕ, (gridFamily q).length ≤ 361000 * gridVolume (degree q) (ledgerDimension q) ∧
      (dagger (gridFamily q)).length ≤ 361000 * gridVolume (degree q) (ledgerDimension q) ∧
      gridFamilySize q ≤ 31000 * gridVolume (degree q) (ledgerDimension q) ∧
      GridPair (degree q) (ledgerDimension q) (gridFamily q) := by
  refine ⟨ledgerRequest_fast,gridSpace_fast degree_fast ledgerDimension_fast,gridFamily_print,
    TMAdjoint.uniform_dagger gridFamily_print,fun _ _ => ledgerRequest_eq,?_⟩
  intro q
  obtain ⟨hh,hk⟩ := gridMachine_bound (degree_ge q) (ledgerDimension_ge q)
  exact ⟨hh,by rw [dagger_cost]; exact hh,hk,gridMachine_exact (degree_ge q) (ledgerDimension_ge q)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Adjacent
section

/-! # Putting unequal clean circuits on adjacent register blocks in order -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
def adjacentSize (n m b k t : ℕ) := n+t+swapWidth n b+(b+k)+swapWidth b m
theorem adjFirst (n m b k t : ℕ) : n+t ≤ adjacentSize n m b k t := by unfold adjacentSize;omega
theorem adjSecond (n m b k t : ℕ) : swapWidth n b ≤ adjacentSize n m b k t := by
  unfold adjacentSize;omega
theorem adjThird (n m b k t : ℕ) : b+k ≤ adjacentSize n m b k t := by unfold adjacentSize;omega
theorem adjLast (n m b k t : ℕ) : swapWidth b m ≤ adjacentSize n m b k t := by
  unfold adjacentSize;omega

def adjacent (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t) :=
  widen (adjFirst n m b k t) (carry n V) ++
  widen (adjSecond n m b k t) (fieldExchange hn hb) ++
  widen (adjThird n m b k t) (carry b U) ++
  widen (adjLast n m b k t) (fieldExchange hb hm)

theorem adjacent_in (n m b k : ℕ) (ha : a≤t) :
    n+a ≤ adjacentSize n m b k t :=
  (Nat.add_le_add_left ha n).trans (adjFirst ..)
theorem adjacent_out (n b t : ℕ) (hm : m≤k) :
    m+b ≤ adjacentSize n m b k t :=
  (show m+b ≤ b+k by omega).trans (adjThird ..)

theorem adjacent_run (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t)
    {x : Bits n} {y : Bits m} {z : Bits a} {w : Bits b}
    (hi : n≤k) (ho : m≤k) (hj : a≤t) (hp : b≤t)
    (hU : run U (ReachPad hi (ket x)) = ReachPad ho (ket y))
    (hV : run V (ReachPad hj (ket z)) = ReachPad hp (ket w)) :
    run (adjacent hn hm hb U V) (ReachPad (adjacent_in n m b k hj) (ket (join x z))) =
      ReachPad (adjacent_out n b t ho) (ket (join y w)) := by
  rw [← basisPad_eq,← basisPad_eq,adjacent,run_append,run_append,run_append,
    carryWiden_run _ _ z w x hj hp hV,fieldExchange_run,
    carryWiden_run _ _ x y w hi ho hU,fieldExchange_run]

theorem adjacent_fee (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t) :
    (adjacent hn hm hb U V).length ≤ U.length+V.length+96+3*n+3*m+6*b := by
  rw [adjacent,List.length_append,List.length_append,List.length_append,
    widen_length,widen_length,widen_length,widen_length,SchurControl.length,SchurControl.length]
  have := fieldExchange_fee hn hb
  have := fieldExchange_fee hb hm
  omega

theorem adjacentSize_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hp : Fast p) (hq : Fast q) :
    Fast (fun z => adjacentSize (l z) (f z) (e z) (p z) (q z)) :=
  nplus (nplus (nplus (nplus hl hq) (swapWidth_fast hl he)) (nplus he hp)) (swapWidth_fast he hf)

theorem adjacent_print {C : ∀ z, Circuit (p z)} {D : ∀ z, Circuit (q z)} (hl : Fast l) (hf : Fast f)
    (he : Fast e) (hp : Fast p) (hq : Fast q) (hn : ∀ z, 0<l z) (hm : ∀ z, 0<f z) (hb : ∀ z, 0<e z)
    (hc : Uniform parameters p C) (hd : Uniform parameters q D) :
    Uniform parameters (fun z => adjacentSize (l z) (f z) (e z) (p z) (q z))
      (fun z => adjacent (hn z) (hm z) (hb z) (C z) (D z)) := by
  have hw := adjacentSize_fast hl hf he hp hq
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append
      (TMAdjoint.uniform_append
        (widen_uniform (carry_uniform hd hl) hw (fun _ => adjFirst _ _ _ _ _))
        (widen_uniform (fieldExchange_print hl he hn hb) hw (fun _ => adjSecond _ _ _ _ _)))
      (widen_uniform (carry_uniform hc he) hw (fun _ => adjThird _ _ _ _ _)))
    (widen_uniform (fieldExchange_print he hf hb hm) hw (fun _ => adjLast _ _ _ _ _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Labels
section

/-! # One uniform conversion on both factors of a full compact Schur label -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
def occupiedSize (n d : ℕ) := width (GT n d)+countSize n (min n d) (bits n)
def fullLabelSize (n d : ℕ) :=
  adjacentSize (compactCellsSize n d) (width (GT n d)) (countSize n (min n d) (bits n))
    (gridSpace n d) (standardWidth n (min n d))

theorem occupiedGT_pos (hn : 2≤n) (hd : 2≤d) : 0<width (GT n d) :=
  (gridForward hn hd).pos
theorem occupiedCount_pos (hn : 2≤n) (hd : 2≤d) : 0<countSize n (min n d) (bits n) :=
  Nat.mul_pos (Nat.mul_pos (stdNonzero hn) (lt_min (stdNonzero hn) (stdNonzero hd)))
    (prefix_positive (stdNonzero hn))

def fullLabelCircuit (hn : 2≤n) (hd : 2≤d) : Circuit (fullLabelSize n d) :=
  adjacent (compactCellsPos hn hd) (occupiedGT_pos hn hd) (occupiedCount_pos hn hd)
    (gridMachine hn hd) (standardConvert hn (lt_min (stdNonzero hn) (stdNonzero hd)))

theorem fullLabelIn (n d : ℕ) : SchurCode.wires n d ≤ fullLabelSize n d :=
  adjacent_in (compactCellsSize n d) (width (GT n d)) (countSize n (min n d) (bits n))
    (gridSpace n d) (pathInput n (min n d))
theorem fullLabelOut (n d : ℕ) : occupiedSize n d ≤ fullLabelSize n d :=
  adjacent_out (compactCellsSize n d) (countSize n (min n d) (bits n))
    (standardWidth n (min n d)) (gridFits n d)

def occupiedBits (l : SchurLabel n d) : Bits (occupiedSize n d) := comparisonOutput l

theorem compact_parts (l : SchurLabel n d) :
    SchurCode.output l = join (code (LabelConversion.cellInput (tableau l))) (standardIn l) :=
  (LabelConversion.full_input_bits l).symm.trans (pair_join _ _)

def basisTransport (C : Circuit N) (hi : n≤N) (ho : m≤N) (x : Bits n) (y : Bits m) :=
  run C (ReachPad hi (ket x)) = ReachPad ho (ket y)

theorem adjacent_transport (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t)
    {x : Bits n} {y : Bits m} {z : Bits a} {w : Bits b}
    (hi : n≤k) (ho : m≤k) (hj : a≤t) (hp : b≤t)
    (hU : basisTransport U hi ho x y) (hV : basisTransport V hj hp z w) :
    basisTransport (adjacent hn hm hb U V) (adjacent_in n m b k hj)
      (adjacent_out n b t ho) (join x z) (join y w) :=
  adjacent_run hn hm hb U V hi ho hj hp hU hV

theorem fullLabel_transport (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    basisTransport (fullLabelCircuit hn hd) (fullLabelIn n d) (fullLabelOut n d)
      (SchurCode.output l) (occupiedBits l) := by
  rw [compact_parts l]
  have hr := lt_min (stdNonzero hn) (stdNonzero hd)
  exact adjacent_transport (x:=code (LabelConversion.cellInput (tableau l)))
    (y:=gtBits l) (z:=standardIn l) (w:=standardOut l)
    (compactCellsPos hn hd) (occupiedGT_pos hn hd) (occupiedCount_pos hn hd)
    (gridMachine hn hd) (standardConvert hn hr) (cellFits n d) (gridFits n d)
    (pathInput n (min n d)) (pathOutput n (min n d)) (gridMachine_ket hn hd (tableau l))
    (standardConvert_run hn hr (min_le_left n d) l.2.2 (standard_height l))

theorem fullLabel_ket (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    run (fullLabelCircuit hn hd) (ReachPad (fullLabelIn n d) (ket (SchurCode.output l))) =
      ReachPad (fullLabelOut n d) (ket (occupiedBits l)) :=
  fullLabel_transport hn hd l

def FullLabelPair (n d : ℕ) (C : Circuit (fullLabelSize n d)) : Prop :=
  ∀ α : SchurLabel n d → ℂ,
    let x := ReachPad (fullLabelIn n d) (∑ l, α l • ket (SchurCode.output l))
    let z := ReachPad (fullLabelOut n d) (∑ l, α l • ket (occupiedBits l))
    run C x = z ∧ run (dagger C) z = x

theorem fullLabel_exact (hn : 2≤n) (hd : 2≤d) :
    FullLabelPair n d (fullLabelCircuit hn hd) := by
  intro α x z
  suffices h : run (fullLabelCircuit hn hd) x = z from ⟨h,undo_action h⟩
  simp only [x,z,map_sum,map_smul,fullLabel_ket]

theorem occupiedSize_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun z => occupiedSize (l z) (f z)) :=
  nplus (packedGT_width_fast hl hf)
    (countSize_fast hl (min_binary hl hf) (bits_small.binary.comp hl))

theorem fullLabelSize_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun z => fullLabelSize (l z) (f z)) :=
  adjacentSize_fast (compactCellsSize_fast hl hf) (packedGT_width_fast hl hf)
    (countSize_fast hl (min_binary hl hf) (bits_small.binary.comp hl))
    (gridSpace_fast hl hf) (standardWidth_fast hl (min_binary hl hf))

theorem fullLabel_print (hl : Fast l) (hf : Fast f) (hn : ∀ z, 2≤l z) (hd : ∀ z, 2≤f z) :
    Uniform parameters (fun z => fullLabelSize (l z) (f z))
      (fun z => fullLabelCircuit (hn z) (hd z)) :=
  adjacent_print (compactCellsSize_fast hl hf) (packedGT_width_fast hl hf)
    (countSize_fast hl (min_binary hl hf) (bits_small.binary.comp hl))
    (gridSpace_fast hl hf) (standardWidth_fast hl (min_binary hl hf))
    (fun z => compactCellsPos (hn z) (hd z)) (fun z => occupiedGT_pos (hn z) (hd z))
    (fun z => occupiedCount_pos (hn z) (hd z)) (gridMachine_print hl hf hn hd)
    (standardConvert_print hl (min_binary hl hf) hn
      (fun z => lt_min (stdNonzero (hn z)) (stdNonzero (hd z))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Types
section

/-! # Physical registers for the compact coset decoder -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

abbrev decodeSrcSpan (n d : ℕ) := digitLength n d + W n
abbrev decodeSpan (n d : ℕ) := pathSpan n + (compactCellsSize n d + pathSpan n)

/-- All arrays here use the explicit row-major packing, including letter and tableau arrays. -/
def decodeTab (P : SYT μ) : Bits (pathSpan n) := code (Packed.mk (RefineCode.tab P))
def decodeData (J : Tableau n d) : Bits (compactCellsSize n d) := code (Packed.mk (RefineCode.data J))

def decodeSrcBit (m : SchurLabel n d) (T : SYT m.1) : Bits (decodeSrcSpan n d) :=
  join (code (Packed.mk (letters m.2.1)))
    ((FourierCode.code n).output ⟨Fin.last n,m.1,T,m.2.2⟩)

def decodeStage (m : SchurLabel n d) (T : SYT m.1) : Bits (decodeSpan n d) :=
  join (decodeTab m.2.2) (join (decodeData (tableau m)) (decodeTab T))

def decodeEmpty (m : SchurLabel n d) : Bits (decodeSpan n d) :=
  join (decodeTab m.2.2) (join (decodeData (tableau m)) (zeros (pathSpan n)))

theorem decodeOutput_eq (m : SchurLabel n d) :
    output m = join (decodeData (tableau m)) (decodeTab m.2.2) :=
  compact_parts m

theorem decodeSpan_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => decodeSpan (f q) (g q)) :=
  nplus (pathSpan_fast.comp hf) (nplus (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf))

theorem decodeSrcSpan_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => decodeSrcSpan (f q) (g q)) :=
  nplus (digitLength_fast hf hg) (recordSize_fast.comp hf)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Types
section

/-! # Explicit spectator layout for a coherent sum over all lengths -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

abbrev pvSpan (n d : ℕ) := bits (n+1) + decodeSrcSpan n (d+n)

def pvFrame (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) : Bits (pvSpan n d) :=
  join (code k) (join (code (Packed.mk (padKey n d k μ))) ((FourierCode.code n).input ⟨k,g⟩))

def pvImages (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ g : Perm k.val, Coset.fullJ (a.val k) μ g •
    ket (pvFrame k μ g)

def pvLabelFrame (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) : Bits (pvSpan n d) :=
  join (code k) (join (code (Packed.mk (padKey n d k μ))) ((FourierCode.code n).output ⟨k,L⟩))

def pvLabels (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
    CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket (pvLabelFrame k μ L)

abbrev pvMiddleWidth (n d b : ℕ) := bits (n+1) + (digitLength n (d+n) + (W n+b))

theorem pvMiddleFit (n d b : ℕ) : pvSpan n d ≤ pvMiddleWidth n d b :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

def pvMiddle (d : ℕ) (c : Circuit (W n+b)) : Circuit (pvMiddleWidth n d b) :=
  carry (bits (n+1)) (carry (digitLength n (d+n)) c)

theorem pvMiddle_length (d : ℕ) (c : Circuit (W n+b)) :
    (pvMiddle d c).length = c.length := by
  rw [pvMiddle,SchurControl.length,SchurControl.length]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Cost
section

/-! # The coherent two-factor conversion fits the Appendix J comparison overhead -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
theorem grid_volume_polylog (hn : 2≤n) (d : ℕ) :
    gridVolume n d ≤ 16*((min n d)^2+n*Nat.clog 2 d)*(Nat.clog 2 n)^4 := by
  have hh : 1≤Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hu : LabelConversion.digits n ≤ Nat.clog 2 n+1 := SmallRows.digits_le n
  have ht := Nat.pow_le_pow_left (show LabelConversion.digits n ≤ 2*Nat.clog 2 n by omega) 4
  change (min n d*min n d+n*Nat.clog 2 d)*LabelConversion.digits n^4 ≤ _
  exact (Nat.mul_le_mul_left _ ht).trans_eq (by ring)

theorem fullLabel_allowance (hn : 2≤n) (d : ℕ) :
    400000*gridVolume n d+10*standardBudget n (min n d) ≤ comparisonOrder n d := by
  have h₁ := grid_volume_polylog hn d
  have h₂ := standardBudget_le hn (min n d)
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans ?_
  unfold comparisonOrder
  ring_nf
  omega

theorem fullLabel_bound (hn : 2≤n) (hd : 2≤d) :
    (fullLabelCircuit hn hd).length ≤ comparisonOrder n d ∧
      fullLabelSize n d ≤ comparisonOrder n d := by
  have hr := lt_min (stdNonzero hn) (stdNonzero hd)
  have h₀ := fullLabel_allowance hn d
  have hs := standardWidth_le hn hr
  have hc := (pathOutput n (min n d)).trans hs
  have hf := standardConvert_fee hn hr
  obtain ⟨hx,hy⟩ := gridMachine_bound hn hd
  obtain ⟨ht,ha,hb,_⟩ := grid_dimensions hn hd
  constructor
  · exact (adjacent_fee (compactCellsPos hn hd) (occupiedGT_pos hn hd) (occupiedCount_pos hn hd)
      (gridMachine hn hd) (standardConvert hn hr)).trans (by omega)
  · unfold fullLabelSize adjacentSize swapWidth
    omega

def fullLabelFamilySize (q : ℕ) := fullLabelSize (degree q) (ledgerDimension q)
def fullLabelFamily (q : ℕ) := fullLabelCircuit (degree_ge q) (ledgerDimension_ge q)

theorem fullLabelFamily_print : Uniform parameters fullLabelFamilySize fullLabelFamily :=
  fullLabel_print degree_fast ledgerDimension_fast degree_ge ledgerDimension_ge

theorem full_label_conversion :
    Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) ∧
    Fast fullLabelFamilySize ∧ Uniform parameters fullLabelFamilySize fullLabelFamily ∧
    Uniform parameters fullLabelFamilySize (fun z => dagger (fullLabelFamily z)) ∧
    (∀ n d : ℕ, 2≤n → 2≤d →
      degree (ledgerRequest n d)=n ∧ ledgerDimension (ledgerRequest n d)=d) ∧
    ∀ z : ℕ, (fullLabelFamily z).length ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      (dagger (fullLabelFamily z)).length ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      fullLabelFamilySize z ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      FullLabelPair (degree z) (ledgerDimension z) (fullLabelFamily z) := by
  refine ⟨ledgerRequest_fast,fullLabelSize_fast degree_fast ledgerDimension_fast,
    fullLabelFamily_print,TMAdjoint.uniform_dagger fullLabelFamily_print,
    fun _ _ => ledgerRequest_eq,?_⟩
  intro z
  obtain ⟨hh,hk⟩ := fullLabel_bound (degree_ge z) (ledgerDimension_ge z)
  exact ⟨hh,by rw [dagger_cost]; exact hh,hk,fullLabel_exact (degree_ge z) (ledgerDimension_ge z)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Wire
section

/-! # Relocating a chronological Boolean computation to arbitrary input and output addresses -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

namespace BinaryMap

def wire (n z : ℕ) (X : ℕ → ℕ) (i : ℕ) := if i<n then X i else z+(i-n)
def wireStep (n z : ℕ) (X : ℕ → ℕ) (s : Step) : Step :=
  (s.1,s.2.1,wire n z X s.2.2.1,wire n z X s.2.2.2)
def pushRows (P : BinaryMap n m) (z : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  wireStep n z X (P.rows i)
def pushOut (P : BinaryMap n m) (z : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  wire n z X (P.out i)

theorem wire_safe (hx : Accepts z n X) (k : ℕ) : Accepts (z+k) (n+k) (wire n z X) := by
  intro i hi
  unfold wire
  split
  · exact (hx _ ‹_›).trans_le (Nat.le_add_right ..)
  · omega

theorem push_safe (P : BinaryMap n m) (hx : Accepts z n X) :
    Live z P.count (P.pushRows z X) := by
  intro i hi hh
  have ht := P.safe i hi hh
  exact ⟨wire_safe hx _ _ ht.1,wire_safe hx _ _ ht.2⟩

theorem push_ready (P : BinaryMap n m) (hx : Accepts z n X) :
    Accepts (z+P.count) m (P.pushOut z X) :=
  fun i hi => wire_safe hx _ _ (P.ready i hi)

theorem push_run (h : ComputesBits P x y) (hx : Reads v X x) (hr : Runs z P.count (P.pushRows z X) v) :
    Reads v (P.pushOut z X) y := by
  let v' := fun i => v (wire n z X i)
  have ha : AtBits v' 0 x := by
    intro i
    change v (wire n z X (0+i.val)) = _
    rw [Nat.zero_add,wire,if_pos i.isLt]
    exact hx i
  have hb : Runs n P.count P.rows v' := by
    intro i hi
    have he : wire n z X (n+i) = z+i := by
      rw [wire,if_neg (by omega),Nat.add_sub_cancel_left]
    change v (wire n z X (n+i)) = _
    rw [he]
    exact hr i hi
  exact h v' ha hb

theorem wire_fast (hn : Fast f) (hz : Fast g) (hx : TableBits S) :
    TableBits (fun q => wire (f q) (g q) (S q)) :=
  fun {_} hi => A2TM.choose (nat_lt.comp (hi.pair hn)) (hx hi)
    (nplus hz (nat_sub.comp (hi.pair hn)))

theorem pushRows_fast (hn : Fast f) (hz : Fast h) (hx : TableBits S)
    (hp : TableRows (fun q => (F q).rows)) :
    TableRows (fun q => (F q).pushRows (h q) (S q)) := by
  intro i hi
  have hs := hp hi
  exact hs.fst.pair (hs.snd.fst.pair ((wire_fast hn hz hx hs.snd.snd.fst).pair
    (wire_fast hn hz hx hs.snd.snd.snd)))

theorem pushOut_fast (hn : Fast f) (hz : Fast h) (hx : TableBits S)
    (hp : TableBits (fun q => (F q).out)) :
    TableBits (fun q => (F q).pushOut (h q) (S q)) :=
  fun {_} hi => wire_fast hn hz hx (hp hi)

end BinaryMap

theorem BinaryPrinted.rows_at (hp : BinaryPrinted F) (hl : Fast l) :
    TableRows (fun q => (F (l q)).rows) := by
  intro i hi
  have he (a b : ℕ) :
      (F (Nat.pair a b).unpair.1).rows (Nat.pair a b).unpair.2 = (F a).rows b := by
    rw [Nat.unpair_pair]
  simpa only [he] using
    (hp.rows TMPair.unpair.snd).comp (fast_two (f:=Nat.pair) TMPair.pair hl hi)

theorem BinaryPrinted.out_at (hp : BinaryPrinted F) (hl : Fast l) :
    TableBits (fun q => (F (l q)).out) := by
  intro i hi
  have he (a b : ℕ) :
      (F (Nat.pair a b).unpair.1).out (Nat.pair a b).unpair.2 = (F a).out b := by
    rw [Nat.unpair_pair]
  simpa only [he] using
    (hp.ports TMPair.unpair.snd).comp (fast_two (f:=Nat.pair) TMPair.pair hl hi)

theorem BinaryPrinted.reindex (hp : BinaryPrinted F) (hl : Fast l) :
    BinaryPrinted (fun q => F (l q)) :=
  ⟨hp.count.comp hl,hp.rows_at (hl.comp TMPair.unpair.fst),hp.out_at (hl.comp TMPair.unpair.fst)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Map
section

/-! # Serial composition, common-input pairing and arbitrary bit projections -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

namespace BinaryMap

def comp (Q : BinaryMap m k) (P : BinaryMap n m) : BinaryMap n k where
  count := P.count + Q.count
  rows := concatAt P.count P.rows (Q.pushRows (n+P.count) P.out)
  out := Q.pushOut (n+P.count) P.out
  pos := Q.pos
  safe := concat_safe P.safe (Q.push_safe P.ready)
  ready := by rw [← Nat.add_assoc];exact Q.push_ready P.ready

def pair (P : BinaryMap n m) (R : BinaryMap n k) : BinaryMap n (m+k) where
  count := P.count + R.count
  rows := concatAt P.count P.rows (R.pushRows (n+P.count) id)
  out := joinAt m P.out (R.pushOut (n+P.count) id)
  pos := P.pos.trans_le (Nat.le_add_right ..)
  safe := concat_safe P.safe (R.push_safe (fun _ hi => hi.trans_le (Nat.le_add_right ..)))
  ready := by
    rw [← Nat.add_assoc]
    exact join_safe (P.ready.weaken (Nat.le_add_right ..))
      (R.push_ready (fun _ hi => hi.trans_le (Nat.le_add_right ..)))

def wiring (hm : 0<m) (X : ℕ → ℕ) (hx : Accepts n m X) : BinaryMap n m :=
  ⟨0,firstPair,X,hm,fun _ hi => by omega,hx⟩

def slice (hm : 0<m) (z : ℕ) (hz : z+m≤n) : BinaryMap n m :=
  wiring hm (fun i => z+i) (fun i hi => by change z+i<n;omega)

def fst (hn : 0<n) (m : ℕ) : BinaryMap (n+m) n := slice hn 0 (by omega)
def snd (n : ℕ) (hm : 0<m) : BinaryMap (n+m) m := slice hm n le_rfl

end BinaryMap

theorem ComputesBits.comp (hq : ComputesBits Q y z') (hp : ComputesBits P x y) :
    ComputesBits (Q.comp P) x z' := by
  intro v hv hs
  obtain ⟨hp',hq'⟩ := concat_run (show Runs n (P.count+Q.count) _ v from hs)
  exact BinaryMap.push_run hq (hp v hv hp') hq'

theorem ComputesBits.pair (hp : ComputesBits P x y) (hr : ComputesBits R x z') :
    ComputesBits (P.pair R) x (join y z') := by
  intro v hv hs
  obtain ⟨hp',hr'⟩ := concat_run (show Runs n (P.count+R.count) _ v from hs)
  exact (hp v hv hp').joined (BinaryMap.push_run hr (reads_seq hv) hr')

theorem ComputesBits.wiring (hm : 0<m) (hx : Accepts n m X)
    (he : ∀ i : Fin m, x ⟨X i.val,hx _ i.isLt⟩ = y i) :
    ComputesBits (BinaryMap.wiring hm X hx) x y :=
  fun _ hv _ i => (reads_seq hv ⟨X i.val,hx _ i.isLt⟩).trans (he i)

theorem ComputesBits.slice (hm : 0<m) (hz : z+m≤n) (he : AtBits v z y) (hx : AtBits v 0 x) :
    ComputesBits (BinaryMap.slice hm z hz) x y := by
  apply ComputesBits.wiring
  intro i
  exact (reads_seq hx ⟨_,by omega⟩).symm.trans (he i)

theorem ComputesBits.fst (hn : 0<n) (x : Bits n) (y : Bits m) :
    ComputesBits (BinaryMap.fst hn m) (join x y) x :=
  fun _ hv _ => (at_join.mp hv).1

theorem ComputesBits.snd (hm : 0<m) (x : Bits n) (y : Bits m) :
    ComputesBits (BinaryMap.snd n hm) (join x y) y := by
  intro v hv _
  have h := (at_join.mp hv).2
  rw [Nat.zero_add] at h
  exact h

theorem BinaryPrinted.comp (hq : BinaryPrinted G) (hp : BinaryPrinted F)
    (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => (G q).comp (F q)) := by
  have hu := TMPair.unpair.fst
  have ha := hp.count.comp hu
  have hb := nplus (hf.comp hu) ha
  refine ⟨nplus hp.count hq.count,?_,?_⟩
  · intro i hi
    exact concat_fast ha hp.rows (BinaryMap.pushRows_fast (hg.comp hu) hb hp.ports hq.rows) hi
  · exact BinaryMap.pushOut_fast (hg.comp hu) hb hp.ports hq.ports

theorem BinaryPrinted.pair (hp : BinaryPrinted F) (hr : BinaryPrinted H)
    (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => (F q).pair (H q)) := by
  have hu := TMPair.unpair.fst
  have ha := hp.count.comp hu
  have hb := nplus (hf.comp hu) ha
  have hd : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨nplus hp.count hr.count,?_,?_⟩
  · intro i hi
    exact concat_fast ha hp.rows (BinaryMap.pushRows_fast (hf.comp hu) hb hd hr.rows) hi
  · exact joinAt_fast (hg.comp hu) hp.ports (BinaryMap.pushOut_fast (hf.comp hu) hb hd hr.ports)

theorem BinaryPrinted.wiring (hm : ∀ q, 0<g q) (hx : ∀ q, Accepts (f q) (g q) (S q))
    (hs : TableBits (fun q : ℕ => S q.unpair.1)) :
    BinaryPrinted (fun q => BinaryMap.wiring (hm q) (S q) (hx q)) :=
  ⟨fast_const 0,firstPair_fast,hs⟩

theorem BinaryPrinted.slice (hm : ∀ q, 0<g q) (hz : ∀ q, h q+g q≤f q) (hh : Fast h) :
    BinaryPrinted (fun q => BinaryMap.slice (hm q) (h q) (hz q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => nplus (hh.comp TMPair.unpair.fst) hi⟩

theorem BinaryPrinted.fst (hn : ∀ q, 0<f q) (g : ℕ → ℕ) :
    BinaryPrinted (fun q => BinaryMap.fst (hn q) (g q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => nplus (fast_const 0) hi⟩
theorem BinaryPrinted.snd (hf : Fast f) (hm : ∀ q, 0<g q) :
    BinaryPrinted (fun q => BinaryMap.snd (f q) (hm q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => nplus (hf.comp TMPair.unpair.fst) hi⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Tab
section

/-! # Uniformly wiring packed arrays with an independent map at each address -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

namespace BinaryMap

def pad (P : BinaryMap n m) (k : ℕ) (hk : P.count ≤ k) : BinaryMap n m where
  count := k
  rows := concatAt P.count P.rows firstPair
  out := P.out
  pos := P.pos
  safe := by
    intro i hi
    unfold concatAt
    split
    · exact P.safe _ ‹_›
    · intro h
      cases h
  ready := P.ready.weaken (Nat.add_le_add_left hk _)

def tab (D : ℕ → BinaryMap n m) (k : ℕ) (hk : ∀ i, (D i).count ≤ k) (ht : 0<t) :
    BinaryMap n (t*m) where
  count := k*t
  rows := tile k (fun i => ((D i).pad k (hk i)).pushRows (n+k*i) id)
  out := interleave m (fun i => (D i).pushOut (n+k*i) id)
  pos := Nat.mul_pos ht (D 0).pos
  safe := tile_safe (fun i _ => ((D i).pad k (hk i)).push_safe
    (fun _ hi => hi.trans_le (Nat.le_add_right ..)))
  ready := by
    apply interleave_safe
    intro i hi
    refine ((D i).push_ready (z:=n+k*i) (X:=id)
      (fun _ hj => hj.trans_le (Nat.le_add_right ..))).weaken ?_
    exact (Nat.add_le_add_left (hk i) _).trans (step_limit _ _ hi)

def entry (hm : 0<m) (i : Fin t) : BinaryMap (t*m) m :=
  slice hm (m*i.val) (by
    rw [← Nat.mul_succ,mul_comm t]
    exact Nat.mul_le_mul_left _ i.isLt)

end BinaryMap

theorem ComputesBits.pad (hp : ComputesBits P x y) (hk : P.count ≤ k) :
    ComputesBits (P.pad k hk) x y := by
  intro v hv hr
  apply hp _ hv
  intro i hi
  have hh := hr i (hi.trans_le hk)
  dsimp only [BinaryMap.pad,concatAt] at hh
  rwa [if_pos hi] at hh

theorem ComputesBits.tab {D : ℕ → BinaryMap n m} (hk : ∀ i, (D i).count ≤ k)
    (ht : 0<t) {Z : Fin t → Bits m} (hp : ∀ i : Fin t, ComputesBits (D i.val) x (Z i)) :
    ComputesBits (BinaryMap.tab D k hk ht) x (SchurCode.pack Z) := by
  intro v hv hs i
  obtain ⟨⟨j,a⟩,rfl⟩ := (finProdFinEquiv : Fin t × Fin m ≃ Fin _).surjective i
  dsimp only [BinaryMap.tab] at hs ⊢
  have hh := BinaryMap.push_run ((hp j).pad (hk j.val)) (reads_seq hv) (tile_run hs _ j.isLt)
  change v (interleave m _ (a.val+m*j.val)) = _
  rw [Nat.add_comm,interleave_position _ _ _ a.isLt,SchurCode.pack_bit]
  exact hh a

theorem ComputesBits.entry (hm : 0<m) (i : Fin t) (Z : Fin t → Bits m) :
    ComputesBits (BinaryMap.entry hm i) (SchurCode.pack Z) (Z i) := by
  apply ComputesBits.wiring
  intro j
  exact (congrArg (SchurCode.pack Z) (show (⟨m*i.val+j.val,_⟩ : Fin (t*m)) =
    finProdFinEquiv (i,j) from Fin.ext (Nat.add_comm ..))).trans (SchurCode.pack_bit Z i j)

theorem BinaryPrinted.pad (hp : BinaryPrinted F) (hl : Fast l) (hk : ∀ q, (F q).count ≤ l q) :
    BinaryPrinted (fun q => (F q).pad (l q) (hk q)) :=
  ⟨hl,fun {_} hi => concat_fast (hp.count.comp TMPair.unpair.fst) hp.rows firstPair_fast hi,hp.ports⟩

theorem BinaryPrinted.entry {i : ∀ q, Fin (f q)} (hm : ∀ q, 0<g q)
    (hg : Fast g) (hi : Fast (fun q => (i q).val)) :
    BinaryPrinted (fun q => BinaryMap.entry (hm q) (i q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hj => nplus ((nprod hg hi).comp TMPair.unpair.fst) hj⟩

theorem BinaryPrinted.atPair {D : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hp : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) (hl : Fast l) (hi : Fast h) :
    BinaryPrinted (fun q => D (l q) (h q)) := by
  have ha := hp.reindex (fast_two (f:=Nat.pair) TMPair.pair hl hi)
  have hc (a b : ℕ) :
      (D (Nat.pair a b).unpair.1 (Nat.pair a b).unpair.2).count = (D a b).count := by
    rw [Nat.unpair_pair]
  have hr (a b : ℕ) :
      (D (Nat.pair a b).unpair.1 (Nat.pair a b).unpair.2).rows = (D a b).rows := by
    rw [Nat.unpair_pair]
  have ho (a b : ℕ) :
      (D (Nat.pair a b).unpair.1 (Nat.pair a b).unpair.2).out = (D a b).out := by
    rw [Nat.unpair_pair]
  constructor
  · simpa only [hc] using ha.count
  · intro j hj
    simpa only [hr] using ha.rows hj
  · intro j hj
    simpa only [ho] using ha.ports hj

theorem BinaryPrinted.tab {D : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (hl : Fast l) (ht : Fast h)
    (hk : ∀ q i, (D q i).count ≤ l q) (hu : ∀ q, 0<h q)
    (hp : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => BinaryMap.tab (D q) (l q) (hk q) (hu q)) := by
  have ha := TMPair.unpair.fst
  have hb := hf.comp ha
  have hc := hl.comp ha
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨nprod hl ht,?_,?_⟩
  · intro j hj
    apply tile_fast hc hj
    intro i r hi hr
    have hd := (atPair (D:=D) hp ha hi).pad hc (fun q => hk _ _)
    exact BinaryMap.pushRows_fast hb (nplus hb (nprod hc hi)) hx (hd.rows_at fast_id) hr
  · apply interleave_fast (B:=fun q i => (D q.unpair.1 i).pushOut
      (f q.unpair.1 + l q.unpair.1*i) id) (hg.comp ha)
    intro i hi j hj
    exact BinaryMap.pushOut_fast hb (nplus hb (nprod hc hi)) hx
      ((atPair (D:=D) hp ha hi).out_at fast_id) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Types
section

/-! # Computable register order for coset preparation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

/-- Each boundary or image is an unsigned little-endian word, in address order. -/
def cosetVector {w : ℕ} (a : Fisher.Vec w) : Bits (2^w*w) :=
  code (Packed.mk (fun i => BitVec.ofFin (a i)))

def cosetOrderTarget (N : ℕ) (s : Fisher.Labels w) : Space N :=
  Coset.amp (Fisher.Orders s.val) • ∑ p : Fisher.Orders s.val,
    basisPad N (join (cosetVector s.val) (cosetVector (fun i => p.val i)))

def CosetOrderAction (n q : ℕ) (U : Circuit N) : Prop :=
  ∀ s : Fisher.Labels (bits n),
    ‖run U (basisPad N (cosetVector s.val)) - cosetOrderTarget N s‖ ≤ 1 / (q:ℝ)

abbrev cosetVectorWidth (n : ℕ) := 2^bits n * bits n
abbrev packedMiddleWidth (n d : ℕ) := digitLength n d + W n

def packedMiddleInput {n d : ℕ} (a : SchurBack.UnitInput n d) : Space (packedMiddleWidth n d) :=
  ∑ μ : Sorted n d, ∑ g : Perm n, Coset.fullJ a.val μ g •
    ket (join (code (Packed.mk μ.val)) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

def cosetStart (x : Word n d) : Bits (digitLength n d + cosetVectorWidth n) :=
  join (code (digitInput x)) (cosetVector (starts (Coset.sort x)))

def cosetFinish (x : Word n d) (p : Perm n) :
    Bits (digitLength n d + (cosetVectorWidth n + cosetVectorWidth n)) :=
  join (code (digitInput x)) (join (cosetVector (starts (Coset.sort x))) (cosetVector (images p)))

def cosetRecord (μ : Sorted n d) (p : Perm n) : Bits (packedMiddleWidth n d) :=
  join (code (Packed.mk μ.val)) ((FourierCode.code n).input ⟨Fin.last n,p⟩)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Scan
section

/-! # Starts of the equal-letter blocks in their absolute address order -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open CosetCode (address)
variable {i : ℕ}

theorem cosetVector_read {a : Fisher.Vec w} (h : AtBits v z (cosetVector a)) :
    WordBank v (wordAt z w) a := fun i =>
  stores_nat.mp (stores_code.mpr (packed_at (P:=Packed.mk (fun j => BitVec.ofFin (a j))) h i))

theorem cosetVector_write {a : Fisher.Vec w} (h : WordBank v X a) :
    Reads v (interleave w X) (cosetVector a) :=
  reads_packed (x:=Packed.mk (fun j => BitVec.ofFin (a j))) (Z:=X) (v:=v)
    (fun i => stores_code.mp (stores_nat.mpr (h i)))

def cosetExtend (z n : ℕ) (X : DataBank) (i : ℕ) :=
  if i < n then X i else fixedWord z i

theorem cosetExtend_safe (hz : z+2 ≤ N) (h : Available N n w X) (m : ℕ) :
    Available N m w (cosetExtend z n X) := by
  intro i _
  rw [cosetExtend]
  split
  · exact h i ‹_›
  · exact (fixedWord_safe _ _ _).weaken hz

theorem cosetExtend_fast (hz : Fast f) (hn : Fast g) (hx : BinaryBank F) :
    BinaryBank (fun q => cosetExtend (f q) (g q) (F q)) := by
  intro i hi j hj
  simp only [cosetExtend,ite_apply]
  exact A2TM.choose (nat_lt.comp (hi.pair hn)) (hx hi hj) (fixedWord_fast hz hi hj)

def borderSpan (a w : ℕ) := 1+7*a + 4*w
def borderBase (z a w i : ℕ) := z+2+borderSpan a w*i
def borderMove (z a w i : ℕ) := borderBase z a w i+(1+7*a)
def borderBank (z a w i : ℕ) :=
  if i=0 then fixedWord z 0 else moved (borderMove z a w (i-1))
def borderBody (z a w : ℕ) (A : DataBank) (i : ℕ) :=
  concatAt (1+7*a) (compareRows (borderBase z a w i) (A i) (A (i+1)))
    (moveRows (borderMove z a w i) (borderBase z a w i+7*a)
      (fixedWord z (i+1)) (borderBank z a w i))
def borderCost (n d : ℕ) := 2+borderSpan (bits d) (bits n)*(n-1)
def borderRows (z n d : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (borderSpan (bits d) (bits n)) (borderBody z (bits d) (bits n) A))
def borderPort (z n d : ℕ) := cosetExtend z n (borderBank z (bits d) (bits n))

theorem border_step (z a w i : ℕ) : borderBase z a w (i+1) = borderMove z a w i + 4*w := by
  simp only [borderBase,borderMove,borderSpan,Nat.mul_succ,Nat.add_assoc]

theorem border_available (z a w i : ℕ) : Accepts (borderBase z a w i) w (borderBank z a w i) := by
  cases i with
  | zero => simpa only [borderBase,borderBank,if_true,Nat.mul_zero,Nat.add_zero] using
      fixedWord_safe z 0 w
  | succ i =>
    rw [border_step,borderBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact moved_before _ _

theorem border_before (z n d : ℕ) :
    Available (z+borderCost n d) (2^bits n) (bits n) (borderPort z n d) := by
  apply cosetExtend_safe (by unfold borderCost; omega)
  intro i hi
  apply (border_available z _ _ i).weaken
  rw [borderCost,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem border_safe (h : Available z n (bits d) A) :
    Live z (borderCost n d) (borderRows z n d A) := by
  apply concat_safe (firstPair_safe z)
  apply tile_safe
  intro i hi
  have ht : z+2 ≤ borderBase z (bits d) (bits n) i := Nat.le_add_right ..
  have hu : z ≤ borderBase z (bits d) (bits n) i := by omega
  apply concat_safe (compare_safe ((h i (by omega)).weaken hu) ((h (i+1) (by omega)).weaken hu))
  exact move_safe ((fixedWord_safe _ _ _).weaken (ht.trans (Nat.le_add_right ..)))
    ((border_available z _ _ i).weaken (Nat.le_add_right ..)) (by omega)

theorem border_live (ha : storesLetters v A μ.val)
    (h : Runs z (borderCost n d) (borderRows z n d A) v) (j : Fin n) :
    Encodes v (bits n) (borderBank z (bits d) (bits n) j.val) (starts μ (address j)).val := by
  have hz := firstPair_run (concat_run h).1
  obtain ⟨i,hi⟩ := j
  induction i with
  | zero =>
    have hu : (starts μ (address ⟨0,hi⟩)).val=0 := Nat.eq_zero_of_le_zero
      ((CosetBoundary.valid μ).1 (address ⟨0,hi⟩))
    rw [hu,borderBank,if_pos rfl]
    exact fixedWord_run hz _ _
  | succ i ih =>
    let j : Fin n := ⟨i,by omega⟩
    let k : Fin n := ⟨i+1,hi⟩
    have hp := ih j.isLt
    have hb := tile_run (concat_run h).2 i (by omega)
    obtain ⟨hc,hu⟩ := concat_run hb
    have hd : d ≤ 2^bits d := Nat.le_pow_clog (by decide : 1<2) _
    have hl := compare_result hc (ha j) (ha k)
      ((μ.val j).isLt.trans_le hd) ((μ.val k).isLt.trans_le hd)
    have ht := move_result hu (fixedWord_run hz (i+1) (bits n)) hp
    unfold borderBase at ht
    rw [hl] at ht
    change Encodes v _ (borderBank z (bits d) (bits n) (i+1)) _
    rw [borderBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,CosetBoundary.start_step μ i hi]
    simp only [Fin.lt_def,apply_ite Fin.val]
    exact ht

theorem border_result (ha : storesLetters v A μ.val)
    (h : Runs z (borderCost n d) (borderRows z n d A) v) :
    WordBank v (borderPort z n d) (starts μ) := by
  intro i
  unfold borderPort cosetExtend
  split
  · exact border_live ha h ⟨i.val,‹_›⟩
  · rw [starts,dif_neg ‹_›]
    exact fixedWord_run (firstPair_run (concat_run h).1) _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Sort
section

/-! # Stable routing of letters and image words with a binary boundary scan -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

theorem cosetSort_result {y : Fin n → RoutingRecord.Word b}
    (hx : storesLetters v X x) (hy : WordBank v Y y)
    (h : Runs z (stableCost n (bits d) b) (stableRows z n (bits d) b X Y) v) :
    let A := stableBank z n (bits d) b X Y
    storesLetters v (keyBank b n A) (Coset.sort x).val ∧
    WordBank v A (y ∘ Tuple.sort x) ∧
    ∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b A i.val) (Tuple.sort x i).val := by
  let r : RoutingRecord.Data (bits d) b n := fun i => (LabelRank.letter (x i),y i)
  have hi : RecordInputs v r X Y := fun i => ⟨hx i,hy i⟩
  obtain ⟨σ,_,hs,ho,hf⟩ := stable_output hi h
  have he : σ = Tuple.sort x := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨fun {i j} hij => ho i j hij,?_⟩
    intro i j hij hh
    apply lt_of_le_of_ne (hf _ _ hij.le (congrArg LabelRank.letter hh))
    exact σ.injective.ne hij.ne
  subst σ
  exact ⟨fun i => (hs i).2.2,fun i => (hs i).1,fun i => (hs i).2.1⟩

theorem cosetRestore_result {y : Fin n → RoutingRecord.Word b}
    (hx : ∀ i : Fin n, Encodes v (bits (n+1)) (X i.val) (σ i).val)
    (hy : WordBank v Y y) (h : Runs z (stableCost n (bits (n+1)) b)
      (stableRows z n (bits (n+1)) b X Y) v) :
    let A := stableBank z n (bits (n+1)) b X Y
    WordBank v A (y ∘ σ.symm) ∧
    ∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b A i.val) (σ.symm i).val := by
  have hi : RecordInputs v (restoreInput σ y) X Y := fun i => ⟨hx i,hy i⟩
  obtain ⟨τ,_,ht,ho,_⟩ := stable_output hi h
  have he : τ = σ.symm := Equiv.ext (sorted_inverse ho)
  subst τ
  exact ⟨fun i => (ht i).1,fun i => (ht i).2.1⟩

theorem borderSpan_fast (he : Fast f) (hd : Fast g) :
    Fast (fun q => borderSpan (f q) (g q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) he)) (nprod (fast_const 4) hd)

theorem borderBase_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hf : Fast f) :
    Fast (fun q => borderBase (l q) (e q) (g q) (f q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (borderSpan_fast he hd) hf)

theorem borderMove_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hf : Fast f) :
    Fast (fun q => borderMove (l q) (e q) (g q) (f q)) :=
  nplus (borderBase_fast hl he hd hf) (nplus (fast_const 1) (nprod (fast_const 7) he))

theorem borderBank_fast (hl : Fast l) (he : Fast e) (hd : Fast g) :
    BinaryBank (fun q => borderBank (l q) (e q) (g q)) := by
  intro i hi j hj
  simp only [borderBank,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hl (fast_const 0) hj)
    (moved_fast (borderMove_fast hl he hd (nat_sub.comp (hi.pair (fast_const 1)))) hj)

theorem borderBody_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hS : BinaryBank F)
    (hf : Fast f) :
    TableRows (fun q => borderBody (l q) (e q) (g q) (F q) (f q)) := by
  intro j hj
  exact concat_fast (nplus (fast_const 1) (nprod (fast_const 7) he))
    (compare_fast (borderBase_fast hl he hd hf) (hS hf) (hS (succ_fast.comp hf)))
    (move_fast (borderMove_fast hl he hd hf)
      (nplus (borderBase_fast hl he hd hf) (nprod (fast_const 7) he))
      (fixedWord_fast hl (succ_fast.comp hf)) (borderBank_fast hl he hd hf)) hj

theorem borderRows_fast (hl : Fast l) (hn : Fast f) (hd : Fast g) (hx : BinaryBank F) :
    TableRows (fun q => borderRows (l q) (f q) (g q) (F q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro i hi
  apply tile_fast (borderSpan_fast (index_fast.comp hd) (index_fast.comp hn)) hi
  exact fun {_ _} ht hu => borderBody_fast hl (index_fast.comp hd) (index_fast.comp hn) hx ht hu

theorem borderCost_fast (hn : Fast f) (hd : Fast g) : Fast (fun q => borderCost (f q) (g q)) :=
  nplus (fast_const 2) (nprod (borderSpan_fast (index_fast.comp hd) (index_fast.comp hn))
    (nat_sub.comp (hn.pair (fast_const 1))))

theorem borderPort_fast (hl : Fast l) (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => borderPort (l q) (f q) (g q)) :=
  cosetExtend_fast hl hn (borderBank_fast hl (index_fast.comp hd) (index_fast.comp hn))

theorem cosetVectorWidth_fast (hn : Fast f) : Fast (fun q => cosetVectorWidth (f q)) := by
  simpa only [cosetVectorWidth,bits,StableRouting.count,Primitives.width_pow] using
    nprod (packedCount_fast hn) (index_fast.comp hn)

theorem packedMiddleWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => packedMiddleWidth (f q) (g q)) :=
  nplus (digitLength_fast hn hd) (recordSize_fast.comp hn)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Prepare
section

/-! # Clean uniform preparation of the initial list boundaries -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

def cosetLetters (d : ℕ) := wordAt 0 (bits d)
def cosetSorted (z n d : ℕ) := keyBank 0 n (rankSortBank z n (bits d) (cosetLetters d))
def cosetScanned (n d : ℕ) := digitLength n d + stableCost n (bits d) 0
def cosetLoadSize (n d : ℕ) := stableCost n (bits d) 0 + borderCost n d
abbrev cosetLoadWidth (n d : ℕ) := digitLength n d + cosetVectorWidth n
abbrev cosetFullWidth (n d : ℕ) := digitLength n d + (cosetVectorWidth n + cosetVectorWidth n)

theorem cosetLetters_safe (h : digitLength n d ≤ z) :
    Available z n (bits d) (cosetLetters d) :=
  lift_bank (wordAt_before 0 n (bits d)) (by rwa [Nat.zero_add])

theorem cosetSorted_safe (h : digitLength n d ≤ z) :
    Available (z+stableCost n (bits d) 0) n (bits d) (cosetSorted z n d) :=
  (stable_ranges (stable_before (letterRank_init (cosetLetters_safe h)))).2.2

theorem cosetSorted_run (hx : AtBits v 0 (code (digitInput x)))
    (h : Runs z (stableCost n (bits d) 0)
      (stableRows z n (bits d) 0 (cosetLetters d) (cosetLetters d)) v) :
    storesLetters v (cosetSorted z n d) (Coset.sort x).val ∧
    ∀ i : Fin n, Encodes v (bits (n+1))
      (placeBank 0 (rankSortBank z n (bits d) (cosetLetters d)) i.val) (Tuple.sort x i).val := by
  have hy : WordBank v (cosetLetters d) (fun _ : Fin n => (0:RoutingRecord.Word 0)) :=
    fun _ _ h => by omega
  obtain ⟨hs,_,hp⟩ := cosetSort_result (digitLetters_read hx) hy h
  exact ⟨hs,hp⟩

theorem cosetDigit_pos (hn : 2≤n) (hd : 2≤d) : 0 < digitLength n d :=
  Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hd)

def cosetLoad (hn : 2≤n) (hd : 2≤d) : BinaryMap (digitLength n d) (cosetLoadWidth n d) where
  count := cosetLoadSize n d
  rows := concatAt (stableCost n (bits d) 0)
    (stableRows (digitLength n d) n (bits d) 0 (cosetLetters d) (cosetLetters d))
    (borderRows (cosetScanned n d) n d (cosetSorted (digitLength n d) n d))
  out := joinAt (digitLength n d) id
    (interleave (bits n) (borderPort (cosetScanned n d) n d))
  pos := (cosetDigit_pos hn hd).trans_le (Nat.le_add_right ..)
  safe := concat_safe (stable_safe (letterRank_init (cosetLetters_safe le_rfl)))
    (border_safe (cosetSorted_safe le_rfl))
  ready := by
    apply join_safe (fun i hi => hi.trans_le (Nat.le_add_right ..))
    rw [cosetLoadSize,← Nat.add_assoc]
    exact interleave_safe (border_before _ _ _)

def cosetDrop (hn : 2≤n) (hd : 2≤d) : BinaryMap (cosetLoadWidth n d) (digitLength n d) where
  count := 2
  rows := firstPair
  out := id
  pos := cosetDigit_pos hn hd
  safe := firstPair_safe _
  ready := fun _ hi => hi.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem cosetLoad_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (cosetLoad hn hd) (code (digitInput x)) (cosetStart x) := by
  intro v hx h
  dsimp only [cosetLoad,cosetLoadSize] at h
  obtain ⟨hs,hb⟩ := concat_run h
  exact (reads_seq hx).joined (cosetVector_write (border_result (cosetSorted_run hx hs).1 hb))

theorem cosetDrop_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (cosetDrop hn hd) (cosetStart x) (code (digitInput x)) :=
  fun _ hx _ => reads_seq (at_join.mp hx).1

theorem cosetLoadWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetLoadWidth (f q) (g q)) :=
  nplus (digitLength_fast hn hd) (cosetVectorWidth_fast hn)

theorem cosetFullWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetFullWidth (f q) (g q)) :=
  nplus (digitLength_fast hn hd) (nplus (cosetVectorWidth_fast hn) (cosetVectorWidth_fast hn))

theorem cosetLetters_fast (hd : Fast g) : BinaryBank (fun q => cosetLetters (g q)) :=
  wordAt_fast (fast_const 0) (index_fast.comp hd)

theorem cosetSorted_fast (hz : Fast h) (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetSorted (h q) (f q) (g q)) :=
  keyBank_fast (fast_const 0) hn (stableBank_fast hz hn (index_fast.comp hd)
    (fast_const 0) (cosetLetters_fast hd) (cosetLetters_fast hd))

theorem cosetScanned_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetScanned (f q) (g q)) :=
  nplus (digitLength_fast hn hd) (stableCost_fast hn (index_fast.comp hd) (fast_const 0))

theorem cosetLoad_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetLoad (hn q) (hd q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  refine ⟨nplus (stableCost_fast hf (index_fast.comp hg) (fast_const 0)) (borderCost_fast hf hg),?_,?_⟩
  · intro j hj
    exact concat_fast (stableCost_fast ha (index_fast.comp hb) (fast_const 0))
      (stableRows_fast (digitLength_fast ha hb) ha (index_fast.comp hb) (fast_const 0)
        (cosetLetters_fast hb) (cosetLetters_fast hb))
      (borderRows_fast (cosetScanned_fast ha hb) ha hb
        (cosetSorted_fast (digitLength_fast ha hb) ha hb)) hj
  · intro j hj
    exact joinAt_fast (digitLength_fast ha hb) (A:=fun _ => id) (fun {_} hi => hi)
      (interleave_fast (index_fast.comp ha) (borderPort_fast (cosetScanned_fast ha hb) ha hb)) hj

theorem cosetDrop_print (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetDrop (hn q) (hd q)) :=
  ⟨fast_const 2,firstPair_fast,fun {_} hi => hi⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Route
section

/-! # Routing the padded permutation to the full Fourier packet -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

def cosetInputPerm (n d : ℕ) :=
  wordAt (0+digitLength n d+cosetVectorWidth n) (bits n)
def cosetPosition (n d : ℕ) :=
  placeBank 0 (rankSortBank (cosetFullWidth n d) n (bits d) (cosetLetters d))
def cosetRouteBase (n d : ℕ) := cosetFullWidth n d + stableCost n (bits d) 0
def cosetRoutePass (n d : ℕ) := stableCost n (bits d) 0 + stableCost n (bits (n+1)) (bits n)
def cosetRouteEnd (n d : ℕ) := cosetFullWidth n d + cosetRoutePass n d
def cosetRouteBank (n d : ℕ) :=
  stableBank (cosetRouteBase n d) n (bits (n+1)) (bits n)
    (cosetPosition n d) (cosetInputPerm n d)
def cosetRouteEntry (n d i j : ℕ) :=
  if j=0 then zeroHigh (cosetRouteEnd n d) (bits n) (cosetRouteBank n d i)
    else fixedWord (cosetRouteEnd n d) 0
def cosetRoutePorts (n d : ℕ) :=
  joinAt (digitLength n d)
    (interleave (bits d) (cosetSorted (cosetFullWidth n d) n d))
    (recordTaps n n (cosetRouteEnd n d) (cosetRouteEntry n d))

theorem cosetInputPerm_safe (n d : ℕ) :
    Available (cosetFullWidth n d) n (bits n) (cosetInputPerm n d) := by
  have h : n ≤ 2^bits n := Nat.le_pow_clog (by decide : 1<2) _
  intro i hi
  exact ((wordAt_before (0+digitLength n d+cosetVectorWidth n) (2^bits n) (bits n))
    i (hi.trans_le h)).weaken (by unfold cosetFullWidth cosetVectorWidth;omega)

theorem cosetRoute_init (n d : ℕ) :
    ReadyRows (cosetFullWidth n d) (bits d) 0 n (cosetLetters d) (cosetLetters d) :=
  letterRank_init (cosetLetters_safe (Nat.le_add_right ..))

theorem cosetRoute_mid (n d : ℕ) :
    ReadyRows (cosetRouteBase n d) (bits (n+1)) (bits n) n (cosetPosition n d) (cosetInputPerm n d) :=
  ⟨(stable_ranges (stable_before (cosetRoute_init n d))).2.1,
    lift_bank (cosetInputPerm_safe n d) (Nat.le_add_right ..)⟩

theorem cosetRoute_ready (n d : ℕ) :
    Accepts (cosetRouteEnd n d+2) (packedMiddleWidth n d) (cosetRoutePorts n d) := by
  have hu : cosetRouteEnd n d = cosetRouteBase n d + stableCost n (bits (n+1)) (bits n) :=
    (Nat.add_assoc ..).symm
  have hr : Available (cosetRouteEnd n d) n (bits n) (cosetRouteBank n d) := by
    rw [hu]
    exact (stable_ranges (stable_before (cosetRoute_mid n d))).1
  apply join_safe
  · apply interleave_safe
    exact lift_bank (cosetSorted_safe (Nat.le_add_right ..)) (by rw [hu]; unfold cosetRouteBase;omega)
  apply recordTaps_safe
  intro i hi j _
  unfold cosetRouteEntry
  split
  · exact zeroHigh_safe (by omega) ((hr i hi).weaken (Nat.le_add_right ..)) _
  · exact fixedWord_safe _ _ _

def cosetRouteMap (hn : 2≤n) (hd : 2≤d) : BinaryMap (cosetFullWidth n d) (packedMiddleWidth n d) where
  count := cosetRoutePass n d + 2
  rows := concatAt (cosetRoutePass n d)
    (concatAt (stableCost n (bits d) 0)
      (stableRows (cosetFullWidth n d) n (bits d) 0 (cosetLetters d) (cosetLetters d))
      (stableRows (cosetRouteBase n d) n (bits (n+1)) (bits n)
        (cosetPosition n d) (cosetInputPerm n d))) firstPair
  out := cosetRoutePorts n d
  pos := (cosetDigit_pos hn hd).trans_le (Nat.le_add_right ..)
  safe := concat_safe (concat_safe (stable_safe (cosetRoute_init n d))
    (stable_safe (cosetRoute_mid n d))) (firstPair_safe _)
  ready := by rw [← Nat.add_assoc];exact cosetRoute_ready _ _

theorem cosetRoute_emit (hz : FixedPair v (cosetRouteEnd n d))
    (hp : ∀ i : Fin n, Encodes v (bits n) (cosetRouteBank n d i.val) (σ i).val) :
    Reads v (recordTaps n n (cosetRouteEnd n d) (cosetRouteEntry n d))
      ((FourierCode.code n).input ⟨Fin.last n,σ⟩) := by
  apply recordTaps_run (le_refl n) (p:=imageCols σ) hz
  intro i j
  by_cases hj : j = 0
  · subst j
    exact zeroHigh_nat ((σ i).isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) n)) hz (hp i) _
  · have he : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [cosetRouteEntry,imageCols,if_neg hj,if_neg he]
    exact fixedWord_run hz _ _

theorem cosetRouteMap_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) :
    ComputesBits (cosetRouteMap hn hd) (cosetFinish x p) (cosetRecord (Coset.sort x) (p*Coset.sorter x)) := by
  intro v hx h
  dsimp only [cosetRouteMap,cosetRoutePass] at h
  obtain ⟨hh,hz⟩ := concat_run h
  obtain ⟨hs,hr⟩ := concat_run hh
  obtain ⟨hu,hp⟩ := cosetSorted_run (at_join.mp hx).1 hs
  have ht := cosetVector_read (at_join.mp (at_join.mp hx).2).2
  have hi : WordBank v (cosetInputPerm n d) (fun i => CosetCode.address (p i)) := by
    intro i
    have hv := ht (CosetCode.address i)
    rw [CosetCode.images_address] at hv
    exact hv
  have ho := (cosetRestore_result hp hi hr).1
  exact (digitLetters_write hu).joined (cosetRoute_emit (σ:=p*Coset.sorter x)
    (firstPair_run hz) (fun i => ho i))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Unroute
section

/-! # Undoing the route by two image sorts followed by a stable letter sort -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

def cosetField (n d i j : ℕ) := digitLength n d + portField n i 0 j
def cosetInvertFee (n : ℕ) := stableCost n (bits (n+1)) 0
def cosetInvertEnd (n d : ℕ) := packedMiddleWidth n d + cosetInvertFee n
def cosetInverseField (n d : ℕ) := placeBank 0
  (rankSortBank (packedMiddleWidth n d) n (bits (n+1)) (cosetField n d))
def cosetRecoverFee (n d : ℕ) := cosetInvertFee n + stableCost n (bits (n+1)) (bits d)
def cosetRecoverEnd (n d : ℕ) := packedMiddleWidth n d + cosetRecoverFee n d
def cosetRecovered (n d : ℕ) :=
  stableBank (cosetInvertEnd n d) n (bits (n+1)) (bits d)
    (cosetInverseField n d) (cosetLetters d)
def cosetUnrouteFee (n d : ℕ) := cosetRecoverFee n d + stableCost n (bits d) (bits n)
def cosetUnrouteEnd (n d : ℕ) := packedMiddleWidth n d + cosetUnrouteFee n d
def cosetUnrouted (n d : ℕ) :=
  stableBank (cosetRecoverEnd n d) n (bits d) (bits n) (cosetRecovered n d) (cosetField n d)
def cosetUnroutePorts (n d : ℕ) :=
  joinAt (digitLength n d) (interleave (bits d) (cosetRecovered n d))
    (joinAt (cosetVectorWidth n) (interleave (bits n) (borderPort (cosetUnrouteEnd n d) n d))
      (interleave (bits n) (cosetExtend (cosetUnrouteEnd n d) n (cosetUnrouted n d))))

theorem cosetField_safe (n d : ℕ) :
    Available (packedMiddleWidth n d) n (bits (n+1)) (cosetField n d) :=
  fun _ hi _ hj => Nat.add_lt_add_left (portField_safe hi (by decide : 0<4) le_rfl _ hj) _

theorem cosetField_run (hx : AtBits v (0+digitLength n d)
    ((FourierCode.code n).input ⟨Fin.last n,σ⟩)) (i : Fin n) :
    Encodes v (bits (n+1)) (cosetField n d i.val) (σ i).val := by
  have hy : AtBits (fun j => v (digitLength n d+j)) 0 (records (le_refl n) (imageCols σ)) := by
    intro j
    rw [Nat.zero_add]
    have ht := hx j
    rw [Nat.zero_add] at ht
    exact ht
  exact portField_read le_rfl hy i 0

theorem cosetInvert_init (n d : ℕ) :
    ReadyRows (packedMiddleWidth n d) (bits (n+1)) 0 n (cosetField n d) (cosetField n d) :=
  letterRank_init (cosetField_safe n d)

theorem cosetRecover_init (n d : ℕ) :
    ReadyRows (cosetInvertEnd n d) (bits (n+1)) (bits d) n
      (cosetInverseField n d) (cosetLetters d) :=
  ⟨(stable_ranges (stable_before (cosetInvert_init n d))).2.1,
    cosetLetters_safe ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩

theorem cosetUnroute_init (n d : ℕ) :
    ReadyRows (cosetRecoverEnd n d) (bits d) (bits n) n
      (cosetRecovered n d) (cosetField n d) := by
  refine ⟨?_,shrink_bank (lift_bank (cosetField_safe n d) (Nat.le_add_right ..))
    (Nat.clog_mono_right _ (Nat.le_succ _))⟩
  rw [cosetRecoverEnd,cosetRecoverFee,← Nat.add_assoc]
  exact (stable_ranges (stable_before (cosetRecover_init n d))).1

theorem cosetUnroute_ready (n d : ℕ) :
    Accepts (cosetUnrouteEnd n d+borderCost n d) (cosetFullWidth n d) (cosetUnroutePorts n d) := by
  have hu : cosetUnrouteEnd n d = cosetRecoverEnd n d+stableCost n (bits d) (bits n) :=
    (Nat.add_assoc ..).symm
  apply join_safe (interleave_safe (lift_bank (cosetUnroute_init n d).1 (by rw [hu];omega)))
  apply join_safe (interleave_safe (border_before _ _ _))
  apply interleave_safe
  apply cosetExtend_safe (by unfold borderCost;omega)
  apply lift_bank _ (Nat.le_add_right ..)
  rw [hu]
  exact (stable_ranges (stable_before (cosetUnroute_init n d))).1

def cosetUnrouteMap (hn : 2≤n) (hd : 2≤d) : BinaryMap (packedMiddleWidth n d) (cosetFullWidth n d) where
  count := cosetUnrouteFee n d + borderCost n d
  rows := concatAt (cosetUnrouteFee n d)
    (concatAt (cosetRecoverFee n d)
      (concatAt (cosetInvertFee n)
        (stableRows (packedMiddleWidth n d) n (bits (n+1)) 0 (cosetField n d) (cosetField n d))
        (stableRows (cosetInvertEnd n d) n (bits (n+1)) (bits d)
          (cosetInverseField n d) (cosetLetters d)))
      (stableRows (cosetRecoverEnd n d) n (bits d) (bits n) (cosetRecovered n d) (cosetField n d)))
    (borderRows (cosetUnrouteEnd n d) n d (cosetLetters d))
  out := cosetUnroutePorts n d
  pos := (cosetDigit_pos hn hd).trans_le (Nat.le_add_right ..)
  safe := concat_safe (concat_safe (concat_safe (stable_safe (cosetInvert_init n d))
    (stable_safe (cosetRecover_init n d))) (stable_safe (cosetUnroute_init n d)))
    (border_safe (cosetLetters_safe ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
  ready := by rw [← Nat.add_assoc];exact cosetUnroute_ready _ _

theorem cosetImage_write (hz : FixedPair v z)
    (hp : WordBank v A (fun i => CosetCode.address (σ i))) :
    Reads v (interleave (bits n) (cosetExtend z n A)) (cosetVector (images σ)) := by
  apply cosetVector_write
  intro i
  unfold cosetExtend images
  split
  · exact hp ⟨i.val,‹_›⟩
  · exact fixedWord_run hz _ _

theorem cosetUnrouteMap_run (hn : 2≤n) (hd : 2≤d) (μ : Sorted n d)
    (x : Coset.Orbit μ) (p : Coset.Stabilizer μ) :
    ComputesBits (cosetUnrouteMap hn hd) (cosetRecord μ (Coset.route μ (x,p)))
      (cosetFinish x.val p.val) := by
  intro v hx h
  let σ := Coset.route μ (x,p)
  have hy : ∀ i : Fin n, Encodes v (bits (n+1)) (cosetField n d i.val) (σ i).val :=
    cosetField_run (at_join.mp hx).2
  have hm : storesLetters v (cosetLetters d) μ.val := digitLetters_read (at_join.mp hx).1
  dsimp only [cosetUnrouteMap,cosetUnrouteFee,cosetRecoverFee] at h
  obtain ⟨ha,hb⟩ := concat_run h
  obtain ⟨hc,ht⟩ := concat_run ha
  obtain ⟨hi,hr⟩ := concat_run hc
  have hu : WordBank v (cosetField n d) (fun _ : Fin n => (0:RoutingRecord.Word 0)) :=
    fun _ _ h => by omega
  have hv := (cosetRestore_result hy hu hi).2
  have hw : WordBank v (cosetLetters d) (fun i => LabelRank.letter (μ.val i)) := hm
  have hh := (cosetRestore_result hv hw hr).1
  have he : μ.val ∘ σ = x.val := by
    have h' := congrArg Subtype.val (Coset.recover_route μ x p)
    change Coset.move σ⁻¹ μ.val = x.val at h'
    simpa only [Coset.move,inv_inv] using h'
  have ha' : storesLetters v (cosetRecovered n d) x.val := by
    rw [← he]
    exact fun i => hh i
  have hu' : WordBank v (cosetField n d) (fun i => CosetCode.address (σ i)) :=
    fun i j hj => hy i j (hj.trans_le (Nat.clog_mono_right _ (Nat.le_succ _)))
  have hp := (cosetSort_result ha' hu' ht).2.1
  have hl : WordBank v (cosetUnrouted n d) (fun i => CosetCode.address (p.val i)) := by
    intro i
    have hk := hp i
    have he' : σ (Tuple.sort x.val i) = p.val i := congrArg p.val ((Tuple.sort x.val).symm_apply_apply i)
    simp only [Function.comp_apply,he'] at hk
    exact hk
  unfold cosetFinish
  rw [x.property]
  exact (digitLetters_write ha').joined ((cosetVector_write (border_result hm hb)).joined
    (cosetImage_write (firstPair_run (concat_run hb).1) hl))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Route TM
section

/-! # Binary address generation for each direction of the route -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

theorem cosetInputPerm_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetInputPerm (f q) (g q)) :=
  wordAt_fast (nplus (nplus (fast_const 0) (digitLength_fast hn hd)) (cosetVectorWidth_fast hn))
    (index_fast.comp hn)

theorem cosetPosition_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetPosition (f q) (g q)) :=
  placeBank_fast (fast_const 0) (stableBank_fast (cosetFullWidth_fast hn hd)
    hn (index_fast.comp hd) (fast_const 0) (cosetLetters_fast hd) (cosetLetters_fast hd))

theorem cosetRouteBase_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRouteBase (f q) (g q)) :=
  nplus (cosetFullWidth_fast hn hd) (stableCost_fast hn (index_fast.comp hd) (fast_const 0))

theorem cosetRoutePass_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRoutePass (f q) (g q)) :=
  nplus (stableCost_fast hn (index_fast.comp hd) (fast_const 0))
    (stableCost_fast hn (bits_small.binary.comp hn) (index_fast.comp hn))

theorem cosetRouteBank_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetRouteBank (f q) (g q)) :=
  stableBank_fast (cosetRouteBase_fast hn hd) hn (bits_small.binary.comp hn) (index_fast.comp hn)
    (cosetPosition_fast hn hd) (cosetInputPerm_fast hn hd)

theorem cosetRoutePorts_fast (hn : Fast f) (hd : Fast g) :
    TableBits (fun q => cosetRoutePorts (f q) (g q)) := by
  have he := nplus (cosetFullWidth_fast hn hd) (cosetRoutePass_fast hn hd)
  apply joinAt_fast (digitLength_fast hn hd)
    (interleave_fast (index_fast.comp hd) (cosetSorted_fast (cosetFullWidth_fast hn hd) hn hd))
  apply recordTaps_fast hn hn he
  intro i j hi hj b hb
  simp only [cosetRouteEntry,ite_apply]
  exact fast_if_eq (z:=0) hj
    (zeroHigh_fast he (index_fast.comp hn) (cosetRouteBank_fast hn hd hi) hb)
    (fixedWord_fast he (fast_const 0) hb)

theorem cosetRouteMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetRouteMap (hn q) (hd q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  refine ⟨nplus (cosetRoutePass_fast hf hg) (fast_const 2),?_,cosetRoutePorts_fast ha hb⟩
  intro j hj
  exact concat_fast (cosetRoutePass_fast ha hb)
    (concat_fast (stableCost_fast ha (index_fast.comp hb) (fast_const 0))
      (stableRows_fast (cosetFullWidth_fast ha hb) ha (index_fast.comp hb) (fast_const 0)
        (cosetLetters_fast hb) (cosetLetters_fast hb))
      (stableRows_fast (cosetRouteBase_fast ha hb) ha (bits_small.binary.comp ha)
        (index_fast.comp ha) (cosetPosition_fast ha hb) (cosetInputPerm_fast ha hb)))
    firstPair_fast hj

theorem cosetField_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetField (f q) (g q)) :=
  fun {_} hi {_} hj => nplus (digitLength_fast hn hd) (portField_fast hn hi (fast_const 0) hj)

theorem cosetInvertFee_fast (hn : Fast f) : Fast (fun q => cosetInvertFee (f q)) :=
  stableCost_fast hn (bits_small.binary.comp hn) (fast_const 0)

theorem cosetInvertEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetInvertEnd (f q) (g q)) :=
  nplus (packedMiddleWidth_fast hn hd) (cosetInvertFee_fast hn)

theorem cosetInverseField_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetInverseField (f q) (g q)) :=
  placeBank_fast (fast_const 0) (stableBank_fast (packedMiddleWidth_fast hn hd) hn
    (bits_small.binary.comp hn) (fast_const 0) (cosetField_fast hn hd) (cosetField_fast hn hd))

theorem cosetRecoverFee_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRecoverFee (f q) (g q)) :=
  nplus (cosetInvertFee_fast hn) (stableCost_fast hn (bits_small.binary.comp hn) (index_fast.comp hd))

theorem cosetRecoverEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRecoverEnd (f q) (g q)) :=
  nplus (packedMiddleWidth_fast hn hd) (cosetRecoverFee_fast hn hd)

theorem cosetRecovered_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetRecovered (f q) (g q)) :=
  stableBank_fast (cosetInvertEnd_fast hn hd) hn (bits_small.binary.comp hn)
    (index_fast.comp hd) (cosetInverseField_fast hn hd) (cosetLetters_fast hd)

theorem cosetUnrouteFee_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetUnrouteFee (f q) (g q)) :=
  nplus (cosetRecoverFee_fast hn hd) (stableCost_fast hn (index_fast.comp hd) (index_fast.comp hn))

theorem cosetUnrouteEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetUnrouteEnd (f q) (g q)) :=
  nplus (packedMiddleWidth_fast hn hd) (cosetUnrouteFee_fast hn hd)

theorem cosetUnrouted_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetUnrouted (f q) (g q)) :=
  stableBank_fast (cosetRecoverEnd_fast hn hd) hn (index_fast.comp hd)
    (index_fast.comp hn) (cosetRecovered_fast hn hd) (cosetField_fast hn hd)

theorem cosetUnroutePorts_fast (hn : Fast f) (hd : Fast g) :
    TableBits (fun q => cosetUnroutePorts (f q) (g q)) :=
  joinAt_fast (digitLength_fast hn hd) (interleave_fast (index_fast.comp hd)
    (cosetRecovered_fast hn hd)) (joinAt_fast (cosetVectorWidth_fast hn)
      (interleave_fast (index_fast.comp hn) (borderPort_fast (cosetUnrouteEnd_fast hn hd) hn hd))
      (interleave_fast (index_fast.comp hn)
        (cosetExtend_fast (cosetUnrouteEnd_fast hn hd) hn (cosetUnrouted_fast hn hd))))

theorem cosetUnrouteMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetUnrouteMap (hn q) (hd q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hw := bits_small.binary.comp ha
  have ht := index_fast.comp hb
  refine ⟨nplus (cosetUnrouteFee_fast hf hg) (borderCost_fast hf hg),?_,cosetUnroutePorts_fast ha hb⟩
  intro j hj
  exact concat_fast (cosetUnrouteFee_fast ha hb)
    (concat_fast (cosetRecoverFee_fast ha hb)
      (concat_fast (cosetInvertFee_fast ha)
        (stableRows_fast (packedMiddleWidth_fast ha hb) ha hw (fast_const 0)
          (cosetField_fast ha hb) (cosetField_fast ha hb))
        (stableRows_fast (cosetInvertEnd_fast ha hb) ha hw ht
          (cosetInverseField_fast ha hb) (cosetLetters_fast hb)))
      (stableRows_fast (cosetRecoverEnd_fast ha hb) ha ht (index_fast.comp ha)
        (cosetRecovered_fast ha hb) (cosetField_fast ha hb)))
    (borderRows_fast (cosetUnrouteEnd_fast ha hb) ha hb (cosetLetters_fast hb)) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Coherent
section

/-! # Coherent sorting and exact reindexing of the Fourier input -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Coset (Stabilizer amp recover route)
open CosetBoundary (label equiv)
open GateBounds (load)
open SchurBack (UnitInput)

theorem cosetSlot (N : ℕ) (x : Bits n) (y : Bits m) :
    slot (turn (flat n N)) x (basisPad N y) = basisPad (n+N) (join x y) := by
  unfold basisPad
  rw [slot_ket]
  have ht := Reach.zeroFill_front N x y
  rw [pack_turn] at ht
  exact congrArg ket ht.symm

theorem cosetOrder_pad (h : cosetVectorWidth n + cosetVectorWidth n ≤ N) (hu : N ≤ m)
    (s : Fisher.Labels (bits n)) :
    cosetOrderTarget m s = ReachPad hu (cosetOrderTarget N s) := by
  unfold cosetOrderTarget
  rw [map_smul,map_sum]
  apply congrArg (_ • ·)
  exact Finset.sum_congr rfl fun j _ => by
    rw [basisPad_eq (h.trans hu),basisPad_eq h,ReachPad_comp]

theorem cosetOrder_widen {U : Circuit N} (h : cosetVectorWidth n + cosetVectorWidth n ≤ N)
    (hu : N ≤ m) (hc : CosetOrderAction n q U) :
    CosetOrderAction n q (widen hu U) := by
  intro s
  have hs : cosetVectorWidth n ≤ N := (Nat.le_add_right ..).trans h
  rw [cosetOrder_pad h hu,basisPad_eq (hs.trans hu),← ReachPad_comp hs hu,widen_run,
    ← map_sub,LinearIsometry.norm_map,← basisPad_eq]
  exact hc s

abbrev cosetPrepWidth (n d : ℕ) :=
  digitLength n d + cosetLoadWidth n d + cosetLoadSize n d + 2 + 3
abbrev cosetSortWidth (n d : ℕ) :=
  cosetFullWidth n d + packedMiddleWidth n d + (cosetRoutePass n d+2) +
    (cosetUnrouteFee n d+borderCost n d) + 3
def cosetPrepCircuit (hn : 2≤n) (hd : 2≤d) : Circuit (cosetPrepWidth n d) :=
  codec (cosetLoad hn hd) (cosetDrop hn hd)
def cosetSortCircuit (hn : 2≤n) (hd : 2≤d) : Circuit (cosetSortWidth n d) :=
  codec (cosetRouteMap hn hd) (cosetUnrouteMap hn hd)

def cosetHeld (x : Word n d) : Bits (digitLength n d) := code (digitInput x)
def cosetSource (N : ℕ) (x : Word n d) := basisPad N (cosetVector (starts (Coset.sort x)))
def cosetTarget (N : ℕ) (x : Word n d) := cosetOrderTarget N (label (Coset.sort x))

theorem cosetHeld_inj (n d : ℕ) : Function.Injective (@cosetHeld n d) :=
  fun _ _ h => congrArg Packed.data (Encoding.inj h)

theorem cosetPrep_exact (hn : 2≤n) (hd : 2≤d) (ha : cosetPrepWidth n d ≤ digitLength n d+N)
    (hi : SchurCode.wires n d ≤ digitLength n d+N) (a : UnitInput n d) :
    run (widen ha (cosetPrepCircuit hn hd))
      (ReachPad hi (load (SchurCode.code n d).input a.val)) =
    ∑ x, a.val x • slot (turn (flat (digitLength n d) N)) (cosetHeld x) (cosetSource N x) := by
  have ha' : load (SchurCode.code n d).input a.val =
      ∑ i, a.val i • ket (SchurCode.input i) := SchurFront.input_expansion a.val
  erw [ha']
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (a.val x • ·) ?_
  have he : cosetLoadWidth n d ≤ cosetPrepWidth n d :=
    (Nat.le_add_left ..).trans (bridgeSpan (cosetLoad hn hd) (cosetDrop hn hd))
  change run _ (ReachPad hi (ket (SchurCode.input x))) = _
  rw [← digitPad,ReachPad_comp,cosetSource,cosetSlot,basisPad_eq (he.trans ha)]
  exact widen_action ha _ _ _ _ (codec_run (cosetLoad_run hn hd x) (cosetDrop_run hn hd x))

theorem cosetSort_exact (hn : 2≤n) (hd : 2≤d) (hb : cosetSortWidth n d ≤ digitLength n d+N)
    (ho : packedMiddleWidth n d ≤ digitLength n d+N)
    (x : Word n d) (p : Stabilizer (Coset.sort x)) :
    run (dagger (widen hb (cosetSortCircuit hn hd)))
      (ReachPad ho (ket (cosetRecord (Coset.sort x) (p.val*Coset.sorter x)))) =
    slot (turn (flat (digitLength n d) N)) (cosetHeld x)
      (basisPad N (join (cosetVector (starts (Coset.sort x)))
        (cosetVector (fun i => (equiv (Coset.sort x) p).val i)))) := by
  have he : cosetFullWidth n d ≤ cosetSortWidth n d :=
    (Nat.le_add_right ..).trans (bridgeSpan (cosetRouteMap hn hd) (cosetUnrouteMap hn hd))
  rw [cosetSlot,basisPad_eq (he.trans hb)]
  apply undo_action
  exact widen_action hb _ _ _ _ (codec_run (cosetRouteMap_run hn hd x p.val)
    (cosetUnrouteMap_run hn hd (Coset.sort x) ⟨x,rfl⟩ p))

theorem cosetSort_reindex (hn : 2≤n) (hd : 2≤d) (hb : cosetSortWidth n d ≤ digitLength n d+N)
    (ho : packedMiddleWidth n d ≤ digitLength n d+N) (a : UnitInput n d) :
    run (dagger (widen hb (cosetSortCircuit hn hd))) (ReachPad ho (packedMiddleInput a)) =
    ∑ x, a.val x • slot (turn (flat (digitLength n d) N)) (cosetHeld x) (cosetTarget N x) := by
  unfold packedMiddleInput
  rw [← Fintype.sum_fiberwise Coset.sort (fun x => a.val x •
    slot (turn (flat (digitLength n d) N)) (cosetHeld x) (cosetTarget N x)),map_sum,map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Equiv.sum_comp (route μ),Fintype.sum_prod_type,map_sum,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨x,hx⟩
  subst μ
  let μ := Coset.sort x
  change run _ (ReachPad ho (∑ p : Stabilizer μ,
    (amp (Stabilizer μ)*a.val (recover μ (route μ (⟨x,rfl⟩,p))).val) •
    ket (cosetRecord μ (route μ (⟨x,rfl⟩,p))))) = _
  simp only [map_sum,map_smul,Coset.recover_route]
  simp only [Coset.route_formula]
  simp only [μ,cosetSort_exact hn hd hb ho]
  change (∑ p : Stabilizer μ, (amp (Stabilizer μ)*a.val x) •
    slot (turn (flat (digitLength n d) N)) (cosetHeld x)
      (basisPad N (join (cosetVector (starts μ))
        (cosetVector (fun i => (equiv μ p).val i))))) =
    a.val x • slot (turn (flat (digitLength n d) N)) (cosetHeld x) (amp (Fisher.Orders (starts μ)) •
      ∑ p : Fisher.Orders (starts μ), basisPad N (join (cosetVector (starts μ))
        (cosetVector (fun i => p.val i))))
  rw [← Equiv.sum_comp (equiv μ),map_smul,map_sum,Finset.smul_sum,Finset.smul_sum]
  have ha : amp (Stabilizer μ) = amp (Fisher.Orders (starts μ)) := by
    unfold amp
    rw [Fintype.card_congr (equiv μ)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ha,mul_comm,mul_smul]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Circuit
section

/-! # Uniform reversible alphabet compression on padded Schur input registers -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Word)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N : ℕ} {f g : ℕ → ℕ}

/-- A single workspace that accommodates the original input, ranked packet, and ledger circuit. -/
def packetInWidth (n d : ℕ) := ledgerSpace n d + SchurCode.wires n d +
  (width (Ledger n d) + SchurCode.wires n (min n d))

theorem packetInIn (n d : ℕ) : SchurCode.wires n d ≤ packetInWidth n d := by
  unfold packetInWidth
  omega

theorem packetInOut (n d : ℕ) :
    width (Ledger n d) + SchurCode.wires n (min n d) ≤ packetInWidth n d :=
  Nat.le_add_left ..

theorem packetInRoom (n d : ℕ) : ledgerSpace n d ≤ packetInWidth n d := by
  unfold packetInWidth
  omega

theorem packetInSlot (x : Bits m) (y : Bits n) :
    slot (turn (flat m n)) x (ket y) = ket (join x y) := by
  rw [slot_ket,pack_turn]
  rfl

theorem packetInPad (x : Word n d) :
    ReachPad (Nat.add_le_add_left (SchurCode.word_fits n (min n d)) (width (Ledger n d)))
      (ket (code (digitCompressed x))) = ket (physicalWord x) := by
  erw [compressedDigits_code,physicalWord,← packetInSlot,Reach.pad_front (SchurCode.word_fits n (min n d)),digitPad,packetInSlot]

/-- Padding beyond both label shapes is inert throughout ledger compression. -/
def packetIn (n d : ℕ) : Circuit (packetInWidth n d) :=
  if h : 2≤n ∧ 2≤d then widen (packetInRoom n d) (ledgerMachine h.1 h.2) else []

theorem packetIn_eq (hn : 2≤n) (hd : 2≤d) :
    packetIn n d = widen (packetInRoom n d) (ledgerMachine hn hd) := by
  rw [packetIn,dif_pos ⟨hn,hd⟩]

theorem packetIn_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    run (packetIn n d) (basisPad (packetInWidth n d) (SchurCode.input x)) =
      basisPad (packetInWidth n d) (physicalWord x) := by
  rw [packetIn_eq hn hd,basisPad_eq (packetInIn n d),basisPad_eq (packetInOut n d),
    ← digitPad,← packetInPad,ReachPad_comp,ReachPad_comp]
  exact widen_action (packetInRoom n d) _ _ _ _ (ledgerMachine_ket hn hd x)

theorem packetIn_reverse (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    run (dagger (packetIn n d)) (basisPad (packetInWidth n d) (physicalWord x)) =
      basisPad (packetInWidth n d) (SchurCode.input x) :=
  undo_action (packetIn_run hn hd x)

theorem packetInWires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => SchurCode.wires (f q) (g q)) :=
  nplus (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf)

theorem packetInWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetInWidth (f q) (g q)) :=
  nplus (nplus (ledgerSpace_fast hf hg) (packetInWires_fast hf hg))
    (nplus (ledgerWidth_fast hf hg) (packetInWires_fast hf (min_binary hf hg)))

theorem packetIn_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetInWidth (f q) (g q))
      (fun q => packetIn (f q) (g q)) := by
  have he : (fun q => packetIn (f q) (g q)) =
      (fun q => widen (packetInRoom (f q) (g q)) (ledgerMachine (hn q) (hd q))) :=
    funext fun q => packetIn_eq (hn q) (hd q)
  rw [he]
  exact widen_uniform (ledgerMachine_print hf hg hn hd) (packetInWidth_fast hf hg)
    (fun q => packetInRoom (f q) (g q))

theorem packetIn_reverse_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetInWidth (f q) (g q))
      (fun q => dagger (packetIn (f q) (g q))) :=
  TMAdjoint.uniform_dagger (packetIn_print hf hg hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Cost
section

/-! # Coherent action and nearly linear size of the input packet circuit -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Word)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N : ℕ} {f g : ℕ → ℕ}

theorem packetIn_coherent (hn : 2≤n) (hd : 2≤d) (α : Word n d → ℂ) :
    let u := ∑ x, α x • basisPad (packetInWidth n d) (SchurCode.input x)
    let v := ∑ x, α x • basisPad (packetInWidth n d) (physicalWord x)
    run (packetIn n d) u = v ∧ run (dagger (packetIn n d)) v = u := by
  intro u v
  suffices h : run (packetIn n d) u = v from ⟨h,undo_action h⟩
  simp only [u,v,map_sum,map_smul,packetIn_run hn hd]

theorem packetIn_length (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length = (ledgerMachine hn hd).length := by
  rw [packetIn_eq hn hd,widen_length]

theorem packetIn_resources (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 190000*packetVolume n d ∧
      packetInWidth n d ≤ 16012*packetVolume n d := by
  obtain ⟨hl,hw⟩ := ledgerMachine_bound hn hd
  obtain ⟨ha,hb,hc,_⟩ := packet_hardware hn hd
  rw [packetIn_length hn hd]
  refine ⟨hl,?_⟩
  unfold packetInWidth
  omega

theorem packetIn_bound (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 190000*n*(bits n)^4*(bits d+1) ∧
      packetInWidth n d ≤ 190000*n*(bits n)^4*(bits d+1) := by
  obtain ⟨hl,hw⟩ := packetIn_resources hn hd
  have hh : Nat.clog 2 d ≤ bits d+1 :=
    (Nat.clog_mono_right 2 (Nat.le_succ d)).trans (Nat.le_succ _)
  have he : 190000*packetVolume n d ≤ 190000*n*(bits n)^4*(bits d+1) := by
    change 190000*(n*Nat.clog 2 d*(bits n)^4) ≤ _
    exact (Nat.mul_le_mul_left 190000 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hh))).trans_eq
      (by ring)
  exact ⟨hl.trans he,hw.trans ((Nat.mul_le_mul_right _ (by decide : 16012≤190000)).trans he)⟩

theorem packetIn_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetIn n d)).length ≤ 190000*n*(bits n)^4*(bits d+1) := by
  rw [dagger_cost]
  exact (packetIn_bound hn hd).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Mass
section

/-! # Rank and ledger join sizes with additive alphabet and position widths -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Word)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N : ℕ} {f g : ℕ → ℕ}

/-- For every table of at most twice the word length, one extra position bit suffices. -/
theorem packetInJoinBits {k : ℕ} (hk : k≤2*n) :
    SmallValid.bits (k+1) ≤ bits n+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have ht : n+1 ≤ 2^bits n := Nat.le_pow_clog (by decide) (n+1)
  rw [pow_succ]
  omega

def packetInScale (n d : ℕ) := n*(bits d+bits n+1)*(bits n+1)^2

theorem packetInScale_base (n d : ℕ) :
    n*(bits d+bits n+1) ≤ packetInScale n d :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem packetInRankMass (n d : ℕ) :
    joinMass n (SmallValid.bits d) 0 ≤ packetInScale n d := by
  have hh : SmallValid.bits d ≤ bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  change n*(SmallValid.bits d+0+bits n+1)*(bits n)^2 ≤ n*(bits d+bits n+1)*(bits n+1)^2
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem packetInJoinMass {k : ℕ} (hk : k≤2*n) (d : ℕ) :
    joinMass k (SmallValid.bits (n+1)) (SmallValid.bits d) ≤ 4*packetInScale n d := by
  have hh : SmallValid.bits d ≤ bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hu := packetInJoinBits hk
  have he : bits n+SmallValid.bits d+SmallValid.bits (k+1)+1 ≤ 2*(bits d+bits n+1) := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul hk he) (Nat.pow_le_pow_left hu 2)).trans_eq
    (by unfold packetInScale;ring)

theorem packetInBody_bound (hn : 2≤n) (d : ℕ) :
    ledgerGatherSize n d + (2+ledgerScatterSize n d) ≤ 1155*packetInScale n d := by
  have ha := (letterRank_bound hn (SmallValid.bits d)).trans
    (Nat.mul_le_mul_left _ (packetInRankMass n d))
  have hb := (ledgerExact_bound (show 2≤n+min n d by omega)
    (SmallValid.bits (n+1)) (SmallValid.bits d)).trans
    (Nat.mul_le_mul_left _ (packetInJoinMass (n:=n) (by omega) d))
  have hc := (ledgerExact_bound (show 2≤min n d+n by omega)
    (SmallValid.bits (n+1)) (SmallValid.bits d)).trans
    (Nat.mul_le_mul_left _ (packetInJoinMass (n:=n) (by omega) d))
  have hh : 2 ≤ packetInScale n d :=
    hn.trans ((Nat.le_mul_of_pos_right n (Nat.succ_pos _)).trans (packetInScale_base n d))
  unfold ledgerGatherSize ledgerPrep ledgerScatterSize
  omega

theorem packetInHardware (n d : ℕ) :
    n ≤ packetInScale n d ∧ digitLength n d ≤ packetInScale n d ∧
    rankedLength n d ≤ 2*packetInScale n d ∧
    SchurCode.wires n d ≤ 5*packetInScale n d ∧
    width (Ledger n d) + SchurCode.wires n (min n d) ≤ 6*packetInScale n d := by
  have h := packetInScale_base n d
  have hn : Nat.clog 2 n ≤ bits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hd : Nat.clog 2 d ≤ bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have ha := (Nat.mul_le_mul_left n (show Nat.clog 2 d ≤ bits d+bits n+1 by omega)).trans h
  have hb := (Nat.mul_le_mul_left n (show Nat.clog 2 n ≤ bits d+bits n+1 by omega)).trans h
  have hc := (Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (min_le_right n d))).trans ha
  have hl : width (Ledger n d) ≤ packetInScale n d := by
    rw [ledgerWidth]
    exact (Nat.mul_le_mul (min_le_left n d) (by omega : 1+Nat.clog 2 d ≤ bits d+bits n+1)).trans h
  refine ⟨(Nat.le_mul_of_pos_right n (Nat.succ_pos _)).trans h,ha,?_,?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add hl hc
  · simp only [SchurCode.wires,GateBounds.bits,Nat.mul_add]
    omega
  · simp only [SchurCode.wires,GateBounds.bits,Nat.mul_add]
    omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Core
section

/-! # Composing the clean classical routes with the controlled permutation preparation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open GateBounds (load)
open SchurBack (UnitInput)
open SchurControl (carry)

def cosetSpare (n d N : ℕ) :=
  N + cosetPrepWidth n d + cosetSortWidth n d + SchurCode.wires n d
abbrev cosetCoreWidth (n d N : ℕ) := digitLength n d + cosetSpare n d N

theorem cosetCoreOrder (n d N : ℕ) : N ≤ cosetSpare n d N := by
  unfold cosetSpare;omega
theorem cosetCoreIn (n d N : ℕ) : SchurCode.wires n d ≤ cosetCoreWidth n d N := by
  unfold cosetCoreWidth cosetSpare;omega
theorem cosetCoreOut (n d N : ℕ) : packedMiddleWidth n d ≤ cosetCoreWidth n d N := by
  unfold cosetCoreWidth cosetSpare cosetSortWidth;omega
theorem cosetCorePrep (n d N : ℕ) : cosetPrepWidth n d ≤ cosetCoreWidth n d N := by
  unfold cosetCoreWidth cosetSpare;omega
theorem cosetCoreSort (n d N : ℕ) : cosetSortWidth n d ≤ cosetCoreWidth n d N := by
  unfold cosetCoreWidth cosetSpare;omega

def cosetCore (hn : 2≤n) (hd : 2≤d) (U : Circuit N) : Circuit (cosetCoreWidth n d N) :=
  widen (cosetCorePrep n d N) (cosetPrepCircuit hn hd) ++
  carry (digitLength n d) (widen (cosetCoreOrder n d N) U) ++
  widen (cosetCoreSort n d N) (cosetSortCircuit hn hd)

theorem cosetCore_run (hn : 2≤n) (hd : 2≤d) {U : Circuit N}
    (hw : cosetVectorWidth n+cosetVectorWidth n ≤ N) (hu : CosetOrderAction n q U)
    (a : UnitInput n d) :
    ‖run (cosetCore hn hd U) (ReachPad (cosetCoreIn n d N)
      (load (SchurCode.code n d).input a.val)) -
      ReachPad (cosetCoreOut n d N) (packedMiddleInput a)‖ ≤ 1/(q:ℝ) := by
  have hs := cosetOrder_widen hw (cosetCoreOrder n d N) hu
  have ht := CosetPhysical.controlled (turn (flat (digitLength n d) (cosetSpare n d N)))
    cosetHeld (cosetHeld_inj n d) _ (cosetSource (cosetSpare n d N))
    (cosetTarget (cosetSpare n d N)) (1/(q:ℝ)) (by positivity)
    (fun x => hs (CosetBoundary.label (Coset.sort x))) a.val
  have ha : ‖WithLp.toLp 2 a.val‖ = 1 := (Coherent.load_norm _ _).symm.trans a.property
  rw [ha,mul_one] at ht
  rw [cosetCore,run_append,run_append,cosetPrep_exact hn hd (N:=cosetSpare n d N)]
  have he := cosetSort_reindex hn hd (N:=cosetSpare n d N)
    (cosetCoreSort n d N) (cosetCoreOut n d N) a
  rw [← he,run_dagger] at ht
  rw [← (run (widen (cosetCoreSort n d N) (cosetSortCircuit hn hd))).symm.norm_map,
    map_sub,LinearIsometryEquiv.symm_apply_apply]
  exact ht

theorem cosetPrepWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetPrepWidth (f q) (g q)) :=
  nplus (nplus (nplus (nplus (digitLength_fast hn hd) (cosetLoadWidth_fast hn hd))
    (nplus (stableCost_fast hn (index_fast.comp hd) (fast_const 0)) (borderCost_fast hn hd)))
    (fast_const 2)) (fast_const 3)

theorem cosetSortWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetSortWidth (f q) (g q)) :=
  nplus (nplus (nplus (nplus (cosetFullWidth_fast hn hd) (packedMiddleWidth_fast hn hd))
    (nplus (cosetRoutePass_fast hn hd) (fast_const 2)))
    (nplus (cosetUnrouteFee_fast hn hd) (borderCost_fast hn hd))) (fast_const 3)

theorem cosetSpare_fast (hn : Fast f) (hd : Fast g) (hN : Fast h) :
    Fast (fun q => cosetSpare (f q) (g q) (h q)) :=
  nplus (nplus (nplus hN (cosetPrepWidth_fast hn hd)) (cosetSortWidth_fast hn hd))
    (packetInWires_fast hn hd)

theorem cosetCoreWidth_fast (hn : Fast f) (hd : Fast g) (hN : Fast h) :
    Fast (fun q => cosetCoreWidth (f q) (g q) (h q)) :=
  nplus (digitLength_fast hn hd) (cosetSpare_fast hn hd hN)

theorem cosetCore_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ q, 2≤f q)
    (hd : ∀ q, 2≤g q) {U : ∀ q, Circuit (h q)} (hu : Uniform parameters h U) :
    Uniform parameters (fun q => cosetCoreWidth (f q) (g q) (h q))
      (fun q => cosetCore (hn q) (hd q) (U q)) := by
  have hw := cosetCoreWidth_fast hf hg hh
  have hp := codec_print (digitLength_fast hf hg) (cosetLoadWidth_fast hf hg)
    (cosetLoad_print hf hg hn hd) (cosetDrop_print hn hd)
  have hr := codec_print (cosetFullWidth_fast hf hg) (packedMiddleWidth_fast hf hg)
    (cosetRouteMap_print hf hg hn hd) (cosetUnrouteMap_print hf hg hn hd)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform hp hw (fun q => cosetCorePrep _ _ _))
    (carry_uniform (widen_uniform hu (cosetSpare_fast hf hg hh)
      (fun q => cosetCoreOrder _ _ _)) (digitLength_fast hf hg)))
    (widen_uniform hr hw (fun q => cosetCoreSort _ _ _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Core Bound
section

/-! # Additive width and gate estimates for all non-Fisher operations -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

local notation "L" => SmallCycleControl.bits

theorem cosetScanCost_bound (hn : 2≤n) (d : ℕ) :
    borderCost n d ≤ 8*packetInScale n d := by
  have ha : bits d ≤ L d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hb : bits n ≤ L n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hc : n ≤ packetInScale n d := (packetInHardware n d).1
  have hu : borderSpan (bits d) (bits n) ≤ 7*(L d+L n+1) := by
    unfold borderSpan;omega
  have ht := Nat.mul_le_mul hu (Nat.sub_le n 1)
  rw [mul_comm _ n,← Nat.mul_assoc,mul_comm n 7,Nat.mul_assoc] at ht
  have he := Nat.mul_le_mul_left 7 (packetInScale_base n d)
  unfold borderCost
  omega

theorem cosetSortCost_bound (hn : 2≤n) (d : ℕ) {a b : ℕ} (h : a+b≤L d+2*L n) :
    stableCost n a b ≤ 75*packetInScale n d := by
  have ht : a+b+L n+1 ≤ 3*(L d+L n+1) := by omega
  have hm : joinMass n a b ≤ 3*packetInScale n d := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n ht)
      (Nat.pow_le_pow_left (show L n ≤ L n+1 by omega) 2)).trans_eq (by unfold packetInScale; ring)
  have := stableCost_bound hn a b
  omega

theorem cosetCoreHardware (hn : 2≤n) (d : ℕ) :
    cosetLoadWidth n d ≤ 3*packetInScale n d ∧
    cosetFullWidth n d ≤ 5*packetInScale n d ∧
    packedMiddleWidth n d ≤ 6*packetInScale n d := by
  have ha : bits n ≤ L n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hb := (packetInHardware n d).2.1
  have hc : cosetVectorWidth n ≤ 2*packetInScale n d := by
    have ht : 2^bits n ≤ 2*n := Fisher.padded_power hn
    refine (Nat.mul_le_mul ht (show bits n ≤ L d+L n+1 by omega)).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (packetInScale_base n d)
  have hw : W n ≤ 5*packetInScale n d := by
    change (n*4+1)*L n ≤ _
    refine (Nat.mul_le_mul (show n*4+1 ≤ 5*n by omega) (show L n ≤ L d+L n+1 by omega)).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 5 (packetInScale_base n d)
  unfold cosetLoadWidth cosetFullWidth packedMiddleWidth
  omega

theorem cosetCoreCosts (hn : 2≤n) (d : ℕ) :
    cosetLoadSize n d + 2 ≤ 84*packetInScale n d ∧
    (cosetRoutePass n d + 2) + (cosetUnrouteFee n d + borderCost n d) ≤ 384*packetInScale n d := by
  have ha : bits d ≤ L d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hb : bits n ≤ L n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hc : bits (n+1) = L n := rfl
  have hm := (packetInHardware n d).1
  have h₁ := cosetSortCost_bound (a:=bits d) (b:=0) hn d (by omega)
  have h₂ := cosetSortCost_bound (a:=bits (n+1)) (b:=bits n) hn d (by omega)
  have h₃ := cosetSortCost_bound (a:=bits (n+1)) (b:=0) hn d (by omega)
  have h₄ := cosetSortCost_bound (a:=bits (n+1)) (b:=bits d) hn d (by omega)
  have h₅ := cosetSortCost_bound (a:=bits d) (b:=bits n) hn d (by omega)
  have h₆ := cosetScanCost_bound hn d
  unfold cosetLoadSize cosetRoutePass cosetUnrouteFee cosetRecoverFee cosetInvertFee
  omega

theorem cosetCore_bound (hn : 2≤n) (hd : 2≤d) (U : Circuit N) :
    cosetCoreWidth n d N ≤ N + 500*packetInScale n d ∧
    (cosetCore hn hd U).length ≤ U.length + 5700*packetInScale n d := by
  obtain ⟨ha,hb,_,hw,_⟩ := packetInHardware n d
  obtain ⟨hx,hy,hz⟩ := cosetCoreHardware hn d
  obtain ⟨hu,hv⟩ := cosetCoreCosts hn d
  constructor
  · unfold cosetCoreWidth cosetSpare cosetPrepWidth cosetSortWidth
    omega
  rw [cosetCore,List.length_append,List.length_append,widen_length,SchurControl.length,
    widen_length,widen_length]
  have hp : (cosetPrepCircuit hn hd).length ≤ 12*(cosetLoadSize n d+2) +
      digitLength n d + 2*cosetLoadWidth n d := codec_fee _ _
  have hr : (cosetSortCircuit hn hd).length ≤
      12*((cosetRoutePass n d+2)+(cosetUnrouteFee n d+borderCost n d)) +
      cosetFullWidth n d + 2*packedMiddleWidth n d := codec_fee _ _
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Reflect
section

/-! # Self-inverse reflection of valid boundary vectors -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Fisher (reflect Valid gap)

def cosetReflectFee (w : ℕ) := 2+diffFee w*2^w
def cosetReflectAt (w i : ℕ) := 2^w*w+2+diffFee w*i
def cosetReflectRow (w i : ℕ) :=
  diffRows (cosetReflectAt w i) (2^w*w) w (fixedWord (2^w*w) i) (wordAt 0 w i)
def cosetReflectPort (w i : ℕ) := diffWord (cosetReflectAt w i) w

def cosetReflectMap (hw : 0<w) : BinaryMap (2^w*w) (2^w*w) where
  count := cosetReflectFee w
  rows := concatAt 2 firstPair (tile (diffFee w) (cosetReflectRow w))
  out := interleave w (cosetReflectPort w)
  pos := by positivity
  safe := by
    apply concat_safe (firstPair_safe _)
    apply tile_safe
    intro i hi
    have ht : 2^w*w+2 ≤ cosetReflectAt w i := Nat.le_add_right ..
    exact diff_safe ht ((fixedWord_safe _ _ _).weaken ht)
      ((wordAt_before 0 (2^w) w i hi).weaken (by omega))
  ready := by
    apply interleave_safe
    intro i hi
    refine (diff_before (cosetReflectAt w i) w).weaken ?_
    rw [cosetReflectAt,cosetReflectFee,← Nat.add_assoc]
    exact step_limit _ _ hi

theorem cosetReflect_result (hw : 0<w) (x : Fisher.Vec w) (hx : Valid x) :
    ComputesBits (cosetReflectMap hw) (cosetVector x) (cosetVector (reflect x)) := by
  intro v hv h
  dsimp only [cosetReflectMap,cosetReflectFee] at h
  obtain ⟨hz,ht⟩ := concat_run h
  have hp := firstPair_run hz
  apply cosetVector_write (X:=cosetReflectPort w)
  intro i
  have hs := stores_nat.mp (diff_run (x:=BitVec.ofFin i) (y:=BitVec.ofFin (x i)) hp
    (fixedWord_run hp i.val w) (cosetVector_read hv i) (tile_run ht _ i.isLt))
  have he : BitVec.ofFin (x i) ≤ BitVec.ofFin i := hx i
  rw [BitVec.toNat_sub_of_le he] at hs
  rw [reflect,Fisher.gap_val]
  exact hs

abbrev cosetReflectWidth (w : ℕ) := 2^w*w + 2^w*w + cosetReflectFee w + cosetReflectFee w + 3
def cosetReflect (hw : 0<w) : Circuit (cosetReflectWidth w) :=
  codec (cosetReflectMap hw) (cosetReflectMap hw)
theorem cosetReflectFit (w : ℕ) : 2^w*w ≤ cosetReflectWidth w := by unfold cosetReflectWidth;omega

theorem cosetReflect_run (hw : 0<w) (s : Fisher.Labels w) :
    run (cosetReflect hw) (basisPad (cosetReflectWidth w) (cosetVector s.val)) =
      basisPad (cosetReflectWidth w) (cosetVector (reflect s.val)) := by
  have ht := cosetReflect_result hw (reflect s.val) (fun i => Fisher.gap_le i (s.val i))
  rw [Fisher.reflect_inverse _ s.property.1] at ht
  rw [basisPad_eq (cosetReflectFit w),basisPad_eq (cosetReflectFit w)]
  exact codec_run (cosetReflect_result hw s.val s.property.1) ht

theorem cosetReflect_bound (hw : 0<w) :
    cosetReflectWidth w + (cosetReflect hw).length ≤ 610*2^w*(w+1) := by
  have h : (cosetReflect hw).length ≤ 12*(cosetReflectFee w+cosetReflectFee w)+
      2^w*w+2*(2^w*w) := codec_fee _ _
  have hu : 0<2^w := by positivity
  unfold cosetReflectWidth cosetReflectFee diffFee sumFee at *
  nlinarith

theorem cosetReflectAt_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) (hi : Fast g) :
    Fast (fun q => cosetReflectAt (f q) (g q)) :=
  nplus (nplus (nprod hk hw) (fast_const 2)) (nprod (diffFee_fast hw) hi)

theorem cosetReflectFee_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) :
    Fast (fun q => cosetReflectFee (f q)) :=
  nplus (fast_const 2) (nprod (diffFee_fast hw) hk)

theorem cosetReflectWidth_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) :
    Fast (fun q => cosetReflectWidth (f q)) :=
  nplus (nplus (nplus (nplus (nprod hk hw) (nprod hk hw))
    (cosetReflectFee_fast hw hk)) (cosetReflectFee_fast hw hk)) (fast_const 3)

theorem cosetReflectMap_print (hw : Fast f) (hk : Fast (fun q => 2^f q)) (h : ∀ q, 0<f q) :
    BinaryPrinted (fun q => cosetReflectMap (h q)) := by
  have ha := hw.comp TMPair.unpair.fst
  have hb := hk.comp TMPair.unpair.fst
  have hc := nprod hb ha
  refine ⟨cosetReflectFee_fast hw hk,?_,?_⟩
  · intro j hj
    apply concat_fast (fast_const 2) firstPair_fast _ hj
    intro i hi
    apply tile_fast (diffFee_fast ha) hi
    exact fun {_ _} hi hj => diffRows_fast (cosetReflectAt_fast ha hb hi) hc ha
      (fixedWord_fast hc hi) (wordAt_fast (fast_const 0) ha hi) hj
  · intro j hj
    exact interleave_fast ha (B:=fun q => cosetReflectPort (f q.unpair.1))
      (fun {_} hi => diffWord_fast (cosetReflectAt_fast ha hb hi) ha) hj

theorem cosetReflect_print (hw : Fast f) (hk : Fast (fun q => 2^f q)) (h : ∀ q, 0<f q) :
    Uniform parameters (fun q => cosetReflectWidth (f q)) (fun q => cosetReflect (h q)) :=
  codec_print (nprod hk hw) (nprod hk hw) (cosetReflectMap_print hw hk h)
    (cosetReflectMap_print hw hk h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cascade
section

/-! # Sequential composition with unrestricted machine-printed ancilla widths -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X)
variable {ι : Type} {P : Encoding ι Bool} {L M : ι → ℕ}
variable {U : ∀ i, Circuit (L i)} {V : ∀ i, Circuit (M i)}

def plainSerial (A : Circuit n) (B : Circuit m) : Circuit (n+m) :=
  widen (Nat.le_add_right ..) A ++ widen (Nat.le_add_left ..) B

theorem plainSerial_length (A : Circuit n) (B : Circuit m) : (plainSerial A B).length = A.length+B.length := by
  rw [plainSerial,List.length_append,widen_length,widen_length]

theorem descriptions_widen (h : n≤N) {A : Circuit n} {tapes : List Tape} {p : ℕ}
    (ht : List.Forall₂ (Describes p) A tapes) : List.Forall₂ (Describes p) (widen h A) tapes := by
  induction ht with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha ih

theorem width_from_output {Xq : ι × ℕ → ℕ} {y : ι × ℕ → Tape}
    (h : Writes Xq (query P) y) (hy : ∀ i, describes U i (y i)) :
    Writes Xq (query P) (fun i => code (L i.1)) := by
  apply TMList.writes_congr (TMParse.number_fast.apply (u:=y) h)
  intro i
  obtain ⟨_,_,he⟩ := hy i
  rw [he,TMParse.number_unsigned]

theorem uniform_plainSerial (hU : Uniform P L U) (hV : Uniform P M V) :
    Uniform P (fun i => L i+M i) (fun i => plainSerial (U i) (V i)) := by
  obtain ⟨y,hy,h₁⟩ := (uniform_iff P U).mp hU
  obtain ⟨z,hz,h₂⟩ := (uniform_iff P V).mp hV
  let W := fun i => plainSerial (U i) (V i)
  apply (uniform_iff P W).mpr
  have hc : Writes (charge P W) (query P) y := by
    refine hy.reindex id X ?_
    intro t
    simp only [eval_X,id,charge,W,plainSerial_length]
    omega
  have hd : Writes (charge P W) (query P) z := by
    refine hz.reindex id X ?_
    intro t
    simp only [eval_X,id,charge,W,plainSerial_length]
    omega
  have hg := EffectiveLibraryInteger.tuple (f:=fun q : ι × ℕ => L q.1) (g:=fun q => M q.1)
    (width_from_output hc h₁) (width_from_output hd h₂)
  have hw := (fast_unsigned.comp nat_add).apply (u:=fun q : ι × ℕ => (L q.1,M q.1)) hg
  have hm := (TMParse.rest_fast.apply (u:=y) hc).append (TMParse.rest_fast.apply (u:=z) hd)
  refine ⟨_,hw.append hm,?_⟩
  intro t
  obtain ⟨a,ha,ea⟩ := h₁ t
  obtain ⟨b,hb,eb⟩ := h₂ t
  refine ⟨a++b,List.rel_append (descriptions_widen (Nat.le_add_right ..) ha)
    (descriptions_widen (Nat.le_add_left ..) hb),?_⟩
  rw [ea,eb,TMParse.rest_unsigned,TMParse.rest_unsigned,List.flatten_append]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Serial
section

/-! # Preserving the clean error and both discarded-workspace channel guarantees -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
open Physical (Source Target)
open FourierSchur.Uniform (Instance params)
variable {ε G : ℝ}

theorem exact_target_change (hn : 2≤n) (hd : 2≤d) (y : Target n d) :
    run (fullLabelCircuit hn hd) (ReachPad (fullLabelIn n d) y.val) =
      ReachPad (fullLabelOut n d) (onOccupied y) := by
  have ht := (fullLabel_exact hn hd (fun l => y.val (SchurCode.output l))).1
  rw [compactExpansion y] at ht
  exact ht

theorem serial_norm {x y : Space n} {z : Space m} (ha : n≤k) (hb : n≤t) (hc : m≤t)
    (A : Circuit k) (B : Circuit t)
    (hB : run B (ReachPad hb y) = ReachPad hc z) :
    ‖run (plainSerial A B) (ReachPad (ha.trans (Nat.le_add_right ..)) x) -
      ReachPad (hc.trans (Nat.le_add_left ..)) z‖ =
      ‖run A (ReachPad ha x) - ReachPad ha y‖ := by
  have hp : k≤k+t := Nat.le_add_right ..
  have hq : t≤k+t := Nat.le_add_left ..
  rw [plainSerial,run_append,← ReachPad_comp ha hp,widen_run,← ReachPad_comp hc hq,← hB,
    ← widen_run hq B,← map_sub,(run _).norm_map,ReachPad_comp hb hq,← ReachPad_comp ha hp,
    ← map_sub,LinearIsometry.norm_map]

theorem serial_occupied (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2)) :
    OccupiedAccurate hn hd ((Nat.le_add_right _ a).trans (Nat.le_add_right ..))
      ((fullLabelOut n d).trans (Nat.le_add_left ..)) (plainSerial A (fullLabelCircuit hn hd)) ε := by
  apply occupied_accurate _ _ _ _ _ he
  intro x hx
  have h := serial_norm (x:=x.val) (Nat.le_add_right (Krovi.B n d) a)
    (fullLabelIn n d) (fullLabelOut n d) A (fullLabelCircuit hn hd)
    (exact_target_change hn hd (Physical.unitary n d x))
  rw [ReachPad_add] at h
  exact h.trans_le (ha x hx)

def PrintedOccupied (hn : 2≤n) (hd : 2≤d) (G ε : ℝ) (A : Circuit N) : Prop :=
  ∃ hi : Krovi.B n d ≤ N, ∃ ho : outputSize n d ≤ N,
    (A.length:ℝ) ≤ G ∧ ((dagger A).length:ℝ) ≤ G ∧
      OccupiedAccurate hn hd hi ho A ε

theorem serial_result (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (hA : (A.length:ℝ)≤G) (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2)) :
    PrintedOccupied hn hd (G+comparisonOrder n d) ε (plainSerial A (fullLabelCircuit hn hd)) := by
  have h : ((plainSerial A (fullLabelCircuit hn hd)).length:ℝ) ≤ G+comparisonOrder n d := by
    rw [plainSerial_length,Nat.cast_add]
    exact add_le_add hA (Nat.cast_le.mpr (fullLabel_bound hn hd).1)
  exact ⟨_,_,h,by rw [dagger_cost];exact h,serial_occupied hn hd he A ha⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Request
section

/-! # Binary size, alphabet and accuracy requests for the combined gate printer -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
open Physical (Source Target)
open FourierSchur.Uniform (Instance params)
variable {ε G : ℝ}

theorem call_query (x : Instance) (j : ℕ) :
    query params (x,j) = unsigned (callKey x) ++ unsigned j := query_eq (callKey x,j)

theorem uniform_call_map {L : Instance → ℕ} {U : ∀ x, Circuit (L x)}
    (hU : Uniform params L U) (f : Instance → Instance)
    (hf : Fast (fun z => callKey (f (callParse z)))) :
    Uniform params (fun x => L (f x)) (fun x => U (f x)) := by
  refine uniform_pullback hU f params
    (fun s => unsigned (callKey (f (callParse (TMParse.number s)))) ++ TMParse.rest s)
    (TMPlaceCore.cat (TMPlaceCore.fast_unsigned.comp (hf.comp TMParse.number_fast))
      TMParse.rest_fast) ?_
  intro i p
  rw [call_query,call_query,TMParse.number_unsigned,TMParse.rest_unsigned,parse_call]

def schurTighter (x : Instance) : Instance := (x.1,x.2.1,2*x.2.2)
def schurLabelsKey (x : Instance) := ledgerRequest x.1 x.2.1

theorem schurTighter_fast : Fast (fun z => callKey (schurTighter (callParse z))) :=
  fast_two (f:=Nat.pair) TMPair.pair TMPair.unpair.fst
    (fast_two (f:=Nat.pair) TMPair.pair (TMPair.unpair.fst.comp TMPair.unpair.snd)
      (nprod (fast_const 2) (TMPair.unpair.snd.comp TMPair.unpair.snd)))

theorem schurLabelsKey_fast : Fast (fun z => schurLabelsKey (callParse z)) :=
  fast_two (f:=ledgerRequest) ledgerRequest_fast TMPair.unpair.fst
    (TMPair.unpair.fst.comp TMPair.unpair.snd)

def conversionAtWidth (x : Instance) := fullLabelFamilySize (schurLabelsKey x)
def conversionAt (x : Instance) : Circuit (conversionAtWidth x) :=
  fullLabelFamily (schurLabelsKey x)

theorem conversionAt_print : Uniform params conversionAtWidth conversionAt :=
  uniform_instance fullLabelFamily_print (f:=schurLabelsKey) schurLabelsKey_fast

def printedWidth (L : Instance → ℕ) (x : Instance) := L (schurTighter x)+conversionAtWidth x
def printedSchur {L : Instance → ℕ} (U : ∀ x, Circuit (L x)) (x : Instance) :
    Circuit (printedWidth L x) := plainSerial (U (schurTighter x)) (conversionAt x)

theorem printedSchur_uniform {L : Instance → ℕ} {U : ∀ x, Circuit (L x)}
    (hU : Uniform params L U) :
    Uniform params (printedWidth L) (printedSchur U) :=
  uniform_plainSerial (uniform_call_map hU schurTighter schurTighter_fast) conversionAt_print

theorem indexed_serial (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (hA : (A.length:ℝ)≤G) (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2))
    (hm : 2≤m) (hb : 2≤b) (hn' : m=n) (hd' : b=d) :
    PrintedOccupied hn hd (G+comparisonOrder n d) ε (plainSerial A (fullLabelCircuit hm hb)) := by
  subst m b
  exact serial_result hn hd he A hA ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Generated Occupied
section

/-! # Appendix J. Reusing the same uniform Schur generator for the alternative output convention -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open SchurControl (carry)
open BitCircuit (width)
variable {p q r s : ℕ → ℕ}
open Physical (Source Target)
open FourierSchur.Uniform (Instance params)
variable {ε G : ℝ}

variable {cost : ℕ → ℕ → ℝ} {C c τ : ℝ}

def occupiedEstimate (cost : ℕ → ℕ → ℝ) (C c : ℝ) (x : Instance) :=
  cost x.1 x.2.1 * (C * Real.log (2 * (x.1:ℝ) * (2 * (x.2.2:ℝ))) ^ c) +
    comparisonOrder x.1 x.2.1

def OccupiedGenerated (cost : ℕ → ℕ → ℝ) (C c : ℝ) : Prop :=
  ∃ (L : Instance → ℕ) (U : ∀ x, Circuit (L x)),
    Uniform params L U ∧ Uniform params L (fun x => dagger (U x)) ∧
    ∀ (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1), 10≤x.2.2 →
      PrintedOccupied hn hd (occupiedEstimate cost C c x) (1/(x.2.2:ℝ)) (U x)

theorem generated_occupied
    (h : FourierSchur.Uniform.generated (GateBounds.schur Main.data)
      (fun n d => 2≤n ∧ 2≤d) cost C c) :
    OccupiedGenerated cost C c := by
  obtain ⟨a,U,hU,_,hu⟩ := h
  have hp := printedSchur_uniform hU
  refine ⟨_,_,hp,TMAdjoint.uniform_dagger hp,?_⟩
  intro x hn hd hx
  obtain ⟨hg,ha⟩ := hu (schurTighter x) ⟨hn,hd⟩ (show 10≤2*x.2.2 by omega)
  have hG : ((U (schurTighter x)).length:ℝ) ≤
      cost x.1 x.2.1 * (C * Real.log (2 * (x.1:ℝ) * (2 * (x.2.2:ℝ))) ^ c) := by
    simpa only [schurTighter,Nat.cast_mul,Nat.cast_ofNat] using hg
  have hb : CleanImplements (a:=a (schurTighter x)) (U (schurTighter x))
      (Source x.1 x.2.1) (Bridge.ideal x.1 x.2.1) ((1/(x.2.2:ℝ))/2) := by
    apply (Bridge.clean_iff (n:=x.1) (d:=x.2.1) (U (schurTighter x))).mpr
    have he : (1/(x.2.2:ℝ))/2 = 1/((schurTighter x).2.2:ℝ) := by
      simp only [div_div,schurTighter,Nat.cast_mul,Nat.cast_ofNat,mul_comm (x.2.2:ℝ)]
    rw [he]
    exact ha
  obtain ⟨h₁,h₂⟩ := ledgerRequest_eq hn hd
  exact indexed_serial hn hd (by positivity : 0≤1/(x.2.2:ℝ)) (U (schurTighter x)) hG hb
    (degree_ge _) (ledgerDimension_ge _) h₁ h₂

theorem generated_main_occupied (h : FourierSchur.Uniform.statement Main.data τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ OccupiedGenerated
      (fun n d => (n:ℝ)*GateBounds.bits d + Recursion.weight (τ-2) n d) C c := by
  obtain ⟨C,c,hC,hc,_,_,_,hs⟩ := h
  exact ⟨C,c,hC,hc,generated_occupied hs⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prefix
section

/-! # One-letter Schur growth. Restricting the Young action with the exact path phases -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

def branchPrefix (h : Covers μ s) : (SYT s → ℂ) →ₗ[ℂ] (SYT μ → ℂ) where
  toFun x P := x (grow h P)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem growth_lift_inv (g : Perm k) : lift (g⁻¹) = (lift g)⁻¹ := by
  apply mul_left_cancel (a:=lift g)
  rw [← lift_mul,mul_inv_cancel,lift_one,mul_inv_cancel]

theorem growth_row (h : Covers μ s) (g : Perm k) (P : SYT μ) (Q : SYT s) :
    (young (k+1)).rho s (lift g) (grow h P) Q =
      ∑ T : SYT μ, if Q = grow h T then (young k).rho μ g P T else 0 := by
  have ht := SmallFourier.column h (young k) (young (k+1)) 1 g⁻¹ Q P
  simpa only [one_mul,growth_lift_inv,(young (k+1)).inverse,(young k).inverse,
    map_one,Matrix.one_apply,ite_mul,zero_mul] using ht

theorem branchPrefix_action (h : Covers μ s) (g : Perm k) (v : SYT s → ℂ) :
    branchPrefix h (Y s (lift g) v) = Y μ g (branchPrefix h v) := by
  funext P
  change (∑ Q : SYT s, ((young (k+1)).rho s (lift g) (grow h P) Q : ℂ) * v Q) =
    ∑ T : SYT μ, ((young k).rho μ g P T : ℂ) * v (grow h T)
  simp only [growth_row h,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_eq_single (grow h T)]
  · rw [if_pos rfl]
  · intro Q _ hq
    rw [if_neg hq,Complex.ofReal_zero,zero_mul]
  · exact fun hm => (hm (Finset.mem_univ _)).elim

def attachLetter (k : ℕ) (a : Fin d) : words k d →ₗ[ℂ] words (k+1) d where
  toFun v x := if x (Fin.last k)=a then v (fun i => x i.castSucc) else 0
  map_add' _ _ := by funext x; simp; split <;> simp
  map_smul' _ _ := by funext x; simp

theorem attachLetter_slots (a : Fin d) (g : Perm k) (v : words k d) :
    attachLetter k a (slots g v) = slots (lift g) (attachLetter k a v) := by
  funext x
  simp only [attachLetter,LinearMap.coe_mk,AddHom.coe_mk,slots,Function.comp_apply,lift_last,lift_cast]
  rfl

def growthComponent (h : Covers μ s) (a : Fin d) (G : SSYT ν d) (H : SSYT s d) :
    (Y ν).IntertwiningMap (Y μ) where
  toLinearMap := (branchPrefix h).comp ((readBlock H).comp ((S (k+1) d).toLinearMap.comp
    ((attachLetter k a).comp (liftBlock G))))
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G (Y ν g v))))) =
      Y μ g (branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G v)))))
    rw [SlotBlocks.lift_slots,attachLetter_slots,SlotBlocks.slot_action,branchPrefix_action]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scalar
section

/-! # The one-letter Clebsch–Gordan matrix is independent of the entry-ordered path -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

def growthScalar (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) : ℂ :=
  growthComponent h a G H (fun _ => 1) (Tableaux.standardize G)

theorem growth_distinct (h : Covers μ s) (a : Fin d) (G : SSYT ν d) (H : SSYT s d)
    (hne : ν ≠ μ) (v : SYT ν → ℂ) :
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G v)))) = 0 := by
  let _ : (Y ν).IsIrreducible := YoungIrrep.irreducible _ _
  let _ : (Y μ).IsIrreducible := YoungIrrep.irreducible _ _
  have hu := Orthogonality.inter_zero (YoungIrrep.inequivalent (young k) hne)
    (growthComponent h a G H)
  exact congrArg (fun f : (Y ν).IntertwiningMap (Y μ) => f.toLinearMap v) hu

theorem growth_equal (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (v : SYT μ → ℂ) :
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G v)))) =
      growthScalar h a G H • v := by
  let _ : (Y μ).IsIrreducible := YoungIrrep.irreducible _ _
  obtain ⟨c,hc⟩ := Orthogonality.inter_scalar (growthComponent h a G H)
  have he : growthScalar h a G H = c := by
    unfold growthScalar
    have hx := congrArg (fun f => f (fun _ => (1:ℂ)) (Tableaux.standardize G)) hc
    exact hx.trans (mul_one _)
  rw [he]
  exact congrArg (fun f => f v) hc

theorem growth_resolution (x : words k d) :
    (∑ t : Shape k, ∑ G : SSYT t d, liftBlock G (readBlock G (S k d x))) = x := by
  apply (S k d).injective
  funext l
  rcases l with ⟨μ,H,P⟩
  change readBlock H (S k d _) P = readBlock H (S k d x) P
  simp only [map_sum,SlotBlocks.apply_lift]
  apply congrFun
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single H]
    · exact SlotBlocks.read_self H _
    · intro G _ hG
      exact SlotBlocks.read_distinct G H (Ne.symm hG) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro t _ ht
    exact Finset.sum_eq_zero (fun G _ => SlotBlocks.read_other G H (Ne.symm ht) _)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem growth_recurrence (h : Covers μ s) (a : Fin d) (H : SSYT s d) (x : words k d) :
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a x))) =
      ∑ G : SSYT μ d, growthScalar h a G H • readBlock G (S k d x) := by
  conv_lhs => rw [← growth_resolution x]
  simp only [map_sum]
  rw [Finset.sum_eq_single μ]
  · exact Finset.sum_congr rfl (fun G _ => growth_equal h a G H _)
  · intro t _ ht
    exact Finset.sum_eq_zero (fun G _ => growth_distinct h a G H ht _)
  · exact fun h => (h (Finset.mem_univ _)).elim

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Ratio
section

/-! # The real CG entries from a canonical sorted input and positive reference amplitude -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

def withLetter (a : Fin d) (x : Word k d) : Word (k+1) d :=
  Fin.snoc (α:=fun _ => Fin d) x a

theorem withLetter_eq (a : Fin d) (x : Word k d) (y : Word (k+1) d) :
    y = withLetter a x ↔ y (Fin.last k) = a ∧ (fun i : Fin k => y i.castSucc) = x := by
  constructor
  · rintro rfl
    exact ⟨Fin.snoc_last ..,funext (Fin.snoc_castSucc _ _)⟩
  · rintro ⟨hy,hx⟩
    funext i
    cases i using Fin.lastCases with
    | last => rw [withLetter,Fin.snoc_last,hy]
    | cast i => rw [withLetter,Fin.snoc_castSucc]; exact congrFun hx i

theorem attach_delta (a : Fin d) (x : Word k d) :
    attachLetter k a (delta x) = delta (withLetter a x) := by
  funext y
  simp only [attachLetter,LinearMap.coe_mk,AddHom.coe_mk,delta,Pi.single_apply,withLetter_eq]
  split <;> simp_all

theorem growth_amplitude (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    (amplitude H (grow h P) (withLetter a x) : ℂ) =
      ∑ G : SSYT μ d, growthScalar h a G H * amplitude G P x := by
  have ht := congrFun (growth_recurrence h a H (delta x)) P
  rw [attach_delta,Finset.sum_apply] at ht
  change Canonical.transform (delta (withLetter a x)) ⟨s,H,grow h P⟩ =
    ∑ G : SSYT μ d, growthScalar h a G H * Canonical.transform (delta x) ⟨μ,G,P⟩ at ht
  simpa only [delta_amplitude] using ht

def growthRatio (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) : ℝ :=
  amplitude H (grow h (standardize G)) (withLetter a (letters G)) /
    amplitude G (standardize G) (letters G)

theorem growth_scalar_real (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthScalar h a G H = (growthRatio h a G H : ℂ) := by
  have ht := growth_amplitude h a H (standardize G) (letters G)
  rw [Finset.sum_eq_single G] at ht
  · rw [growthRatio,Complex.ofReal_div]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr
      (amplitude_pos G _ (standardize_refines G)).ne')).mpr ht.symm
  · intro F _ hF
    rw [← delta_amplitude,CanonicalGT.delta_off G F hF,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem growth_matrix_real (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, growthRatio h a G H * amplitude G P x := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,growth_scalar_real] using
    growth_amplitude h a H P x

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Column
section

/-! # Exact columns of the one-letter isometry in the canonical Schur basis -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

abbrev LetterChoices (μ : Shape k) (d : ℕ) := SSYT μ d × Fin d
abbrev LetterResults (μ : Shape k) (d : ℕ) := Σ u : Up μ, SSYT u.val d

def letterChild (P : SYT μ) (r : LetterResults μ d) : SchurLabel (k+1) d :=
  ⟨r.1.val,r.2,grow r.1.property P⟩

def letterBranch (r : LetterResults μ d) (j : LetterChoices μ d) : ℝ :=
  growthRatio r.1.property j.2 j.1 r.2

def letterColumn (P : SYT μ) (j : LetterChoices μ d) :=
  attachLetter k j.2 (Canonical.basis ⟨μ,j.1,P⟩)

theorem letterChild_injective (P : SYT μ) : Function.Injective (letterChild (d:=d) P) := by
  rintro ⟨⟨s,h⟩,H⟩ ⟨⟨t,ht⟩,K⟩ he
  have hst : s=t := congrArg Sigma.fst he
  subst t
  have heq : (H,grow h P)=(K,grow ht P) := eq_of_heq (Sigma.mk.inj he).2
  obtain rfl := (Prod.mk.inj heq).1
  rfl

theorem growth_read_column (h : Covers ν s) (H : SSYT s d)
    (Q : SYT ν) (P : SYT μ) (j : LetterChoices μ d) :
    Canonical.transform (letterColumn P j) ⟨s,H,grow h Q⟩ =
      ∑ G : SSYT ν d, growthScalar h j.2 G H *
        (if (⟨ν,G,Q⟩ : SchurLabel k d) = ⟨μ,j.1,P⟩ then 1 else 0) := by
  have ht := congrFun (growth_recurrence h j.2 H (Canonical.basis ⟨μ,j.1,P⟩)) Q
  rw [Finset.sum_apply] at ht
  refine ht.trans ?_
  apply Finset.sum_congr rfl
  intro G _
  exact congrArg (growthScalar h j.2 G H * ·) (Canonical.decode ⟨μ,j.1,P⟩ ⟨ν,G,Q⟩)

theorem letterColumn_child (P : SYT μ) (j : LetterChoices μ d) (r : LetterResults μ d) :
    Canonical.transform (letterColumn P j) (letterChild P r) = (letterBranch r j : ℂ) := by
  rcases r with ⟨⟨s,h⟩,H⟩
  rw [letterChild,growth_read_column]
  simp [growth_scalar_real,letterBranch]

theorem letterColumn_support (P : SYT μ) (j : LetterChoices μ d)
    (l : SchurLabel (k+1) d) (hl : Canonical.transform (letterColumn P j) l ≠ 0) :
    ∃ r : LetterResults μ d, letterChild P r = l := by
  rcases l with ⟨s,H,T⟩
  let ν := YoungPrefix.shape (Nat.le_succ k) T
  let Q := YoungPrefix.path (Nat.le_succ k) T
  have haux (ν : Shape k) (h : Covers ν s) (Q : SYT ν) (ht : grow h Q = T) :
      ∃ r : LetterResults μ d, letterChild P r = ⟨s,H,T⟩ := by
    rw [← ht,growth_read_column] at hl
    obtain ⟨G,_,hG⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have he : (⟨ν,G,Q⟩ : SchurLabel k d) = ⟨μ,j.1,P⟩ := by
      by_contra hne
      exact hG (by rw [if_neg hne,mul_zero])
    have hν : ν=μ := congrArg Sigma.fst he
    subst ν
    have heq : (G,Q) = (j.1,P) := eq_of_heq (Sigma.mk.inj he).2
    obtain rfl := (Prod.mk.inj heq).2
    exact ⟨⟨⟨s,h⟩,H⟩,by rw [← ht];rfl⟩
  exact haux ν (pred_cover T) Q (grow_preceding T)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Inner
section

/-! # Orthonormal columns and path-independent phase conventions of the insertion block -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

theorem letter_column_eval (P : SYT μ) (j : LetterChoices μ d) (a : Fin d) (x : Word k d) :
    letterColumn P j (withLetter a x) =
      if a = j.2 then Canonical.basis ⟨μ,j.1,P⟩ x else 0 := by
  simp only [letterColumn,attachLetter,LinearMap.coe_mk,AddHom.coe_mk,withLetter,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem sum_withLetter {M : Type} [AddCommMonoid M] (f : Word (k+1) d → M) :
    ∑ y, f y = ∑ a : Fin d, ∑ x : Word k d, f (withLetter a x) := by
  rw [← (Fin.snocEquiv (n:=k) (fun _ => Fin d)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem letter_column_ip (P : SYT μ) (i j : LetterChoices μ d) :
    Coset.ip (letterColumn P i) (letterColumn P j) = if i=j then 1 else 0 := by
  unfold Coset.ip
  rw [sum_withLetter]
  simp only [letter_column_eval]
  rw [Finset.sum_eq_single i.2]
  · simp only [if_pos rfl]
    by_cases he : i.2=j.2
    · simp only [if_pos he]
      have hc := Canonical.orthonormal ⟨μ,i.1,P⟩ ⟨μ,j.1,P⟩
      simpa [Coset.ip,Prod.ext_iff,he] using hc
    · simp [he,mt (congrArg Prod.snd) he]
  · intro a _ ha
    simp [ha]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem letter_branch_columns (i j : LetterChoices μ d) :
    (∑ r : LetterResults μ d, letterBranch r i * letterBranch r j) =
      if i=j then 1 else 0 := by
  let P := standardize i.1
  have hu := Canonical.inner (letterColumn P i) (letterColumn P j)
  rw [letter_column_ip,Coset.ip,SmallFourier.sum_along (letterChild_injective P)] at hu
  · apply Complex.ofReal_injective
    simpa only [letterColumn_child,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul,
      apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using hu
  · intro l hl
    have hz : Canonical.transform (letterColumn P i) l = 0 := by
      by_contra hn
      obtain ⟨r,hr⟩ := letterColumn_support P i l hn
      exact hl r hr.symm
    rw [hz,map_zero,zero_mul]

theorem real_basis_value (G : SSYT μ d) (P : SYT μ) (x : Word k d) :
    Canonical.basis ⟨μ,G,P⟩ x = (amplitude G P x : ℂ) := by
  have ht : Coset.ip (Canonical.basis ⟨μ,G,P⟩) (delta x) = (amplitude G P x : ℂ) :=
    (SchurBasis.schur_entry (young k) Canonical.vectors (SchurAssembly.irreps _)
      (Canonical.complete k) _ _).trans (delta_amplitude G P x)
  rw [Coset.ip,Finset.sum_eq_single x] at ht
  · simpa [delta] using congrArg (starRingEnd ℂ) ht
  · intro y _ hy
    simp [delta,hy]
  · exact fun h => (h (Finset.mem_univ _)).elim

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rows
section

/-! # A real orthogonal insertion block for every old shape, including the empty shape -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

def letterSection (P : SYT μ) (r : LetterResults μ d) (x : Word (k+1) d) :=
  amplitude r.2 (grow r.1.property P) x

theorem section_product (P : SYT μ) (r t : LetterResults μ d) :
    (∑ x, letterSection P r x * letterSection P t x) = if r=t then 1 else 0 := by
  have hu := Canonical.orthonormal (letterChild P r) (letterChild P t)
  simp only [(letterChild_injective P).eq_iff] at hu
  apply Complex.ofReal_injective
  simpa only [letterChild,Coset.ip,letterSection,real_basis_value,Complex.conj_ofReal,
    Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero] using hu

theorem amplitude_product (P : SYT μ) (G H : SSYT μ d) :
    (∑ x, amplitude G P x * amplitude H P x) = if G=H then 1 else 0 := by
  have hu := Canonical.orthonormal ⟨μ,G,P⟩ ⟨μ,H,P⟩
  have he : (⟨μ,G,P⟩ : SchurLabel k d) = ⟨μ,H,P⟩ ↔ G=H := by simp
  simp only [he] at hu
  apply Complex.ofReal_injective
  simpa only [Coset.ip,real_basis_value,Complex.conj_ofReal,Complex.ofReal_sum,
    Complex.ofReal_mul,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using hu

theorem section_split (P : SYT μ) (r : LetterResults μ d) (a : Fin d) (x : Word k d) :
    letterSection P r (withLetter a x) =
      ∑ G : SSYT μ d, letterBranch r (G,a) * amplitude G P x :=
  growth_matrix_real r.1.property a r.2 P x

theorem section_extract (P : SYT μ) (r : LetterResults μ d) (a : Fin d) (G : SSYT μ d) :
    ∑ x, amplitude G P x * letterSection P r (withLetter a x) = letterBranch r (G,a) := by
  simp only [section_split,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single G]
  · simp_rw [mul_left_comm (amplitude _ _ _) (letterBranch _ _)]
    rw [← Finset.mul_sum,amplitude_product,if_pos rfl,mul_one]
  · intro H _ hH
    simp_rw [mul_left_comm (amplitude _ _ _) (letterBranch _ _)]
    rw [← Finset.mul_sum,amplitude_product,if_neg hH.symm,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem section_pair (P : SYT μ) (r t : LetterResults μ d) (a : Fin d) :
    ∑ x, letterSection P r (withLetter a x) * letterSection P t (withLetter a x) =
      ∑ G : SSYT μ d, letterBranch r (G,a) * letterBranch t (G,a) := by
  simp only [section_split P r,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  rw [← Finset.mul_sum,section_extract]

theorem letter_branch_rows (r t : LetterResults μ d) :
    (∑ j : LetterChoices μ d, letterBranch r j * letterBranch t j) =
      if r=t then 1 else 0 := by
  obtain ⟨P⟩ := Fintype.card_pos_iff.mp (SmallFourier.dim_pos μ)
  rw [← section_product P,sum_withLetter,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => (section_pair P r t a).symm)

end FourierSchur.SmallUniform

end
end
