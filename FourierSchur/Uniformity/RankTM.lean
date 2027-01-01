import FourierSchur.Uniformity.Program

-- Small Uniform Chronology Rank TM
section

/-! # Binary gate queries for each prefix, including the initial zero and final row -/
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

variable {l i : ℕ → ℕ}
open LabelConversion (digits)

theorem profileSpan_fast : Fast profileSpan := nprod (fast_id (α:=ℕ)) bits_small.binary

theorem rowPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => rowPort (l q) (i q)) := by
  intro j hj
  simp only [rowPort,ite_apply]
  exact A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (wordAt_fast (fast_const 0) (bits_small.binary.comp hl) hi hj)
    (fixedWord_fast (profileSpan_fast.comp hl) (fast_const 0) hj)

theorem rankSize_fast (hl : Fast l) : Fast (fun q => rankSize (l q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) hl))
    (nplus (incrementCost_fast hl) (nprod (fast_const 4) hl))

theorem rankBase_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => rankBase (l q) (i q)) :=
  nplus (nplus (profileSpan_fast.comp hl) (fast_const 2))
    (nprod (rankSize_fast (bits_small.binary.comp hl)) hi)

theorem dropFlag_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => dropFlag (l q) (i q)) :=
  nplus (rankBase_fast hl hi) (nprod (fast_const 7) (bits_small.binary.comp hl))

theorem nextRank_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => nextRank (l q) (i q)) :=
  nplus (rankBase_fast hl hi) (nplus (fast_const 1) (nprod (fast_const 7) (bits_small.binary.comp hl)))

theorem rankMove_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => rankMove (l q) (i q)) :=
  nplus (nextRank_fast hl hi) (incrementCost_fast (bits_small.binary.comp hl))

theorem rankWord_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => rankWord (l q) (i q)) := by
  intro j hj
  simp only [rankWord,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast (profileSpan_fast.comp hl) (fast_const 0) hj)
    (moved_fast (rankMove_fast hl (nat_sub.comp (hi.pair (fast_const 1)))) hj)

theorem rankBody_fast (hl : Fast l) (hi : Fast i) :
    TableRows (fun q => rankBody (l q) (i q)) := by
  intro j hj
  have hd := bits_small.binary.comp hl
  apply concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hd))
    (compare_fast (rankBase_fast hl hi) (rowPort_fast hl (succ_fast.comp hi)) (rowPort_fast hl hi)) _ hj
  intro k hk
  exact concat_fast (incrementCost_fast hd)
    (incrementRows_fast (nextRank_fast hl hi) (rankWord_fast hl hi))
    (move_fast (rankMove_fast hl hi) (dropFlag_fast hl hi)
      (incrementAddr_fast (nextRank_fast hl hi)) (rankWord_fast hl hi)) hk

theorem rankCost_fast : Fast rankCost :=
  nplus (fast_const 2) (nprod (rankSize_fast bits_small.binary) (fast_id (α:=ℕ)))

theorem rankRows_fast (hl : Fast l) :
    TableRows (fun q => rankRows (l q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro i hi
  apply tile_fast (rankSize_fast (bits_small.binary.comp hl)) hi
  exact fun {_ _} ht hu => rankBody_fast hl ht hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stream
section

/-! # Each rank-indexed field and its sentinel for rows without a drop -/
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

open SmallRows (Profile dropAt ranks stream readRow)
open LabelConversion (digits Index idx idx_val)
variable {v : ℕ → Bool} {x : Profile k} {a : Option Bool}

def fieldPort (k : ℕ) (a : Option Bool) (i : ℕ) :=
  match a with
  | none => fixedWord (profileSpan k) (i+1)
  | some b => rowPort k (if b then i+1 else i)

theorem fieldPort_ready (k : ℕ) (a : Option Bool) (i : ℕ) :
    Accepts (profileSpan k+2) (digits k) (fieldPort k a i) := by
  cases a
  · exact fixedWord_safe _ _ _
  · exact rowPort_ready _ _

theorem fieldPort_read (hx : WordsAt v 0 x) (hz : FixedPair v (profileSpan k))
    (a : Option Bool) (i : Fin k) :
    Encodes v (digits k) (fieldPort k a i.val) (SmallRows.field a x i).val := by
  cases a
  · rw [SmallRows.field,idx_val i.isLt]
    exact fixedWord_run hz _ _
  · exact rowPort_read hx hz _

def pairNumber {w : ℕ} (y : RoutingRecord.Word w × RoutingRecord.Word w) := field w y.2.val y.1.val
def activeField (k : ℕ) (a : Option Bool) (i : ℕ) :=
  joinAt (digits k) (rankWord k i) (fieldPort k a i)
def sentinel (k : ℕ) :=
  joinAt (digits k) (fixedWord (profileSpan k) k) (fixedWord (profileSpan k) 0)

def streamStep (k : ℕ) := 4*(digits k+digits k)
def streamStart (k : ℕ) := profileSpan k+rankCost k
def streamAddr (k i : ℕ) := streamStart k+streamStep k*i
def streamBank (k i : ℕ) := moved (streamAddr k i)
def streamCost (k : ℕ) := rankCost k+streamStep k*k
def streamRows (k : ℕ) (a : Option Bool) :=
  concatAt (rankCost k) (rankRows k) (tile (streamStep k) (fun i =>
    moveRows (streamAddr k i) (dropFlag k i) (activeField k a i) (sentinel k)))

theorem stream_safe (k : ℕ) (a : Option Bool) :
    Live (profileSpan k) (streamCost k) (streamRows k a) := by
  apply concat_safe (rank_safe k)
  apply tile_safe
  intro i hi
  have hp : rankBase k i+rankSize (digits k) ≤ streamAddr k i := by
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [rankBase,Nat.add_assoc,← Nat.mul_succ,streamStart,rankCost,← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  have hs : rankBase k i ≤ streamAddr k i := (Nat.le_add_right _ _).trans hp
  have ht : profileSpan k+2 ≤ streamAddr k i := (Nat.le_add_right _ _).trans hs
  exact move_safe (join_safe ((rank_before k i).weaken hs) ((fieldPort_ready k a i).weaken ht))
    (join_safe ((fixedWord_safe _ _ _).weaken ht) ((fixedWord_safe _ _ _).weaken ht))
    ((show dropFlag k i < rankBase k i+rankSize (digits k) by unfold dropFlag rankSize;omega).trans_le hp)

theorem stream_before (k : ℕ) :
    Available (profileSpan k+streamCost k) k (digits k+digits k) (streamBank k) := by
  intro i hi
  refine (moved_before _ _).weaken ?_
  rw [streamAddr,← streamStep,Nat.add_assoc,← Nat.mul_succ,streamCost,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem stream_action (hx : WordsAt v 0 x)
    (h : Runs (profileSpan k) (streamCost k) (streamRows k a) v) (i : Fin k) :
    Encodes v (digits k+digits k) (streamBank k i.val) (pairNumber (stream a x i)) := by
  obtain ⟨hr,hu⟩ := concat_run h
  have hz := firstPair_run (concat_run hr).1
  have ht := join_value (ranks x i.val).isLt (ranks_action hx hr i.val i.isLt.le) (fieldPort_read hx hz a i)
  have hs := join_value (LabelConversion.fits k) (fixedWord_run hz k (digits k))
    (fixedWord_run hz 0 (digits k))
  have hp := move_result (tile_run hu i.val i.isLt) ht hs
  rw [drop_action hx hr i.val i.isLt] at hp
  unfold stream SmallRows.indexed
  split <;> rename_i hi
  · rw [if_pos hi] at hp
    exact hp
  · rw [if_neg hi] at hp
    rw [pairNumber,idx_val le_rfl]
    exact hp

theorem stream_fee (k : ℕ) : streamCost k < 16*SmallRows.streamPrice k := by
  unfold streamCost rankCost rankSize incrementCost streamStep SmallRows.streamPrice
    SmallRows.perRow SmallRows.rankStep
  ring_nf
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stream Emit
section

/-! # The first and last stages of rank lookup toggle the entire encoded table -/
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

open SparseLookup (Table Arr)
open SmallRows (Profile stream)
open LabelConversion (digits)
open NandCompiler (ket)
variable {w a b c : ℕ} {v u₀ : ℕ → Bool}

def pairArray (x : Table w k) : Arr (w+w) k := fun i =>
  ⟨pairNumber (x i),field_bound (x i).2.isLt (x i).1.isLt⟩

theorem table_pair {x : Table w k} :
    WordsAt v a (pairArray x) ↔ TableAt v a x := by
  constructor
  · intro h i
    exact split_value (x i).1.isLt (h i)
  · intro h i j hj
    change v (wordAt a (w+w) i.val j) = (pairNumber (x i)).testBit j
    rw [pairNumber,field_bits (x i).1.isLt]
    split
    · exact (h i).1 _ (by assumption)
    · have hr := (h i).2 (j-w) (by omega)
      unfold cellPayload beyond at hr
      rw [show w+(j-w)=j by omega] at hr
      exact hr

theorem words_shift {x : Arr w k} (hx : WordsAt u₀ a x)
    (h : ∀ i < k*w, v i = u₀ (a+i)) : WordsAt v 0 x := by
  intro i j hj
  have hi := wordAt_before 0 k w _ i.isLt _ hj
  rw [Nat.zero_add] at hi
  rw [h _ hi]
  simpa only [wordAt,Nat.zero_add,Nat.add_assoc] using hx i j hj

theorem keeps_words {x : Arr w k} (hx : WordsAt v a x) (h : Keeps b c v u₀)
    (he : a+k*w ≤ b ∨ b+c ≤ a) : WordsAt u₀ a x := by
  intro i j hj
  have ht := wordAt_inside a i j hj
  exact (h _ (by omega)).trans (hx i j hj)

def streamGate (h : Windows N a (profileSpan k) b (tableSpan k (digits k)) c (streamCost k))
    (f : Option Bool) :=
  windowEmit h (stream_safe k f) (interleave_safe (stream_before k))

theorem streamGate_run {x : Profile k}
    (h : Windows N a (profileSpan k) b (tableSpan k (digits k)) c (streamCost k))
    (f : Option Bool) (s : Bits N) (hz : Blank (observe s) c (streamCost k)) (hx : WordsAt (observe s) a x) :
    ∃ y, run (streamGate h f) (ket s) = ket y ∧
      Toggled b (pairArray (stream f x)) (observe s) (observe y) :=
  window_words (x:=pairArray (stream f x)) h (stream_safe k f) (stream_before k)
    s hz (fun _ hv hr => stream_action (words_shift hx hv) hr)

variable {l i : ℕ → ℕ}
theorem fieldPort_fast (hl : Fast l) (f : Option Bool) (hi : Fast i) :
    TableBits (fun q => fieldPort (l q) f (i q)) := by
  intro j hj
  cases f with
  | none => exact fixedWord_fast (profileSpan_fast.comp hl) (succ_fast.comp hi) hj
  | some b =>
    cases b
    · exact rowPort_fast hl hi hj
    · exact rowPort_fast hl (succ_fast.comp hi) hj

theorem activeField_fast (hl : Fast l) (f : Option Bool) (hi : Fast i) :
    TableBits (fun q => activeField (l q) f (i q)) :=
  fun {_} hj => joinAt_fast (bits_small.binary.comp hl) (rankWord_fast hl hi) (fieldPort_fast hl f hi) hj
theorem sentinel_fast (hl : Fast l) : TableBits (fun q => sentinel (l q)) :=
  fun {_} hj => joinAt_fast (bits_small.binary.comp hl) (fixedWord_fast (profileSpan_fast.comp hl) hl)
    (fixedWord_fast (profileSpan_fast.comp hl) (fast_const 0)) hj
theorem streamStep_fast : Fast streamStep :=
  nprod (fast_const 4) (nplus bits_small.binary bits_small.binary)
theorem streamCost_fast : Fast streamCost :=
  nplus rankCost_fast (nprod streamStep_fast (fast_id (α:=ℕ)))
theorem streamAddr_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => streamAddr (l q) (i q)) :=
  nplus ((nplus profileSpan_fast rankCost_fast).comp hl) (nprod (streamStep_fast.comp hl) hi)

theorem streamBank_fast (hl : Fast l) : BinaryBank (fun q => streamBank (l q)) :=
  fun {_} hi {_} hj => moved_fast (streamAddr_fast hl hi) hj

theorem streamRows_fast (hl : Fast l) (f : Option Bool) :
    TableRows (fun q => streamRows (l q) f) := by
  intro j hj
  apply concat_fast (rankCost_fast.comp hl) (rankRows_fast hl) _ hj
  intro p hp
  apply tile_fast (streamStep_fast.comp hl) hp
  intro a b ha hb
  exact move_fast (streamAddr_fast hl ha) (dropFlag_fast hl ha)
    (activeField_fast hl f ha) (sentinel_fast hl) hb

variable {A B C W : ℕ → ℕ}
theorem digit_function_fast : Fast digits := bits_small.binary

def streamOutputs (k : ℕ) := interleave (digits k+digits k) (streamBank k)
theorem interleave_index {M D : ℕ → ℕ} {G : ℕ → DataBank}
    (hm : Fast M) (hd : Fast (fun q : ℕ => D q.unpair.1))
    (hg : BinaryBank (fun q : ℕ => G q.unpair.1)) :
    Fast (fun q : ℕ => interleave (D q.unpair.1) (G q.unpair.1)
      (min q.unpair.2 (M q.unpair.1-1))) :=
  interleave_fast hd hg
    (min_binary TMPair.unpair.snd (nat_sub.comp ((hm.comp TMPair.unpair.fst).pair (fast_const 1))))

theorem stream_index (hl : Fast l) :
    Fast (fun q : ℕ => streamOutputs (l q.unpair.1) (min q.unpair.2 (rowDest (l q.unpair.1)-1))) := by
  have hi := hl.comp TMPair.unpair.fst
  have hd := digit_function_fast.comp hi
  exact interleave_index (M:=fun q => rowDest (l q)) (D:=fun q => digits (l q)+digits (l q))
    (G:=fun q => streamBank (l q)) (rowDest_fast.comp hl) (nplus hd hd) (streamBank_fast hi)

theorem streamGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast l) (f : Option Bool)
    (h : ∀ q, Windows (W q) (A q) (profileSpan (l q)) (B q) (rowDest (l q)) (C q) (streamCost (l q))) :
    Uniform parameters W (fun q => streamGate (h q) f) := by
  have hi := hl.comp TMPair.unpair.fst
  unfold streamGate
  exact window_print (l:=A) (d:=fun q => profileSpan (l q)) (e:=B) (g:=C)
    (f:=fun q => rowDest (l q)) (u:=fun q => streamCost (l q))
    (R:=fun q => streamRows (l q) f) (O:=fun q => streamOutputs (l q))
    hw ha (profileSpan_fast.comp hl) hb (rowDest_fast.comp hl) hc (streamCost_fast.comp hl)
    (streamRows_fast hi f TMPair.unpair.snd) (stream_index hl)
    h (fun q => stream_safe (l q) f) (fun q => interleave_safe (stream_before (l q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reclaim
section

/-! # Reusing a computed table between two identical XOR passes leaves every temporary wire clean -/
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

open NandCompiler (ket)
open SparseLookup (Arr Table)
variable {a b c w d e : ℕ} {v y : ℕ → Bool}

theorem sandwich_toggle {x : Arr w k} {r : Arr d m} {s z : ℕ → Bool}
    (hs : Blank s c (k*w)) (hb : b+m*d ≤ c)
    (h₁ : Toggled c x s v) (h₂ : Toggled b r v y) (h₃ : Toggled c x y z) :
    Toggled b r s z := by
  have ht := keeps_words (on_blank h₁ hs) h₂.2 (Or.inr hb)
  have ha := on_words h₃ ht
  refine ⟨?_,keeps_restored hb hs ha h₁.2 h₂.2 h₃.2⟩
  intro i j hj
  have hu := (wordAt_inside b i j hj).2.trans_le hb
  rw [h₃.2 _ (Or.inl hu),h₂.1 i j hj,h₁.2 _ (Or.inl hu)]

theorem reclaim {x : Arr w k} {r : Arr d m} {p : Arr e n} {F G : Circuit N}
    (ha : a+n*e ≤ c) (hb : b+m*d ≤ c) (hh : a+n*e ≤ b ∨ b+m*d ≤ a)
    (s : Bits N) (hp : WordsAt (observe s) a p) (hz : Blank (observe s) c (k*w))
    (hf : Blank (observe s) (c+k*w) t) (hg : Blank (observe s) (c+k*w) u)
    (hF : ∀ z, WordsAt (observe z) a p → Blank (observe z) (c+k*w) t →
      ∃ y, run F (ket z) = ket y ∧ Toggled c x (observe z) (observe y))
    (hG : ∀ z, WordsAt (observe z) c x → Blank (observe z) (c+k*w) u →
      ∃ y, run G (ket z) = ket y ∧ Toggled b r (observe z) (observe y)) :
    ∃ y, run (F ++ G ++ F) (ket s) = ket y ∧ Toggled b r (observe s) (observe y) := by
  obtain ⟨y,hy,ht⟩ := hF s hp hf
  obtain ⟨z,hz',hr⟩ := hG y (on_blank ht hz) (keeps_blank ht.2 le_rfl hg)
  have hp' := keeps_words (keeps_words hp ht.2 (Or.inl ha)) hr.2 hh
  have hv := keeps_blank hr.2 (hb.trans (Nat.le_add_right _ _)) (keeps_blank ht.2 le_rfl hf)
  obtain ⟨y',hy',ht'⟩ := hF z hp' hv
  refine ⟨y',?_,sandwich_toggle hz hb ht hr ht'⟩
  rw [run_append,run_append,hy,hz',hy']

theorem blank_slice (h : Blank v c t) (he : a+b ≤ t) : Blank v (c+a) b := by
  intro i hi
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem blank_weaken (h : Blank v c t) (he : b ≤ t) : Blank v c b :=
  fun i hi => h _ (hi.trans_le he)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Field Gate
section

/-! # An in-place uniform compiler for all three fields of the row diagram -/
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

open NandCompiler (ket)
open SparseLookup (Arr Table)
open SmallRows (stream Profile get fieldRoom fieldPrice streamPrice scratch keys)
open LabelConversion (digits)
open SmallCornersBits (cap)
variable {a b c : ℕ}

def fieldSpan (k : ℕ) := cap k*digits k
def FieldArea (N a b c k : ℕ) := 0 < k ∧
  (a+profileSpan k ≤ b ∨ b+fieldSpan k ≤ a) ∧ a+profileSpan k ≤ c ∧ b+fieldSpan k ≤ c ∧
  c+fieldRoom k ≤ N ∧ 3 ≤ N

theorem width_table (k : ℕ) : BitCircuit.width (Table (digits k) k) = rowDest k := by
  simp only [Table,BitCircuit.width_function,Fintype.card_fin,BitCircuit.width_product,
    SortedJoin.width_word]
  rfl

theorem field_room (k : ℕ) : rowDest k + streamCost k < fieldRoom k ∧
    rowDest k + scratch k (digits k) (cap k) ≤ fieldRoom k := by
  have := stream_fee k
  rw [fieldRoom,width_table]
  omega

theorem field_stream (h : FieldArea N a b c k) :
    Windows N a (profileSpan k) c (rowDest k) (c+rowDest k) (streamCost k) := by
  obtain ⟨hk,_,ha,_,hn,hN⟩ := h
  refine ⟨Nat.mul_pos hk (Nat.add_pos_left (digits_pos hk) _),Or.inl ha,
    ha.trans (Nat.le_add_right _ _),le_rfl,?_,hN⟩
  rw [Nat.add_assoc]
  exact (Nat.add_lt_add_left (field_room k).1 _).trans_le hn

theorem field_query (h : FieldArea N a b c k) :
    QueryArea N c b (c+rowDest k) k (digits k) (cap k) := by
  obtain ⟨hk,_,_,hb,hn,hN⟩ := h
  refine ⟨hk,keyCount_pos true k,digits_pos hk,keyBound hk true,Or.inr hb,
    le_rfl,hb.trans (Nat.le_add_right _ _),?_,hN⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (field_room k).2 _).trans hn

def fieldGate (h : FieldArea N a b c k) (f : Option Bool) :=
  streamGate (field_stream h) f ++ chunkQuery (field_query h) id ++ streamGate (field_stream h) f

theorem fieldGate_fee (h : FieldArea N a b c k) (f : Option Bool) :
    (fieldGate h f).length ≤ fieldPrice k := by
  have ht := (window_cost (field_stream h) (stream_safe k f) (interleave_safe (stream_before k))).2
  change (streamGate (field_stream h) f).length ≤ 12*streamCost k+rowDest k at ht
  have := query_fee (field_query h) id
  have := stream_fee k
  rw [fieldGate,List.length_append,List.length_append,fieldPrice,width_table]
  omega

theorem fieldGate_run (h : FieldArea N a b c k) (f : Option Bool) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (fieldRoom k)) :
    ∃ y, run (fieldGate h f) (ket s) = ket y ∧ Toggled b (get h.1 f x) (observe s) (observe y) := by
  have hq (i : Fin (cap k)) : id i.val = (keys k i).val := keys_at h.1 0 true i
  have hf := blank_slice hz (field_room k).1.le
  have hg := blank_slice hz (field_room k).2
  exact reclaim (x:=pairArray (stream f x)) (F:=streamGate (field_stream h) f)
    (G:=chunkQuery (field_query h) id)
    h.2.2.1 h.2.2.2.1 h.2.1 s hx
    (blank_weaken hz ((Nat.le_add_right _ _).trans (field_room k).1.le)) hf hg
    (fun z hr hu => streamGate_run (field_stream h) f z hu hr)
    (fun z hr hu => chunkQuery_run (field_query h) hq z (table_pair.mp hr) hu)

theorem fieldSpan_fast : Fast fieldSpan := nprod cap_fast digit_function_fast

variable {W A B C L : ℕ → ℕ}
theorem fieldGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, FieldArea (W q) (A q) (B q) (C q) (L q)) (f : Option Bool) :
    Uniform parameters W (fun q => fieldGate (h q) f) := by
  have ht := nplus hc (rowDest_fast.comp hl)
  have hu := streamGate_print hw ha hc ht hl f (fun q => field_stream (h q))
  have hg := query_print (Q:=fun _ => id) hw hc hb ht hl (cap_fast.comp hl)
    (digit_function_fast.comp hl) (fun {_ _} _ hi => hi) (fun q => field_query (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hg) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rewire
section

/-! # Generate pure word-array copies with repetition and arbitrary binary source indices -/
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

open NandCompiler (ket)
open SparseLookup (Arr)
variable {a b c w : ℕ} {Y : DataBank}
def noSteps (_ : ℕ) := fixedStep false
theorem idle_live (n : ℕ) : Live n 0 noSteps := fun i hi => (Nat.not_lt_zero _ hi).elim

def sendWords (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y) :=
  windowEmit h (idle_live n) (interleave_safe hy)
theorem sendWords_fee (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y) :
    (sendWords h hy).length = m*w := by
  have hh := window_cost h (idle_live n) (interleave_safe hy)
  unfold sendWords
  omega
theorem sendWords_run (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y)
    (s : Bits N) {x : Arr w m}
    (hx : ∀ i : Fin m, ∀ j < w, observe s (a+Y i.val j) = (x i).val.testBit j) :
    ∃ y, run (sendWords h hy) (ket s) = ket y ∧ Toggled b x (observe s) (observe y) :=
  window_words h (idle_live n) hy s (fun i hi => (Nat.not_lt_zero _ hi).elim)
    (fun _ hv _ i j hj => (hv _ (hy i.val i.isLt j hj)).trans (hx i j hj))

variable {W A B C L M D : ℕ → ℕ} {F : ℕ → DataBank}
theorem sendWords_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hm : Fast M) (hd : Fast D)
    (h : ∀ q, Windows (W q) (A q) (L q) (B q) (M q*D q) (C q) 0)
    (hy : ∀ q, Available (L q) (M q) (D q) (F q))
    (hf : BinaryBank (fun q : ℕ => F q.unpair.1)) :
    Uniform parameters W (fun q => sendWords (h q) (hy q)) := by
  have hu := interleave_index (D:=D) (G:=F) (nprod hm hd) (hd.comp TMPair.unpair.fst) hf
  exact window_print (R:=fun _ => noSteps) (O:=fun q => interleave (D q) (F q))
    hw ha hl hb (nprod hm hd) hc (fast_const 0) (fast_const _) hu h
    (fun q => idle_live (L q)) (fun q => interleave_safe (hy q))

open LabelConversion (digits)
open SmallCornersBits (cap)
open SmallRows (Profile)
def replicateWord (k : ℕ) : DataBank := fun _ => wordAt 0 (digits k) 0
theorem replicate_ready (hk : 0 < k) :
    Available (profileSpan k) (cap k) (digits k) (replicateWord k) := by
  intro i hi
  have h := wordAt_before 0 k (digits k) 0 hk
  rw [Nat.zero_add] at h
  exact h

theorem replicate_run (hk : 0 < k)
    (h : Windows N a (profileSpan k) b (fieldSpan k) c 0) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) :
    ∃ y, run (sendWords h (replicate_ready hk)) (ket s) = ket y ∧
      Toggled b (fun _ : Fin (cap k) => x ⟨0,hk⟩) (observe s) (observe y) := by
  apply sendWords_run
  intro i j hj
  simpa only [replicateWord,wordAt,Nat.zero_add,Nat.add_assoc] using hx ⟨0,hk⟩ j hj

theorem replicate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, Windows (W q) (A q) (profileSpan (L q)) (B q) (fieldSpan (L q)) (C q) 0) :
    Uniform parameters W (fun q => sendWords (h q) (replicate_ready (hk q))) :=
  sendWords_print hw ha hb hc (profileSpan_fast.comp hl) (cap_fast.comp hl)
    (digit_function_fast.comp hl) h (fun q => replicate_ready (hk q))
    (fun {_} _ {_} hj => wordAt_fast (fast_const 0)
      (digit_function_fast.comp (hl.comp TMPair.unpair.fst)) (fast_const 0) hj)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Row Range
section

/-! # A bounded concatenation toggles an entire matrix using one reusable workspace -/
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

open NandCompiler (ket)
open SparseLookup (Arr)
variable {a b c w r : ℕ}

def rowRange (U : ℕ → Circuit N) (r : ℕ) := (List.range r).flatMap U
theorem rowRange_run {x : Fin k → Arr w m} {U : ℕ → Circuit N} (s : Bits N)
    (hU : ∀ j : Fin k, ∀ y, Keeps b (j.val*(m*w)) (observe s) (observe y) →
      ∃ z, run (U j.val) (ket y) = ket z ∧ Toggled (b+j.val*(m*w)) (x j) (observe y) (observe z))
    (r : ℕ) (hr : r ≤ k) :
    ∃ y, run (rowRange U r) (ket s) = ket y ∧ RowChanges b r x (observe s) (observe y) := by
  induction r with
  | zero => exact ⟨s,rfl,row_initial _ _ _⟩
  | succ r ih =>
    obtain ⟨y,hy,he⟩ := ih (by omega)
    obtain ⟨z,hz,ht⟩ := hU ⟨r,hr⟩ y he.2
    refine ⟨z,?_,row_next he hr ht⟩
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append]
    rw [rowRange] at hy
    rw [hy,hz]

theorem rowRange_fee {U : ℕ → Circuit N} (h : ∀ j : Fin k, (U j.val).length ≤ t) (r : ℕ) (hr : r ≤ k) :
    (rowRange U r).length ≤ r*t := by
  induction r with
  | zero => simp [rowRange]
  | succ r ih =>
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (h ⟨r,hr⟩)

theorem row_disjoint (h : a+n ≤ b ∨ b+k*w ≤ a) (j : Fin k) :
    a+n ≤ b+j.val*w ∨ b+j.val*w+w ≤ a := by
  have ht := Nat.mul_le_mul_right w j.isLt
  rw [Nat.succ_mul] at ht
  omega

theorem row_room (h : b+k*w ≤ c) (j : Fin k) : b+j.val*w+w ≤ c := by
  have ht := Nat.mul_le_mul_right w j.isLt
  rw [Nat.succ_mul] at ht
  omega

theorem prior_disjoint (h : a+n ≤ b ∨ b+k*w ≤ a) (j : Fin k) :
    a+n ≤ b ∨ b+j.val*w ≤ a := by
  have ht := Nat.mul_le_mul_right w j.isLt.le
  omega

theorem fourRows_print {W : ℕ → ℕ} {U : ∀ q, ℕ → Circuit (W q)}
    (h : ∀ j : Fin 4, Uniform parameters W (fun q => U q j.val)) :
    Uniform parameters W (fun q => rowRange (U q) 4) := by
  have he (q : ℕ) : rowRange (U q) 4 = U q 0 ++ U q 1 ++ U q 2 ++ U q 3 := by
    rw [rowRange,show List.range 4=[0,1,2,3] by decide]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [funext he]
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append (h 0) (h 1)) (h 2)) (h 3)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet
section

/-! # Assemble the three rank lookups and the repeated leading row in a single printed packet -/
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

open NandCompiler (ket)
open SmallRows (Profile packet fieldRoom fieldPrice)
open LabelConversion (digits)
open SmallCornersBits (cap)
variable {a b c : ℕ}

def packetSpan (k : ℕ) := 4*fieldSpan k
def PacketArea (N a b c k : ℕ) := 0 < k ∧
  (a+profileSpan k ≤ b ∨ b+packetSpan k ≤ a) ∧ a+profileSpan k ≤ c ∧ b+packetSpan k ≤ c ∧
  c+fieldRoom k ≤ N ∧ 3 ≤ N

theorem packet_area (h : PacketArea N a b c k) (j : Fin 4) :
    FieldArea N a (b+j.val*fieldSpan k) c k :=
  ⟨h.1,row_disjoint h.2.1 j,h.2.2.1,row_room h.2.2.2.1 j,h.2.2.2.2⟩
theorem field_copy (h : FieldArea N a b c k) :
    Windows N a (profileSpan k) b (fieldSpan k) c 0 := by
  obtain ⟨hk,hh,ha,hb,hn,hN⟩ := h
  have := (field_room k).1
  exact ⟨Nat.mul_pos (keyCount_pos true k) (digits_pos hk),hh,ha,hb,by omega,hN⟩

def packetCell (h : PacketArea N a b c k) (j : Fin 4) :=
  let e := packet_area h j
  if j.val = 0 then fieldGate e none else
  if j.val = 1 then fieldGate e (some false) else
  if j.val = 2 then fieldGate e (some true) else
  sendWords (field_copy e) (replicate_ready h.1)
def packetChunk (h : PacketArea N a b c k) (j : ℕ) :=
  if hj : j < 4 then packetCell h ⟨j,hj⟩ else []
def packetGate (h : PacketArea N a b c k) := rowRange (packetChunk h) 4

theorem packetChunk_run (h : PacketArea N a b c k) (j : Fin 4) (s : Bits N) {x : Profile k}
    (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (fieldRoom k)) :
    ∃ y, run (packetChunk h j.val) (ket s) = ket y ∧
      Toggled (b+j.val*fieldSpan k) (packet h.1 x j) (observe s) (observe y) := by
  rw [packetChunk,dif_pos j.isLt]
  fin_cases j
  · exact fieldGate_run (packet_area h 0) none s hx hz
  · exact fieldGate_run (packet_area h 1) (some false) s hx hz
  · exact fieldGate_run (packet_area h 2) (some true) s hx hz
  · exact replicate_run h.1 (field_copy (packet_area h 3)) s hx

theorem packetGate_run (h : PacketArea N a b c k) (s : Bits N) {x : Profile k}
    (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (fieldRoom k)) :
    ∃ y, run (packetGate h) (ket s) = ket y ∧
      RowChanges b 4 (packet h.1 x) (observe s) (observe y) := by
  apply rowRange_run (U:=packetChunk h) s _ 4 le_rfl
  intro j y hy
  have hp := prior_disjoint h.2.1 j
  have hr := row_room h.2.2.2.1 j
  exact packetChunk_run h j y (keeps_words hx hy hp)
    (keeps_blank hy ((Nat.le_add_right _ _).trans hr) hz)

theorem packetGate_fee (h : PacketArea N a b c k) :
    (packetGate h).length ≤ 4*(fieldPrice k+fieldSpan k) := by
  apply rowRange_fee (k:=4) _ _ le_rfl
  intro j
  rw [packetChunk,dif_pos j.isLt]
  fin_cases j
  · exact (fieldGate_fee (packet_area h 0) none).trans (Nat.le_add_right _ _)
  · exact (fieldGate_fee (packet_area h 1) (some false)).trans (Nat.le_add_right _ _)
  · exact (fieldGate_fee (packet_area h 2) (some true)).trans (Nat.le_add_right _ _)
  · exact (sendWords_fee (field_copy (packet_area h 3)) (replicate_ready h.1)).trans_le
      (Nat.le_add_left _ _)

variable {W A B C L : ℕ → ℕ}
theorem packetGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, PacketArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => packetGate (h q)) := by
  have hf (j : Fin 4) := nplus hb (nprod (fast_const j.val) (fieldSpan_fast.comp hl))
  apply fourRows_print (U:=fun q => packetChunk (h q))
  intro j
  have he (q : ℕ) : packetChunk (h q) j.val = packetCell (h q) j := dif_pos j.isLt
  rw [funext he]
  fin_cases j
  · exact fieldGate_print hw ha (hf 0) hc hl (fun q => packet_area (h q) 0) none
  · exact fieldGate_print hw ha (hf 1) hc hl (fun q => packet_area (h q) 1) (some false)
  · exact fieldGate_print hw ha (hf 2) hc hl (fun q => packet_area (h q) 2) (some true)
  · exact replicate_print hw ha (hf 3) hc hl (fun q => (h q).1) (fun q => field_copy (packet_area (h q) 3))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Narrow
section

/-! # Clip an arbitrary address word to a valid row index, sending out-of-range words to zero -/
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

open SmallRows (narrow)
open LabelConversion (digits Index)
variable {z : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool}

def clampRows (n z k : ℕ) (X : ℕ → ℕ) :=
  let w := digits k
  concatAt (1+7*w) (compareRows n (fixedWord z k) X)
    (moveRows (n+(1+7*w)) (n+7*w) (fixedWord z 0) X)

theorem clamp_safe (hz : z+2 ≤ n) (hx : Accepts n (digits k) X) :
    Live n (countPair (digits k)) (clampRows n z k X) :=
  concat_safe (compare_safe ((fixedWord_safe z k _).weaken hz) hx)
    (move_safe ((fixedWord_safe z 0 _).weaken (hz.trans (Nat.le_add_right _ _)))
      (hx.weaken (Nat.le_add_right _ _)) (by omega))

theorem clamp_action {x : Index k} (hz : FixedPair v z) (hx : Encodes v (digits k) X x.val)
    (h : Runs n (countPair (digits k)) (clampRows n z k X) v) :
    Encodes v (digits k) (pairResult n (digits k)) (narrow x).val := by
  obtain ⟨hf,hg⟩ := concat_run h
  have hc := compare_result hf (fixedWord_run hz _ _) hx (LabelConversion.fits k) x.isLt
  have hm := move_result hg (fixedWord_run hz 0 (digits k)) hx
  rw [hc] at hm
  by_cases hi : x.val ≤ k
  · rw [decide_eq_false (not_lt.mpr hi)] at hm
    rw [narrow,dif_pos hi]
    exact hm
  · rw [decide_eq_true (lt_of_not_ge hi)] at hm
    rw [narrow,dif_neg hi]
    exact hm

theorem narrow_bound (x : Fin (k+1)) : x.val < 2^digits k :=
  (Nat.le_of_lt_succ x.isLt).trans_lt (LabelConversion.fits k)

def itemNumber (x : SmallCornersBits.Item k) :=
  field 1 (field (digits k) x.2.2.val x.2.1.val) x.1.toNat
def itemSpan (k : ℕ) := 1+(digits k+digits k)
theorem item_bound (x : SmallCornersBits.Item k) :
    itemNumber x < 2^itemSpan k :=
  field_bound (field_bound (narrow_bound x.2.2) (narrow_bound x.2.1))
    (by cases x.1 <;> decide)

variable {l e d : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem clampRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hb : TableBits B) :
    TableRows (fun q => clampRows (l q) (e q) (d q) (B q)) := by
  intro j hj
  have ht := nprod (fast_const 7) (digit_function_fast.comp hd)
  have hs := nplus (fast_const 1) ht
  exact concat_fast hs (compare_fast hl (fixedWord_fast he hd) hb)
    (move_fast (nplus hl hs) (nplus hl ht) (fixedWord_fast he (fast_const 0)) hb) hj

theorem itemSpan_fast : Fast itemSpan :=
  nplus (fast_const 1) (nplus digit_function_fast digit_function_fast)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Item
section

/-! # Build each corner record from the indicator word and two bounded coordinates -/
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

open LabelConversion (digits Index)
open SmallRows (narrow)
open SmallCornersBits (Item)
variable {z : ℕ} {X Y Z : ℕ → ℕ} {v : ℕ → Bool}

def lineItem (x y t : Index k) : Item k := (decide (0<x),narrow y,narrow t)
def itemCost (k : ℕ) := 1+7*digits k + (countPair (digits k)+countPair (digits k))
def itemA (n k : ℕ) := n+(1+7*digits k)
def itemB (n k : ℕ) := itemA n k+countPair (digits k)
def itemRows (n z k : ℕ) (X Y Z : ℕ → ℕ) :=
  concatAt (1+7*digits k) (compareRows n (fixedWord z 0) X)
    (concatAt (countPair (digits k)) (clampRows (itemA n k) z k Y)
      (clampRows (itemB n k) z k Z))
def itemWord (n k : ℕ) :=
  joinAt 1 (fun _ => n+7*digits k)
    (joinAt (digits k) (pairResult (itemA n k) (digits k)) (pairResult (itemB n k) (digits k)))

theorem item_safe (hz : z+2 ≤ n) (hx : Accepts n (digits k) X)
    (hy : Accepts n (digits k) Y) (ht : Accepts n (digits k) Z) :
    Live n (itemCost k) (itemRows n z k X Y Z) := by
  have ha : n ≤ itemA n k := Nat.le_add_right _ _
  have hb : n ≤ itemB n k := ha.trans (Nat.le_add_right _ _)
  exact concat_safe (compare_safe ((fixedWord_safe _ _ _).weaken hz) hx)
    (concat_safe (clamp_safe (hz.trans ha) (hy.weaken ha)) (clamp_safe (hz.trans hb) (ht.weaken hb)))

theorem item_before (n k : ℕ) : Accepts (n+itemCost k) (itemSpan k) (itemWord n k) := by
  rw [itemCost,← Nat.add_assoc n,← Nat.add_assoc]
  exact join_safe (fun _ _ => by omega) (join_safe ((pair_before _ _).weaken (Nat.le_add_right _ _))
    (pair_before _ _))

theorem item_action {x y t : Index k} (hz : FixedPair v z) (hx : Encodes v (digits k) X x.val)
    (hy : Encodes v (digits k) Y y.val) (ht : Encodes v (digits k) Z t.val)
    (h : Runs n (itemCost k) (itemRows n z k X Y Z) v) :
    Encodes v (itemSpan k) (itemWord n k) (itemNumber (lineItem x y t)) := by
  obtain ⟨hf,hg⟩ := concat_run h
  have he := compare_result hf (fixedWord_run hz _ _) hx (Nat.two_pow_pos _) x.isLt
  have hb : Encodes v 1 (fun _ => n+7*digits k) (decide (0 < x)).toNat := by
    intro i hi
    have hi' : i=0 := by omega
    rw [hi',he]
    change decide (0<x.val) = (decide (0<x.val)).toNat.testBit 0
    cases decide (0<x.val) <;> rfl
  exact join_value (by cases (lineItem x y t).1 <;> decide) hb
    (join_value (narrow_bound (narrow y)) (clamp_action (x:=y) hz hy (concat_run hg).1)
      (clamp_action (x:=t) hz ht (concat_run hg).2))

variable {l d e : ℕ → ℕ} {A B C : ℕ → ℕ → ℕ}
theorem itemCost_fast : Fast itemCost := by
  have h := countPair_fast digit_function_fast
  exact nplus (nplus (fast_const 1) (nprod (fast_const 7) digit_function_fast)) (nplus h h)
theorem itemA_fast (hl : Fast l) (hd : Fast d) :
    Fast (fun q => itemA (l q) (d q)) :=
  nplus hl (nplus (fast_const 1) (nprod (fast_const 7) (digit_function_fast.comp hd)))
theorem itemB_fast (hl : Fast l) (hd : Fast d) :
    Fast (fun q => itemB (l q) (d q)) :=
  nplus (itemA_fast hl hd) (countPair_fast (digit_function_fast.comp hd))
theorem fixedTap_fast (hl : Fast l) : TableBits (fun q _ => l q) := fun {_} _ => hl

theorem three_parts {i j : ℕ → ℕ} (hl : Fast l) (hd : Fast d) (hi : Fast i) (hj : Fast j) :
    TableBits (fun q => joinAt 1 (fun _ => l q)
      (joinAt (d q) (pairResult (i q) (d q)) (pairResult (j q) (d q)))) :=
  fun {_} hf => joinAt_fast (fast_const 1) (fixedTap_fast hl)
    (joinAt_fast hd (pairResult_fast hi hd) (pairResult_fast hj hd)) hf

theorem itemWord_fast (hl : Fast l) (hd : Fast d) :
    TableBits (fun q => itemWord (l q) (d q)) := by
  intro i hi
  have hw := digit_function_fast.comp hd
  exact three_parts (nplus hl (nprod (fast_const 7) hw)) hw
    (itemA_fast hl hd) (itemB_fast hl hd) hi

theorem itemRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d)
    (ha : TableBits A) (hb : TableBits B) (hc : TableBits C) :
    TableRows (fun q => itemRows (l q) (e q) (d q) (A q) (B q) (C q)) := by
  intro i hi
  have hw := digit_function_fast.comp hd
  exact concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hw))
    (compare_fast hl (fixedWord_fast he (fast_const 0)) ha) (fun {_} hj =>
      concat_fast (countPair_fast hw) (clampRows_fast (itemA_fast hl hd) he hd hb)
        (clampRows_fast (itemB_fast hl hd) he hd hc) hj) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Corners
section

/-! # Read the addable and removable corners, including the exceptional initial row -/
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

open SmallRows (Bundle render prev unpack)
open SmallCornersBits (Item cap)
open LabelConversion (digits Index idx idx_val)
variable {v : ℕ → Bool} {p : Bundle k}

def cornerRecords (y : SmallCornersBits.Data k) : Fin (cap k+cap k) → Item k := Fin.append y.1 y.2
def Rendered (p : Bundle k) : SparseLookup.Arr (itemSpan k) (cap k+cap k) :=
  fun i => ⟨itemNumber (cornerRecords (render p) i),item_bound _⟩

def packetWire (k j i : ℕ) := wordAt (j*fieldSpan k) (digits k) i
def PacketAt (v : ℕ → Bool) (c : ℕ) (p : Bundle k) :=
  ∀ j : Fin 4, WordsAt v (c+j.val*fieldSpan k) (p j)

def cornerPos (k i : ℕ) := if i < cap k then i-1 else i-cap k
def countPort (k i : ℕ) := packetWire k 0 (cornerPos k i)
def coordPort (k i : ℕ) :=
  if i = 0 then packetWire k 3 0 else if i < cap k then packetWire k 2 (i-1)
  else packetWire k 1 (i-cap k)
def leadingPort (k i : ℕ) :=
  if i = 0 then fixedWord (packetSpan k) 1 else countPort k i
def indexPort (k i : ℕ) :=
  if i = 0 then fixedWord (packetSpan k) 0 else countPort k i

theorem packetWire_ready (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < cap k) :
    Accepts (packetSpan k) (digits k) (packetWire k j i) := by
  refine (wordAt_before _ _ _ _ hi).weaken ?_
  change j*fieldSpan k+fieldSpan k ≤ 4*fieldSpan k
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj

theorem packetWire_read (hp : PacketAt v 0 p) (j : Fin 4) (i : Fin (cap k)) :
    Encodes v (digits k) (packetWire k j.val i.val) (p j i).val := by
  have h := hp j i
  rw [Nat.zero_add] at h
  exact h

theorem corner_ready (k i : ℕ) (hi : i < cap k+cap k) :
    Accepts (packetSpan k+2) (digits k) (leadingPort k i) ∧
    Accepts (packetSpan k+2) (digits k) (coordPort k i) ∧
    Accepts (packetSpan k+2) (digits k) (indexPort k i) := by
  have hc : cornerPos k i < cap k := by unfold cornerPos;split <;> omega
  have hx := (packetWire_ready 0 (by decide) _ hc).weaken (Nat.le_add_right _ 2)
  refine ⟨?_,?_,?_⟩
  · unfold leadingPort
    split
    · exact fixedWord_safe _ _ _
    · exact hx
  · unfold coordPort
    split_ifs <;> exact (packetWire_ready _ (by decide) _ (by omega)).weaken (Nat.le_add_right _ _)
  · unfold indexPort
    split
    · exact fixedWord_safe _ _ _
    · exact hx

def CornerRead (v : ℕ → Bool) (p : Bundle k) (i : Fin (cap k+cap k)) :=
  ∃ x y z : Index k, Encodes v (digits k) (leadingPort k i.val) x.val ∧
    Encodes v (digits k) (coordPort k i.val) y.val ∧
    Encodes v (digits k) (indexPort k i.val) z.val ∧
    cornerRecords (render p) i = lineItem x y z

theorem corner_read (hk : 0 < k) (hp : PacketAt v 0 p) (hz : FixedPair v (packetSpan k))
    (i : Fin (cap k+cap k)) : CornerRead v p i := by
  cases i using Fin.addCases with
  | left i =>
    rw [CornerRead,cornerRecords,Fin.append_left,Fin.val_castAdd]
    by_cases hi : i.val = 0
    · refine ⟨idx k 1,p 3 i,idx k 0,?_,?_,?_,?_⟩
      · rw [leadingPort,if_pos hi,idx_val hk]
        exact fixedWord_run hz _ _
      · rw [coordPort,if_pos hi,← hi]
        exact packetWire_read hp 3 i
      · rw [indexPort,if_pos hi,idx_val (Nat.zero_le _)]
        exact fixedWord_run hz _ _
      · have h₀ : (0 : Index k) < idx k 1 := by
          rw [Fin.lt_def,idx_val hk]
          exact Nat.zero_lt_one
        have hn : SmallRows.narrow (idx k 0) = 0 := Fin.ext (SmallRows.narrow_idx 0 (Nat.zero_le k))
        simp only [render,hi,if_true,lineItem,decide_eq_true h₀,hn]
    · simp only [leadingPort,coordPort,indexPort,countPort,cornerPos,if_neg hi,if_pos i.isLt,
        render,unpack]
      exact ⟨p 0 (prev i),p 2 (prev i),p 0 (prev i),packetWire_read hp 0 (prev i),
        packetWire_read hp 2 (prev i),packetWire_read hp 0 (prev i),rfl⟩
  | right i =>
    rw [CornerRead,cornerRecords,Fin.append_right,Fin.val_natAdd]
    have h₀ : cap k+i.val ≠ 0 := by have := i.isLt;omega
    simp only [leadingPort,coordPort,indexPort,countPort,cornerPos,if_neg h₀,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    exact ⟨p 0 i,p 1 i,p 0 i,packetWire_read hp 0 i,packetWire_read hp 1 i,
      packetWire_read hp 0 i,rfl⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Render
section

/-! # Uniform assembly of both lines in the encoded corner book -/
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

open SmallCornersBits (cap)
open SmallRows (renderPrice Bundle)
open LabelConversion (digits)
open NandCompiler (ket)
variable {a b c : ℕ} {v : ℕ → Bool} {p : Bundle k}

def renderBase (k i : ℕ) := packetSpan k+2+itemCost k*i
def renderBank (k i : ℕ) := itemWord (renderBase k i) k
def renderCount (k : ℕ) := cap k+cap k
def renderSpan (k : ℕ) := renderCount k*itemSpan k
def renderCost (k : ℕ) := 2+itemCost k*renderCount k
def renderRows (k : ℕ) :=
  concatAt 2 firstPair (tile (itemCost k) (fun i =>
    itemRows (renderBase k i) (packetSpan k) k (leadingPort k i) (coordPort k i) (indexPort k i)))

theorem render_safe (k : ℕ) :
    Live (packetSpan k) (renderCost k) (renderRows k) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  obtain ⟨hx,hy,hz⟩ := corner_ready k i hi
  have hh : packetSpan k+2 ≤ renderBase k i := Nat.le_add_right _ _
  exact item_safe hh (hx.weaken hh) (hy.weaken hh) (hz.weaken hh)

theorem render_before (k : ℕ) :
    Available (packetSpan k+renderCost k) (renderCount k) (itemSpan k) (renderBank k) := by
  intro i hi
  refine (item_before _ _).weaken ?_
  rw [renderBase,Nat.add_assoc,← Nat.mul_succ,renderCost,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem render_action (hk : 0 < k) (hp : PacketAt v 0 p)
    (h : Runs (packetSpan k) (renderCost k) (renderRows k) v) (i : Fin (renderCount k)) :
    Encodes v (itemSpan k) (renderBank k i.val) (Rendered p i).val := by
  obtain ⟨hz,ht⟩ := concat_run h
  obtain ⟨x,y,t,hx,hy,hu,he⟩ := corner_read hk hp (firstPair_run hz) i
  change Encodes _ _ _ (itemNumber (cornerRecords (SmallRows.render p) i))
  rw [he]
  exact item_action (x:=x) (y:=y) (t:=t) (firstPair_run hz) hx hy hu (tile_run ht i.val i.isLt)

theorem render_fee (k : ℕ) : renderCost k < 16*renderPrice k := by
  have hp : 0 < cap k := keyCount_pos true _
  unfold renderCost itemCost countPair renderCount renderPrice SmallRows.unpackPrice SmallRows.clipPrice
  ring_nf
  omega

def renderGate (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k)) :=
  windowEmit h (render_safe k) (interleave_safe (render_before k))

theorem renderGate_fee (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k)) :
    (renderGate h).length ≤ 192*renderPrice k+renderSpan k := by
  refine (window_cost h (render_safe k) (interleave_safe (render_before k))).2.trans ?_
  have := render_fee k
  omega

theorem packet_shift {y : ℕ → Bool} (hp : PacketAt y a p)
    (h : ∀ i < packetSpan k, v i = y (a+i)) : PacketAt v 0 p := by
  intro j
  rw [Nat.zero_add]
  exact reports_shift (x:=p) hp h j

theorem renderGate_run (hk : 0 < k)
    (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k))
    (s : Bits N) (hp : PacketAt (observe s) a p) (hz : Blank (observe s) c (renderCost k)) :
    ∃ y, run (renderGate h) (ket s) = ket y ∧ Toggled b (Rendered p) (observe s) (observe y) :=
  window_words h (render_safe k) (render_before k) s hz (fun _ hv hr => render_action hk (packet_shift hp hv) hr)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Render TM
section

/-! # Print all comparison and clipping rows of the diagram in the original output order -/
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

open SmallCornersBits (cap)
variable {l i e : ℕ → ℕ}

theorem packetSpan_fast : Fast packetSpan := nprod (fast_const 4) fieldSpan_fast
theorem packetWire_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => packetWire (l q) (e q) (i q)) :=
  fun {_} hj => wordAt_fast (nprod he (fieldSpan_fast.comp hl)) (digit_function_fast.comp hl) hi hj
theorem relative_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => if i q < l q then i q-1 else i q-l q) :=
  A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (nat_sub.comp (hi.pair (fast_const 1))) (nat_sub.comp (hi.pair hl))
theorem cornerPos_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => cornerPos (l q) (i q)) :=
  relative_fast (cap_fast.comp hl) hi
theorem countPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => countPort (l q) (i q)) :=
  fun {_} hj => packetWire_fast hl (fast_const 0) (cornerPos_fast hl hi) hj

theorem leadingPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => leadingPort (l q) (i q)) := by
  intro j hj
  simp only [leadingPort,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast (packetSpan_fast.comp hl) (fast_const 1) hj)
    (countPort_fast hl hi hj)

theorem coordPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => coordPort (l q) (i q)) := by
  intro j hj
  simp only [coordPort,ite_apply]
  exact fast_if_eq (z:=0) hi (packetWire_fast hl (fast_const 3) (fast_const 0) hj)
    (A2TM.choose (p:=fun q => i q < cap (l q)) (nat_lt.comp (hi.pair (cap_fast.comp hl)))
      (packetWire_fast hl (fast_const 2) (nat_sub.comp (hi.pair (fast_const 1))) hj)
      (packetWire_fast hl (fast_const 1) (nat_sub.comp (hi.pair (cap_fast.comp hl))) hj))

theorem indexPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => indexPort (l q) (i q)) := by
  intro j hj
  simp only [indexPort,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast (packetSpan_fast.comp hl) (fast_const 0) hj)
    (countPort_fast hl hi hj)

theorem renderBase_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => renderBase (l q) (i q)) :=
  nplus (nplus (packetSpan_fast.comp hl) (fast_const 2)) (nprod (itemCost_fast.comp hl) hi)
theorem renderBank_fast (hl : Fast l) :
    BinaryBank (fun q => renderBank (l q)) :=
  fun {_} hi {_} hj => itemWord_fast (renderBase_fast hl hi) hl hj

theorem renderCount_fast : Fast renderCount := nplus cap_fast cap_fast
theorem renderSpan_fast : Fast renderSpan := nprod renderCount_fast itemSpan_fast
theorem renderCost_fast : Fast renderCost :=
  nplus (fast_const 2) (nprod itemCost_fast renderCount_fast)
theorem renderRows_fast (hl : Fast l) : TableRows (fun q => renderRows (l q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (itemCost_fast.comp hl) hj
  intro a b ha hb
  exact itemRows_fast (renderBase_fast hl ha) (packetSpan_fast.comp hl) hl
    (leadingPort_fast hl ha) (coordPort_fast hl ha) (indexPort_fast hl ha) hb

variable {W A B C : ℕ → ℕ}
theorem renderGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast l)
    (h : ∀ q, Windows (W q) (A q) (packetSpan (l q)) (B q) (renderSpan (l q)) (C q) (renderCost (l q))) :
    Uniform parameters W (fun q => renderGate (h q)) := by
  have hu := hl.comp TMPair.unpair.fst
  have hi := interleave_index (D:=fun q => itemSpan (l q)) (G:=fun q => renderBank (l q))
    (renderSpan_fast.comp hl) (itemSpan_fast.comp hu) (renderBank_fast hu)
  exact window_print (R:=fun q => renderRows (l q))
    (O:=fun q => interleave (itemSpan (l q)) (renderBank (l q)))
    hw ha (packetSpan_fast.comp hl) hb (renderSpan_fast.comp hl) hc (renderCost_fast.comp hl)
    (renderRows_fast hu TMPair.unpair.snd) hi h (fun q => render_safe (l q))
    (fun q => interleave_safe (render_before (l q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reclaim Rows
section

/-! # Uncompute a matrix of intermediate words by regenerating it after the last read -/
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

open NandCompiler (ket)
open SparseLookup (Arr)
variable {a b c w d e r : ℕ} {v y : ℕ → Bool}

def MatrixAt (v : ℕ → Bool) (c : ℕ) (x : Fin k → Arr w m) :=
  ∀ j : Fin k, WordsAt v (c+j.val*(m*w)) (x j)

theorem row_toggle {x : Fin k → Arr w m} {z : Arr d r} {s u₀ : ℕ → Bool}
    (hs : Blank s c (inputSpan k m w)) (hb : b+r*d ≤ c)
    (hf : RowChanges c k x s v) (hg : Toggled b z v y) (hh : RowChanges c k x y u₀) :
    Toggled b z s u₀ := by
  have ht : MatrixAt y c x :=
    fun j => keeps_words (row_filled hf hs j) hg.2 (Or.inr (hb.trans (Nat.le_add_right _ _)))
  have ha := row_zeroed hh ht
  refine ⟨?_,keeps_restored hb hs ha hf.2 hg.2 hh.2⟩
  intro i j hj
  have hu := (wordAt_inside b i j hj).2.trans_le hb
  rw [hh.2 _ (Or.inl hu),hg.1 i j hj,hf.2 _ (Or.inl hu)]

theorem reclaim_rows {x : Fin k → Arr w m} {z : Arr d r} {F G : Circuit N}
    {P : (ℕ → Bool) → Prop} (hp : ∀ v y, P v → Keeps c (inputSpan k m w) v y → P y)
    (ha : ∀ v y, P v → Keeps b (r*d) v y → P y) (hb : b+r*d ≤ c)
    (s : Bits N) (hs : P (observe s)) (hz : Blank (observe s) c (inputSpan k m w))
    (hf : Blank (observe s) (c+inputSpan k m w) t) (hg : Blank (observe s) (c+inputSpan k m w) u)
    (hF : ∀ s, P (observe s) → Blank (observe s) (c+inputSpan k m w) t →
      ∃ y, run F (ket s) = ket y ∧ RowChanges c k x (observe s) (observe y))
    (hG : ∀ s, MatrixAt (observe s) c x → Blank (observe s) (c+inputSpan k m w) u →
      ∃ y, run G (ket s) = ket y ∧ Toggled b z (observe s) (observe y)) :
    ∃ y, run (F ++ G ++ F) (ket s) = ket y ∧ Toggled b z (observe s) (observe y) := by
  obtain ⟨y,hy,hr⟩ := hF s hs hf
  obtain ⟨p,hu,ht⟩ := hG y (row_filled hr hz) (keeps_blank hr.2 le_rfl hg)
  have hv := keeps_blank ht.2 (hb.trans (Nat.le_add_right _ _)) (keeps_blank hr.2 le_rfl hf)
  obtain ⟨y',hy',hr'⟩ := hF p (ha _ _ (hp _ _ hs hr.2) ht.2) hv
  refine ⟨y',?_,row_toggle hz hb hr ht hr'⟩
  rw [run_append,run_append,hy,hu,hy']

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Profile
section

/-! # A full reversible, printed map from arbitrary row profiles to corner books -/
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

open NandCompiler (ket)
open SmallRows (Profile fieldRoom renderPrice fieldPrice packet)
variable {a b c : ℕ}

def profileRoom (k : ℕ) := packetSpan k + (fieldRoom k + 16*renderPrice k)
def profileFee (k : ℕ) :=
  2*(4*(fieldPrice k + fieldSpan k)) + (192*renderPrice k + renderSpan k)
def ProfileArea (N a b c k : ℕ) := 0 < k ∧
  (a+profileSpan k ≤ b ∨ b+renderSpan k ≤ a) ∧ a+profileSpan k ≤ c ∧ b+renderSpan k ≤ c ∧
  c+profileRoom k ≤ N ∧ 3 ≤ N

theorem profile_room (k : ℕ) : packetSpan k + fieldRoom k ≤ profileRoom k ∧
    packetSpan k + renderCost k < profileRoom k := by
  have := render_fee k
  unfold profileRoom
  omega

theorem profile_packet (h : ProfileArea N a b c k) :
    PacketArea N a c (c+packetSpan k) k :=
  ⟨h.1,Or.inl h.2.2.1,h.2.2.1.trans (Nat.le_add_right _ _),le_rfl,
    (Nat.add_assoc _ _ _).trans_le
      ((Nat.add_le_add_left (profile_room k).1 c).trans h.2.2.2.2.1),h.2.2.2.2.2⟩

theorem profile_render (h : ProfileArea N a b c k) :
    Windows N c (packetSpan k) b (renderSpan k) (c+packetSpan k) (renderCost k) := by
  have hv : 0 < renderSpan k := by
    have hc := keyCount_pos true k
    change 0 < SmallCornersBits.cap k at hc
    unfold renderSpan renderCount itemSpan
    positivity
  refine ⟨hv,Or.inr h.2.2.2.1,le_rfl,h.2.2.2.1.trans (Nat.le_add_right _ _),?_,h.2.2.2.2.2⟩
  rw [Nat.add_assoc]
  exact (Nat.add_lt_add_left (profile_room k).2 c).trans_le h.2.2.2.2.1

def profileGate (h : ProfileArea N a b c k) :=
  packetGate (profile_packet h) ++ renderGate (profile_render h) ++ packetGate (profile_packet h)

theorem profileGate_fee (h : ProfileArea N a b c k) : (profileGate h).length ≤ profileFee k := by
  have := packetGate_fee (profile_packet h)
  have := renderGate_fee (profile_render h)
  rw [profileGate,List.length_append,List.length_append,profileFee]
  omega

theorem profileGate_run (h : ProfileArea N a b c k) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (profileRoom k)) :
    ∃ y, run (profileGate h) (ket s) = ket y ∧ Toggled b (Rendered (packet h.1 x)) (observe s) (observe y) := by
  have hp := profile_room k
  exact reclaim_rows (P:=fun v => WordsAt v a x) (x:=packet h.1 x)
    (F:=packetGate (profile_packet h)) (G:=renderGate (profile_render h))
    (fun _ _ hh he => keeps_words hh he (Or.inl h.2.2.1))
    (fun _ _ hh he => keeps_words hh he h.2.1)
    h.2.2.2.1 s hx (blank_weaken hz ((Nat.le_add_right _ _).trans hp.1))
    (blank_slice hz hp.1) (blank_slice hz hp.2.le)
    (fun y hy hh => packetGate_run (profile_packet h) y hy hh)
    (fun y hy hh => renderGate_run h.1 (profile_render h) y hy hh)

variable {W A B C L : ℕ → ℕ}
theorem profileGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, ProfileArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => profileGate (h q)) := by
  have ht := nplus hc (packetSpan_fast.comp hl)
  have hu := packetGate_print hw ha hc ht hl (fun q => profile_packet (h q))
  have hv := renderGate_print hw hc hb ht hl (fun q => profile_render (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Gather
section

/-! # Use explicit quotient and remainder in place of a noncomputable representative of a clipped cell -/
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

open SmallValid (chunks spanSize blocks)
open LabelConversion (digits Index expand)
open SparseLookup (Arr Table)
open SmallRows (Profile answer query group gather reports Chunks)
open NandCompiler (ket)
variable {w a b c : ℕ}

theorem same_answer {x : Table w k} {q z : Arr w m} {i j : Fin m} (h : q i = z j) :
    answer x q i = answer x z j := by
  by_cases hf : (SmallValid.fetch x q i).1 = true
  · simp only [answer,SmallValid.fetch_eq h hf]
  · have hh : (SmallValid.fetch x z j).1 ≠ true := by
      intro ht
      exact hf ((SmallValid.fetch_hit _ _ _).mpr (by rw [h];exact (SmallValid.fetch_hit _ _ _).mp ht))
    simp only [answer,if_neg hf,if_neg hh]

theorem same_query (hk : 0 < k) (x : Table w k) {q z : Arr w m} {i j : Fin m} (h : q i = z j) :
    query hk q x i = query hk z x j := by
  have hu : (fun a => reports hk x q a i) = (fun a => reports hk x z a j) :=
    funext fun a => same_answer (x:=x ∘ chunks hk a) h
  unfold SmallRows.query SmallRows.aggregate
  rw [hu]

def rowPart (_hk : 0 < k) (i : Fin k) : Fin (blocks k) :=
  ⟨i.val/spanSize k,(Nat.div_lt_iff_lt_mul (SmallValid.span_pos k)).mpr
    (i.isLt.trans_le (SmallValid.fits k))⟩
def rowCell (i : Fin k) : Fin (spanSize k) := ⟨i.val%spanSize k,Nat.mod_lt _ (SmallValid.span_pos k)⟩

theorem explicit_cell (hk : 0 < k) (i : Fin k) :
    chunks hk (rowPart hk i) (rowCell i) = i := by
  apply Fin.ext
  change min (i.val%spanSize k+spanSize k*(i.val/spanSize k)) (k-1) = i.val
  rw [Nat.mod_add_div,min_eq_left (by omega)]

def grouped (hk : 0 < k) (x : Table (digits k) k) : Chunks k :=
  fun a => query hk (group hk a) x

theorem explicit_gather (hk : 0 < k) (x : Table (digits k) k) (i : Fin k) :
    gather hk (grouped hk x) i = grouped hk x (rowPart hk i) (rowCell i) := by
  apply same_query
  rw [group,group,SmallRows.locate_eq,explicit_cell]

def groupSpan (k : ℕ) := inputSpan (blocks k) (spanSize k) (digits k)
def gatherBank (k i : ℕ) :=
  wordAt ((i/spanSize k)*(spanSize k*digits k)) (digits k) (i%spanSize k)

theorem gather_ready (hk : 0 < k) : Available (groupSpan k) k (digits k) (gatherBank k) := by
  intro i hi
  exact valueColumn_ready (blocks k) (rowCell ⟨i,hi⟩) _ (rowPart hk ⟨i,hi⟩).isLt

def gatherGate (hk : 0 < k) (h : Windows N a (groupSpan k) b (profileSpan k) c 0) :=
  sendWords h (gather_ready hk)

theorem gatherGate_run (hk : 0 < k) (h : Windows N a (groupSpan k) b (profileSpan k) c 0)
    (s : Bits N) {x : Table (digits k) k} (hx : MatrixAt (observe s) a (grouped hk x)) :
    ∃ y, run (gatherGate hk h) (ket s) = ket y ∧
      Toggled b (gather hk (grouped hk x)) (observe s) (observe y) := by
  apply sendWords_run
  intro i j hj
  rw [explicit_gather]
  have ht := hx (rowPart hk i) (rowCell i) j hj
  simpa only [rowPart,rowCell,gatherBank,wordAt,Nat.add_assoc] using ht

theorem groupSpan_fast : Fast groupSpan := inputSpan_fast blocks_fast span_fast digit_function_fast
theorem gatherBank_fast {l : ℕ → ℕ} (hl : Fast l) :
    BinaryBank (fun q => gatherBank (l q)) := by
  intro i hi j hj
  have hs := span_fast.comp hl
  have hd := digit_function_fast.comp hl
  exact wordAt_fast (nprod (TMDiv.nat_div.comp (hi.pair hs)) (nprod hs hd)) hd
    (TMDiv.nat_mod.comp (hi.pair hs)) hj

variable {W A B C L : ℕ → ℕ}
theorem gatherGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, Windows (W q) (A q) (groupSpan (L q)) (B q) (profileSpan (L q)) (C q) 0) :
    Uniform parameters W (fun q => gatherGate (hk q) (h q)) :=
  sendWords_print hw ha hb hc (groupSpan_fast.comp hl) hl (digit_function_fast.comp hl)
    h (fun q => gather_ready (hk q)) (gatherBank_fast (hl.comp TMPair.unpair.fst))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Groups
section

/-! # All row-length queries share one reusable lookup area -/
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

open NandCompiler (ket)
open SmallValid (blocks spanSize)
open LabelConversion (digits)
open SmallRows (scratch)
open SparseLookup (Table)
variable {a b c : ℕ}

def groupRoom (k : ℕ) := scratch k (digits k) (spanSize k)
def groupFee (k : ℕ) := blocks k*SmallRows.price k (digits k) (spanSize k)
def groupDest (b k j : ℕ) := b+cappedRow k j*(spanSize k*digits k)
def GroupArea (N a b c k : ℕ) := 0 < k ∧ a+rowDest k ≤ b ∧ b+groupSpan k ≤ c ∧
  c+groupRoom k ≤ N ∧ 3 ≤ N

theorem group_window (h : GroupArea N a b c k) (j : ℕ) :
    QueryArea N a (groupDest b k j) c k (digits k) (spanSize k) := by
  obtain ⟨hk,ha,hb,hc,hN⟩ := h
  have hh := row_room (b:=b) (w:=spanSize k*digits k) hb (⟨_,capped_lt k j⟩ : Fin (blocks k))
  exact ⟨hk,SmallValid.span_pos k,digits_pos hk,keyBound hk false,
    Or.inl (ha.trans (Nat.le_add_right _ _)),
    ha.trans ((Nat.le_add_right _ _).trans hb),hh,hc,hN⟩

def groupStep (h : GroupArea N a b c k) (j : ℕ) :=
  chunkQuery (group_window h j) (keyNumbers false k j)
def groupGate (h : GroupArea N a b c k) := rowRange (groupStep h) (blocks k)

theorem groupGate_run (h : GroupArea N a b c k) (s : Bits N) {x : Table (digits k) k}
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (groupRoom k)) :
    ∃ y, run (groupGate h) (ket s) = ket y ∧
      RowChanges b (blocks k) (grouped h.1 x) (observe s) (observe y) := by
  apply rowRange_run (U:=groupStep h) s _ _ le_rfl
  intro j y hy
  have ht := row_room (w:=spanSize k*digits k) h.2.2.1 j
  have hx' := keeps_table hy h.2.1 hx
  have hz' := keeps_blank hy ((Nat.le_add_right _ _).trans ht) hz
  obtain ⟨z,hz₁,hz₂⟩ := chunkQuery_run (group_window h j.val) (keys_at h.1 j.val false) y hx' hz'
  refine ⟨z,hz₁,?_⟩
  have he : (⟨cappedRow k j.val,capped_lt k j.val⟩ : Fin (blocks k)) = j :=
    Fin.ext (capped_eq j.isLt)
  change Toggled (groupDest b k j.val) (SmallRows.query h.1 (keyList h.1 j.val false) x) (observe y) (observe z) at hz₂
  rw [keyList,he,groupDest,capped_eq j.isLt] at hz₂
  exact hz₂

theorem groupGate_fee (h : GroupArea N a b c k) : (groupGate h).length ≤ groupFee k :=
  rowRange_fee (k:=blocks k) (U:=groupStep h)
    (fun j => query_fee (group_window h j.val) (keyNumbers false k j.val)) _ le_rfl

theorem groupGate_length (h : GroupArea N a b c k) :
    blocks k ≤ (groupGate h).length := by
  have hh (j : ℕ) : 0 < (groupStep h j).length := by
    have ht := (chunk_range_fee (group_window h j) (keyNumbers false k j) (blocks k)).1
    rw [groupStep,chunkQuery,List.length_append,List.length_append,firstGates]
    have := SmallValid.blocks_pos k
    omega
  have hl (r : ℕ) : r ≤ (rowRange (groupStep h) r).length := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      unfold rowRange at *
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
      exact Nat.add_le_add ih (hh r)
  exact hl _

theorem groupRoom_fast : Fast groupRoom := scratch_fast span_fast
variable {W A B C L : ℕ → ℕ}
theorem groupDest_fast {J : ℕ → ℕ} (hb : Fast B) (hl : Fast L) (hj : Fast J) :
    Fast (fun q => groupDest (B q) (L q) (J q)) :=
  nplus hb (nprod (min_binary hj (subCols_fast.comp hl))
    (nprod (span_fast.comp hl) (digit_function_fast.comp hl)))

theorem groupStep_print {J : ℕ → ℕ} (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hj : Fast J) (h : ∀ q, GroupArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => groupStep (h q) (J q)) :=
  query_print (Q:=fun q => keyNumbers false (L q) (J q))
    hw ha (groupDest_fast hb hl hj) hc hl (span_fast.comp hl) (digit_function_fast.comp hl)
    (keyNumbers_fast false hl hj) (fun q => group_window (h q) (J q))

theorem groupGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (h : ∀ q, GroupArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => groupGate (h q)) := by
  apply uniform_range (fun q => groupStep (h q)) hw (blocks_fast.comp hl) (fun q => groupGate_length (h q))
  have hu := TMPair.unpair.fst
  exact groupStep_print (hw.comp hu) (ha.comp hu) (hb.comp hu) (hc.comp hu)
    (hl.comp hu) TMPair.unpair.snd (fun q => h q.unpair.1)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Lengths
section

/-! # Reversible generation of the row-length vector from its row and column records -/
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

open NandCompiler (ket)
open SparseLookup (Table)
open LabelConversion (digits)
open SmallRows (gather)
variable {a b c : ℕ}

def lengthRoom (k : ℕ) := groupSpan k+groupRoom k
def lengthFee (k : ℕ) := 2*groupFee k+profileSpan k
def LengthArea (N a b c k : ℕ) := 0 < k ∧ (a+rowDest k ≤ b ∨ b+profileSpan k ≤ a) ∧
  a+rowDest k ≤ c ∧ b+profileSpan k ≤ c ∧ c+lengthRoom k ≤ N ∧ 3 ≤ N

theorem length_groups (h : LengthArea N a b c k) :
    GroupArea N a c (c+groupSpan k) k :=
  ⟨h.1,h.2.2.1,le_rfl,(Nat.add_assoc _ _ _).trans_le h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem length_gather (h : LengthArea N a b c k) :
    Windows N c (groupSpan k) b (profileSpan k) (c+groupSpan k) 0 := by
  have ht : 0 < groupRoom k := by
    unfold groupRoom SmallRows.scratch SmallRows.firstPass
    positivity
  refine ⟨Nat.mul_pos h.1 (digits_pos h.1),Or.inr h.2.2.2.1,le_rfl,
    h.2.2.2.1.trans (Nat.le_add_right _ _),?_,h.2.2.2.2.2⟩
  have hp := h.2.2.2.2.1
  unfold lengthRoom at hp
  omega

def lengthGate (h : LengthArea N a b c k) :=
  groupGate (length_groups h) ++ gatherGate h.1 (length_gather h) ++ groupGate (length_groups h)

theorem lengthGate_run (h : LengthArea N a b c k) (s : Bits N) {x : Table (digits k) k}
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (lengthRoom k)) :
    ∃ y, run (lengthGate h) (ket s) = ket y ∧
      Toggled b (gather h.1 (grouped h.1 x)) (observe s) (observe y) := by
  have hp : ∀ v y, TableAt v a x → Keeps b (profileSpan k) v y → TableAt y a x :=
    fun _ _ ht hu => table_pair.mp (keeps_words (table_pair.mpr ht) hu h.2.1)
  exact reclaim_rows (P:=fun v => TableAt v a x) (x:=grouped h.1 x)
    (F:=groupGate (length_groups h)) (G:=gatherGate h.1 (length_gather h)) (u:=0)
    (fun _ _ ht hu => keeps_table hu h.2.2.1 ht) hp h.2.2.2.1 s hx
    (blank_weaken hz (Nat.le_add_right _ _)) (blank_slice hz le_rfl)
    (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    (fun y hy hh => groupGate_run (length_groups h) y hy hh)
    (fun y hy _ => gatherGate_run h.1 (length_gather h) y hy)

theorem lengthGate_fee (h : LengthArea N a b c k) :
    (lengthGate h).length ≤ lengthFee k := by
  have hv := groupGate_fee (length_groups h)
  have hu : (gatherGate h.1 (length_gather h)).length = profileSpan k :=
    sendWords_fee _ _
  rw [lengthGate,List.length_append,List.length_append,hu,lengthFee]
  omega

variable {W A B C L : ℕ → ℕ}
theorem lengthGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (h : ∀ q, LengthArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => lengthGate (h q)) := by
  have ht := nplus hc (groupSpan_fast.comp hl)
  have hg := groupGate_print hw ha hc ht hl (fun q => length_groups (h q))
  have hh := gatherGate_print hw hc hb ht hl (fun q => (h q).1) (fun q => length_gather (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hg hh) hg

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Words
section

/-! # Read both raw coordinates and extend them by zeros to the diagram index width -/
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

open SmallValid (bits Path)
open LabelConversion (digits Index expand idx_val)
open SparseLookup (Arr)
variable {v : ℕ → Bool} {p : Path k} {X : ℕ → ℕ} {z : ℕ}

def pathSpan (k : ℕ) := k*rawStride k
def pathWords (p : Path k) : Arr (rawStride k) k := fun i =>
  ⟨field (bits k) (p.data i).2.val (p.data i).1.val,
    field_bound ((p.data i).2.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) k))
      ((p.data i).1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) k))⟩

def widenWord (z k : ℕ) (X : ℕ → ℕ) := joinAt (bits k) X (fixedWord z 0)

theorem widenWord_safe (k : ℕ) (hx : Accepts z (bits k) X) :
    Accepts (z+2) (digits k) (widenWord z k X) := by
  intro i hi
  rw [widenWord,joinAt]
  split
  · exact (hx i ‹_›).trans_le (Nat.le_add_right _ _)
  · exact fixedWord_safe z 0 (i-bits k+1) _ (Nat.lt_succ_self _)

theorem widenWord_read (x : Fin k) (hz : FixedPair v z) (hx : Encodes v (bits k) X x.val) :
    Encodes v (digits k) (widenWord z k X) (expand x).val := by
  intro i hi
  rw [expand,idx_val x.isLt.le,widenWord,joinAt]
  split
  · exact hx i ‹_›
  · rename_i he
    have hh : x.val < 2^i := x.isLt.trans_le
      ((Nat.le_pow_clog (by decide : 1 < 2) k).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt he)))
    rw [Nat.testBit_lt_two_pow hh,fixedWord,bitAddr_run hz]
    exact Nat.testBit_lt_two_pow (Nat.two_pow_pos _)

def firstCoord (k i : ℕ) := widenWord (pathSpan k) k (wordAt 0 (rawStride k) i)
def otherCoord (k i : ℕ) := widenWord (pathSpan k) k (beyond (bits k) (wordAt 0 (rawStride k) i))

theorem coord_before (i : Fin k) :
    Accepts (pathSpan k+2) (digits k) (firstCoord k i.val) ∧
    Accepts (pathSpan k+2) (digits k) (otherCoord k i.val) := by
  have ht := wordAt_before 0 k (rawStride k) _ i.isLt
  rw [Nat.zero_add] at ht
  exact ⟨widenWord_safe k (split_safe ht).1,widenWord_safe k (split_safe ht).2⟩

theorem coord_read (hp : WordsAt v 0 (pathWords p)) (hz : FixedPair v (pathSpan k)) (i : Fin k) :
    Encodes v (digits k) (firstCoord k i.val) (expand (p.data i).1).val ∧
    Encodes v (digits k) (otherCoord k i.val) (expand (p.data i).2).val := by
  have hy : (p.data i).1.val < 2^bits k :=
    (p.data i).1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) k)
  have ht := split_value (x:=(p.data i).2.val) (d:=bits k) hy (hp i)
  exact ⟨widenWord_read _ hz ht.1,widenWord_read _ hz ht.2⟩

variable {l : ℕ → ℕ} {B : ℕ → DataBank}
theorem pathSpan_fast : Fast pathSpan := path_width_fast
theorem widenWord_fast (hl : Fast l) (hb : BinaryBank B) :
    BinaryBank (fun q i => widenWord (pathSpan (l q)) (l q) (B q i)) :=
  fun {_} hi {_} hj => joinAt_fast (index_fast.comp hl) (hb hi)
    (fixedWord_fast (pathSpan_fast.comp hl) (fast_const 0)) hj

theorem firstCoord_fast (hl : Fast l) : BinaryBank (fun q => firstCoord (l q)) :=
  fun {_} hi {_} hj => widenWord_fast hl
    (wordAt_fast (fast_const 0) (rawStride_fast.comp hl)) hi hj

theorem otherCoord_fast (hl : Fast l) : BinaryBank (fun q => otherCoord (l q)) :=
  fun {_} hi {_} hj => widenWord_fast hl
    (placeBank_fast (index_fast.comp hl) (wordAt_fast (fast_const 0) (rawStride_fast.comp hl))) hi hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Record
section

/-! # The table of row and successor-column records is printed directly from the path bits -/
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

open SmallValid (Path)
open LabelConversion (digits Index expand idx idx_val)
open SmallRows (records recordPrice)
open NandCompiler (ket)
variable {p : Path k} {v : ℕ → Bool} {a b c : ℕ}

def cellStart (k i : ℕ) := pathSpan k+2+incrementCost (digits k)*i
def cellRows (k : ℕ) := concatAt 2 firstPair
  (tile (incrementCost (digits k)) (fun i => incrementRows (cellStart k i) (otherCoord k i)))
def cellCost (k : ℕ) := 2+incrementCost (digits k)*k
def cellBankAt (k i : ℕ) :=
  joinAt (digits k) (firstCoord k i) (incrementAddr (cellStart k i))

theorem cellRows_safe (k : ℕ) : Live (pathSpan k) (cellCost k) (cellRows k) :=
  concat_safe (firstPair_safe _)
    (tile_safe fun i hi => increment_safe ((coord_before ⟨i,hi⟩).2.weaken (Nat.le_add_right _ _)))

theorem cellBankAt_ready (k : ℕ) :
    Available (pathSpan k+cellCost k) k (digits k+digits k) (cellBankAt k) := by
  intro i hi
  rw [cellCost,← Nat.add_assoc]
  apply join_safe ((coord_before ⟨i,hi⟩).1.weaken (Nat.le_add_right _ _))
  refine (increment_before _ _).weaken ?_
  rw [cellStart,Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem successor_entry (x : Fin k) :
    (SmallValid.incr (expand x)).val = (idx k (x.val+1)).val := by
  rw [SmallValid.incr,expand]
  simp only [idx_val x.isLt.le]
  rfl

theorem cellRows_action (hp : WordsAt v 0 (pathWords p))
    (h : Runs (pathSpan k) (cellCost k) (cellRows k) v) (i : Fin k) :
    Encodes v (digits k+digits k) (cellBankAt k i.val) (pairArray (records p) i).val := by
  obtain ⟨hz,he⟩ := concat_run h
  obtain ⟨ha,hb⟩ := coord_read hp (firstPair_run hz) i
  have hr := increment_action (r:=expand (p.data i).2) hb (tile_run he _ i.isLt)
  rw [successor_entry] at hr
  exact join_value (expand (p.data i).1).isLt ha hr

theorem cellCost_bound (hk : 0 < k) : cellCost k < 16*recordPrice k := by
  unfold cellCost incrementCost recordPrice
  ring_nf
  omega

def recordGate (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k)) :=
  windowEmit h (cellRows_safe k) (interleave_safe (cellBankAt_ready k))

theorem recordGate_fee (hk : 0 < k)
    (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k)) :
    (recordGate h).length ≤ 192*recordPrice k+rowDest k := by
  have := cellCost_bound hk
  refine (window_cost h (cellRows_safe k) (interleave_safe (cellBankAt_ready k))).2.trans ?_
  omega

theorem recordGate_run (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k))
    (s : Bits N) (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (cellCost k)) :
    ∃ y, run (recordGate h) (ket s) = ket y ∧
      Toggled b (pairArray (records p)) (observe s) (observe y) :=
  window_words h (cellRows_safe k) (cellBankAt_ready k) s hz
    (fun _ hv hr => cellRows_action (words_shift hp hv) hr)

variable {W A B C L I : ℕ → ℕ}

theorem cellCost_fast : Fast cellCost :=
  nplus (fast_const 2) (nprod (incrementCost_fast digit_function_fast) (fast_id (α:=ℕ)))
theorem cellStart_fast (hl : Fast L) (hi : Fast I) :
    Fast (fun q => cellStart (L q) (I q)) :=
  nplus (nplus (pathSpan_fast.comp hl) (fast_const 2))
    (nprod (incrementCost_fast (digit_function_fast.comp hl)) hi)
theorem cellRows_fast (hl : Fast L) : TableRows (fun q => cellRows (L q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (incrementCost_fast (digit_function_fast.comp hl)) hj
  intro a b ha hb
  exact incrementRows_fast (cellStart_fast hl ha) (otherCoord_fast hl ha) hb
theorem cellBankAt_fast (hl : Fast L) : BinaryBank (fun q => cellBankAt (L q)) :=
  fun {_} hi {_} hj => joinAt_fast (digit_function_fast.comp hl) (firstCoord_fast hl hi)
    (incrementAddr_fast (cellStart_fast hl hi)) hj

theorem recordGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, Windows (W q) (A q) (pathSpan (L q)) (B q) (rowDest (L q)) (C q) (cellCost (L q))) :
    Uniform parameters W (fun q => recordGate (h q)) := by
  have hi := hl.comp TMPair.unpair.fst
  have hd := digit_function_fast.comp hi
  have hu := interleave_index (M:=fun q => rowDest (L q)) (D:=fun q => digits (L q)+digits (L q))
    (G:=fun q => cellBankAt (L q)) (rowDest_fast.comp hl) (nplus hd hd) (cellBankAt_fast hi)
  exact window_print (R:=fun q => cellRows (L q))
    (O:=fun q => interleave (digits (L q)+digits (L q)) (cellBankAt (L q)))
    hw ha (pathSpan_fast.comp hl) hb (rowDest_fast.comp hl) hc (cellCost_fast.comp hl)
    (cellRows_fast hi TMPair.unpair.snd) hu h (fun q => cellRows_safe (L q))
    (fun q => interleave_safe (cellBankAt_ready (L q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Height
section

/-! # A binary generator for every row length, including missing rows and repeated clipped addresses -/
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

open NandCompiler (ket)
open SmallValid (Path)
open SmallRows (rowRoom rowPrice lengthsOf)
variable {a b c : ℕ}

def HeightArea (N a b c k : ℕ) := 0 < k ∧
  (a+pathSpan k ≤ b ∨ b+profileSpan k ≤ a) ∧ a+pathSpan k ≤ c ∧ b+profileSpan k ≤ c ∧
  c+rowRoom k ≤ N ∧ 3 ≤ N

theorem width_chunks (k : ℕ) : BitCircuit.width (SmallRows.Chunks k) = groupSpan k := by
  simp only [SmallRows.Chunks,SparseLookup.Arr,BitCircuit.width_function,Fintype.card_fin,
    SortedJoin.width_word]
  rfl

theorem width_profile (k : ℕ) : BitCircuit.width (SmallRows.Profile k) = profileSpan k := by
  simp only [SmallRows.Profile,LabelConversion.Index,BitCircuit.width_function,Fintype.card_fin,
    SortedJoin.width_word]
  rfl

theorem height_room (hk : 0 < k) : rowDest k+cellCost k < rowRoom k ∧
    rowDest k+lengthRoom k ≤ rowRoom k := by
  have := cellCost_bound hk
  rw [rowRoom,width_table,width_chunks,lengthRoom,groupRoom]
  omega

theorem height_record (h : HeightArea N a b c k) :
    Windows N a (pathSpan k) c (rowDest k) (c+rowDest k) (cellCost k) := by
  refine ⟨Nat.mul_pos h.1 (Nat.add_pos_left (digits_pos h.1) _),Or.inl h.2.2.1,
    h.2.2.1.trans (Nat.le_add_right _ _),le_rfl,?_,h.2.2.2.2.2⟩
  rw [Nat.add_assoc]
  exact (Nat.add_lt_add_left (height_room h.1).1 c).trans_le h.2.2.2.2.1

theorem height_length (h : HeightArea N a b c k) :
    LengthArea N c b (c+rowDest k) k :=
  ⟨h.1,Or.inr h.2.2.2.1,le_rfl,h.2.2.2.1.trans (Nat.le_add_right _ _),
    (Nat.add_assoc _ _ _).trans_le
      ((Nat.add_le_add_left (height_room h.1).2 c).trans h.2.2.2.2.1),h.2.2.2.2.2⟩

def heightGate (h : HeightArea N a b c k) :=
  recordGate (height_record h) ++ lengthGate (height_length h) ++ recordGate (height_record h)

theorem heightGate_fee (h : HeightArea N a b c k) : (heightGate h).length ≤ rowPrice k := by
  have ht := recordGate_fee h.1 (height_record h)
  have hv := lengthGate_fee (height_length h)
  unfold lengthFee groupFee at hv
  rw [heightGate,List.length_append,List.length_append,rowPrice,width_table,width_profile]
  omega

theorem heightGate_run (h : HeightArea N a b c k) (s : Bits N)
    {p : Path k} (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (rowRoom k)) :
    ∃ y, run (heightGate h) (ket s) = ket y ∧ Toggled b (lengthsOf h.1 p) (observe s) (observe y) := by
  have hr := height_room h.1
  exact reclaim (x:=pairArray (SmallRows.records p)) (F:=recordGate (height_record h))
    (G:=lengthGate (height_length h)) h.2.2.1 h.2.2.2.1 h.2.1 s hp
    (blank_weaken hz ((Nat.le_add_right _ _).trans hr.1.le)) (blank_slice hz hr.1.le) (blank_slice hz hr.2)
    (fun y hy hh => recordGate_run (height_record h) y hy hh)
    (fun y hy hh => lengthGate_run (height_length h) y (table_pair.mp hy) hh)

variable {W A B C L : ℕ → ℕ}
theorem heightGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, HeightArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => heightGate (h q)) := by
  have ht := nplus hc (rowDest_fast.comp hl)
  have hu := recordGate_print hw ha hc ht hl (fun q => height_record (h q))
  have hv := lengthGate_print hw hc hb ht hl (fun q => height_length (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Diagram
section

/-! # The complete addressed row-diagram computation and its original price and workspace bounds -/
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

open NandCompiler (ket)
open SmallValid (Path)
open SmallRows (diagramRoom diagramPrice rowRoom lengthsOf packet)
open LabelConversion (digits)
open SmallCornersBits (cap)
open BitCircuit (width)
variable {a b c : ℕ}

def DiagramArea (N a b c k : ℕ) := 0 < k ∧
  (a+pathSpan k ≤ b ∨ b+renderSpan k ≤ a) ∧ a+pathSpan k ≤ c ∧ b+renderSpan k ≤ c ∧
  c+diagramRoom k ≤ N ∧ 3 ≤ N

theorem width_render (k : ℕ) : dataWidth k = renderSpan k := by
  simp only [dataWidth,SmallCornersBits.Data,SmallCornersBits.Line,SmallCornersBits.Item,
    BitCircuit.width_product,BitCircuit.width_function,Fintype.card_fin,renderSpan,renderCount,Nat.add_mul]
  rfl

theorem width_fields (k : ℕ) :
    width (SparseLookup.Arr (digits k) (cap k)) = fieldSpan k := by
  simp only [SparseLookup.Arr,BitCircuit.width_function,Fintype.card_fin,SortedJoin.width_word]
  rfl

theorem width_packet (k : ℕ) : width (SmallRows.Bundle k) = packetSpan k := by
  rw [BitCircuit.width_function,Fintype.card_fin,width_fields]
  rfl

theorem diagram_room (k : ℕ) : profileSpan k+rowRoom k ≤ diagramRoom k ∧
    profileSpan k+profileRoom k ≤ diagramRoom k := by
  rw [diagramRoom,width_profile,width_packet,profileRoom]
  omega

theorem diagram_height (h : DiagramArea N a b c k) :
    HeightArea N a c (c+profileSpan k) k :=
  ⟨h.1,Or.inl h.2.2.1,h.2.2.1.trans (Nat.le_add_right _ _),le_rfl,
    (Nat.add_assoc _ _ _).trans_le
      ((Nat.add_le_add_left (diagram_room k).1 c).trans h.2.2.2.2.1),h.2.2.2.2.2⟩
theorem diagram_profile (h : DiagramArea N a b c k) :
    ProfileArea N c b (c+profileSpan k) k :=
  ⟨h.1,Or.inr h.2.2.2.1,le_rfl,h.2.2.2.1.trans (Nat.le_add_right _ _),
    (Nat.add_assoc _ _ _).trans_le
      ((Nat.add_le_add_left (diagram_room k).2 c).trans h.2.2.2.2.1),h.2.2.2.2.2⟩

def diagramGate (h : DiagramArea N a b c k) :=
  heightGate (diagram_height h) ++ profileGate (diagram_profile h) ++ heightGate (diagram_height h)

theorem diagramGate_fee (h : DiagramArea N a b c k) : (diagramGate h).length ≤ diagramPrice k := by
  have hh := heightGate_fee (diagram_height h)
  have ht := profileGate_fee (diagram_profile h)
  unfold profileFee at ht
  have hd : width (SmallCornersBits.Data k) = renderSpan k := width_render k
  rw [diagramGate,List.length_append,List.length_append,diagramPrice,width_fields,hd]
  omega

theorem diagramGate_run (h : DiagramArea N a b c k) (s : Bits N)
    {p : Path k} (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (diagramRoom k)) :
    ∃ y, run (diagramGate h) (ket s) = ket y ∧
      Toggled b (Rendered (packet h.1 (lengthsOf h.1 p))) (observe s) (observe y) :=
  reclaim (x:=lengthsOf h.1 p) (F:=heightGate (diagram_height h)) (G:=profileGate (diagram_profile h))
    h.2.2.1 h.2.2.2.1 h.2.1 s hp
    (blank_weaken hz ((Nat.le_add_right _ _).trans (diagram_room k).1))
    (blank_slice hz (diagram_room k).1) (blank_slice hz (diagram_room k).2)
    (fun y hy hh => heightGate_run (diagram_height h) y hy hh)
    (fun y hy hh => profileGate_run (diagram_profile h) y hy hh)

variable {W A B C L : ℕ → ℕ}
theorem diagramGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, DiagramArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => diagramGate (h q)) := by
  have ht := nplus hc (profileSpan_fast.comp hl)
  have hu := heightGate_print hw ha hc ht hl (fun q => diagram_height (h q))
  have hv := profileGate_print hw hc hb ht hl (fun q => diagram_profile (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codes
section

/-! # Deterministic packed bit order for both the input path and the corner book -/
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

open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (Path bits)
open SmallCornersBits (Item cap)
open SparseLookup (Arr)
variable {A B : Type} [Encoding A] [Encoding B] {a : ℕ} {v : ℕ → Bool}

def AtBits (v : ℕ → Bool) (a : ℕ) (x : Bits n) := ∀ i : Fin n, v (a+i.val) = x i
def Numbered (x : A) (n : ℕ) := ∀ i : Fin (width A), code x i = n.testBit i.val

theorem fin_numbered (x : Fin n) : Numbered x x.val := by
  intro i
  rw [LabelConversion.code_fin]
  rfl

theorem bool_numbered (x : Bool) : Numbered x x.toNat := by
  intro i
  have ht : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt))
  rw [ht]
  change x = x.toNat.testBit 0
  cases x <;> rfl

theorem pair_numbered {x : A} {y : B} {u₀ t₀ : ℕ}
    (hx : Numbered x u₀) (hy : Numbered y t₀) (hu : u₀ < 2^width A) :
    Numbered (x,y) (field (width A) t₀ u₀) := by
  intro i
  rw [LabelConversion.code_pair,field_bits hu]
  cases i using Fin.addCases with
  | left j =>
    rw [SchurCode.join_left,hx,Fin.val_castAdd,if_pos j.isLt]
  | right j =>
    rw [SchurCode.join_right,hy,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

theorem packed_read {x : Packed n A} {y : Arr (width A) n}
    (hy : ∀ i, Numbered (x.data i) (y i).val) :
    AtBits v a (code x) ↔ WordsAt v a y := by
  have hc (i : Fin n) (j : Fin (width A)) :
      code x (finProdFinEquiv (i,j)) = (y i).val.testBit j.val :=
    (SchurCode.pack_bit (fun i => code (x.data i)) i j).trans (hy i j)
  have hv (i : Fin n) (j : Fin (width A)) :
      a+(finProdFinEquiv (i,j)).val = wordAt a (width A) i.val j.val := by
    change a+(j.val+width A*i.val) = a+width A*i.val+j.val
    omega
  constructor
  · intro h i j hj
    exact (congrArg v (hv i ⟨j,hj⟩)).symm.trans
      ((h (finProdFinEquiv (i,⟨j,hj⟩))).trans (hc i ⟨j,hj⟩))
  · intro h i
    obtain ⟨⟨r,s⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [hv,hc,h _ _ s.isLt]

theorem path_read (p : Path k) : AtBits v a (code p) ↔ WordsAt v a (pathWords p) :=
  packed_read (x:=p) (y:=pathWords p) fun i =>
    pair_numbered (fin_numbered (p.data i).1) (fin_numbered (p.data i).2)
      ((p.data i).1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem item_numbered (x : Item k) : Numbered x (itemNumber x) :=
  pair_numbered (bool_numbered x.1)
    (pair_numbered (fin_numbered x.2.1) (fin_numbered x.2.2) (narrow_bound x.2.1))
    (by cases x.1 <;> decide)

abbrev PackedBook (k : ℕ) := Packed (cap k+cap k) (Item k)
def asBook (y : SmallCornersBits.Data k) : PackedBook k := ⟨cornerRecords y⟩
def asLines (x : PackedBook k) : SmallCornersBits.Data k :=
  (fun i => x.data (i.castAdd (cap k)),fun i => x.data (Fin.natAdd (cap k) i))

theorem book_left (y : SmallCornersBits.Data k) : asLines (asBook y) = y := by
  simp only [asLines,asBook,cornerRecords,Fin.append_left,Fin.append_right]
theorem book_right (x : PackedBook k) : asBook (asLines x) = x := by
  rcases x with ⟨f⟩
  apply congrArg Packed.mk
  funext i
  cases i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right i => exact Fin.append_right _ _ i

def bookEquiv (k : ℕ) : SmallCornersBits.Data k ≃ PackedBook k :=
  ⟨asBook,asLines,book_left,book_right⟩

theorem packed_book_read (p : SmallRows.Bundle k) :
    AtBits v a (code (asBook (SmallRows.render p))) ↔ WordsAt v a (Rendered p) :=
  packed_read (x:=asBook (SmallRows.render p)) (y:=Rendered p) (fun i => item_numbered _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Load
section

/-! # Relating absolute circuit intervals to the model's clean ket convention -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code Encoding)
variable {a b : ℕ} {x : Bits n} {y : Bits m} {v u₀ : ℕ → Bool}

theorem at_join : AtBits v a (join x y) ↔ AtBits v a x ∧ AtBits v (a+n) y := by
  constructor
  · intro h
    constructor
    · exact fun i => (h (left _ _ i)).trans (join_left x y i)
    · intro i
      rw [Nat.add_assoc]
      exact (h (right _ _ i)).trans (join_right x y i)
  · rintro ⟨hx,hy⟩ i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
    cases j with
    | inl i => exact (hx i).trans (join_left x y i).symm
    | inr i =>
      have hh := hy i
      rw [Nat.add_assoc] at hh
      exact hh.trans (join_right x y i).symm

theorem at_pair {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B} :
    AtBits v a (code (x,y)) ↔ AtBits v a (code x) ∧ AtBits v (a+BitCircuit.width A) (code y) := by
  rw [LabelConversion.code_pair]
  constructor
  · intro h
    constructor
    · exact fun i => (h (Fin.castAdd _ i)).trans (SchurCode.join_left _ _ i)
    · intro i
      rw [Nat.add_assoc]
      exact (h (Fin.natAdd _ i)).trans (SchurCode.join_right _ _ i)
  · rintro ⟨hx,hy⟩ i
    cases i using Fin.addCases with
    | left i => exact (hx i).trans (SchurCode.join_left _ _ i).symm
    | right i =>
      have hh := hy i
      rw [Nat.add_assoc] at hh
      exact hh.trans (SchurCode.join_right _ _ i).symm

theorem at_zero : AtBits v a (zeros n) ↔ Blank v a n :=
  ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.isLt⟩

theorem read_all (x : Bits n) : AtBits (observe x) 0 x := by
  intro i
  rw [Nat.zero_add,observe_at]

theorem read_ext {x y : Bits n} (h : AtBits (observe x) 0 y) : x = y := by
  funext i
  have ht := h i
  rwa [Nat.zero_add,observe_at] at ht

theorem at_preserved (hx : AtBits v a x) (h : Keeps b t v u₀)
    (ha : a+n ≤ b ∨ b+t ≤ a) : AtBits u₀ a x := by
  intro i
  exact (h _ (by omega)).trans (hx i)

theorem all_input (x : Bits n) :
    AtBits (observe (join x (zeros (m+t)))) 0 x ∧
      Blank (observe (join x (zeros (m+t)))) n m ∧
      Blank (observe (join x (zeros (m+t)))) (n+m) t := by
  obtain ⟨hx,hz⟩ := at_join.mp (read_all (join x (zeros (m+t))))
  rw [Nat.zero_add,at_zero] at hz
  exact ⟨hx,blank_weaken hz (Nat.le_add_right _ _),blank_slice hz le_rfl⟩

theorem all_output {s : Bits (n+(m+t))} (h : Keeps n m (observe (join x (zeros (m+t)))) (observe s))
    (hy : AtBits (observe s) n y) : s = join x (join y (zeros t)) := by
  obtain ⟨hx,_,hz⟩ := all_input (m:=m) (t:=t) x
  apply read_ext
  rw [at_join,Nat.zero_add,at_join,at_zero]
  exact ⟨at_preserved hx h (Or.inl (Nat.zero_add _).le),hy,keeps_blank h le_rfl hz⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Book
section

/-! # A machine for the actual table in explicit packed order with no input validity promise -/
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

open NandCompiler (ket join zeros)
open SmallValid (Label)
open SmallRows (diagramRoom diagramPrice)
open BitCircuit (code width)
variable {a w : ℕ}

def packedTable (hk : 0 < k) (x : Label k) : PackedBook k := asBook (SmallGrowth.table hk x)
abbrev bookSize (k a w : ℕ) := labelBits k+a+(renderSpan k+w)

theorem book_exact (hk : 0 < k) (x : Label k) : asLines (packedTable hk x) = SmallGrowth.table hk x :=
  book_left _

theorem book_area (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    DiagramArea (bookSize k a w) 0 (labelBits k+a) (labelBits k+a+renderSpan k) k := by
  have hp : pathSpan k ≤ labelBits k :=
    show pathSpan k ≤ pathSpan k+pathSpan k from Nat.le_add_right _ _
  have hc : 0 < SmallCornersBits.cap k := keyCount_pos true k
  have hd := digits_pos hk
  have ht : 3 ≤ renderSpan k := by
    unfold renderSpan renderCount itemSpan
    exact (show 3 ≤ 1*3 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  unfold bookSize
  exact ⟨hk,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

def bookGate (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :=
  diagramGate (book_area hk a h)

theorem bookGate_fee (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    (bookGate hk a h).length ≤ diagramPrice k := diagramGate_fee _

theorem bookGate_load (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    Loads (packedTable hk) a w (bookGate hk a h) := by
  intro x y
  let z := join (code x) y
  let s := join z (zeros (renderSpan k+w))
  have hz := all_input (m:=renderSpan k) (t:=w) z
  have hp : WordsAt (observe s) 0 (pathWords x.1) :=
    (path_read _).mp (at_pair.mp (at_join.mp hz.1).1).1
  obtain ⟨r,hr,ht⟩ := diagramGate_run (book_area hk a h) s hp (blank_weaken hz.2.2 h)
  have hb : AtBits (observe r) (labelBits k+a) (code (packedTable hk x)) :=
    (packed_book_read _).mpr (on_blank ht hz.2.1)
  have hu : r = join z (join (code (packedTable hk x)) (zeros w)) :=
    all_output (n:=labelBits k+a) (m:=renderSpan k) (t:=w) (x:=z) ht.2 hb
  exact hr.trans (congrArg ket hu)

variable {L A E : ℕ → ℕ}
theorem bookSize_fast (hl : Fast L) (ha : Fast A) (he : Fast E) :
    Fast (fun q => bookSize (L q) (A q) (E q)) :=
  nplus (nplus (labelBits_fast.comp hl) ha) (nplus (renderSpan_fast.comp hl) he)

theorem bookGate_print (hl : Fast L) (ha : Fast A) (he : Fast E) (hk : ∀ q, 0 < L q)
    (h : ∀ q, diagramRoom (L q) ≤ E q) :
    Uniform parameters (fun q => bookSize (L q) (A q) (E q))
      (fun q => bookGate (hk q) (A q) (h q)) := by
  have hb := nplus (labelBits_fast.comp hl) ha
  exact diagramGate_print (bookSize_fast hl ha he) (fast_const 0) hb (nplus hb (renderSpan_fast.comp hl))
    hl (fun q => book_area (hk q) (A q) (h q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Bit Xor
section

/-! # XOR on an interval of arbitrary packed bits, with an unchanged exterior -/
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

open BitCircuit (code)
open NandCompiler (ket join)
variable {a b c : ℕ} {x : Bits n} {y : Bits m} {v u₀ : ℕ → Bool}

def BitXor (b : ℕ) (y : Bits m) (v z : ℕ → Bool) := (∀ i : Fin m, z (b+i.val) = (v (b+i.val) ^^ y i)) ∧
  Keeps b m v z
def Transfer (U : Circuit N) (a b c t : ℕ) (x : Bits n) (y : Bits m) :=
  ∀ s : Bits N, AtBits (observe s) a x → Blank (observe s) c t →
    ∃ z, run U (ket s) = ket z ∧ BitXor b y (observe s) (observe z)

theorem xor_load (h : BitXor b y v u₀) (hz : Blank v b m) : AtBits u₀ b y := by
  intro i
  rw [h.1 i,hz _ i.isLt,Bool.false_xor]
theorem xor_clear (h : BitXor b y v u₀) (hy : AtBits v b y) : Blank u₀ b m := by
  intro i hi
  exact (h.1 ⟨i,hi⟩).trans (by rw [hy ⟨i,hi⟩,Bool.xor_self])

theorem xor_restore {p z : ℕ → Bool} (hb : b+m ≤ c) (hz : Blank v c n)
    (hf : BitXor c x v p) (hg : BitXor b y p u₀) (hh : BitXor c x u₀ z) : BitXor b y v z := by
  have ht := at_preserved (xor_load hf hz) hg.2 (Or.inr hb)
  have hk := keeps_restored (m:=m) (w:=1) (b:=b) (by simpa using hb) hz (xor_clear hh ht)
    hf.2 (by simpa using hg.2) hh.2
  refine ⟨?_,by simpa using hk⟩
  intro i
  have hi : b+i.val < c := by omega
  rw [hh.2 _ (Or.inl hi),hg.1 i,hf.2 _ (Or.inl hi)]

theorem xor_array {Y : SparseLookup.Arr t k} {z : Bits (k*t)}
    (h : Toggled b Y v u₀)
    (hy : ∀ v, AtBits v b z ↔ WordsAt v b Y) : BitXor b z v u₀ := by
  let s := fun i => if hi : i < k*t then z ⟨i,hi⟩ else false
  have ht : AtBits (fun i => s (i-b)) b z := by
    intro i
    simp [s]
  have hp := (hy _).mp ht
  refine ⟨?_,h.2⟩
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin k × Fin t ≃ Fin (k*t)).surjective i
  have hv : b+(finProdFinEquiv (j,l)).val = wordAt b t j.val l.val := by
    change b+(l.val+t*j.val) = b+t*j.val+l.val
    omega
  have he := ht (finProdFinEquiv (j,l))
  rw [hv,hp j _ l.isLt] at he
  rw [hv,h.1 j _ l.isLt,he]

theorem window_transfer {r : ℕ → Step} {o : ℕ → ℕ}
    (h : Windows N a n b m c t) (hr : Live n t r) (ho : Accepts (n+t) m o)
    (hv : ∀ v, AtBits v 0 x → Runs n t r v → ∀ i : Fin m, v (o i.val) = y i) :
    Transfer (windowEmit h hr ho) a b c t x y := by
  intro s hs hz
  obtain ⟨v,z,he,hg,ht,hu,hk⟩ := window_run h hr ho s hz
  have hx : AtBits v 0 x := by
    intro i
    rw [Nat.zero_add,he _ i.isLt,hs i]
  exact ⟨z,ht,fun i => (hu _ i.isLt).trans (congrArg (fun u => observe s (b+i.val) ^^ u)
    (hv v hx hg i)),hk⟩

theorem table_transfer (h : DiagramArea N a b c k) (l : ℕ) (p : SmallValid.Label k)
    (r : Bits l) :
    Transfer (diagramGate h) a b c (SmallRows.diagramRoom k)
      (join (code p) r) (code (packedTable h.1 p)) := by
  intro s hs hz
  have hp := (path_read p.1).mp (at_pair.mp (at_join.mp hs).1).1
  obtain ⟨z,hz',ht⟩ := diagramGate_run h s hp hz
  exact ⟨z,hz',xor_array ht (fun _ => packed_book_read _)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage
section

/-! # A two-stage XOR computation cleans its entire table and intermediate copy -/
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

open NandCompiler (ket join zeros)
variable {a b c d r : ℕ} {x : Bits n} {y : Bits m} {z : Bits r} {F G : Circuit N}

theorem transfer_more (h : Transfer F a b c t x y) (ht : t ≤ u) : Transfer F a b c u x y :=
  fun s hs hz => h s hs (blank_weaken hz ht)

theorem transfer_wrap (h : Transfer F a c (c+r) t x z) (hab : a+n ≤ b ∨ b+m ≤ a)
    (ha : a+n ≤ c) (hb : b+m ≤ c)
    (hg : ∀ s, AtBits (observe s) a x → AtBits (observe s) c z → Blank (observe s) (c+r) u →
      ∃ p, run G (ket s) = ket p ∧ BitXor b y (observe s) (observe p)) :
    Transfer (F ++ G ++ F) a b c (r+(t+u)) x y := by
  intro s hx hz
  have h₀ := blank_weaken hz (Nat.le_add_right _ _)
  have hf := blank_slice hz (show r+t ≤ r+(t+u) by omega)
  have hu := blank_slice hz (show r+u ≤ r+(t+u) by omega)
  obtain ⟨s₁,h₁,he⟩ := h s hx hf
  have hi := at_preserved hx he.2 (Or.inl ha)
  obtain ⟨s₂,h₂,hp⟩ := hg s₁ hi (xor_load he h₀) (keeps_blank he.2 le_rfl hu)
  have hv := keeps_blank hp.2 (hb.trans (Nat.le_add_right _ _)) (keeps_blank he.2 le_rfl hf)
  obtain ⟨s₃,h₃,hw⟩ := h s₂ (at_preserved hi hp.2 hab) hv
  refine ⟨s₃,?_,xor_restore hb h₀ he hp hw⟩
  rw [run_append,run_append,h₁,h₂,h₃]

theorem stage_wrap {p : ℕ} {D : Circuit N} {v : Bits p}
    (hc : Transfer F 0 (n+m) (n+m+r) 0 x z)
    (hd : Transfer D (n+m) (n+m+r) (n+m+r+p) t z v)
    (hg : Transfer G (n+m) n (n+m+r+p) u (join z v) y) :
    Transfer (F ++ (D ++ G ++ D) ++ F) 0 n (n+m) (r+(0+(p+(t+u)))) x y := by
  apply transfer_wrap hc (Or.inl (Nat.zero_add _).le) (by omega) le_rfl
  have he : Transfer (D ++ G ++ D) (n+m) n (n+m+r) (p+(t+u)) z y :=
    transfer_wrap hd (Or.inr le_rfl) le_rfl (by omega)
      (fun s hz hv => hg s (at_join.mpr ⟨hz,hv⟩))
  exact fun s _ hz => he s hz

theorem transfer_clean (h : Transfer F 0 n (n+m) t x y) (hw : n+m+t ≤ N) (hi : n ≤ N) (ho : n+m ≤ N) :
    run F (ReachPad hi (ket x)) = ReachPad ho (ket (join x y)) := by
  obtain ⟨u,hN⟩ := Nat.exists_eq_add_of_le ho
  rw [Nat.add_assoc] at hN
  subst N
  rw [ReachPad_add,NandCompiler.clean_ket]
  obtain ⟨hx,hz,ht⟩ := all_input (m:=m) (t:=u) x
  obtain ⟨v,hv,hh⟩ := h _ hx (blank_weaken ht (by omega))
  rw [hv,all_output hh.2 (xor_load hh hz),ReachPad_ket]
  apply congrArg ket
  apply read_ext
  intro i
  rw [Nat.zero_add,observe_at]
  have hk := at_join.mp (read_all (join x (join y (zeros u))))
  rw [Nat.zero_add,at_join,at_zero] at hk
  dsimp only
  by_cases hy : i.val < n+m
  · rw [dif_pos hy]
    have hj := (at_join (a:=0) (x:=x) (y:=y)).mpr
      ⟨hk.1,by rw [Nat.zero_add];exact hk.2.1⟩ ⟨i.val,hy⟩
    rw [Nat.zero_add] at hj
    exact (observe_at _ i).symm.trans hj
  · rw [dif_neg hy]
    have hj := hk.2.2 (i.val-(n+m)) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : n+m ≤ i.val),observe_at] at hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Find
section

/-! # A uniform search for a unique record with a specified key, preserving the selected payload -/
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

variable {w d z : ℕ} {X A : DataBank} {Y : ℕ → ℕ} {v : ℕ → Bool}

def missSize (w : ℕ) := exactCost w+1
def missBase (n w i : ℕ) := n+missSize w*i
def missFlag (n w i : ℕ) := missBase n w i+exactCost w
def missRows (n z w : ℕ) (X : DataBank) (Y : ℕ → ℕ) :=
  tile (missSize w) (fun i =>
    concatAt (exactCost w) (exactRows (missBase n w i) w (X i) Y (z+1))
      (fun _ => nand (exactAddr (missBase n w i) w) (exactAddr (missBase n w i) w)))

theorem miss_safe (hz : z+2 ≤ n) (hx : Available n m w X) (hy : Accepts n w Y) :
    Live n (missSize w*m) (missRows n z w X Y) := by
  apply tile_safe
  intro i hi
  have ht : n ≤ missBase n w i := Nat.le_add_right _ _
  apply concat_safe (exact_safe ((hx i hi).weaken ht) (hy.weaken ht) (by omega))
  intro j hj
  have hh := (exact_before (missBase n w i) w).trans_le
    (Nat.le_add_right (missBase n w i+exactCost w) j)
  exact fun _ => ⟨hh,hh⟩

theorem miss_before (n w m : ℕ) :
    Accepts (n+missSize w*m) m (missFlag n w) := by
  intro i hi
  have ht := Nat.mul_le_mul_left (missSize w) hi
  rw [Nat.mul_succ] at ht
  unfold missFlag missBase
  have hh : missSize w=exactCost w+1 := rfl
  omega

theorem miss_action {x y i : ℕ} (hz : FixedPair v z)
    (h : Runs n (missSize w*m) (missRows n z w X Y) v) (hi : i < m)
    (ha : Encodes v w (X i) x) (hb : Encodes v w Y y) (hx : x < 2^w) (hy : y < 2^w) :
    v (missFlag n w i) = !decide (x = y) := by
  obtain ⟨hu,hf⟩ := concat_run (tile_run h i hi)
  have ht := exact_result hu ha hb hx hy
  have hr : v (missFlag n w i) =
      !(v (exactAddr (missBase n w i) w) && v (exactAddr (missBase n w i) w)) := hf 0 (by decide)
  rw [hr,missBase,ht,hz.2]
  simp

def selectCost (m w d : ℕ) := missSize w*m+scanCost m d
def selectOffset (n m w : ℕ) := n+missSize w*m
def selectWord (n m w d : ℕ) := scanPrev (selectOffset n m w) d m
def selectRows (n z m w d : ℕ) (X : DataBank) (Y : ℕ → ℕ) (A : DataBank) :=
  concatAt (missSize w*m) (missRows n z w X Y)
    (scanRows (selectOffset n m w) d (missFlag n w) A)

theorem selected_safe (hz : z+2 ≤ n) (hx : Available n m w X) (hy : Accepts n w Y)
    (ha : Available n m d A) :
    Live n (selectCost m w d) (selectRows n z m w d X Y A) :=
  concat_safe (miss_safe hz hx hy) (scan_safe
    (fun i hi => (ha i hi).weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((miss_before n w m).weaken (Nat.le_add_right _ _)))

theorem selected_before (n m w d : ℕ) :
    Accepts (n+selectCost m w d) d (selectWord n m w d) := by
  rw [selectCost,← Nat.add_assoc,scanCost,← Nat.add_assoc]
  exact prev_safe _ _ _

theorem selected_action {j : Fin m} {y r : ℕ} {x : Fin m → ℕ}
    (hz : FixedPair v z) (h : Runs n (selectCost m w d) (selectRows n z m w d X Y A) v)
    (hx : ∀ i, Encodes v w (X i.val) (x i) ∧ x i < 2^w)
    (hy : Encodes v w Y y) (hu : y < 2^w) (he : ∀ i, x i = y ↔ i = j)
    (hr : Encodes v d (A j.val) r) : Encodes v d (selectWord n m w d) r := by
  obtain ⟨hf,hg⟩ := concat_run h
  have hm (i : Fin m) : v (missFlag n w i.val) = !decide (i = j) := by
    rw [miss_action hz hf i.isLt (hx i).1 hy (hx i).2 hu]
    simp only [he]
  let value := fun i => if j.val < i then r else 0
  have ht (i : ℕ) (_hi : i < m) (hr : v (missFlag n w i) = true) : value (i+1) = value i := by
    have hh : i ≠ j.val := by
      intro hh
      rw [hh,hm j] at hr
      simp at hr
    unfold value
    split_ifs <;> omega
  have hb (i : ℕ) (hi : i < m) (hv : v (missFlag n w i) = false) : Encodes v d (A i) (value (i+1)) := by
    have hh := hm ⟨i,hi⟩
    have hc : (⟨i,hi⟩ : Fin m) = j := by
      by_contra he'
      rw [hv,decide_eq_false he'] at hh
      exact Bool.false_ne_true hh
    have hi' : i = j.val := congrArg Fin.val hc
    rw [hi',show value (j.val+1) = r from if_pos (Nat.lt_succ_self _)]
    exact hr
  have hm₁ := Nat.zero_lt_of_lt j.isLt
  have ha := scan_action (x:=value) hg ht hb (if_neg (Nat.not_lt_zero _)) (m-1) (by omega)
  rw [selectWord,scanPrev,if_neg hm₁.ne']
  rw [Nat.sub_add_cancel hm₁,show value m = r from if_pos j.isLt] at ha
  exact ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Find TM
section

/-! # Address a search circuit and its result directly, with the two constant wires included -/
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

variable {w d : ℕ} {X A : DataBank} {Y : ℕ → ℕ} {v : ℕ → Bool}

def searchSize (m w d : ℕ) := 2+selectCost m w d
def searchSteps (n m w d : ℕ) (X : DataBank) (Y : ℕ → ℕ) (A : DataBank) :=
  concatAt 2 firstPair (selectRows (n+2) n m w d X Y A)
def searchBits (n m w d : ℕ) := selectWord (n+2) m w d

theorem search_safe (hx : Available (n+2) m w X) (hy : Accepts (n+2) w Y)
    (ha : Available (n+2) m d A) :
    Live n (searchSize m w d) (searchSteps n m w d X Y A) :=
  concat_safe (firstPair_safe _) (selected_safe le_rfl hx hy ha)

theorem search_before (n m w d : ℕ) :
    Accepts (n+searchSize m w d) d (searchBits n m w d) := by
  rw [searchSize,← Nat.add_assoc]
  exact selected_before _ _ _ _

theorem search_action {j : Fin m} {y r : ℕ} {x : Fin m → ℕ}
    (h : Runs n (searchSize m w d) (searchSteps n m w d X Y A) v)
    (hx : FixedPair v n → ∀ i, Encodes v w (X i.val) (x i) ∧ x i < 2^w)
    (hy : FixedPair v n → Encodes v w Y y) (hu : y < 2^w) (he : ∀ i, x i = y ↔ i = j)
    (hr : FixedPair v n → Encodes v d (A j.val) r) : Encodes v d (searchBits n m w d) r := by
  have ht := firstPair_run (concat_run h).1
  exact selected_action ht (concat_run h).2 (hx ht) (hy ht) hu he (hr ht)

variable {l z h e f i : ℕ → ℕ} {B C : ℕ → DataBank} {D : ℕ → ℕ → ℕ}

theorem missSize_fast (he : Fast e) :
    Fast (fun q => missSize (e q)) := nplus (exactCost_fast he) (fast_const 1)
theorem missBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => missBase (l q) (e q) (i q)) :=
  nplus hl (nprod (missSize_fast he) hi)
theorem missFlag_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => missFlag (l q) (e q)) :=
  fun {_} hi => nplus (missBase_fast hl he hi) (exactCost_fast he)
theorem missRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e)
    (hb : BinaryBank B) (hd : TableBits D) :
    TableRows (fun q => missRows (l q) (z q) (e q) (B q) (D q)) := by
  intro i hi
  apply tile_fast (missSize_fast he) hi
  intro j k hj hk
  have hu := missBase_fast hl he hj
  have ht := exactAddr_fast hu he
  exact concat_fast (exactCost_fast he) (exactRows_fast hu he (hb hj) hd (nplus hz (fast_const 1)))
    (fun {_} _ => fast_nand ht ht) hk

theorem selectCost_fast (hh : Fast h) (he : Fast e) (hf : Fast f) :
    Fast (fun q => selectCost (h q) (e q) (f q)) :=
  nplus (nprod (missSize_fast he) hh) (scanCost_fast hh hf)
theorem selectOffset_fast (hl : Fast l) (hh : Fast h) (he : Fast e) :
    Fast (fun q => selectOffset (l q) (h q) (e q)) :=
  nplus hl (nprod (missSize_fast he) hh)
theorem selectWord_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => selectWord (l q) (h q) (e q) (f q)) :=
  fun {_} hi => scanPrev_fast (selectOffset_fast hl hh he) hf hh hi

theorem selectRows_fast (hl : Fast l) (hz : Fast z) (hh : Fast h) (he : Fast e) (hf : Fast f)
    (hb : BinaryBank B) (hd : TableBits D) (hc : BinaryBank C) :
    TableRows (fun q => selectRows (l q) (z q) (h q) (e q) (f q) (B q) (D q) (C q)) :=
  fun {_} hi => concat_fast (nprod (missSize_fast he) hh) (missRows_fast hl hz he hb hd)
    (scanRows_fast (selectOffset_fast hl hh he) hf (missFlag_fast hl he) hc) hi

theorem searchSize_fast (hh : Fast h) (he : Fast e) (hf : Fast f) :
    Fast (fun q => searchSize (h q) (e q) (f q)) :=
  nplus (fast_const 2) (selectCost_fast hh he hf)
theorem searchBits_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => searchBits (l q) (h q) (e q) (f q)) :=
  fun {_} hi => selectWord_fast (nplus hl (fast_const 2)) hh he hf hi

theorem searchSteps_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f)
    (hb : BinaryBank B) (hd : TableBits D) (hc : BinaryBank C) :
    TableRows (fun q => searchSteps (l q) (h q) (e q) (f q) (B q) (D q) (C q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (selectRows_fast (nplus hl (fast_const 2)) hl hh he hf hb hd hc) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Scatter
section

/-! # Read noncontiguous wires as a packed word, pair or array -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed)
open NandCompiler (join)
variable {A B : Type} [Encoding A] [Encoding B] {v : ℕ → Bool}
variable {a : ℕ} {X Y : ℕ → ℕ} {Z : DataBank}

def Reads (v : ℕ → Bool) (X : ℕ → ℕ) (x : Bits n) := ∀ i : Fin n, v (X i.val) = x i

theorem pair_join (x : A) (y : B) : code (x,y) = join (code x) (code y) :=
  read_ext (at_join.mpr (at_pair.mp (read_all _)))

theorem Reads.joined {x : Bits n} {y : Bits m}
    (hx : Reads v X x) (hy : Reads v Y y) :
    Reads v (joinAt n X Y) (join x y) := by
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
  cases j with
  | inl i =>
    change v (joinAt n X Y i.val) = join x y (NandCompiler.left n m i)
    rw [joinAt,if_pos i.isLt,hx i,NandCompiler.join_left]
  | inr i =>
    change v (joinAt n X Y (n+i.val)) = join x y (NandCompiler.right n m i)
    rw [joinAt,if_neg (Nat.not_lt_of_le (Nat.le_add_right n _)),Nat.add_sub_cancel_left,
      hy i,NandCompiler.join_right]

theorem Reads.paired {x : A} {y : B} (hx : Reads v X (code x)) (hy : Reads v Y (code y)) :
    Reads v (joinAt (width A) X Y) (code (x,y)) := by
  rw [pair_join]
  exact hx.joined hy

theorem reads_word {x : A} (h : Numbered x a) : Reads v X (code x) ↔ Encodes v (width A) X a :=
  ⟨fun hx i hi => (hx ⟨i,hi⟩).trans (h _),fun hx i => (hx _ i.isLt).trans (h i).symm⟩

theorem reads_packed {x : Packed n A} (h : ∀ i, Reads v (Z i.val) (code (x.data i))) :
    Reads v (interleave (width A) Z) (code x) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (width A) ≃ Fin (n*width A)).surjective i
  change v (interleave (width A) Z (l.val+width A*j.val)) = _
  rw [Nat.add_comm,interleave_position Z j.val l.val l.isLt,h j l]
  exact (SchurCode.pack_bit (fun i => code (x.data i)) j l).symm

theorem reads_seq {x : Bits n} (h : AtBits v 0 x) : Reads v id x := by
  intro i
  simpa using h i

theorem reads_at {x : Bits n} (h : AtBits v a x) : Reads v (fun i => a+i) x := h

theorem seq_safe (n : ℕ) : Accepts n n id := fun _ hi => hi

theorem seq_at (a n : ℕ) : Accepts (a+n) n (fun i => a+i) :=
  fun _ hi => Nat.add_lt_add_left hi _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Slice
section

/-! # Recover the old label by wiring together the low bits of both coordinates -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

theorem Reads.parts {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B}
    (h : Reads v X (code (x,y))) :
    Reads v X (code x) ∧ Reads v (beyond (width A) X) (code y) := by
  rw [LabelConversion.code_pair] at h
  exact ⟨fun i => (h (Fin.castAdd _ i)).trans (SchurCode.join_left _ _ i),
    fun i => (h (Fin.natAdd _ i)).trans (SchurCode.join_right _ _ i)⟩

theorem reads_packed_at {A : Type} [Encoding A] {x : Packed k A}
    (h : AtBits v a (code x)) (i : Fin k) :
    Reads v (wordAt a (width A) i.val) (code (x.data i)) := by
  intro j
  have he := h (finProdFinEquiv (i,j))
  have hv : a+(finProdFinEquiv (i,j)).val = wordAt a (width A) i.val j.val := by
    change a+(j.val+width A*i.val) = a+width A*i.val+j.val
    omega
  rw [hv] at he
  exact he.trans (SchurCode.pack_bit (fun i => code (x.data i)) i j)

def takePos (k : ℕ) (X : ℕ → ℕ) := joinAt (bits k) X (beyond (digits k) X)
def takePath (a k : ℕ) := interleave (rawStride k) (fun i =>
  takePos k (wordAt a (rawStride (k+1)) i))
def takeTail (k : ℕ) := wordAt 0 (rawStride (k+1)) k
def takeBoth (k : ℕ) := joinAt (pathSpan k) (takePath 0 k) (takePath (pathSpan (k+1)) k)
def takeMiddle (k : ℕ) := joinAt (labelBits k) (takeBoth k) (takeTail k)
abbrev middleSize (k : ℕ) := width (SmallGrowth.Middle k)
abbrev slotSize (k : ℕ) := width (Slot k)
abbrev cellSize (k : ℕ) := width (CellPos k)

theorem narrow_copy {x : Fin k}
    (h : Reads v X (code (Fin.castLE (Nat.le_succ k) x))) : Reads v X (code x) := by
  apply (reads_word (fin_numbered x)).mpr
  intro j hj
  exact ((reads_word (fin_numbered _)).mp h) j
    (lt_of_lt_of_le hj (Nat.clog_mono_right _ (Nat.le_succ _)))

theorem takePath_read {p : Path k} {c : CellPos k} (h : AtBits v a (code (extend p c))) :
    Reads v (takePath a k) (code p) := by
  apply reads_packed (x:=p)
  intro i
  have hc := reads_packed_at (x:=extend p c) h i.castSucc
  simp only [SmallGrowth.extend, Fin.lastCases_castSucc, YoungPrefix.liftPos] at hc
  exact (narrow_copy hc.parts.1).paired (narrow_copy hc.parts.2)

theorem takeMiddle_read {p : Label k} {c : CellPos k}
    (h : AtBits v 0 (code (attach p c))) :
    Reads v (takeMiddle k) (join (code p) (code c)) := by
  obtain ⟨hf,hg⟩ := at_pair.mp h
  rw [Nat.zero_add] at hg
  have ht := reads_packed_at (x:=extend p.1 c) hf (Fin.last k)
  simp only [SmallGrowth.extend, Fin.lastCases_last] at ht
  exact ((takePath_read hf).paired (takePath_read hg)).joined ht

theorem takePath_safe (a k : ℕ) : Accepts (a+pathSpan (k+1)) (pathSpan k) (takePath a k) := by
  apply interleave_safe
  intro i hi
  have hw : bits k ≤ digits k := Nat.clog_mono_right _ (Nat.le_succ k)
  have ht := wordAt_before a (k+1) (rawStride (k+1)) i (Nat.lt_succ_of_lt hi)
  obtain ⟨hf,hg⟩ := split_safe (w:=digits k) (d:=digits k) ht
  exact join_safe (fun j hj => hf j (hj.trans_le hw)) (fun j hj => hg j (hj.trans_le hw))

theorem takeMiddle_safe (k : ℕ) : Accepts (SmallLayer.after k) (middleSize k) (takeMiddle k) := by
  have hf := takePath_safe 0 k
  have hg := takePath_safe (pathSpan (k+1)) k
  have ht := wordAt_before 0 (k+1) (rawStride (k+1)) k (Nat.lt_succ_self _)
  rw [Nat.zero_add] at hf ht
  exact join_safe (join_safe (hf.weaken (Nat.le_add_right _ _)) hg)
    (ht.weaken (Nat.le_add_right _ _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Push
section

/-! # Extend both paths using padded coordinates and the recovered corner -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

def pushPos (z k : ℕ) (X : ℕ → ℕ) := joinAt (digits k)
  (widenWord z k X) (widenWord z k (beyond (bits k) X))
def pushBank (z a k : ℕ) (Y : ℕ → ℕ) (i : ℕ) :=
  if i < k then pushPos z k (wordAt a (rawStride k) i) else Y
def pushPath (z a k : ℕ) (Y : ℕ → ℕ) := interleave (rawStride (k+1)) (pushBank z a k Y)
def pushBoth (z k : ℕ) (Y : ℕ → ℕ) :=
  joinAt (pathSpan (k+1)) (pushPath z 0 k Y) (pushPath z (pathSpan k) k Y)

theorem wide_copy {x : Fin k} (hz : FixedPair v z)
    (h : Reads v X (code x)) :
    Reads v (widenWord z k X) (code (Fin.castLE (Nat.le_succ k) x)) := by
  apply (reads_word (fin_numbered _)).mpr
  have ht := widenWord_read x hz ((reads_word (fin_numbered x)).mp h)
  rw [LabelConversion.expand, LabelConversion.idx_val x.isLt.le] at ht
  exact ht

theorem pushPath_read {p : Path k} {c : CellPos k} (hz : FixedPair v z)
    (hp : AtBits v a (code p)) (hc : Reads v Y (code c)) :
    Reads v (pushPath z a k Y) (code (extend p c)) := by
  apply reads_packed (x:=extend p c)
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [SmallGrowth.extend,Fin.lastCases_last,Fin.val_last,pushBank,
      Nat.lt_irrefl, if_false]
    exact hc
  | cast i =>
    simp only [SmallGrowth.extend,Fin.lastCases_castSucc,Fin.val_castSucc,pushBank,
      if_pos i.isLt,YoungPrefix.liftPos]
    have ht := reads_packed_at (x:=p) hp i
    exact (wide_copy hz ht.parts.1).paired (wide_copy hz ht.parts.2)

theorem pushBoth_read {p : Label k} {c : CellPos k} (hz : FixedPair v z)
    (hp : AtBits v 0 (code p)) (hc : Reads v Y (code c)) :
    Reads v (pushBoth z k Y) (code (attach p c)) := by
  obtain ⟨hf,hg⟩ := at_pair.mp hp
  rw [Nat.zero_add] at hg
  exact (pushPath_read hz hf hc).paired (pushPath_read hz hg hc)

theorem pushPath_safe (ha : a+pathSpan k ≤ z) (hy : Accepts (z+t) (cellSize k) Y) (ht : 2 ≤ t) :
    Accepts (z+t) (pathSpan (k+1)) (pushPath z a k Y) := by
  apply interleave_safe
  intro i hi
  by_cases he : i < k
  · have hp := (wordAt_before a k (rawStride k) i he).weaken ha
    have hh := join_safe (widenWord_safe k (split_safe hp).1) (widenWord_safe k (split_safe hp).2)
    intro j hj
    rw [pushBank,if_pos he]
    exact hh.weaken (by omega) j hj
  · intro j hj
    rw [pushBank,if_neg he]
    exact hy j hj

theorem pushBoth_safe (hz : labelBits k ≤ z) (hy : Accepts (z+t) (cellSize k) Y)
    (ht : 2 ≤ t) : Accepts (z+t) (SmallLayer.after k) (pushBoth z k Y) := by
  have hp : pathSpan k+pathSpan k ≤ z := hz
  exact join_safe (pushPath_safe (by omega) hy ht) (pushPath_safe hp hy ht)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Wire
section

/-! # Generate the extension and restriction wiring from binary indices -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

variable {L D E I : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {Q : ℕ → DataBank}

theorem middleSize_fast : Fast middleSize := nplus labelBits_fast cell_width_fast

theorem takePos_fast (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => takePos (L q) (S q)) :=
  fun {_} hi => joinAt_fast (index_fast.comp hl) hs (beyond_fast (digit_function_fast.comp hl) hs) hi

theorem takePath_fast (hd : Fast D) (hl : Fast L) :
    TableBits (fun q => takePath (D q) (L q)) :=
  fun {_} hi => interleave_fast (rawStride_fast.comp hl)
    (B:=fun q i => takePos (L q) (wordAt (D q) (rawStride (L q+1)) i))
    (fun {j} hj {_} hm => takePos_fast hl
      (S:=fun q => wordAt (D q) (rawStride (L q+1)) (j q))
      (wordAt_fast hd (rawStride_fast.comp (succ_fast.comp hl)) hj) hm) hi

theorem takeMiddle_fast (hl : Fast L) :
    TableBits (fun q => takeMiddle (L q)) := by
  have hp := pathSpan_fast.comp (succ_fast.comp hl)
  have hx : TableBits (fun q => takeBoth (L q)) :=
    fun {_} hi => joinAt_fast (pathSpan_fast.comp hl)
      (takePath_fast (fast_const 0) hl) (takePath_fast hp hl) hi
  exact fun {_} hi => joinAt_fast (labelBits_fast.comp hl) hx
    (wordAt_fast (fast_const 0) (rawStride_fast.comp (succ_fast.comp hl)) hl) hi

theorem paddedWord_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => widenWord (D q) (L q) (S q)) :=
  fun {_} hi => joinAt_fast (index_fast.comp hl) hs (fixedWord_fast hd (fast_const 0)) hi

theorem pushPos_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushPos (D q) (L q) (S q)) :=
  fun {_} hi => joinAt_fast (digit_function_fast.comp hl) (paddedWord_fast hd hl hs)
    (paddedWord_fast hd hl (beyond_fast (index_fast.comp hl) hs)) hi

theorem pushBank_fast (hd : Fast D) (he : Fast E) (hl : Fast L) (hs : TableBits S) :
    BinaryBank (fun q => pushBank (D q) (E q) (L q) (S q)) := by
  intro i hi j hj
  simp only [pushBank,ite_apply]
  exact A2TM.choose (p:=fun q => i q < L q) (nat_lt.comp (hi.pair hl))
    (pushPos_fast hd hl (wordAt_fast he (rawStride_fast.comp hl) hi) hj) (hs hj)

theorem pushPath_fast (hd : Fast D) (he : Fast E) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushPath (D q) (E q) (L q) (S q)) :=
  fun {_} hi => interleave_fast (rawStride_fast.comp (succ_fast.comp hl))
    (pushBank_fast hd he hl hs) hi

theorem pushBoth_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushBoth (D q) (L q) (S q)) :=
  fun {_} hi => joinAt_fast (pathSpan_fast.comp (succ_fast.comp hl))
    (pushPath_fast hd (fast_const 0) hl hs)
    (pushPath_fast hd (pathSpan_fast.comp hl) hl hs) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Corner
section

/-! # Read and identify the unique valid corner record, including the flag bit -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

theorem inject_number {A : Type} [Encoding A] {x y : A} {b c : ℕ}
    (hx : Numbered x b) (hy : Numbered y c) (h : b=c) : x=y := by
  apply Encoding.inj
  funext i
  change code x i = code y i
  rw [hx i,hy i,h]

theorem item_key {s : Tableaux.Shape k} (u : SmallFourier.Up s) (i : Slot k) :
    itemNumber ((book s).1 i) =
      itemNumber (k:=k) (true,(SmallGrowth.cell ((book s).1 (up s u))).2,(SmallGrowth.cell ((book s).1 (up s u))).1)
       ↔ i = up s u := by
  constructor
  · intro h
    have he := inject_number (item_numbered _) (item_numbered _) h
    have hv : ((book s).1 i).1 = true := congrArg Prod.fst he
    obtain ⟨v,rfl⟩ := (SmallCornersBits.up_valid s i).mp hv
    exact congrArg _ (SmallGrowth.cell_injective v u (by rw [he];rfl))
  · rintro rfl
    exact congrArg itemNumber
      (Prod.ext ((SmallCornersBits.up_valid _ _).mpr ⟨u,rfl⟩) rfl)

theorem slot_bound (j : Slot k) : j.val < 2^slotSize k :=
  j.isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem bookRecords_read {y : SmallCornersBits.Data k}
    (h : AtBits v a (code (asBook y))) (i : Slot k) :
    Reads v (wordAt a (itemSpan k) i.val) (code (y.1 i)) := by
  have ht := reads_packed_at (x:=asBook y) h (i.castAdd (cap k))
  simp only [asBook,cornerRecords,Fin.append_left,Fin.val_castAdd] at ht
  exact ht

theorem bookRecords_safe (a k : ℕ) :
    Available (a+renderSpan k) (cap k) (itemSpan k) (wordAt a (itemSpan k)) :=
  fun i hi => wordAt_before a (renderCount k) _ i (hi.trans_le (Nat.le_add_right _ _))

def flipped (k : ℕ) (X : ℕ → ℕ) := joinAt (digits k) (beyond (digits k) X) X
def cellBits (k : ℕ) (X : ℕ → ℕ) := flipped k (beyond 1 X)
def itemBits (z k : ℕ) (X : ℕ → ℕ) := joinAt 1 (fixedWord z 1) (flipped k X)
def positionNumber (x : CellPos k) := field (digits k) x.2.val x.1.val

theorem cell_numbered (x : CellPos k) : Numbered x (positionNumber x) :=
  pair_numbered (fin_numbered _) (fin_numbered _) (narrow_bound _)

theorem flipped_safe (h : Accepts n (cellSize k) X) : Accepts n (cellSize k) (flipped k X) :=
  join_safe (split_safe h).2 (split_safe h).1
theorem cellBits_safe (h : Accepts n (itemSpan k) X) : Accepts n (cellSize k) (cellBits k X) :=
  flipped_safe (split_safe h).2
theorem itemBits_safe (h : Accepts z (cellSize k) X) :
    Accepts (z+2) (itemSpan k) (itemBits z k X) :=
  join_safe (fixedWord_safe z 1 1) ((flipped_safe h).weaken (Nat.le_add_right _ _))

theorem cellBits_read {x : Item k} (h : Reads v X (code x)) :
    Encodes v (cellSize k) (cellBits k X) (positionNumber (SmallGrowth.cell x)) :=
  (reads_word (cell_numbered (SmallGrowth.cell x))).mp (h.parts.2.parts.2.paired h.parts.2.parts.1)

theorem itemBits_read {x : CellPos k} (h : Reads v X (code x)) (hz : FixedPair v z) :
    Encodes v (itemSpan k) (itemBits z k X) (itemNumber (k:=k) (true,x.2,x.1)) :=
  (reads_word (item_numbered (k:=k) (true,x.2,x.1))).mp
    (((reads_word (bool_numbered true)).mpr (fixedWord_run hz 1 1)).paired (h.parts.2.paired h.parts.1))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Append
section

/-! # Fetch the addressed addable cell and generate the two complete extended paths -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

def forwardSpan (k : ℕ) := inputCount k+renderSpan k
def forwardSize (k : ℕ) := searchSize (cap k) (slotSize k) (cellSize k)
def forwardBank (k i : ℕ) := cellBits k (wordAt (inputCount k) (itemSpan k) i)
def forwardSteps (k : ℕ) :=
  searchSteps (forwardSpan k) (cap k) (slotSize k) (cellSize k)
    (stamps (forwardSpan k) id) (fun j => labelBits k+j) (forwardBank k)
def forwardBits (k : ℕ) := pushBoth (forwardSpan k) k
  (searchBits (forwardSpan k) (cap k) (slotSize k) (cellSize k))

theorem forward_safe (k : ℕ) : Live (forwardSpan k) (forwardSize k) (forwardSteps k) :=
  search_safe (fun i _ => fixedWord_safe _ i _)
    ((seq_at (labelBits k) (slotSize k)).weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (fun i hi => (cellBits_safe (bookRecords_safe (inputCount k) k i hi)).weaken (Nat.le_add_right _ _))

theorem forward_before (k : ℕ) :
    Accepts (forwardSpan k+forwardSize k) (SmallLayer.after k) (forwardBits k) :=
  pushBoth_safe ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (search_before _ _ _ _) (Nat.le_add_right _ _)

theorem forward_read (p : Label k) (y : SmallCornersBits.Data k) (j : Slot k)
    (hx : AtBits v 0 (join (join (code p) (code j)) (code (asBook y))))
    (hr : Runs (forwardSpan k) (forwardSize k) (forwardSteps k) v) :
    Reads v (forwardBits k) (code (attach p (SmallGrowth.cell (y.1 j)))) := by
  obtain ⟨hp,hb⟩ := at_join.mp hx
  obtain ⟨hf,hg⟩ := at_join.mp hp
  rw [Nat.zero_add] at hb hg
  have hs := search_action (j:=j) (x:=fun i => i.val) hr
    (fun hz i => ⟨fixedWord_run hz i.val _,slot_bound i⟩)
    (fun _ => (reads_word (fin_numbered j)).mp (reads_at hg)) (slot_bound j)
    (fun _ => Fin.ext_iff.symm) (fun _ => cellBits_read (bookRecords_read hb j))
  exact pushBoth_read (firstPair_run (concat_run hr).1) hf ((reads_word (cell_numbered _)).mpr hs)

def assigned (s : SmallFourier.Step k) : Slot k := up s.1.1 s.2
def newPosition (s : SmallFourier.Step k) : CellPos k :=
  SmallGrowth.cell ((book s.1.1).1 (assigned s))

theorem packed_actual (hk : 0 < k) (s : SmallFourier.Step k) :
    packedTable hk (label s.1) = asBook (book s.1.1) := by
  unfold packedTable SmallGrowth.table
  simp only [label,SmallRows.diagram_path]

theorem forward_stage (hk : 0 < k) (s : SmallFourier.Step k)
    (hx : AtBits v 0 (join (join (code (label s.1)) (code (assigned s))) (code (packedTable hk (label s.1)))))
    (hr : Runs (forwardSpan k) (forwardSize k) (forwardSteps k) v) :
    Reads v (forwardBits k) (code (post s)) := by
  rw [packed_actual] at hx
  rw [post,← SmallGrowth.attach_pair]
  exact forward_read _ _ _ hx hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Recover
section

/-! # Recover the address by comparing the stored final cell with all valid records -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

def reverseSpan (k : ℕ) := middleSize k+renderSpan k
def reverseSize (k : ℕ) := searchSize (cap k) (itemSpan k) (slotSize k)
def reverseSteps (k : ℕ) :=
  searchSteps (reverseSpan k) (cap k) (itemSpan k) (slotSize k)
    (wordAt (middleSize k) (itemSpan k)) (itemBits (reverseSpan k) k (fun j => labelBits k+j))
    (stamps (reverseSpan k) id)
def reverseBits (k : ℕ) := joinAt (labelBits k) id
  (searchBits (reverseSpan k) (cap k) (itemSpan k) (slotSize k))

theorem reverse_safe (k : ℕ) : Live (reverseSpan k) (reverseSize k) (reverseSteps k) :=
  search_safe (fun i hi => (bookRecords_safe (middleSize k) k i hi).weaken (Nat.le_add_right _ _))
    (itemBits_safe ((seq_at (labelBits k) (cellSize k)).weaken (Nat.le_add_right _ _)))
    (fun i _ => fixedWord_safe _ i _)

theorem reverse_before (k : ℕ) :
    Accepts (reverseSpan k+reverseSize k) (inputCount k) (reverseBits k) :=
  join_safe ((seq_safe (labelBits k)).weaken (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))) (search_before _ _ _ _)

theorem reverse_stage (hk : 0 < k) (s : SmallFourier.Step k)
    (hx : AtBits v 0 (join (join (code (label s.1)) (code (newPosition s)))
      (code (packedTable hk (label s.1)))))
    (hr : Runs (reverseSpan k) (reverseSize k) (reverseSteps k) v) :
    Reads v (reverseBits k) (code (pre s)) := by
  rw [packed_actual] at hx
  obtain ⟨hp,hb⟩ := at_join.mp hx
  obtain ⟨hf,hg⟩ := at_join.mp hp
  rw [Nat.zero_add] at hb hg
  have hs := search_action (j:=assigned s) (x:=fun i => itemNumber ((book s.1.1).1 i)) hr
    (fun _ i => ⟨(reads_word (item_numbered _)).mp (bookRecords_read hb i),item_bound _⟩)
    (itemBits_read (reads_at hg)) (item_bound _) (item_key s.2)
    (fun hz => fixedWord_run hz (assigned s).val _)
  exact (reads_seq hf).paired ((reads_word (fin_numbered _)).mpr hs)

theorem reverse_copy (s : SmallFourier.Step k) (hx : AtBits v 0 (code (post s))) :
    Reads v (takeMiddle k) (join (code (label s.1)) (code (newPosition s))) := by
  rw [post,← SmallGrowth.attach_pair] at hx
  exact takeMiddle_read hx

theorem forward_copy (s : SmallFourier.Step k) (hx : AtBits v 0 (code (pre s))) :
    Reads v id (join (code (label s.1)) (code (assigned s))) := by
  rw [pre,pair_join] at hx
  exact reads_seq hx

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Lookup
section

/-! # Random access to both bounded searches and all destination wires -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

variable {L D E I : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {Q : ℕ → DataBank}

theorem forwardSpan_fast : Fast forwardSpan := nplus input_width_fast renderSpan_fast
theorem reverseSpan_fast : Fast reverseSpan := nplus middleSize_fast renderSpan_fast
theorem forwardSize_fast : Fast forwardSize := searchSize_fast cap_fast slot_width_fast cell_width_fast
theorem reverseSize_fast : Fast reverseSize := searchSize_fast cap_fast itemSpan_fast slot_width_fast

theorem flipped_fast (hl : Fast L) (hs : TableBits S) : TableBits (fun q => flipped (L q) (S q)) :=
  fun {_} hi => joinAt_fast (digit_function_fast.comp hl)
    (beyond_fast (digit_function_fast.comp hl) hs) hs hi
theorem itemBits_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => itemBits (D q) (L q) (S q)) :=
  fun {_} hi => joinAt_fast (fast_const 1) (fixedWord_fast hd (fast_const 1))
    (flipped_fast hl hs) hi

theorem forwardBank_fast (hl : Fast L) : BinaryBank (fun q => forwardBank (L q)) :=
  fun {_} hi {_} hj => flipped_fast hl (beyond_fast (fast_const 1)
    (wordAt_fast (input_width_fast.comp hl) (itemSpan_fast.comp hl) hi)) hj

theorem firstSlot_fast (hl : Fast L) : TableBits (fun q i => labelBits (L q)+i) :=
  fun {_} hi => nplus (labelBits_fast.comp hl) hi
theorem identity_addr : TableBits (fun _ : ℕ => (id : ℕ → ℕ)) := fun {_} hi => hi

theorem forwardSteps_fast (hl : Fast L) : TableRows (fun q => forwardSteps (L q)) :=
  fun {_} hi => searchSteps_fast (forwardSpan_fast.comp hl) (cap_fast.comp hl)
    (slot_width_fast.comp hl) (cell_width_fast.comp hl)
    (stamps_fast (forwardSpan_fast.comp hl) identity_addr) (firstSlot_fast hl) (forwardBank_fast hl) hi
theorem forwardBits_fast (hl : Fast L) : TableBits (fun q => forwardBits (L q)) :=
  fun {_} hi => pushBoth_fast (forwardSpan_fast.comp hl) hl
    (searchBits_fast (forwardSpan_fast.comp hl) (cap_fast.comp hl)
      (slot_width_fast.comp hl) (cell_width_fast.comp hl)) hi
theorem reverseSteps_fast (hl : Fast L) : TableRows (fun q => reverseSteps (L q)) :=
  fun {_} hi => searchSteps_fast (reverseSpan_fast.comp hl) (cap_fast.comp hl)
    (itemSpan_fast.comp hl) (slot_width_fast.comp hl)
    (wordAt_fast (middleSize_fast.comp hl) (itemSpan_fast.comp hl))
    (itemBits_fast (reverseSpan_fast.comp hl) hl (firstSlot_fast hl))
    (stamps_fast (reverseSpan_fast.comp hl) identity_addr) hi
theorem reverseBits_fast (hl : Fast L) : TableBits (fun q => reverseBits (L q)) :=
  fun {_} hi => joinAt_fast (labelBits_fast.comp hl) identity_addr
    (searchBits_fast (reverseSpan_fast.comp hl) (cap_fast.comp hl)
      (itemSpan_fast.comp hl) (slot_width_fast.comp hl)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Assembly
section

/-! # Compile both clean path updates from a copy, diagram and bounded search -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

open SmallRows (diagramRoom diagramPrice)
variable {r w : ℕ} {O : ℕ → ℕ} {U : ℕ → Step}

def updateRoom (k r t : ℕ) := r+(0+(renderSpan k+(diagramRoom k+t)))
def updatePrice (k m r t : ℕ) := r+(diagramPrice k+(12*t+m)+diagramPrice k)+r
def UpdateArea (N k n m r t : ℕ) := 0 < k ∧ 0 < m ∧ 0 < r ∧ pathSpan k ≤ r ∧
  n+m+updateRoom k r t < N

theorem UpdateArea.copy (h : UpdateArea N k n m r t) : Windows N 0 n (n+m) r (n+m+r) 0 := by
  obtain ⟨_,hm,hr,_,hh⟩ := h
  unfold updateRoom at hh
  exact ⟨hr,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩
theorem UpdateArea.diag (h : UpdateArea N k n m r t) :
    DiagramArea N (n+m) (n+m+r) (n+m+r+renderSpan k) k := by
  obtain ⟨hk,hm,hr,hp,hh⟩ := h
  unfold updateRoom at hh
  exact ⟨hk,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩
theorem UpdateArea.answer (h : UpdateArea N k n m r t) :
    Windows N (n+m) (r+renderSpan k) n m (n+m+r+renderSpan k) t := by
  obtain ⟨_,hm,hr,_,hh⟩ := h
  unfold updateRoom at hh
  exact ⟨hm,Or.inr le_rfl,by omega,by omega,by omega,by omega⟩

def updateGate (h : UpdateArea N k n m r t) (hx : Accepts n r X)
    (hr : Live (r+renderSpan k) t U) (ho : Accepts (r+renderSpan k+t) m O) :=
  let c := windowEmit h.copy (idle_live n) hx
  let d := diagramGate h.diag
  c ++ (d ++ windowEmit h.answer hr ho ++ d) ++ c

theorem updateGate_fee (h : UpdateArea N k n m r t) (hx : Accepts n r X)
    (hr : Live (r+renderSpan k) t U) (ho : Accepts (r+renderSpan k+t) m O) :
    (updateGate h hx hr ho).length ≤ updatePrice k m r t := by
  have hc := (window_cost h.copy (idle_live n) hx).2
  have hd := diagramGate_fee h.diag
  have hg := (window_cost h.answer hr ho).2
  simp only [updateGate,List.length_append,updatePrice]
  omega

theorem updateGate_action {x : Bits n} {y : Bits m} (p : Label k) (z : Bits w)
    (h : UpdateArea N k n m (labelBits k+w) t) (hx : Accepts n (labelBits k+w) X)
    (hr : Live (labelBits k+w+renderSpan k) t U)
    (ho : Accepts (labelBits k+w+renderSpan k+t) m O)
    (h₁ : ∀ v, AtBits v 0 x → Reads v X (join (code p) z))
    (h₂ : ∀ v, AtBits v 0 (join (join (code p) z) (code (packedTable h.1 p))) →
      Runs (labelBits k+w+renderSpan k) t U v → Reads v O y)
    (hi : n ≤ N) (hu : n+m ≤ N) :
    run (updateGate h hx hr ho) (ReachPad hi (NandCompiler.ket x)) =
      ReachPad hu (NandCompiler.ket (join x y)) := by
  have hc := window_transfer (x:=x) (y:=join (code p) z) h.copy (idle_live n) hx
    (fun v hv _ => h₁ v hv)
  have hg := window_transfer (x:=join (join (code p) z) (code (packedTable h.1 p))) (y:=y)
    h.answer hr ho h₂
  exact transfer_clean (stage_wrap hc (table_transfer h.diag w p z) hg) h.2.2.2.2.le hi hu

end FourierSchur.SmallUniform

end
end
