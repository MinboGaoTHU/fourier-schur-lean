import Reference.Uniformity.Program

-- Small Uniform Chronology Rank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem profileSpan_fast : Fast profileSpan := by sorry

theorem rowPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => rowPort (l q) (i q)) := by sorry

theorem rankSize_fast (hl : Fast l) : Fast (fun q => rankSize (l q)) := by sorry

theorem rankBase_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => rankBase (l q) (i q)) := by sorry

theorem dropFlag_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => dropFlag (l q) (i q)) := by sorry

theorem nextRank_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => nextRank (l q) (i q)) := by sorry

theorem rankMove_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => rankMove (l q) (i q)) := by sorry

theorem rankWord_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => rankWord (l q) (i q)) := by sorry

theorem rankBody_fast (hl : Fast l) (hi : Fast i) :
    TableRows (fun q => rankBody (l q) (i q)) := by sorry

theorem rankCost_fast : Fast rankCost := by sorry

theorem rankRows_fast (hl : Fast l) :
    TableRows (fun q => rankRows (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stream
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (profileSpan k+2) (digits k) (fieldPort k a i) := by sorry

theorem fieldPort_read (hx : WordsAt v 0 x) (hz : FixedPair v (profileSpan k))
    (a : Option Bool) (i : Fin k) :
    Encodes v (digits k) (fieldPort k a i.val) (SmallRows.field a x i).val := by sorry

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
    Live (profileSpan k) (streamCost k) (streamRows k a) := by sorry

theorem stream_before (k : ℕ) :
    Available (profileSpan k+streamCost k) k (digits k+digits k) (streamBank k) := by sorry

theorem stream_action (hx : WordsAt v 0 x)
    (h : Runs (profileSpan k) (streamCost k) (streamRows k a) v) (i : Fin k) :
    Encodes v (digits k+digits k) (streamBank k i.val) (pairNumber (stream a x i)) := by sorry

theorem stream_fee (k : ℕ) : streamCost k < 16*SmallRows.streamPrice k := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stream Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    WordsAt v a (pairArray x) ↔ TableAt v a x := by sorry

theorem words_shift {x : Arr w k} (hx : WordsAt u₀ a x)
    (h : ∀ i < k*w, v i = u₀ (a+i)) : WordsAt v 0 x := by sorry

theorem keeps_words {x : Arr w k} (hx : WordsAt v a x) (h : Keeps b c v u₀)
    (he : a+k*w ≤ b ∨ b+c ≤ a) : WordsAt u₀ a x := by sorry

def streamGate (h : Windows N a (profileSpan k) b (tableSpan k (digits k)) c (streamCost k))
    (f : Option Bool) :=
  windowEmit h (stream_safe k f) (interleave_safe (stream_before k))

theorem streamGate_run {x : Profile k}
    (h : Windows N a (profileSpan k) b (tableSpan k (digits k)) c (streamCost k))
    (f : Option Bool) (s : Bits N) (hz : Blank (observe s) c (streamCost k)) (hx : WordsAt (observe s) a x) :
    ∃ y, run (streamGate h f) (ket s) = ket y ∧
      Toggled b (pairArray (stream f x)) (observe s) (observe y) := by sorry

variable {l i : ℕ → ℕ}
theorem fieldPort_fast (hl : Fast l) (f : Option Bool) (hi : Fast i) :
    TableBits (fun q => fieldPort (l q) f (i q)) := by sorry

theorem activeField_fast (hl : Fast l) (f : Option Bool) (hi : Fast i) :
    TableBits (fun q => activeField (l q) f (i q)) := by sorry

theorem sentinel_fast (hl : Fast l) : TableBits (fun q => sentinel (l q)) := by sorry

theorem streamStep_fast : Fast streamStep := by sorry

theorem streamCost_fast : Fast streamCost := by sorry

theorem streamAddr_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => streamAddr (l q) (i q)) := by sorry

theorem streamBank_fast (hl : Fast l) : BinaryBank (fun q => streamBank (l q)) := by sorry

theorem streamRows_fast (hl : Fast l) (f : Option Bool) :
    TableRows (fun q => streamRows (l q) f) := by sorry

variable {A B C W : ℕ → ℕ}
theorem digit_function_fast : Fast digits := by sorry

def streamOutputs (k : ℕ) := interleave (digits k+digits k) (streamBank k)
theorem interleave_index {M D : ℕ → ℕ} {G : ℕ → DataBank}
    (hm : Fast M) (hd : Fast (fun q : ℕ => D q.unpair.1))
    (hg : BinaryBank (fun q : ℕ => G q.unpair.1)) :
    Fast (fun q : ℕ => interleave (D q.unpair.1) (G q.unpair.1)
      (min q.unpair.2 (M q.unpair.1-1))) := by sorry

theorem stream_index (hl : Fast l) :
    Fast (fun q : ℕ => streamOutputs (l q.unpair.1) (min q.unpair.2 (rowDest (l q.unpair.1)-1))) := by sorry

theorem streamGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast l) (f : Option Bool)
    (h : ∀ q, Windows (W q) (A q) (profileSpan (l q)) (B q) (rowDest (l q)) (C q) (streamCost (l q))) :
    Uniform parameters W (fun q => streamGate (h q) f) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reclaim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Toggled b r s z := by sorry

theorem reclaim {x : Arr w k} {r : Arr d m} {p : Arr e n} {F G : Circuit N}
    (ha : a+n*e ≤ c) (hb : b+m*d ≤ c) (hh : a+n*e ≤ b ∨ b+m*d ≤ a)
    (s : Bits N) (hp : WordsAt (observe s) a p) (hz : Blank (observe s) c (k*w))
    (hf : Blank (observe s) (c+k*w) t) (hg : Blank (observe s) (c+k*w) u)
    (hF : ∀ z, WordsAt (observe z) a p → Blank (observe z) (c+k*w) t →
      ∃ y, run F (ket z) = ket y ∧ Toggled c x (observe z) (observe y))
    (hG : ∀ z, WordsAt (observe z) c x → Blank (observe z) (c+k*w) u →
      ∃ y, run G (ket z) = ket y ∧ Toggled b r (observe z) (observe y)) :
    ∃ y, run (F ++ G ++ F) (ket s) = ket y ∧ Toggled b r (observe s) (observe y) := by sorry

theorem blank_slice (h : Blank v c t) (he : a+b ≤ t) : Blank v (c+a) b := by sorry

theorem blank_weaken (h : Blank v c t) (he : b ≤ t) : Blank v c b := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Field Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem width_table (k : ℕ) : BitCircuit.width (Table (digits k) k) = rowDest k := by sorry

theorem field_room (k : ℕ) : rowDest k + streamCost k < fieldRoom k ∧
    rowDest k + scratch k (digits k) (cap k) ≤ fieldRoom k := by sorry

theorem field_stream (h : FieldArea N a b c k) :
    Windows N a (profileSpan k) c (rowDest k) (c+rowDest k) (streamCost k) := by sorry

theorem field_query (h : FieldArea N a b c k) :
    QueryArea N c b (c+rowDest k) k (digits k) (cap k) := by sorry

def fieldGate (h : FieldArea N a b c k) (f : Option Bool) :=
  streamGate (field_stream h) f ++ chunkQuery (field_query h) id ++ streamGate (field_stream h) f

theorem fieldGate_fee (h : FieldArea N a b c k) (f : Option Bool) :
    (fieldGate h f).length ≤ fieldPrice k := by sorry

theorem fieldGate_run (h : FieldArea N a b c k) (f : Option Bool) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (fieldRoom k)) :
    ∃ y, run (fieldGate h f) (ket s) = ket y ∧ Toggled b (get h.1 f x) (observe s) (observe y) := by sorry

theorem fieldSpan_fast : Fast fieldSpan := by sorry

variable {W A B C L : ℕ → ℕ}
theorem fieldGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, FieldArea (W q) (A q) (B q) (C q) (L q)) (f : Option Bool) :
    Uniform parameters W (fun q => fieldGate (h q) f) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rewire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem idle_live (n : ℕ) : Live n 0 noSteps := by sorry

def sendWords (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y) :=
  windowEmit h (idle_live n) (interleave_safe hy)
theorem sendWords_fee (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y) :
    (sendWords h hy).length = m*w := by sorry

theorem sendWords_run (h : Windows N a n b (m*w) c 0) (hy : Available n m w Y)
    (s : Bits N) {x : Arr w m}
    (hx : ∀ i : Fin m, ∀ j < w, observe s (a+Y i.val j) = (x i).val.testBit j) :
    ∃ y, run (sendWords h hy) (ket s) = ket y ∧ Toggled b x (observe s) (observe y) := by sorry

variable {W A B C L M D : ℕ → ℕ} {F : ℕ → DataBank}
theorem sendWords_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hm : Fast M) (hd : Fast D)
    (h : ∀ q, Windows (W q) (A q) (L q) (B q) (M q*D q) (C q) 0)
    (hy : ∀ q, Available (L q) (M q) (D q) (F q))
    (hf : BinaryBank (fun q : ℕ => F q.unpair.1)) :
    Uniform parameters W (fun q => sendWords (h q) (hy q)) := by sorry

open LabelConversion (digits)
open SmallCornersBits (cap)
open SmallRows (Profile)
def replicateWord (k : ℕ) : DataBank := fun _ => wordAt 0 (digits k) 0
theorem replicate_ready (hk : 0 < k) :
    Available (profileSpan k) (cap k) (digits k) (replicateWord k) := by sorry

theorem replicate_run (hk : 0 < k)
    (h : Windows N a (profileSpan k) b (fieldSpan k) c 0) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) :
    ∃ y, run (sendWords h (replicate_ready hk)) (ket s) = ket y ∧
      Toggled b (fun _ : Fin (cap k) => x ⟨0,hk⟩) (observe s) (observe y) := by sorry

theorem replicate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, Windows (W q) (A q) (profileSpan (L q)) (B q) (fieldSpan (L q)) (C q) 0) :
    Uniform parameters W (fun q => sendWords (h q) (replicate_ready (hk q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Row Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ y, run (rowRange U r) (ket s) = ket y ∧ RowChanges b r x (observe s) (observe y) := by sorry

theorem rowRange_fee {U : ℕ → Circuit N} (h : ∀ j : Fin k, (U j.val).length ≤ t) (r : ℕ) (hr : r ≤ k) :
    (rowRange U r).length ≤ r*t := by sorry

theorem row_disjoint (h : a+n ≤ b ∨ b+k*w ≤ a) (j : Fin k) :
    a+n ≤ b+j.val*w ∨ b+j.val*w+w ≤ a := by sorry

theorem row_room (h : b+k*w ≤ c) (j : Fin k) : b+j.val*w+w ≤ c := by sorry

theorem prior_disjoint (h : a+n ≤ b ∨ b+k*w ≤ a) (j : Fin k) :
    a+n ≤ b ∨ b+j.val*w ≤ a := by sorry

theorem fourRows_print {W : ℕ → ℕ} {U : ∀ q, ℕ → Circuit (W q)}
    (h : ∀ j : Fin 4, Uniform parameters W (fun q => U q j.val)) :
    Uniform parameters W (fun q => rowRange (U q) 4) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    FieldArea N a (b+j.val*fieldSpan k) c k := by sorry

theorem field_copy (h : FieldArea N a b c k) :
    Windows N a (profileSpan k) b (fieldSpan k) c 0 := by sorry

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
      Toggled (b+j.val*fieldSpan k) (packet h.1 x j) (observe s) (observe y) := by sorry

theorem packetGate_run (h : PacketArea N a b c k) (s : Bits N) {x : Profile k}
    (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (fieldRoom k)) :
    ∃ y, run (packetGate h) (ket s) = ket y ∧
      RowChanges b 4 (packet h.1 x) (observe s) (observe y) := by sorry

theorem packetGate_fee (h : PacketArea N a b c k) :
    (packetGate h).length ≤ 4*(fieldPrice k+fieldSpan k) := by sorry

variable {W A B C L : ℕ → ℕ}
theorem packetGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, PacketArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => packetGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Narrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (countPair (digits k)) (clampRows n z k X) := by sorry

theorem clamp_action {x : Index k} (hz : FixedPair v z) (hx : Encodes v (digits k) X x.val)
    (h : Runs n (countPair (digits k)) (clampRows n z k X) v) :
    Encodes v (digits k) (pairResult n (digits k)) (narrow x).val := by sorry

theorem narrow_bound (x : Fin (k+1)) : x.val < 2^digits k := by sorry

def itemNumber (x : SmallCornersBits.Item k) :=
  field 1 (field (digits k) x.2.2.val x.2.1.val) x.1.toNat
def itemSpan (k : ℕ) := 1+(digits k+digits k)
theorem item_bound (x : SmallCornersBits.Item k) :
    itemNumber x < 2^itemSpan k := by sorry

variable {l e d : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem clampRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hb : TableBits B) :
    TableRows (fun q => clampRows (l q) (e q) (d q) (B q)) := by sorry

theorem itemSpan_fast : Fast itemSpan := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Item
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (itemCost k) (itemRows n z k X Y Z) := by sorry

theorem item_before (n k : ℕ) : Accepts (n+itemCost k) (itemSpan k) (itemWord n k) := by sorry

theorem item_action {x y t : Index k} (hz : FixedPair v z) (hx : Encodes v (digits k) X x.val)
    (hy : Encodes v (digits k) Y y.val) (ht : Encodes v (digits k) Z t.val)
    (h : Runs n (itemCost k) (itemRows n z k X Y Z) v) :
    Encodes v (itemSpan k) (itemWord n k) (itemNumber (lineItem x y t)) := by sorry

variable {l d e : ℕ → ℕ} {A B C : ℕ → ℕ → ℕ}
theorem itemCost_fast : Fast itemCost := by sorry

theorem itemA_fast (hl : Fast l) (hd : Fast d) :
    Fast (fun q => itemA (l q) (d q)) := by sorry

theorem itemB_fast (hl : Fast l) (hd : Fast d) :
    Fast (fun q => itemB (l q) (d q)) := by sorry

theorem fixedTap_fast (hl : Fast l) : TableBits (fun q _ => l q) := by sorry

theorem three_parts {i j : ℕ → ℕ} (hl : Fast l) (hd : Fast d) (hi : Fast i) (hj : Fast j) :
    TableBits (fun q => joinAt 1 (fun _ => l q)
      (joinAt (d q) (pairResult (i q) (d q)) (pairResult (j q) (d q)))) := by sorry

theorem itemWord_fast (hl : Fast l) (hd : Fast d) :
    TableBits (fun q => itemWord (l q) (d q)) := by sorry

theorem itemRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d)
    (ha : TableBits A) (hb : TableBits B) (hc : TableBits C) :
    TableRows (fun q => itemRows (l q) (e q) (d q) (A q) (B q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Corners
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (packetSpan k) (digits k) (packetWire k j i) := by sorry

theorem packetWire_read (hp : PacketAt v 0 p) (j : Fin 4) (i : Fin (cap k)) :
    Encodes v (digits k) (packetWire k j.val i.val) (p j i).val := by sorry

theorem corner_ready (k i : ℕ) (hi : i < cap k+cap k) :
    Accepts (packetSpan k+2) (digits k) (leadingPort k i) ∧
    Accepts (packetSpan k+2) (digits k) (coordPort k i) ∧
    Accepts (packetSpan k+2) (digits k) (indexPort k i) := by sorry

def CornerRead (v : ℕ → Bool) (p : Bundle k) (i : Fin (cap k+cap k)) :=
  ∃ x y z : Index k, Encodes v (digits k) (leadingPort k i.val) x.val ∧
    Encodes v (digits k) (coordPort k i.val) y.val ∧
    Encodes v (digits k) (indexPort k i.val) z.val ∧
    cornerRecords (render p) i = lineItem x y z

theorem corner_read (hk : 0 < k) (hp : PacketAt v 0 p) (hz : FixedPair v (packetSpan k))
    (i : Fin (cap k+cap k)) : CornerRead v p i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Render
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live (packetSpan k) (renderCost k) (renderRows k) := by sorry

theorem render_before (k : ℕ) :
    Available (packetSpan k+renderCost k) (renderCount k) (itemSpan k) (renderBank k) := by sorry

theorem render_action (hk : 0 < k) (hp : PacketAt v 0 p)
    (h : Runs (packetSpan k) (renderCost k) (renderRows k) v) (i : Fin (renderCount k)) :
    Encodes v (itemSpan k) (renderBank k i.val) (Rendered p i).val := by sorry

theorem render_fee (k : ℕ) : renderCost k < 16*renderPrice k := by sorry

def renderGate (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k)) :=
  windowEmit h (render_safe k) (interleave_safe (render_before k))

theorem renderGate_fee (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k)) :
    (renderGate h).length ≤ 192*renderPrice k+renderSpan k := by sorry

theorem packet_shift {y : ℕ → Bool} (hp : PacketAt y a p)
    (h : ∀ i < packetSpan k, v i = y (a+i)) : PacketAt v 0 p := by sorry

theorem renderGate_run (hk : 0 < k)
    (h : Windows N a (packetSpan k) b (renderSpan k) c (renderCost k))
    (s : Bits N) (hp : PacketAt (observe s) a p) (hz : Blank (observe s) c (renderCost k)) :
    ∃ y, run (renderGate h) (ket s) = ket y ∧ Toggled b (Rendered p) (observe s) (observe y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Render TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem packetSpan_fast : Fast packetSpan := by sorry

theorem packetWire_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => packetWire (l q) (e q) (i q)) := by sorry

theorem relative_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => if i q < l q then i q-1 else i q-l q) := by sorry

theorem cornerPos_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => cornerPos (l q) (i q)) := by sorry

theorem countPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => countPort (l q) (i q)) := by sorry

theorem leadingPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => leadingPort (l q) (i q)) := by sorry

theorem coordPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => coordPort (l q) (i q)) := by sorry

theorem indexPort_fast (hl : Fast l) (hi : Fast i) :
    TableBits (fun q => indexPort (l q) (i q)) := by sorry

theorem renderBase_fast (hl : Fast l) (hi : Fast i) :
    Fast (fun q => renderBase (l q) (i q)) := by sorry

theorem renderBank_fast (hl : Fast l) :
    BinaryBank (fun q => renderBank (l q)) := by sorry

theorem renderCount_fast : Fast renderCount := by sorry

theorem renderSpan_fast : Fast renderSpan := by sorry

theorem renderCost_fast : Fast renderCost := by sorry

theorem renderRows_fast (hl : Fast l) : TableRows (fun q => renderRows (l q)) := by sorry

variable {W A B C : ℕ → ℕ}
theorem renderGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast l)
    (h : ∀ q, Windows (W q) (A q) (packetSpan (l q)) (B q) (renderSpan (l q)) (C q) (renderCost (l q))) :
    Uniform parameters W (fun q => renderGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reclaim Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Toggled b z s u₀ := by sorry

theorem reclaim_rows {x : Fin k → Arr w m} {z : Arr d r} {F G : Circuit N}
    {P : (ℕ → Bool) → Prop} (hp : ∀ v y, P v → Keeps c (inputSpan k m w) v y → P y)
    (ha : ∀ v y, P v → Keeps b (r*d) v y → P y) (hb : b+r*d ≤ c)
    (s : Bits N) (hs : P (observe s)) (hz : Blank (observe s) c (inputSpan k m w))
    (hf : Blank (observe s) (c+inputSpan k m w) t) (hg : Blank (observe s) (c+inputSpan k m w) u)
    (hF : ∀ s, P (observe s) → Blank (observe s) (c+inputSpan k m w) t →
      ∃ y, run F (ket s) = ket y ∧ RowChanges c k x (observe s) (observe y))
    (hG : ∀ s, MatrixAt (observe s) c x → Blank (observe s) (c+inputSpan k m w) u →
      ∃ y, run G (ket s) = ket y ∧ Toggled b z (observe s) (observe y)) :
    ∃ y, run (F ++ G ++ F) (ket s) = ket y ∧ Toggled b z (observe s) (observe y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Profile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    packetSpan k + renderCost k < profileRoom k := by sorry

theorem profile_packet (h : ProfileArea N a b c k) :
    PacketArea N a c (c+packetSpan k) k := by sorry

theorem profile_render (h : ProfileArea N a b c k) :
    Windows N c (packetSpan k) b (renderSpan k) (c+packetSpan k) (renderCost k) := by sorry

def profileGate (h : ProfileArea N a b c k) :=
  packetGate (profile_packet h) ++ renderGate (profile_render h) ++ packetGate (profile_packet h)

theorem profileGate_fee (h : ProfileArea N a b c k) : (profileGate h).length ≤ profileFee k := by sorry

theorem profileGate_run (h : ProfileArea N a b c k) (s : Bits N)
    {x : Profile k} (hx : WordsAt (observe s) a x) (hz : Blank (observe s) c (profileRoom k)) :
    ∃ y, run (profileGate h) (ket s) = ket y ∧ Toggled b (Rendered (packet h.1 x)) (observe s) (observe y) := by sorry

variable {W A B C L : ℕ → ℕ}
theorem profileGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, ProfileArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => profileGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    answer x q i = answer x z j := by sorry

theorem same_query (hk : 0 < k) (x : Table w k) {q z : Arr w m} {i j : Fin m} (h : q i = z j) :
    query hk q x i = query hk z x j := by sorry

def rowPart (_hk : 0 < k) (i : Fin k) : Fin (blocks k) :=
  ⟨i.val/spanSize k,(Nat.div_lt_iff_lt_mul (SmallValid.span_pos k)).mpr
    (i.isLt.trans_le (SmallValid.fits k))⟩
def rowCell (i : Fin k) : Fin (spanSize k) := ⟨i.val%spanSize k,Nat.mod_lt _ (SmallValid.span_pos k)⟩

theorem explicit_cell (hk : 0 < k) (i : Fin k) :
    chunks hk (rowPart hk i) (rowCell i) = i := by sorry

def grouped (hk : 0 < k) (x : Table (digits k) k) : Chunks k :=
  fun a => query hk (group hk a) x

theorem explicit_gather (hk : 0 < k) (x : Table (digits k) k) (i : Fin k) :
    gather hk (grouped hk x) i = grouped hk x (rowPart hk i) (rowCell i) := by sorry

def groupSpan (k : ℕ) := inputSpan (blocks k) (spanSize k) (digits k)
def gatherBank (k i : ℕ) :=
  wordAt ((i/spanSize k)*(spanSize k*digits k)) (digits k) (i%spanSize k)

theorem gather_ready (hk : 0 < k) : Available (groupSpan k) k (digits k) (gatherBank k) := by sorry

def gatherGate (hk : 0 < k) (h : Windows N a (groupSpan k) b (profileSpan k) c 0) :=
  sendWords h (gather_ready hk)

theorem gatherGate_run (hk : 0 < k) (h : Windows N a (groupSpan k) b (profileSpan k) c 0)
    (s : Bits N) {x : Table (digits k) k} (hx : MatrixAt (observe s) a (grouped hk x)) :
    ∃ y, run (gatherGate hk h) (ket s) = ket y ∧
      Toggled b (gather hk (grouped hk x)) (observe s) (observe y) := by sorry

theorem groupSpan_fast : Fast groupSpan := by sorry

theorem gatherBank_fast {l : ℕ → ℕ} (hl : Fast l) :
    BinaryBank (fun q => gatherBank (l q)) := by sorry

variable {W A B C L : ℕ → ℕ}
theorem gatherGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, Windows (W q) (A q) (groupSpan (L q)) (B q) (profileSpan (L q)) (C q) 0) :
    Uniform parameters W (fun q => gatherGate (hk q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Groups
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    QueryArea N a (groupDest b k j) c k (digits k) (spanSize k) := by sorry

def groupStep (h : GroupArea N a b c k) (j : ℕ) :=
  chunkQuery (group_window h j) (keyNumbers false k j)
def groupGate (h : GroupArea N a b c k) := rowRange (groupStep h) (blocks k)

theorem groupGate_run (h : GroupArea N a b c k) (s : Bits N) {x : Table (digits k) k}
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (groupRoom k)) :
    ∃ y, run (groupGate h) (ket s) = ket y ∧
      RowChanges b (blocks k) (grouped h.1 x) (observe s) (observe y) := by sorry

theorem groupGate_fee (h : GroupArea N a b c k) : (groupGate h).length ≤ groupFee k := by sorry

theorem groupGate_length (h : GroupArea N a b c k) :
    blocks k ≤ (groupGate h).length := by sorry

theorem groupRoom_fast : Fast groupRoom := by sorry

variable {W A B C L : ℕ → ℕ}
theorem groupDest_fast {J : ℕ → ℕ} (hb : Fast B) (hl : Fast L) (hj : Fast J) :
    Fast (fun q => groupDest (B q) (L q) (J q)) := by sorry

theorem groupStep_print {J : ℕ → ℕ} (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hj : Fast J) (h : ∀ q, GroupArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => groupStep (h q) (J q)) := by sorry

theorem groupGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (h : ∀ q, GroupArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => groupGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Lengths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    GroupArea N a c (c+groupSpan k) k := by sorry

theorem length_gather (h : LengthArea N a b c k) :
    Windows N c (groupSpan k) b (profileSpan k) (c+groupSpan k) 0 := by sorry

def lengthGate (h : LengthArea N a b c k) :=
  groupGate (length_groups h) ++ gatherGate h.1 (length_gather h) ++ groupGate (length_groups h)

theorem lengthGate_run (h : LengthArea N a b c k) (s : Bits N) {x : Table (digits k) k}
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (lengthRoom k)) :
    ∃ y, run (lengthGate h) (ket s) = ket y ∧
      Toggled b (gather h.1 (grouped h.1 x)) (observe s) (observe y) := by sorry

theorem lengthGate_fee (h : LengthArea N a b c k) :
    (lengthGate h).length ≤ lengthFee k := by sorry

variable {W A B C L : ℕ → ℕ}
theorem lengthGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (h : ∀ q, LengthArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => lengthGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (z+2) (digits k) (widenWord z k X) := by sorry

theorem widenWord_read (x : Fin k) (hz : FixedPair v z) (hx : Encodes v (bits k) X x.val) :
    Encodes v (digits k) (widenWord z k X) (expand x).val := by sorry

def firstCoord (k i : ℕ) := widenWord (pathSpan k) k (wordAt 0 (rawStride k) i)
def otherCoord (k i : ℕ) := widenWord (pathSpan k) k (beyond (bits k) (wordAt 0 (rawStride k) i))

theorem coord_before (i : Fin k) :
    Accepts (pathSpan k+2) (digits k) (firstCoord k i.val) ∧
    Accepts (pathSpan k+2) (digits k) (otherCoord k i.val) := by sorry

theorem coord_read (hp : WordsAt v 0 (pathWords p)) (hz : FixedPair v (pathSpan k)) (i : Fin k) :
    Encodes v (digits k) (firstCoord k i.val) (expand (p.data i).1).val ∧
    Encodes v (digits k) (otherCoord k i.val) (expand (p.data i).2).val := by sorry

variable {l : ℕ → ℕ} {B : ℕ → DataBank}
theorem pathSpan_fast : Fast pathSpan := by sorry

theorem widenWord_fast (hl : Fast l) (hb : BinaryBank B) :
    BinaryBank (fun q i => widenWord (pathSpan (l q)) (l q) (B q i)) := by sorry

theorem firstCoord_fast (hl : Fast l) : BinaryBank (fun q => firstCoord (l q)) := by sorry

theorem otherCoord_fast (hl : Fast l) : BinaryBank (fun q => otherCoord (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cellRows_safe (k : ℕ) : Live (pathSpan k) (cellCost k) (cellRows k) := by sorry

theorem cellBankAt_ready (k : ℕ) :
    Available (pathSpan k+cellCost k) k (digits k+digits k) (cellBankAt k) := by sorry

theorem successor_entry (x : Fin k) :
    (SmallValid.incr (expand x)).val = (idx k (x.val+1)).val := by sorry

theorem cellRows_action (hp : WordsAt v 0 (pathWords p))
    (h : Runs (pathSpan k) (cellCost k) (cellRows k) v) (i : Fin k) :
    Encodes v (digits k+digits k) (cellBankAt k i.val) (pairArray (records p) i).val := by sorry

theorem cellCost_bound (hk : 0 < k) : cellCost k < 16*recordPrice k := by sorry

def recordGate (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k)) :=
  windowEmit h (cellRows_safe k) (interleave_safe (cellBankAt_ready k))

theorem recordGate_fee (hk : 0 < k)
    (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k)) :
    (recordGate h).length ≤ 192*recordPrice k+rowDest k := by sorry

theorem recordGate_run (h : Windows N a (pathSpan k) b (rowDest k) c (cellCost k))
    (s : Bits N) (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (cellCost k)) :
    ∃ y, run (recordGate h) (ket s) = ket y ∧
      Toggled b (pairArray (records p)) (observe s) (observe y) := by sorry

variable {W A B C L I : ℕ → ℕ}

theorem cellCost_fast : Fast cellCost := by sorry

theorem cellStart_fast (hl : Fast L) (hi : Fast I) :
    Fast (fun q => cellStart (L q) (I q)) := by sorry

theorem cellRows_fast (hl : Fast L) : TableRows (fun q => cellRows (L q)) := by sorry

theorem cellBankAt_fast (hl : Fast L) : BinaryBank (fun q => cellBankAt (L q)) := by sorry

theorem recordGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, Windows (W q) (A q) (pathSpan (L q)) (B q) (rowDest (L q)) (C q) (cellCost (L q))) :
    Uniform parameters W (fun q => recordGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Height
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem width_chunks (k : ℕ) : BitCircuit.width (SmallRows.Chunks k) = groupSpan k := by sorry

theorem width_profile (k : ℕ) : BitCircuit.width (SmallRows.Profile k) = profileSpan k := by sorry

theorem height_room (hk : 0 < k) : rowDest k+cellCost k < rowRoom k ∧
    rowDest k+lengthRoom k ≤ rowRoom k := by sorry

theorem height_record (h : HeightArea N a b c k) :
    Windows N a (pathSpan k) c (rowDest k) (c+rowDest k) (cellCost k) := by sorry

theorem height_length (h : HeightArea N a b c k) :
    LengthArea N c b (c+rowDest k) k := by sorry

def heightGate (h : HeightArea N a b c k) :=
  recordGate (height_record h) ++ lengthGate (height_length h) ++ recordGate (height_record h)

theorem heightGate_fee (h : HeightArea N a b c k) : (heightGate h).length ≤ rowPrice k := by sorry

theorem heightGate_run (h : HeightArea N a b c k) (s : Bits N)
    {p : Path k} (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (rowRoom k)) :
    ∃ y, run (heightGate h) (ket s) = ket y ∧ Toggled b (lengthsOf h.1 p) (observe s) (observe y) := by sorry

variable {W A B C L : ℕ → ℕ}
theorem heightGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, HeightArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => heightGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Diagram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem width_render (k : ℕ) : dataWidth k = renderSpan k := by sorry

theorem width_fields (k : ℕ) :
    width (SparseLookup.Arr (digits k) (cap k)) = fieldSpan k := by sorry

theorem width_packet (k : ℕ) : width (SmallRows.Bundle k) = packetSpan k := by sorry

theorem diagram_room (k : ℕ) : profileSpan k+rowRoom k ≤ diagramRoom k ∧
    profileSpan k+profileRoom k ≤ diagramRoom k := by sorry

theorem diagram_height (h : DiagramArea N a b c k) :
    HeightArea N a c (c+profileSpan k) k := by sorry

theorem diagram_profile (h : DiagramArea N a b c k) :
    ProfileArea N c b (c+profileSpan k) k := by sorry

def diagramGate (h : DiagramArea N a b c k) :=
  heightGate (diagram_height h) ++ profileGate (diagram_profile h) ++ heightGate (diagram_height h)

theorem diagramGate_fee (h : DiagramArea N a b c k) : (diagramGate h).length ≤ diagramPrice k := by sorry

theorem diagramGate_run (h : DiagramArea N a b c k) (s : Bits N)
    {p : Path k} (hp : WordsAt (observe s) a (pathWords p)) (hz : Blank (observe s) c (diagramRoom k)) :
    ∃ y, run (diagramGate h) (ket s) = ket y ∧
      Toggled b (Rendered (packet h.1 (lengthsOf h.1 p))) (observe s) (observe y) := by sorry

variable {W A B C L : ℕ → ℕ}
theorem diagramGate_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) (hl : Fast L)
    (h : ∀ q, DiagramArea (W q) (A q) (B q) (C q) (L q)) :
    Uniform parameters W (fun q => diagramGate (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fin_numbered (x : Fin n) : Numbered x x.val := by sorry

theorem bool_numbered (x : Bool) : Numbered x x.toNat := by sorry

theorem pair_numbered {x : A} {y : B} {u₀ t₀ : ℕ}
    (hx : Numbered x u₀) (hy : Numbered y t₀) (hu : u₀ < 2^width A) :
    Numbered (x,y) (field (width A) t₀ u₀) := by sorry

theorem packed_read {x : Packed n A} {y : Arr (width A) n}
    (hy : ∀ i, Numbered (x.data i) (y i).val) :
    AtBits v a (code x) ↔ WordsAt v a y := by sorry

theorem path_read (p : Path k) : AtBits v a (code p) ↔ WordsAt v a (pathWords p) := by sorry

theorem item_numbered (x : Item k) : Numbered x (itemNumber x) := by sorry

abbrev PackedBook (k : ℕ) := Packed (cap k+cap k) (Item k)
def asBook (y : SmallCornersBits.Data k) : PackedBook k := ⟨cornerRecords y⟩
def asLines (x : PackedBook k) : SmallCornersBits.Data k :=
  (fun i => x.data (i.castAdd (cap k)),fun i => x.data (Fin.natAdd (cap k) i))

theorem book_left (y : SmallCornersBits.Data k) : asLines (asBook y) = y := by sorry

theorem book_right (x : PackedBook k) : asBook (asLines x) = x := by sorry

def bookEquiv (k : ℕ) : SmallCornersBits.Data k ≃ PackedBook k :=
  ⟨asBook,asLines,book_left,book_right⟩

theorem packed_book_read (p : SmallRows.Bundle k) :
    AtBits v a (code (asBook (SmallRows.render p))) ↔ WordsAt v a (Rendered p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem at_join : AtBits v a (join x y) ↔ AtBits v a x ∧ AtBits v (a+n) y := by sorry

theorem at_pair {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B} :
    AtBits v a (code (x,y)) ↔ AtBits v a (code x) ∧ AtBits v (a+BitCircuit.width A) (code y) := by sorry

theorem at_zero : AtBits v a (zeros n) ↔ Blank v a n := by sorry

theorem read_all (x : Bits n) : AtBits (observe x) 0 x := by sorry

theorem read_ext {x y : Bits n} (h : AtBits (observe x) 0 y) : x = y := by sorry

theorem at_preserved (hx : AtBits v a x) (h : Keeps b t v u₀)
    (ha : a+n ≤ b ∨ b+t ≤ a) : AtBits u₀ a x := by sorry

theorem all_input (x : Bits n) :
    AtBits (observe (join x (zeros (m+t)))) 0 x ∧
      Blank (observe (join x (zeros (m+t)))) n m ∧
      Blank (observe (join x (zeros (m+t)))) (n+m) t := by sorry

theorem all_output {s : Bits (n+(m+t))} (h : Keeps n m (observe (join x (zeros (m+t)))) (observe s))
    (hy : AtBits (observe s) n y) : s = join x (join y (zeros t)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem book_exact (hk : 0 < k) (x : Label k) : asLines (packedTable hk x) = SmallGrowth.table hk x := by sorry

theorem book_area (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    DiagramArea (bookSize k a w) 0 (labelBits k+a) (labelBits k+a+renderSpan k) k := by sorry

def bookGate (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :=
  diagramGate (book_area hk a h)

theorem bookGate_fee (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    (bookGate hk a h).length ≤ diagramPrice k := by sorry

theorem bookGate_load (hk : 0 < k) (a : ℕ) (h : diagramRoom k ≤ w) :
    Loads (packedTable hk) a w (bookGate hk a h) := by sorry

variable {L A E : ℕ → ℕ}
theorem bookSize_fast (hl : Fast L) (ha : Fast A) (he : Fast E) :
    Fast (fun q => bookSize (L q) (A q) (E q)) := by sorry

theorem bookGate_print (hl : Fast L) (ha : Fast A) (he : Fast E) (hk : ∀ q, 0 < L q)
    (h : ∀ q, diagramRoom (L q) ≤ E q) :
    Uniform parameters (fun q => bookSize (L q) (A q) (E q))
      (fun q => bookGate (hk q) (A q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Bit Xor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem xor_load (h : BitXor b y v u₀) (hz : Blank v b m) : AtBits u₀ b y := by sorry

theorem xor_clear (h : BitXor b y v u₀) (hy : AtBits v b y) : Blank u₀ b m := by sorry

theorem xor_restore {p z : ℕ → Bool} (hb : b+m ≤ c) (hz : Blank v c n)
    (hf : BitXor c x v p) (hg : BitXor b y p u₀) (hh : BitXor c x u₀ z) : BitXor b y v z := by sorry

theorem xor_array {Y : SparseLookup.Arr t k} {z : Bits (k*t)}
    (h : Toggled b Y v u₀)
    (hy : ∀ v, AtBits v b z ↔ WordsAt v b Y) : BitXor b z v u₀ := by sorry

theorem window_transfer {r : ℕ → Step} {o : ℕ → ℕ}
    (h : Windows N a n b m c t) (hr : Live n t r) (ho : Accepts (n+t) m o)
    (hv : ∀ v, AtBits v 0 x → Runs n t r v → ∀ i : Fin m, v (o i.val) = y i) :
    Transfer (windowEmit h hr ho) a b c t x y := by sorry

theorem table_transfer (h : DiagramArea N a b c k) (l : ℕ) (p : SmallValid.Label k)
    (r : Bits l) :
    Transfer (diagramGate h) a b c (SmallRows.diagramRoom k)
      (join (code p) r) (code (packedTable h.1 p)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem transfer_more (h : Transfer F a b c t x y) (ht : t ≤ u) : Transfer F a b c u x y := by sorry

theorem transfer_wrap (h : Transfer F a c (c+r) t x z) (hab : a+n ≤ b ∨ b+m ≤ a)
    (ha : a+n ≤ c) (hb : b+m ≤ c)
    (hg : ∀ s, AtBits (observe s) a x → AtBits (observe s) c z → Blank (observe s) (c+r) u →
      ∃ p, run G (ket s) = ket p ∧ BitXor b y (observe s) (observe p)) :
    Transfer (F ++ G ++ F) a b c (r+(t+u)) x y := by sorry

theorem stage_wrap {p : ℕ} {D : Circuit N} {v : Bits p}
    (hc : Transfer F 0 (n+m) (n+m+r) 0 x z)
    (hd : Transfer D (n+m) (n+m+r) (n+m+r+p) t z v)
    (hg : Transfer G (n+m) n (n+m+r+p) u (join z v) y) :
    Transfer (F ++ (D ++ G ++ D) ++ F) 0 n (n+m) (r+(0+(p+(t+u)))) x y := by sorry

theorem transfer_clean (h : Transfer F 0 n (n+m) t x y) (hw : n+m+t ≤ N) (hi : n ≤ N) (ho : n+m ≤ N) :
    run F (ReachPad hi (ket x)) = ReachPad ho (ket (join x y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Find
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (missSize w*m) (missRows n z w X Y) := by sorry

theorem miss_before (n w m : ℕ) :
    Accepts (n+missSize w*m) m (missFlag n w) := by sorry

theorem miss_action {x y i : ℕ} (hz : FixedPair v z)
    (h : Runs n (missSize w*m) (missRows n z w X Y) v) (hi : i < m)
    (ha : Encodes v w (X i) x) (hb : Encodes v w Y y) (hx : x < 2^w) (hy : y < 2^w) :
    v (missFlag n w i) = !decide (x = y) := by sorry

def selectCost (m w d : ℕ) := missSize w*m+scanCost m d
def selectOffset (n m w : ℕ) := n+missSize w*m
def selectWord (n m w d : ℕ) := scanPrev (selectOffset n m w) d m
def selectRows (n z m w d : ℕ) (X : DataBank) (Y : ℕ → ℕ) (A : DataBank) :=
  concatAt (missSize w*m) (missRows n z w X Y)
    (scanRows (selectOffset n m w) d (missFlag n w) A)

theorem selected_safe (hz : z+2 ≤ n) (hx : Available n m w X) (hy : Accepts n w Y)
    (ha : Available n m d A) :
    Live n (selectCost m w d) (selectRows n z m w d X Y A) := by sorry

theorem selected_before (n m w d : ℕ) :
    Accepts (n+selectCost m w d) d (selectWord n m w d) := by sorry

theorem selected_action {j : Fin m} {y r : ℕ} {x : Fin m → ℕ}
    (hz : FixedPair v z) (h : Runs n (selectCost m w d) (selectRows n z m w d X Y A) v)
    (hx : ∀ i, Encodes v w (X i.val) (x i) ∧ x i < 2^w)
    (hy : Encodes v w Y y) (hu : y < 2^w) (he : ∀ i, x i = y ↔ i = j)
    (hr : Encodes v d (A j.val) r) : Encodes v d (selectWord n m w d) r := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Find TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (searchSize m w d) (searchSteps n m w d X Y A) := by sorry

theorem search_before (n m w d : ℕ) :
    Accepts (n+searchSize m w d) d (searchBits n m w d) := by sorry

theorem search_action {j : Fin m} {y r : ℕ} {x : Fin m → ℕ}
    (h : Runs n (searchSize m w d) (searchSteps n m w d X Y A) v)
    (hx : FixedPair v n → ∀ i, Encodes v w (X i.val) (x i) ∧ x i < 2^w)
    (hy : FixedPair v n → Encodes v w Y y) (hu : y < 2^w) (he : ∀ i, x i = y ↔ i = j)
    (hr : FixedPair v n → Encodes v d (A j.val) r) : Encodes v d (searchBits n m w d) r := by sorry

variable {l z h e f i : ℕ → ℕ} {B C : ℕ → DataBank} {D : ℕ → ℕ → ℕ}

theorem missSize_fast (he : Fast e) :
    Fast (fun q => missSize (e q)) := by sorry

theorem missBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => missBase (l q) (e q) (i q)) := by sorry

theorem missFlag_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => missFlag (l q) (e q)) := by sorry

theorem missRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e)
    (hb : BinaryBank B) (hd : TableBits D) :
    TableRows (fun q => missRows (l q) (z q) (e q) (B q) (D q)) := by sorry

theorem selectCost_fast (hh : Fast h) (he : Fast e) (hf : Fast f) :
    Fast (fun q => selectCost (h q) (e q) (f q)) := by sorry

theorem selectOffset_fast (hl : Fast l) (hh : Fast h) (he : Fast e) :
    Fast (fun q => selectOffset (l q) (h q) (e q)) := by sorry

theorem selectWord_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => selectWord (l q) (h q) (e q) (f q)) := by sorry

theorem selectRows_fast (hl : Fast l) (hz : Fast z) (hh : Fast h) (he : Fast e) (hf : Fast f)
    (hb : BinaryBank B) (hd : TableBits D) (hc : BinaryBank C) :
    TableRows (fun q => selectRows (l q) (z q) (h q) (e q) (f q) (B q) (D q) (C q)) := by sorry

theorem searchSize_fast (hh : Fast h) (he : Fast e) (hf : Fast f) :
    Fast (fun q => searchSize (h q) (e q) (f q)) := by sorry

theorem searchBits_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => searchBits (l q) (h q) (e q) (f q)) := by sorry

theorem searchSteps_fast (hl : Fast l) (hh : Fast h) (he : Fast e) (hf : Fast f)
    (hb : BinaryBank B) (hd : TableBits D) (hc : BinaryBank C) :
    TableRows (fun q => searchSteps (l q) (h q) (e q) (f q) (B q) (D q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pair_join (x : A) (y : B) : code (x,y) = join (code x) (code y) := by sorry

theorem Reads.joined {x : Bits n} {y : Bits m}
    (hx : Reads v X x) (hy : Reads v Y y) :
    Reads v (joinAt n X Y) (join x y) := by sorry

theorem Reads.paired {x : A} {y : B} (hx : Reads v X (code x)) (hy : Reads v Y (code y)) :
    Reads v (joinAt (width A) X Y) (code (x,y)) := by sorry

theorem reads_word {x : A} (h : Numbered x a) : Reads v X (code x) ↔ Encodes v (width A) X a := by sorry

theorem reads_packed {x : Packed n A} (h : ∀ i, Reads v (Z i.val) (code (x.data i))) :
    Reads v (interleave (width A) Z) (code x) := by sorry

theorem reads_seq {x : Bits n} (h : AtBits v 0 x) : Reads v id x := by sorry

theorem reads_at {x : Bits n} (h : AtBits v a x) : Reads v (fun i => a+i) x := by sorry

theorem seq_safe (n : ℕ) : Accepts n n id := by sorry

theorem seq_at (a n : ℕ) : Accepts (a+n) n (fun i => a+i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads v X (code x) ∧ Reads v (beyond (width A) X) (code y) := by sorry

theorem reads_packed_at {A : Type} [Encoding A] {x : Packed k A}
    (h : AtBits v a (code x)) (i : Fin k) :
    Reads v (wordAt a (width A) i.val) (code (x.data i)) := by sorry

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
    (h : Reads v X (code (Fin.castLE (Nat.le_succ k) x))) : Reads v X (code x) := by sorry

theorem takePath_read {p : Path k} {c : CellPos k} (h : AtBits v a (code (extend p c))) :
    Reads v (takePath a k) (code p) := by sorry

theorem takeMiddle_read {p : Label k} {c : CellPos k}
    (h : AtBits v 0 (code (attach p c))) :
    Reads v (takeMiddle k) (join (code p) (code c)) := by sorry

theorem takePath_safe (a k : ℕ) : Accepts (a+pathSpan (k+1)) (pathSpan k) (takePath a k) := by sorry

theorem takeMiddle_safe (k : ℕ) : Accepts (SmallLayer.after k) (middleSize k) (takeMiddle k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Push
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads v (widenWord z k X) (code (Fin.castLE (Nat.le_succ k) x)) := by sorry

theorem pushPath_read {p : Path k} {c : CellPos k} (hz : FixedPair v z)
    (hp : AtBits v a (code p)) (hc : Reads v Y (code c)) :
    Reads v (pushPath z a k Y) (code (extend p c)) := by sorry

theorem pushBoth_read {p : Label k} {c : CellPos k} (hz : FixedPair v z)
    (hp : AtBits v 0 (code p)) (hc : Reads v Y (code c)) :
    Reads v (pushBoth z k Y) (code (attach p c)) := by sorry

theorem pushPath_safe (ha : a+pathSpan k ≤ z) (hy : Accepts (z+t) (cellSize k) Y) (ht : 2 ≤ t) :
    Accepts (z+t) (pathSpan (k+1)) (pushPath z a k Y) := by sorry

theorem pushBoth_safe (hz : labelBits k ≤ z) (hy : Accepts (z+t) (cellSize k) Y)
    (ht : 2 ≤ t) : Accepts (z+t) (SmallLayer.after k) (pushBoth z k Y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem middleSize_fast : Fast middleSize := by sorry

theorem takePos_fast (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => takePos (L q) (S q)) := by sorry

theorem takePath_fast (hd : Fast D) (hl : Fast L) :
    TableBits (fun q => takePath (D q) (L q)) := by sorry

theorem takeMiddle_fast (hl : Fast L) :
    TableBits (fun q => takeMiddle (L q)) := by sorry

theorem paddedWord_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => widenWord (D q) (L q) (S q)) := by sorry

theorem pushPos_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushPos (D q) (L q) (S q)) := by sorry

theorem pushBank_fast (hd : Fast D) (he : Fast E) (hl : Fast L) (hs : TableBits S) :
    BinaryBank (fun q => pushBank (D q) (E q) (L q) (S q)) := by sorry

theorem pushPath_fast (hd : Fast D) (he : Fast E) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushPath (D q) (E q) (L q) (S q)) := by sorry

theorem pushBoth_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => pushBoth (D q) (L q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Corner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hx : Numbered x b) (hy : Numbered y c) (h : b=c) : x=y := by sorry

theorem item_key {s : Tableaux.Shape k} (u : SmallFourier.Up s) (i : Slot k) :
    itemNumber ((book s).1 i) =
      itemNumber (k:=k) (true,(SmallGrowth.cell ((book s).1 (up s u))).2,(SmallGrowth.cell ((book s).1 (up s u))).1)
       ↔ i = up s u := by sorry

theorem slot_bound (j : Slot k) : j.val < 2^slotSize k := by sorry

theorem bookRecords_read {y : SmallCornersBits.Data k}
    (h : AtBits v a (code (asBook y))) (i : Slot k) :
    Reads v (wordAt a (itemSpan k) i.val) (code (y.1 i)) := by sorry

theorem bookRecords_safe (a k : ℕ) :
    Available (a+renderSpan k) (cap k) (itemSpan k) (wordAt a (itemSpan k)) := by sorry

def flipped (k : ℕ) (X : ℕ → ℕ) := joinAt (digits k) (beyond (digits k) X) X
def cellBits (k : ℕ) (X : ℕ → ℕ) := flipped k (beyond 1 X)
def itemBits (z k : ℕ) (X : ℕ → ℕ) := joinAt 1 (fixedWord z 1) (flipped k X)
def positionNumber (x : CellPos k) := field (digits k) x.2.val x.1.val

theorem cell_numbered (x : CellPos k) : Numbered x (positionNumber x) := by sorry

theorem flipped_safe (h : Accepts n (cellSize k) X) : Accepts n (cellSize k) (flipped k X) := by sorry

theorem cellBits_safe (h : Accepts n (itemSpan k) X) : Accepts n (cellSize k) (cellBits k X) := by sorry

theorem itemBits_safe (h : Accepts z (cellSize k) X) :
    Accepts (z+2) (itemSpan k) (itemBits z k X) := by sorry

theorem cellBits_read {x : Item k} (h : Reads v X (code x)) :
    Encodes v (cellSize k) (cellBits k X) (positionNumber (SmallGrowth.cell x)) := by sorry

theorem itemBits_read {x : CellPos k} (h : Reads v X (code x)) (hz : FixedPair v z) :
    Encodes v (itemSpan k) (itemBits z k X) (itemNumber (k:=k) (true,x.2,x.1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Append
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem forward_safe (k : ℕ) : Live (forwardSpan k) (forwardSize k) (forwardSteps k) := by sorry

theorem forward_before (k : ℕ) :
    Accepts (forwardSpan k+forwardSize k) (SmallLayer.after k) (forwardBits k) := by sorry

theorem forward_read (p : Label k) (y : SmallCornersBits.Data k) (j : Slot k)
    (hx : AtBits v 0 (join (join (code p) (code j)) (code (asBook y))))
    (hr : Runs (forwardSpan k) (forwardSize k) (forwardSteps k) v) :
    Reads v (forwardBits k) (code (attach p (SmallGrowth.cell (y.1 j)))) := by sorry

def assigned (s : SmallFourier.Step k) : Slot k := up s.1.1 s.2
def newPosition (s : SmallFourier.Step k) : CellPos k :=
  SmallGrowth.cell ((book s.1.1).1 (assigned s))

theorem packed_actual (hk : 0 < k) (s : SmallFourier.Step k) :
    packedTable hk (label s.1) = asBook (book s.1.1) := by sorry

theorem forward_stage (hk : 0 < k) (s : SmallFourier.Step k)
    (hx : AtBits v 0 (join (join (code (label s.1)) (code (assigned s))) (code (packedTable hk (label s.1)))))
    (hr : Runs (forwardSpan k) (forwardSize k) (forwardSteps k) v) :
    Reads v (forwardBits k) (code (post s)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Recover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem reverse_safe (k : ℕ) : Live (reverseSpan k) (reverseSize k) (reverseSteps k) := by sorry

theorem reverse_before (k : ℕ) :
    Accepts (reverseSpan k+reverseSize k) (inputCount k) (reverseBits k) := by sorry

theorem reverse_stage (hk : 0 < k) (s : SmallFourier.Step k)
    (hx : AtBits v 0 (join (join (code (label s.1)) (code (newPosition s)))
      (code (packedTable hk (label s.1)))))
    (hr : Runs (reverseSpan k) (reverseSize k) (reverseSteps k) v) :
    Reads v (reverseBits k) (code (pre s)) := by sorry

theorem reverse_copy (s : SmallFourier.Step k) (hx : AtBits v 0 (code (post s))) :
    Reads v (takeMiddle k) (join (code (label s.1)) (code (newPosition s))) := by sorry

theorem forward_copy (s : SmallFourier.Step k) (hx : AtBits v 0 (code (pre s))) :
    Reads v id (join (code (label s.1)) (code (assigned s))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem forwardSpan_fast : Fast forwardSpan := by sorry

theorem reverseSpan_fast : Fast reverseSpan := by sorry

theorem forwardSize_fast : Fast forwardSize := by sorry

theorem reverseSize_fast : Fast reverseSize := by sorry

theorem flipped_fast (hl : Fast L) (hs : TableBits S) : TableBits (fun q => flipped (L q) (S q)) := by sorry

theorem itemBits_fast (hd : Fast D) (hl : Fast L) (hs : TableBits S) :
    TableBits (fun q => itemBits (D q) (L q) (S q)) := by sorry

theorem forwardBank_fast (hl : Fast L) : BinaryBank (fun q => forwardBank (L q)) := by sorry

theorem firstSlot_fast (hl : Fast L) : TableBits (fun q i => labelBits (L q)+i) := by sorry

theorem identity_addr : TableBits (fun _ : ℕ => (id : ℕ → ℕ)) := by sorry

theorem forwardSteps_fast (hl : Fast L) : TableRows (fun q => forwardSteps (L q)) := by sorry

theorem forwardBits_fast (hl : Fast L) : TableBits (fun q => forwardBits (L q)) := by sorry

theorem reverseSteps_fast (hl : Fast L) : TableRows (fun q => reverseSteps (L q)) := by sorry

theorem reverseBits_fast (hl : Fast L) : TableBits (fun q => reverseBits (L q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem UpdateArea.copy (h : UpdateArea N k n m r t) : Windows N 0 n (n+m) r (n+m+r) 0 := by sorry

theorem UpdateArea.diag (h : UpdateArea N k n m r t) :
    DiagramArea N (n+m) (n+m+r) (n+m+r+renderSpan k) k := by sorry

theorem UpdateArea.answer (h : UpdateArea N k n m r t) :
    Windows N (n+m) (r+renderSpan k) n m (n+m+r+renderSpan k) t := by sorry

def updateGate (h : UpdateArea N k n m r t) (hx : Accepts n r X)
    (hr : Live (r+renderSpan k) t U) (ho : Accepts (r+renderSpan k+t) m O) :=
  let c := windowEmit h.copy (idle_live n) hx
  let d := diagramGate h.diag
  c ++ (d ++ windowEmit h.answer hr ho ++ d) ++ c

theorem updateGate_fee (h : UpdateArea N k n m r t) (hx : Accepts n r X)
    (hr : Live (r+renderSpan k) t U) (ho : Accepts (r+renderSpan k+t) m O) :
    (updateGate h hx hr ho).length ≤ updatePrice k m r t := by sorry

theorem updateGate_action {x : Bits n} {y : Bits m} (p : Label k) (z : Bits w)
    (h : UpdateArea N k n m (labelBits k+w) t) (hx : Accepts n (labelBits k+w) X)
    (hr : Live (labelBits k+w+renderSpan k) t U)
    (ho : Accepts (labelBits k+w+renderSpan k+t) m O)
    (h₁ : ∀ v, AtBits v 0 x → Reads v X (join (code p) z))
    (h₂ : ∀ v, AtBits v 0 (join (join (code p) z) (code (packedTable h.1 p))) →
      Runs (labelBits k+w+renderSpan k) t U v → Reads v O y)
    (hi : n ≤ N) (hu : n+m ≤ N) :
    run (updateGate h hx hr ho) (ReachPad hi (NandCompiler.ket x)) =
      ReachPad hu (NandCompiler.ket (join x y)) := by sorry

end FourierSchur.SmallUniform

end
end
