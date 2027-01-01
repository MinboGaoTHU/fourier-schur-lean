import Reference.Uniformity.AlphabetSupport
import Reference.Interactions.ApproximateDesigns
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Encodings.RectCreateRoute
import Reference.SchurTransform.Padding
import Reference.QueryCircuits.QueryKeyCost

-- Small Uniform Chronology Grid Offset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Encodes v (digits m) (sumWord n) (idx m (i+j)).val := by sorry

def gridRowBase (n m i : ℕ) := n+2+sumFee (digits m)*i
def offsetPort (n m i : ℕ) :=
  if i=0 then fixedWord n 0 else sumWord (gridRowBase n m (i-1))
def offsetPrice (m h : ℕ) := 2+sumFee (digits m)*h
def offsetProgram (n m h : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (sumFee (digits m)) (fun i =>
    sumRows (gridRowBase n m i) (offsetPort n m i) (A (h-1+h*i))))

theorem offset_before (n m i : ℕ) :
    Accepts (gridRowBase n m i) (digits m) (offsetPort n m i) := by sorry

theorem offset_available (n m h : ℕ) :
    Available (n+offsetPrice m h) (h+1) (digits m) (offsetPort n m) := by sorry

theorem offset_safe (ha : Available n (h*h) (digits m) A) :
    Live n (offsetPrice m h) (offsetProgram n m h A) := by sorry

theorem offset_action (ha : WordBank v A G.grid)
    (hs : Runs n (offsetPrice m h) (offsetProgram n m h A) v) (i : ℕ) (hi : i≤h) :
    Encodes v (digits m) (offsetPort n m i) (idx m (G.offset i)).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Intervals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (intervalCount m h) (intervalRows n m h A) := by sorry

theorem interval_before (n m h : ℕ) :
    Available (n+intervalCount m h) (h*h) (digits m) (intervalBank n m h) := by sorry

theorem interval_action (ha : WordBank v A G.grid)
    (hs : Runs n (intervalCount m h) (intervalRows n m h A) v) :
    WordBank v (intervalBank n m h) G.starts := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Intervals TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => gridRowBase (l q) (f q) (c q)) := by sorry

theorem offsetPort_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => offsetPort (l q) (f q)) := by sorry

theorem offsetPrice_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => offsetPrice (f q) (c q)) := by sorry

theorem offsetProgram_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => offsetProgram (l q) (f q) (c q) (S q)) := by sorry

theorem oldLevel_fast (hl : Fast l) (hc : Fast c) (hS : BinaryBank S) :
    BinaryBank (fun q => oldLevel (l q) (c q) (S q)) := by sorry

theorem intervalCount_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => intervalCount (f q) (c q)) := by sorry

theorem startBase_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hg : Fast g) :
    Fast (fun q => startBase (l q) (f q) (c q) (g q)) := by sorry

theorem intervalBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => intervalBank (l q) (f q) (c q)) := by sorry

theorem intervalRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => intervalRows (l q) (f q) (c q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      p (G.address i) := by sorry

def tripleWires (n m h i : ℕ) :=
  joinAt (digits m) (fixedWord n (i/h))
    (joinAt (digits m) (fixedWord n (i%h)) (offsetPort n m (i/h)))

theorem interval_head (n m h : ℕ) : n+2 ≤ n+intervalCount m h := by sorry

theorem triples_ready (n m h : ℕ) :
    ReadyRows (n+intervalCount m h) (digits m) (tripleWidth m) (h*h)
      (intervalBank n m h) (tripleWires n m h) := by sorry

theorem triples_read (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (intervalCount m h) (intervalRows n m h A) v) :
    RecordInputs v (fun j => (G.starts j,tripleData G j))
      (intervalBank n m h) (tripleWires n m h) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (n+intervalCount m h) m (digits m) (slotBank n) := by sorry

theorem expandGT_safe (ha : Available n (h*h) (digits m) A) :
    Live n (expandGTSize m h) (expandGTRows n m h A) := by sorry

theorem expandGT_before (n m h : ℕ) :
    CellBanksReady (n+expandGTSize m h) m (expandGTBank n m h)
      (rowBasePort m (expandGTBank n m h)) (rowRankPort m (expandGTBank n m h)) := by sorry

theorem tripleData_action {P : ℕ → ℕ} (i : Fin m)
    (ht : Encodes v (tripleWidth m) P (tripleData G (G.address i)).val) :
    Encodes v (digits m) P (G.rows i).val ∧
      Encodes v (digits m) (beyond (digits m) (beyond (digits m) P)) (entryOffsets G i).val ∧
      Encodes v (digits m) (beyond (digits m) P) (G.ranks i).val := by sorry

theorem expandGT_action (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (expandGTSize m h) (expandGTRows n m h A) v) :
    WordBank v (expandGTBank n m h) G.rows ∧
      WordBank v (rowBasePort m (expandGTBank n m h)) (entryOffsets G) ∧
      WordBank v (rowRankPort m (expandGTBank n m h)) G.ranks := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (columnSweepCost m h) (columnSweepRows n m h A) := by sorry

theorem columnSweep_before (n m h : ℕ) :
    CellBanksReady (n+columnSweepCost m h) m (expandGTBank n m h)
      (columnSweepBank n m h) (rowRankPort m (expandGTBank n m h)) := by sorry

theorem column_difference (hz : FixedPair v n) (i : Fin m) {P : ℕ → ℕ}
    (hp : Encodes v (digits m) P (entryOffsets G i).val)
    (hr : Runs t (diffFee (digits m)) (diffRows t n (digits m) (fixedWord n i.val) P) v) :
    Encodes v (digits m) (diffWord t (digits m)) (G.columns i).val := by sorry

theorem columnSweep_action (hh : h≤m) (ha : WordBank v A G.grid)
    (hs : Runs n (columnSweepCost m h) (columnSweepRows n m h A) v) :
    CellBanks v G (expandGTBank n m h) (columnSweepBank n m h)
      (rowRankPort m (expandGTBank n m h)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Columns TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => tripleWidth (f q)) := by sorry

theorem tripleWires_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => tripleWires (l q) (f q) (c q)) := by sorry

theorem expandGTSize_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => expandGTSize (f q) (c q)) := by sorry

theorem expandGTRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => expandGTRows (l q) (f q) (c q) (S q)) := by sorry

theorem expandGTBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => expandGTBank (l q) (f q) (c q)) := by sorry

theorem rowRankPort_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => rowRankPort (f q) (S q)) := by sorry

theorem columnSweepCost_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => columnSweepCost (f q) (c q)) := by sorry

theorem columnSweepBase_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (he : Fast e) :
    Fast (fun q => columnSweepBase (l q) (f q) (c q) (e q)) := by sorry

theorem columnSweepBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => columnSweepBank (l q) (f q) (c q)) := by sorry

theorem columnSweepRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) (hS : BinaryBank S) :
    TableRows (fun q => columnSweepRows (l q) (f q) (c q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts n (compactCellsSize m D) (returnCells m D X Y B) := by sorry

theorem returnCoordinate {P : ℕ → ℕ} (i : Fin m)
    (hx : Encodes v (digits m) P (idx m i.val).val) :
    Reads v P (code i) := by sorry

theorem returnCells_read (hu : CellBanks v (actual J) X Y A)
    (hb : storesLetters v B (symbols J)) :
    Reads v (returnCells m D X Y B) (code (cellInput J)) := by sorry

def gtInputPorts (m D : ℕ) := wordAt (0+width (Ledger m D)) (digits m)
def gridRearSpace (m D : ℕ) := width (GT m D)+columnSweepCost m (min m D)
def gridRearRows (m D : ℕ) := expandGTBank (width (GT m D)) m (min m D)
def gridRearCols (m D : ℕ) := columnSweepBank (width (GT m D)) m (min m D)
def gridRearRanks (m D : ℕ) := rowRankPort m (gridRearRows m D)

theorem packedGT_width (m D : ℕ) :
    width (GT m D) = 0+width (Ledger m D)+min m D*min m D*digits m := by sorry

theorem gtInput_safe (m D : ℕ) :
    Available (width (GT m D)) (min m D*min m D) (digits m) (gtInputPorts m D) := by sorry

theorem gtInput_read (hu : AtBits v 0 (code (output J))) :
    storesLedger v (ledgerFlagAt 0 D) (ledgerPayloadAt 0 D) (symbols J) ∧
      WordBank v (gtInputPorts m D) (actual J).grid := by sorry

theorem gridRear_ready (m D : ℕ) :
    Available (gridRearSpace m D) (min m D) (bits D) (ledgerPayloadAt 0 D) ∧
      CellBanksReady (gridRearSpace m D) m (gridRearRows m D) (gridRearCols m D)
        (gridRearRanks m D) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (width (GT m D)+gridReverseCount m D) (compactCellsSize m D) (gridReverseOut m D) := by sorry

theorem compactCellsPos (hm : 2≤m) (hd : 2≤D) : 0 < compactCellsSize m D := by sorry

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
    ComputesBits (gridReverse hm hd) (code (output J)) (code (cellInput J)) := by sorry

theorem gridReverseCount_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridReverseCount (f q) (g q)) := by sorry

theorem gridRearSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridRearSpace (f q) (g q)) := by sorry

theorem gtInputPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => gtInputPorts (f q) (g q)) := by sorry

theorem returnCells_fast (hf : Fast f) (hg : Fast g)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableBits (fun q => returnCells (f q) (g q) (S q) (T q) (R q)) := by sorry

theorem gridReverseOut_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => gridReverseOut (f q) (g q)) := by sorry

theorem gridReverse_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => gridReverse (hm q) (hd q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun q => gridSpace (f q) (g q)) (fun q => gridMachine (hm q) (hd q)) := by sorry

theorem gridSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridSpace (f q) (g q)) := by sorry

theorem cellFits (m D : ℕ) : compactCellsSize m D ≤ gridSpace m D := by sorry

theorem gridFits (m D : ℕ) : width (GT m D) ≤ gridSpace m D := by sorry

theorem gridMachine_ket (hm : 2≤m) (hd : 2≤D) (J : Tableau m D) :
    run (gridMachine hm hd) (ReachPad (cellFits m D) (ket (code (cellInput J)))) =
      ReachPad (gridFits m D) (ket (code (output J))) := by sorry

theorem gridMachine_exact (hm : 2≤m) (hd : 2≤D) (α : Tableau m D → ℂ) :
    let x := ReachPad (cellFits m D) (∑ J, α J • ket (code (cellInput J)))
    let z := ReachPad (gridFits m D) (∑ J, α J • ket (code (output J)))
    run (gridMachine hm hd) x = z ∧ run (dagger (gridMachine hm hd)) z = x := by sorry

def gridVolume (m D : ℕ) := (min m D*min m D+m*bits D)*digits m^4

theorem grid_volume_packet (m D : ℕ) : packetVolume m D ≤ gridVolume m D := by sorry

theorem grid_volume_covered (hd : 2≤D) :
    (min m D*min m D + m)*digits m^4 ≤ gridVolume m D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    joinMass k a b ≤ 56 * gridVolume m D := by sorry

theorem grid_dimensions (hm : 2≤m) (hd : 2≤D) :
    2 ≤ gridVolume m D ∧ compactCellsSize m D ≤ 3*gridVolume m D ∧
      width (GT m D) ≤ 3*gridVolume m D ∧
      (min m D*min m D+m)*digits m ≤ gridVolume m D := by sorry

theorem grid_sweeps (hm : 2≤m) (hd : 2≤D) :
    endpointCost m + intervalCount m (min m D) + diffFee (digits m)*m ≤ 50*gridVolume m D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    gridForwardCount m D + gridReverseCount m D ≤ 30000*gridVolume m D := by sorry

theorem gridMachine_bound (hm : 2≤m) (hd : 2≤D) :
    (gridMachine hm hd).length ≤ 361000 * gridVolume m D ∧ gridSpace m D ≤ 31000*gridVolume m D := by sorry

def gridFamilySize (q : ℕ) := gridSpace (degree q) (ledgerDimension q)
def gridFamily (q : ℕ) : Circuit (gridFamilySize q) :=
  gridMachine (degree_ge q) (ledgerDimension_ge q)

theorem gridFamily_print : Uniform parameters gridFamilySize gridFamily := by sorry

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
      GridPair (degree q) (ledgerDimension q) (gridFamily q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Adjacent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem adjFirst (n m b k t : ℕ) : n+t ≤ adjacentSize n m b k t := by sorry

theorem adjSecond (n m b k t : ℕ) : swapWidth n b ≤ adjacentSize n m b k t := by sorry

theorem adjThird (n m b k t : ℕ) : b+k ≤ adjacentSize n m b k t := by sorry

theorem adjLast (n m b k t : ℕ) : swapWidth b m ≤ adjacentSize n m b k t := by sorry

def adjacent (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t) :=
  widen (adjFirst n m b k t) (carry n V) ++
  widen (adjSecond n m b k t) (fieldExchange hn hb) ++
  widen (adjThird n m b k t) (carry b U) ++
  widen (adjLast n m b k t) (fieldExchange hb hm)

theorem adjacent_in (n m b k : ℕ) (ha : a≤t) :
    n+a ≤ adjacentSize n m b k t := by sorry

theorem adjacent_out (n b t : ℕ) (hm : m≤k) :
    m+b ≤ adjacentSize n m b k t := by sorry

theorem adjacent_run (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t)
    {x : Bits n} {y : Bits m} {z : Bits a} {w : Bits b}
    (hi : n≤k) (ho : m≤k) (hj : a≤t) (hp : b≤t)
    (hU : run U (ReachPad hi (ket x)) = ReachPad ho (ket y))
    (hV : run V (ReachPad hj (ket z)) = ReachPad hp (ket w)) :
    run (adjacent hn hm hb U V) (ReachPad (adjacent_in n m b k hj) (ket (join x z))) =
      ReachPad (adjacent_out n b t ho) (ket (join y w)) := by sorry

theorem adjacent_fee (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t) :
    (adjacent hn hm hb U V).length ≤ U.length+V.length+96+3*n+3*m+6*b := by sorry

theorem adjacentSize_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hp : Fast p) (hq : Fast q) :
    Fast (fun z => adjacentSize (l z) (f z) (e z) (p z) (q z)) := by sorry

theorem adjacent_print {C : ∀ z, Circuit (p z)} {D : ∀ z, Circuit (q z)} (hl : Fast l) (hf : Fast f)
    (he : Fast e) (hp : Fast p) (hq : Fast q) (hn : ∀ z, 0<l z) (hm : ∀ z, 0<f z) (hb : ∀ z, 0<e z)
    (hc : Uniform parameters p C) (hd : Uniform parameters q D) :
    Uniform parameters (fun z => adjacentSize (l z) (f z) (e z) (p z) (q z))
      (fun z => adjacent (hn z) (hm z) (hb z) (C z) (D z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem occupiedGT_pos (hn : 2≤n) (hd : 2≤d) : 0<width (GT n d) := by sorry

theorem occupiedCount_pos (hn : 2≤n) (hd : 2≤d) : 0<countSize n (min n d) (bits n) := by sorry

def fullLabelCircuit (hn : 2≤n) (hd : 2≤d) : Circuit (fullLabelSize n d) :=
  adjacent (compactCellsPos hn hd) (occupiedGT_pos hn hd) (occupiedCount_pos hn hd)
    (gridMachine hn hd) (standardConvert hn (lt_min (stdNonzero hn) (stdNonzero hd)))

theorem fullLabelIn (n d : ℕ) : SchurCode.wires n d ≤ fullLabelSize n d := by sorry

theorem fullLabelOut (n d : ℕ) : occupiedSize n d ≤ fullLabelSize n d := by sorry

def occupiedBits (l : SchurLabel n d) : Bits (occupiedSize n d) := comparisonOutput l

theorem compact_parts (l : SchurLabel n d) :
    SchurCode.output l = join (code (LabelConversion.cellInput (tableau l))) (standardIn l) := by sorry

def basisTransport (C : Circuit N) (hi : n≤N) (ho : m≤N) (x : Bits n) (y : Bits m) :=
  run C (ReachPad hi (ket x)) = ReachPad ho (ket y)

theorem adjacent_transport (hn : 0<n) (hm : 0<m) (hb : 0<b) (U : Circuit k) (V : Circuit t)
    {x : Bits n} {y : Bits m} {z : Bits a} {w : Bits b}
    (hi : n≤k) (ho : m≤k) (hj : a≤t) (hp : b≤t)
    (hU : basisTransport U hi ho x y) (hV : basisTransport V hj hp z w) :
    basisTransport (adjacent hn hm hb U V) (adjacent_in n m b k hj)
      (adjacent_out n b t ho) (join x z) (join y w) := by sorry

theorem fullLabel_transport (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    basisTransport (fullLabelCircuit hn hd) (fullLabelIn n d) (fullLabelOut n d)
      (SchurCode.output l) (occupiedBits l) := by sorry

theorem fullLabel_ket (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    run (fullLabelCircuit hn hd) (ReachPad (fullLabelIn n d) (ket (SchurCode.output l))) =
      ReachPad (fullLabelOut n d) (ket (occupiedBits l)) := by sorry

def FullLabelPair (n d : ℕ) (C : Circuit (fullLabelSize n d)) : Prop :=
  ∀ α : SchurLabel n d → ℂ,
    let x := ReachPad (fullLabelIn n d) (∑ l, α l • ket (SchurCode.output l))
    let z := ReachPad (fullLabelOut n d) (∑ l, α l • ket (occupiedBits l))
    run C x = z ∧ run (dagger C) z = x

theorem fullLabel_exact (hn : 2≤n) (hd : 2≤d) :
    FullLabelPair n d (fullLabelCircuit hn hd) := by sorry

theorem occupiedSize_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun z => occupiedSize (l z) (f z)) := by sorry

theorem fullLabelSize_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun z => fullLabelSize (l z) (f z)) := by sorry

theorem fullLabel_print (hl : Fast l) (hf : Fast f) (hn : ∀ z, 2≤l z) (hd : ∀ z, 2≤f z) :
    Uniform parameters (fun z => fullLabelSize (l z) (f z))
      (fun z => fullLabelCircuit (hn z) (hd z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    output m = join (decodeData (tableau m)) (decodeTab m.2.2) := by sorry

theorem decodeSpan_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => decodeSpan (f q) (g q)) := by sorry

theorem decodeSrcSpan_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => decodeSrcSpan (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvMiddleFit (n d b : ℕ) : pvSpan n d ≤ pvMiddleWidth n d b := by sorry

def pvMiddle (d : ℕ) (c : Circuit (W n+b)) : Circuit (pvMiddleWidth n d b) :=
  carry (bits (n+1)) (carry (digitLength n (d+n)) c)

theorem pvMiddle_length (d : ℕ) (c : Circuit (W n+b)) :
    (pvMiddle d c).length = c.length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    gridVolume n d ≤ 16*((min n d)^2+n*Nat.clog 2 d)*(Nat.clog 2 n)^4 := by sorry

theorem fullLabel_allowance (hn : 2≤n) (d : ℕ) :
    400000*gridVolume n d+10*standardBudget n (min n d) ≤ comparisonOrder n d := by sorry

theorem fullLabel_bound (hn : 2≤n) (hd : 2≤d) :
    (fullLabelCircuit hn hd).length ≤ comparisonOrder n d ∧
      fullLabelSize n d ≤ comparisonOrder n d := by sorry

def fullLabelFamilySize (q : ℕ) := fullLabelSize (degree q) (ledgerDimension q)
def fullLabelFamily (q : ℕ) := fullLabelCircuit (degree_ge q) (ledgerDimension_ge q)

theorem fullLabelFamily_print : Uniform parameters fullLabelFamilySize fullLabelFamily := by sorry

theorem full_label_conversion :
    Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) ∧
    Fast fullLabelFamilySize ∧ Uniform parameters fullLabelFamilySize fullLabelFamily ∧
    Uniform parameters fullLabelFamilySize (fun z => dagger (fullLabelFamily z)) ∧
    (∀ n d : ℕ, 2≤n → 2≤d →
      degree (ledgerRequest n d)=n ∧ ledgerDimension (ledgerRequest n d)=d) ∧
    ∀ z : ℕ, (fullLabelFamily z).length ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      (dagger (fullLabelFamily z)).length ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      fullLabelFamilySize z ≤ comparisonOrder (degree z) (ledgerDimension z) ∧
      FullLabelPair (degree z) (ledgerDimension z) (fullLabelFamily z) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem wire_safe (hx : Accepts z n X) (k : ℕ) : Accepts (z+k) (n+k) (wire n z X) := by sorry

theorem push_safe (P : BinaryMap n m) (hx : Accepts z n X) :
    Live z P.count (P.pushRows z X) := by sorry

theorem push_ready (P : BinaryMap n m) (hx : Accepts z n X) :
    Accepts (z+P.count) m (P.pushOut z X) := by sorry

theorem push_run (h : ComputesBits P x y) (hx : Reads v X x) (hr : Runs z P.count (P.pushRows z X) v) :
    Reads v (P.pushOut z X) y := by sorry

theorem wire_fast (hn : Fast f) (hz : Fast g) (hx : TableBits S) :
    TableBits (fun q => wire (f q) (g q) (S q)) := by sorry

theorem pushRows_fast (hn : Fast f) (hz : Fast h) (hx : TableBits S)
    (hp : TableRows (fun q => (F q).rows)) :
    TableRows (fun q => (F q).pushRows (h q) (S q)) := by sorry

theorem pushOut_fast (hn : Fast f) (hz : Fast h) (hx : TableBits S)
    (hp : TableBits (fun q => (F q).out)) :
    TableBits (fun q => (F q).pushOut (h q) (S q)) := by sorry

end BinaryMap

theorem BinaryPrinted.rows_at (hp : BinaryPrinted F) (hl : Fast l) :
    TableRows (fun q => (F (l q)).rows) := by sorry

theorem BinaryPrinted.out_at (hp : BinaryPrinted F) (hl : Fast l) :
    TableBits (fun q => (F (l q)).out) := by sorry

theorem BinaryPrinted.reindex (hp : BinaryPrinted F) (hl : Fast l) :
    BinaryPrinted (fun q => F (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (Q.comp P) x z' := by sorry

theorem ComputesBits.pair (hp : ComputesBits P x y) (hr : ComputesBits R x z') :
    ComputesBits (P.pair R) x (join y z') := by sorry

theorem ComputesBits.wiring (hm : 0<m) (hx : Accepts n m X)
    (he : ∀ i : Fin m, x ⟨X i.val,hx _ i.isLt⟩ = y i) :
    ComputesBits (BinaryMap.wiring hm X hx) x y := by sorry

theorem ComputesBits.slice (hm : 0<m) (hz : z+m≤n) (he : AtBits v z y) (hx : AtBits v 0 x) :
    ComputesBits (BinaryMap.slice hm z hz) x y := by sorry

theorem ComputesBits.fst (hn : 0<n) (x : Bits n) (y : Bits m) :
    ComputesBits (BinaryMap.fst hn m) (join x y) x := by sorry

theorem ComputesBits.snd (hm : 0<m) (x : Bits n) (y : Bits m) :
    ComputesBits (BinaryMap.snd n hm) (join x y) y := by sorry

theorem BinaryPrinted.comp (hq : BinaryPrinted G) (hp : BinaryPrinted F)
    (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => (G q).comp (F q)) := by sorry

theorem BinaryPrinted.pair (hp : BinaryPrinted F) (hr : BinaryPrinted H)
    (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => (F q).pair (H q)) := by sorry

theorem BinaryPrinted.wiring (hm : ∀ q, 0<g q) (hx : ∀ q, Accepts (f q) (g q) (S q))
    (hs : TableBits (fun q : ℕ => S q.unpair.1)) :
    BinaryPrinted (fun q => BinaryMap.wiring (hm q) (S q) (hx q)) := by sorry

theorem BinaryPrinted.slice (hm : ∀ q, 0<g q) (hz : ∀ q, h q+g q≤f q) (hh : Fast h) :
    BinaryPrinted (fun q => BinaryMap.slice (hm q) (h q) (hz q)) := by sorry

theorem BinaryPrinted.fst (hn : ∀ q, 0<f q) (g : ℕ → ℕ) :
    BinaryPrinted (fun q => BinaryMap.fst (hn q) (g q)) := by sorry

theorem BinaryPrinted.snd (hf : Fast f) (hm : ∀ q, 0<g q) :
    BinaryPrinted (fun q => BinaryMap.snd (f q) (hm q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Tab
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (P.pad k hk) x y := by sorry

theorem ComputesBits.tab {D : ℕ → BinaryMap n m} (hk : ∀ i, (D i).count ≤ k)
    (ht : 0<t) {Z : Fin t → Bits m} (hp : ∀ i : Fin t, ComputesBits (D i.val) x (Z i)) :
    ComputesBits (BinaryMap.tab D k hk ht) x (SchurCode.pack Z) := by sorry

theorem ComputesBits.entry (hm : 0<m) (i : Fin t) (Z : Fin t → Bits m) :
    ComputesBits (BinaryMap.entry hm i) (SchurCode.pack Z) (Z i) := by sorry

theorem BinaryPrinted.pad (hp : BinaryPrinted F) (hl : Fast l) (hk : ∀ q, (F q).count ≤ l q) :
    BinaryPrinted (fun q => (F q).pad (l q) (hk q)) := by sorry

theorem BinaryPrinted.entry {i : ∀ q, Fin (f q)} (hm : ∀ q, 0<g q)
    (hg : Fast g) (hi : Fast (fun q => (i q).val)) :
    BinaryPrinted (fun q => BinaryMap.entry (hm q) (i q)) := by sorry

theorem BinaryPrinted.atPair {D : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hp : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) (hl : Fast l) (hi : Fast h) :
    BinaryPrinted (fun q => D (l q) (h q)) := by sorry

theorem BinaryPrinted.tab {D : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (hl : Fast l) (ht : Fast h)
    (hk : ∀ q i, (D q i).count ≤ l q) (hu : ∀ q, 0<h q)
    (hp : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => BinaryMap.tab (D q) (l q) (hk q) (hu q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    WordBank v (wordAt z w) a := by sorry

theorem cosetVector_write {a : Fisher.Vec w} (h : WordBank v X a) :
    Reads v (interleave w X) (cosetVector a) := by sorry

def cosetExtend (z n : ℕ) (X : DataBank) (i : ℕ) :=
  if i < n then X i else fixedWord z i

theorem cosetExtend_safe (hz : z+2 ≤ N) (h : Available N n w X) (m : ℕ) :
    Available N m w (cosetExtend z n X) := by sorry

theorem cosetExtend_fast (hz : Fast f) (hn : Fast g) (hx : BinaryBank F) :
    BinaryBank (fun q => cosetExtend (f q) (g q) (F q)) := by sorry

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

theorem border_step (z a w i : ℕ) : borderBase z a w (i+1) = borderMove z a w i + 4*w := by sorry

theorem border_available (z a w i : ℕ) : Accepts (borderBase z a w i) w (borderBank z a w i) := by sorry

theorem border_before (z n d : ℕ) :
    Available (z+borderCost n d) (2^bits n) (bits n) (borderPort z n d) := by sorry

theorem border_safe (h : Available z n (bits d) A) :
    Live z (borderCost n d) (borderRows z n d A) := by sorry

theorem border_live (ha : storesLetters v A μ.val)
    (h : Runs z (borderCost n d) (borderRows z n d A) v) (j : Fin n) :
    Encodes v (bits n) (borderBank z (bits d) (bits n) j.val) (starts μ (address j)).val := by sorry

theorem border_result (ha : storesLetters v A μ.val)
    (h : Runs z (borderCost n d) (borderRows z n d A) v) :
    WordBank v (borderPort z n d) (starts μ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b A i.val) (Tuple.sort x i).val := by sorry

theorem cosetRestore_result {y : Fin n → RoutingRecord.Word b}
    (hx : ∀ i : Fin n, Encodes v (bits (n+1)) (X i.val) (σ i).val)
    (hy : WordBank v Y y) (h : Runs z (stableCost n (bits (n+1)) b)
      (stableRows z n (bits (n+1)) b X Y) v) :
    let A := stableBank z n (bits (n+1)) b X Y
    WordBank v A (y ∘ σ.symm) ∧
    ∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b A i.val) (σ.symm i).val := by sorry

theorem borderSpan_fast (he : Fast f) (hd : Fast g) :
    Fast (fun q => borderSpan (f q) (g q)) := by sorry

theorem borderBase_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hf : Fast f) :
    Fast (fun q => borderBase (l q) (e q) (g q) (f q)) := by sorry

theorem borderMove_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hf : Fast f) :
    Fast (fun q => borderMove (l q) (e q) (g q) (f q)) := by sorry

theorem borderBank_fast (hl : Fast l) (he : Fast e) (hd : Fast g) :
    BinaryBank (fun q => borderBank (l q) (e q) (g q)) := by sorry

theorem borderBody_fast (hl : Fast l) (he : Fast e) (hd : Fast g) (hS : BinaryBank F)
    (hf : Fast f) :
    TableRows (fun q => borderBody (l q) (e q) (g q) (F q) (f q)) := by sorry

theorem borderRows_fast (hl : Fast l) (hn : Fast f) (hd : Fast g) (hx : BinaryBank F) :
    TableRows (fun q => borderRows (l q) (f q) (g q) (F q)) := by sorry

theorem borderCost_fast (hn : Fast f) (hd : Fast g) : Fast (fun q => borderCost (f q) (g q)) := by sorry

theorem borderPort_fast (hl : Fast l) (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => borderPort (l q) (f q) (g q)) := by sorry

theorem cosetVectorWidth_fast (hn : Fast f) : Fast (fun q => cosetVectorWidth (f q)) := by sorry

theorem packedMiddleWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => packedMiddleWidth (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available z n (bits d) (cosetLetters d) := by sorry

theorem cosetSorted_safe (h : digitLength n d ≤ z) :
    Available (z+stableCost n (bits d) 0) n (bits d) (cosetSorted z n d) := by sorry

theorem cosetSorted_run (hx : AtBits v 0 (code (digitInput x)))
    (h : Runs z (stableCost n (bits d) 0)
      (stableRows z n (bits d) 0 (cosetLetters d) (cosetLetters d)) v) :
    storesLetters v (cosetSorted z n d) (Coset.sort x).val ∧
    ∀ i : Fin n, Encodes v (bits (n+1))
      (placeBank 0 (rankSortBank z n (bits d) (cosetLetters d)) i.val) (Tuple.sort x i).val := by sorry

theorem cosetDigit_pos (hn : 2≤n) (hd : 2≤d) : 0 < digitLength n d := by sorry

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
    ComputesBits (cosetLoad hn hd) (code (digitInput x)) (cosetStart x) := by sorry

theorem cosetDrop_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (cosetDrop hn hd) (cosetStart x) (code (digitInput x)) := by sorry

theorem cosetLoadWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetLoadWidth (f q) (g q)) := by sorry

theorem cosetFullWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetFullWidth (f q) (g q)) := by sorry

theorem cosetLetters_fast (hd : Fast g) : BinaryBank (fun q => cosetLetters (g q)) := by sorry

theorem cosetSorted_fast (hz : Fast h) (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetSorted (h q) (f q) (g q)) := by sorry

theorem cosetScanned_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetScanned (f q) (g q)) := by sorry

theorem cosetLoad_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetLoad (hn q) (hd q)) := by sorry

theorem cosetDrop_print (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetDrop (hn q) (hd q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (cosetFullWidth n d) n (bits n) (cosetInputPerm n d) := by sorry

theorem cosetRoute_init (n d : ℕ) :
    ReadyRows (cosetFullWidth n d) (bits d) 0 n (cosetLetters d) (cosetLetters d) := by sorry

theorem cosetRoute_mid (n d : ℕ) :
    ReadyRows (cosetRouteBase n d) (bits (n+1)) (bits n) n (cosetPosition n d) (cosetInputPerm n d) := by sorry

theorem cosetRoute_ready (n d : ℕ) :
    Accepts (cosetRouteEnd n d+2) (packedMiddleWidth n d) (cosetRoutePorts n d) := by sorry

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
      ((FourierCode.code n).input ⟨Fin.last n,σ⟩) := by sorry

theorem cosetRouteMap_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) :
    ComputesBits (cosetRouteMap hn hd) (cosetFinish x p) (cosetRecord (Coset.sort x) (p*Coset.sorter x)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Unroute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (packedMiddleWidth n d) n (bits (n+1)) (cosetField n d) := by sorry

theorem cosetField_run (hx : AtBits v (0+digitLength n d)
    ((FourierCode.code n).input ⟨Fin.last n,σ⟩)) (i : Fin n) :
    Encodes v (bits (n+1)) (cosetField n d i.val) (σ i).val := by sorry

theorem cosetInvert_init (n d : ℕ) :
    ReadyRows (packedMiddleWidth n d) (bits (n+1)) 0 n (cosetField n d) (cosetField n d) := by sorry

theorem cosetRecover_init (n d : ℕ) :
    ReadyRows (cosetInvertEnd n d) (bits (n+1)) (bits d) n
      (cosetInverseField n d) (cosetLetters d) := by sorry

theorem cosetUnroute_init (n d : ℕ) :
    ReadyRows (cosetRecoverEnd n d) (bits d) (bits n) n
      (cosetRecovered n d) (cosetField n d) := by sorry

theorem cosetUnroute_ready (n d : ℕ) :
    Accepts (cosetUnrouteEnd n d+borderCost n d) (cosetFullWidth n d) (cosetUnroutePorts n d) := by sorry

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
    Reads v (interleave (bits n) (cosetExtend z n A)) (cosetVector (images σ)) := by sorry

theorem cosetUnrouteMap_run (hn : 2≤n) (hd : 2≤d) (μ : Sorted n d)
    (x : Coset.Orbit μ) (p : Coset.Stabilizer μ) :
    ComputesBits (cosetUnrouteMap hn hd) (cosetRecord μ (Coset.route μ (x,p)))
      (cosetFinish x.val p.val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Route TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryBank (fun q => cosetInputPerm (f q) (g q)) := by sorry

theorem cosetPosition_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetPosition (f q) (g q)) := by sorry

theorem cosetRouteBase_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRouteBase (f q) (g q)) := by sorry

theorem cosetRoutePass_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRoutePass (f q) (g q)) := by sorry

theorem cosetRouteBank_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetRouteBank (f q) (g q)) := by sorry

theorem cosetRoutePorts_fast (hn : Fast f) (hd : Fast g) :
    TableBits (fun q => cosetRoutePorts (f q) (g q)) := by sorry

theorem cosetRouteMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetRouteMap (hn q) (hd q)) := by sorry

theorem cosetField_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetField (f q) (g q)) := by sorry

theorem cosetInvertFee_fast (hn : Fast f) : Fast (fun q => cosetInvertFee (f q)) := by sorry

theorem cosetInvertEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetInvertEnd (f q) (g q)) := by sorry

theorem cosetInverseField_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetInverseField (f q) (g q)) := by sorry

theorem cosetRecoverFee_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRecoverFee (f q) (g q)) := by sorry

theorem cosetRecoverEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetRecoverEnd (f q) (g q)) := by sorry

theorem cosetRecovered_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetRecovered (f q) (g q)) := by sorry

theorem cosetUnrouteFee_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetUnrouteFee (f q) (g q)) := by sorry

theorem cosetUnrouteEnd_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetUnrouteEnd (f q) (g q)) := by sorry

theorem cosetUnrouted_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => cosetUnrouted (f q) (g q)) := by sorry

theorem cosetUnroutePorts_fast (hn : Fast f) (hd : Fast g) :
    TableBits (fun q => cosetUnroutePorts (f q) (g q)) := by sorry

theorem cosetUnrouteMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => cosetUnrouteMap (hn q) (hd q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slot (turn (flat n N)) x (basisPad N y) = basisPad (n+N) (join x y) := by sorry

theorem cosetOrder_pad (h : cosetVectorWidth n + cosetVectorWidth n ≤ N) (hu : N ≤ m)
    (s : Fisher.Labels (bits n)) :
    cosetOrderTarget m s = ReachPad hu (cosetOrderTarget N s) := by sorry

theorem cosetOrder_widen {U : Circuit N} (h : cosetVectorWidth n + cosetVectorWidth n ≤ N)
    (hu : N ≤ m) (hc : CosetOrderAction n q U) :
    CosetOrderAction n q (widen hu U) := by sorry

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

theorem cosetHeld_inj (n d : ℕ) : Function.Injective (@cosetHeld n d) := by sorry

theorem cosetPrep_exact (hn : 2≤n) (hd : 2≤d) (ha : cosetPrepWidth n d ≤ digitLength n d+N)
    (hi : SchurCode.wires n d ≤ digitLength n d+N) (a : UnitInput n d) :
    run (widen ha (cosetPrepCircuit hn hd))
      (ReachPad hi (load (SchurCode.code n d).input a.val)) =
    ∑ x, a.val x • slot (turn (flat (digitLength n d) N)) (cosetHeld x) (cosetSource N x) := by sorry

theorem cosetSort_exact (hn : 2≤n) (hd : 2≤d) (hb : cosetSortWidth n d ≤ digitLength n d+N)
    (ho : packedMiddleWidth n d ≤ digitLength n d+N)
    (x : Word n d) (p : Stabilizer (Coset.sort x)) :
    run (dagger (widen hb (cosetSortCircuit hn hd)))
      (ReachPad ho (ket (cosetRecord (Coset.sort x) (p.val*Coset.sorter x)))) =
    slot (turn (flat (digitLength n d) N)) (cosetHeld x)
      (basisPad N (join (cosetVector (starts (Coset.sort x)))
        (cosetVector (fun i => (equiv (Coset.sort x) p).val i)))) := by sorry

theorem cosetSort_reindex (hn : 2≤n) (hd : 2≤d) (hb : cosetSortWidth n d ≤ digitLength n d+N)
    (ho : packedMiddleWidth n d ≤ digitLength n d+N) (a : UnitInput n d) :
    run (dagger (widen hb (cosetSortCircuit hn hd))) (ReachPad ho (packedMiddleInput a)) =
    ∑ x, a.val x • slot (turn (flat (digitLength n d) N)) (cosetHeld x) (cosetTarget N x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem packetInIn (n d : ℕ) : SchurCode.wires n d ≤ packetInWidth n d := by sorry

theorem packetInOut (n d : ℕ) :
    width (Ledger n d) + SchurCode.wires n (min n d) ≤ packetInWidth n d := by sorry

theorem packetInRoom (n d : ℕ) : ledgerSpace n d ≤ packetInWidth n d := by sorry

theorem packetInSlot (x : Bits m) (y : Bits n) :
    slot (turn (flat m n)) x (ket y) = ket (join x y) := by sorry

theorem packetInPad (x : Word n d) :
    ReachPad (Nat.add_le_add_left (SchurCode.word_fits n (min n d)) (width (Ledger n d)))
      (ket (code (digitCompressed x))) = ket (physicalWord x) := by sorry

/-- Padding beyond both label shapes is inert throughout ledger compression. -/
def packetIn (n d : ℕ) : Circuit (packetInWidth n d) :=
  if h : 2≤n ∧ 2≤d then widen (packetInRoom n d) (ledgerMachine h.1 h.2) else []

theorem packetIn_eq (hn : 2≤n) (hd : 2≤d) :
    packetIn n d = widen (packetInRoom n d) (ledgerMachine hn hd) := by sorry

theorem packetIn_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    run (packetIn n d) (basisPad (packetInWidth n d) (SchurCode.input x)) =
      basisPad (packetInWidth n d) (physicalWord x) := by sorry

theorem packetIn_reverse (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    run (dagger (packetIn n d)) (basisPad (packetInWidth n d) (physicalWord x)) =
      basisPad (packetInWidth n d) (SchurCode.input x) := by sorry

theorem packetInWires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => SchurCode.wires (f q) (g q)) := by sorry

theorem packetInWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetInWidth (f q) (g q)) := by sorry

theorem packetIn_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetInWidth (f q) (g q))
      (fun q => packetIn (f q) (g q)) := by sorry

theorem packetIn_reverse_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetInWidth (f q) (g q))
      (fun q => dagger (packetIn (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (packetIn n d) u = v ∧ run (dagger (packetIn n d)) v = u := by sorry

theorem packetIn_length (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length = (ledgerMachine hn hd).length := by sorry

theorem packetIn_resources (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 190000*packetVolume n d ∧
      packetInWidth n d ≤ 16012*packetVolume n d := by sorry

theorem packetIn_bound (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 190000*n*(bits n)^4*(bits d+1) ∧
      packetInWidth n d ≤ 190000*n*(bits n)^4*(bits d+1) := by sorry

theorem packetIn_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetIn n d)).length ≤ 190000*n*(bits n)^4*(bits d+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    SmallValid.bits (k+1) ≤ bits n+1 := by sorry

def packetInScale (n d : ℕ) := n*(bits d+bits n+1)*(bits n+1)^2

theorem packetInScale_base (n d : ℕ) :
    n*(bits d+bits n+1) ≤ packetInScale n d := by sorry

theorem packetInRankMass (n d : ℕ) :
    joinMass n (SmallValid.bits d) 0 ≤ packetInScale n d := by sorry

theorem packetInJoinMass {k : ℕ} (hk : k≤2*n) (d : ℕ) :
    joinMass k (SmallValid.bits (n+1)) (SmallValid.bits d) ≤ 4*packetInScale n d := by sorry

theorem packetInBody_bound (hn : 2≤n) (d : ℕ) :
    ledgerGatherSize n d + (2+ledgerScatterSize n d) ≤ 1155*packetInScale n d := by sorry

theorem packetInHardware (n d : ℕ) :
    n ≤ packetInScale n d ∧ digitLength n d ≤ packetInScale n d ∧
    rankedLength n d ≤ 2*packetInScale n d ∧
    SchurCode.wires n d ≤ 5*packetInScale n d ∧
    width (Ledger n d) + SchurCode.wires n (min n d) ≤ 6*packetInScale n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cosetCoreOrder (n d N : ℕ) : N ≤ cosetSpare n d N := by sorry

theorem cosetCoreIn (n d N : ℕ) : SchurCode.wires n d ≤ cosetCoreWidth n d N := by sorry

theorem cosetCoreOut (n d N : ℕ) : packedMiddleWidth n d ≤ cosetCoreWidth n d N := by sorry

theorem cosetCorePrep (n d N : ℕ) : cosetPrepWidth n d ≤ cosetCoreWidth n d N := by sorry

theorem cosetCoreSort (n d N : ℕ) : cosetSortWidth n d ≤ cosetCoreWidth n d N := by sorry

def cosetCore (hn : 2≤n) (hd : 2≤d) (U : Circuit N) : Circuit (cosetCoreWidth n d N) :=
  widen (cosetCorePrep n d N) (cosetPrepCircuit hn hd) ++
  carry (digitLength n d) (widen (cosetCoreOrder n d N) U) ++
  widen (cosetCoreSort n d N) (cosetSortCircuit hn hd)

theorem cosetCore_run (hn : 2≤n) (hd : 2≤d) {U : Circuit N}
    (hw : cosetVectorWidth n+cosetVectorWidth n ≤ N) (hu : CosetOrderAction n q U)
    (a : UnitInput n d) :
    ‖run (cosetCore hn hd U) (ReachPad (cosetCoreIn n d N)
      (load (SchurCode.code n d).input a.val)) -
      ReachPad (cosetCoreOut n d N) (packedMiddleInput a)‖ ≤ 1/(q:ℝ) := by sorry

theorem cosetPrepWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetPrepWidth (f q) (g q)) := by sorry

theorem cosetSortWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => cosetSortWidth (f q) (g q)) := by sorry

theorem cosetSpare_fast (hn : Fast f) (hd : Fast g) (hN : Fast h) :
    Fast (fun q => cosetSpare (f q) (g q) (h q)) := by sorry

theorem cosetCoreWidth_fast (hn : Fast f) (hd : Fast g) (hN : Fast h) :
    Fast (fun q => cosetCoreWidth (f q) (g q) (h q)) := by sorry

theorem cosetCore_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ q, 2≤f q)
    (hd : ∀ q, 2≤g q) {U : ∀ q, Circuit (h q)} (hu : Uniform parameters h U) :
    Uniform parameters (fun q => cosetCoreWidth (f q) (g q) (h q))
      (fun q => cosetCore (hn q) (hd q) (U q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Core Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    borderCost n d ≤ 8*packetInScale n d := by sorry

theorem cosetSortCost_bound (hn : 2≤n) (d : ℕ) {a b : ℕ} (h : a+b≤L d+2*L n) :
    stableCost n a b ≤ 75*packetInScale n d := by sorry

theorem cosetCoreHardware (hn : 2≤n) (d : ℕ) :
    cosetLoadWidth n d ≤ 3*packetInScale n d ∧
    cosetFullWidth n d ≤ 5*packetInScale n d ∧
    packedMiddleWidth n d ≤ 6*packetInScale n d := by sorry

theorem cosetCoreCosts (hn : 2≤n) (d : ℕ) :
    cosetLoadSize n d + 2 ≤ 84*packetInScale n d ∧
    (cosetRoutePass n d + 2) + (cosetUnrouteFee n d + borderCost n d) ≤ 384*packetInScale n d := by sorry

theorem cosetCore_bound (hn : 2≤n) (hd : 2≤d) (U : Circuit N) :
    cosetCoreWidth n d N ≤ N + 500*packetInScale n d ∧
    (cosetCore hn hd U).length ≤ U.length + 5700*packetInScale n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Reflect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (cosetReflectMap hw) (cosetVector x) (cosetVector (reflect x)) := by sorry

abbrev cosetReflectWidth (w : ℕ) := 2^w*w + 2^w*w + cosetReflectFee w + cosetReflectFee w + 3
def cosetReflect (hw : 0<w) : Circuit (cosetReflectWidth w) :=
  codec (cosetReflectMap hw) (cosetReflectMap hw)
theorem cosetReflectFit (w : ℕ) : 2^w*w ≤ cosetReflectWidth w := by sorry

theorem cosetReflect_run (hw : 0<w) (s : Fisher.Labels w) :
    run (cosetReflect hw) (basisPad (cosetReflectWidth w) (cosetVector s.val)) =
      basisPad (cosetReflectWidth w) (cosetVector (reflect s.val)) := by sorry

theorem cosetReflect_bound (hw : 0<w) :
    cosetReflectWidth w + (cosetReflect hw).length ≤ 610*2^w*(w+1) := by sorry

theorem cosetReflectAt_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) (hi : Fast g) :
    Fast (fun q => cosetReflectAt (f q) (g q)) := by sorry

theorem cosetReflectFee_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) :
    Fast (fun q => cosetReflectFee (f q)) := by sorry

theorem cosetReflectWidth_fast (hw : Fast f) (hk : Fast (fun q => 2^f q)) :
    Fast (fun q => cosetReflectWidth (f q)) := by sorry

theorem cosetReflectMap_print (hw : Fast f) (hk : Fast (fun q => 2^f q)) (h : ∀ q, 0<f q) :
    BinaryPrinted (fun q => cosetReflectMap (h q)) := by sorry

theorem cosetReflect_print (hw : Fast f) (hk : Fast (fun q => 2^f q)) (h : ∀ q, 0<f q) :
    Uniform parameters (fun q => cosetReflectWidth (f q)) (fun q => cosetReflect (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cascade
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem plainSerial_length (A : Circuit n) (B : Circuit m) : (plainSerial A B).length = A.length+B.length := by sorry

theorem descriptions_widen (h : n≤N) {A : Circuit n} {tapes : List Tape} {p : ℕ}
    (ht : List.Forall₂ (Describes p) A tapes) : List.Forall₂ (Describes p) (widen h A) tapes := by sorry

theorem width_from_output {Xq : ι × ℕ → ℕ} {y : ι × ℕ → Tape}
    (h : Writes Xq (query P) y) (hy : ∀ i, describes U i (y i)) :
    Writes Xq (query P) (fun i => code (L i.1)) := by sorry

theorem uniform_plainSerial (hU : Uniform P L U) (hV : Uniform P M V) :
    Uniform P (fun i => L i+M i) (fun i => plainSerial (U i) (V i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Serial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (fullLabelOut n d) (onOccupied y) := by sorry

theorem serial_norm {x y : Space n} {z : Space m} (ha : n≤k) (hb : n≤t) (hc : m≤t)
    (A : Circuit k) (B : Circuit t)
    (hB : run B (ReachPad hb y) = ReachPad hc z) :
    ‖run (plainSerial A B) (ReachPad (ha.trans (Nat.le_add_right ..)) x) -
      ReachPad (hc.trans (Nat.le_add_left ..)) z‖ =
      ‖run A (ReachPad ha x) - ReachPad ha y‖ := by sorry

theorem serial_occupied (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2)) :
    OccupiedAccurate hn hd ((Nat.le_add_right _ a).trans (Nat.le_add_right ..))
      ((fullLabelOut n d).trans (Nat.le_add_left ..)) (plainSerial A (fullLabelCircuit hn hd)) ε := by sorry

def PrintedOccupied (hn : 2≤n) (hd : 2≤d) (G ε : ℝ) (A : Circuit N) : Prop :=
  ∃ hi : Krovi.B n d ≤ N, ∃ ho : outputSize n d ≤ N,
    (A.length:ℝ) ≤ G ∧ ((dagger A).length:ℝ) ≤ G ∧
      OccupiedAccurate hn hd hi ho A ε

theorem serial_result (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (hA : (A.length:ℝ)≤G) (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2)) :
    PrintedOccupied hn hd (G+comparisonOrder n d) ε (plainSerial A (fullLabelCircuit hn hd)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Full Label Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    query params (x,j) = unsigned (callKey x) ++ unsigned j := by sorry

theorem uniform_call_map {L : Instance → ℕ} {U : ∀ x, Circuit (L x)}
    (hU : Uniform params L U) (f : Instance → Instance)
    (hf : Fast (fun z => callKey (f (callParse z)))) :
    Uniform params (fun x => L (f x)) (fun x => U (f x)) := by sorry

def schurTighter (x : Instance) : Instance := (x.1,x.2.1,2*x.2.2)
def schurLabelsKey (x : Instance) := ledgerRequest x.1 x.2.1

theorem schurTighter_fast : Fast (fun z => callKey (schurTighter (callParse z))) := by sorry

theorem schurLabelsKey_fast : Fast (fun z => schurLabelsKey (callParse z)) := by sorry

def conversionAtWidth (x : Instance) := fullLabelFamilySize (schurLabelsKey x)
def conversionAt (x : Instance) : Circuit (conversionAtWidth x) :=
  fullLabelFamily (schurLabelsKey x)

theorem conversionAt_print : Uniform params conversionAtWidth conversionAt := by sorry

def printedWidth (L : Instance → ℕ) (x : Instance) := L (schurTighter x)+conversionAtWidth x
def printedSchur {L : Instance → ℕ} (U : ∀ x, Circuit (L x)) (x : Instance) :
    Circuit (printedWidth L x) := plainSerial (U (schurTighter x)) (conversionAt x)

theorem printedSchur_uniform {L : Instance → ℕ} {U : ∀ x, Circuit (L x)}
    (hU : Uniform params L U) :
    Uniform params (printedWidth L) (printedSchur U) := by sorry

theorem indexed_serial (hn : 2≤n) (hd : 2≤d) (he : 0≤ε) (A : Circuit (Krovi.B n d+a))
    (hA : (A.length:ℝ)≤G) (ha : CleanImplements A (Source n d) (Bridge.ideal n d) (ε/2))
    (hm : 2≤m) (hb : 2≤b) (hn' : m=n) (hd' : b=d) :
    PrintedOccupied hn hd (G+comparisonOrder n d) ε (plainSerial A (fullLabelCircuit hm hb)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Generated Occupied
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    OccupiedGenerated cost C c := by sorry

theorem generated_main_occupied (h : FourierSchur.Uniform.statement Main.data τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ OccupiedGenerated
      (fun n d => (n:ℝ)*GateBounds.bits d + Recursion.weight (τ-2) n d) C c := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem growth_lift_inv (g : Perm k) : lift (g⁻¹) = (lift g)⁻¹ := by sorry

theorem growth_row (h : Covers μ s) (g : Perm k) (P : SYT μ) (Q : SYT s) :
    (young (k+1)).rho s (lift g) (grow h P) Q =
      ∑ T : SYT μ, if Q = grow h T then (young k).rho μ g P T else 0 := by sorry

theorem branchPrefix_action (h : Covers μ s) (g : Perm k) (v : SYT s → ℂ) :
    branchPrefix h (Y s (lift g) v) = Y μ g (branchPrefix h v) := by sorry

def attachLetter (k : ℕ) (a : Fin d) : words k d →ₗ[ℂ] words (k+1) d where
  toFun v x := if x (Fin.last k)=a then v (fun i => x i.castSucc) else 0
  map_add' _ _ := by funext x; simp; split <;> simp
  map_smul' _ _ := by funext x; simp

theorem attachLetter_slots (a : Fin d) (g : Perm k) (v : words k d) :
    attachLetter k a (slots g v) = slots (lift g) (attachLetter k a v) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G v)))) = 0 := by sorry

theorem growth_equal (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (v : SYT μ → ℂ) :
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a (liftBlock G v)))) =
      growthScalar h a G H • v := by sorry

theorem growth_resolution (x : words k d) :
    (∑ t : Shape k, ∑ G : SSYT t d, liftBlock G (readBlock G (S k d x))) = x := by sorry

theorem growth_recurrence (h : Covers μ s) (a : Fin d) (H : SSYT s d) (x : words k d) :
    branchPrefix h (readBlock H (S (k+1) d (attachLetter k a x))) =
      ∑ G : SSYT μ d, growthScalar h a G H • readBlock G (S k d x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    y = withLetter a x ↔ y (Fin.last k) = a ∧ (fun i : Fin k => y i.castSucc) = x := by sorry

theorem attach_delta (a : Fin d) (x : Word k d) :
    attachLetter k a (delta x) = delta (withLetter a x) := by sorry

theorem growth_amplitude (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    (amplitude H (grow h P) (withLetter a x) : ℂ) =
      ∑ G : SSYT μ d, growthScalar h a G H * amplitude G P x := by sorry

def growthRatio (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) : ℝ :=
  amplitude H (grow h (standardize G)) (withLetter a (letters G)) /
    amplitude G (standardize G) (letters G)

theorem growth_scalar_real (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthScalar h a G H = (growthRatio h a G H : ℂ) := by sorry

theorem growth_matrix_real (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, growthRatio h a G H * amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem letterChild_injective (P : SYT μ) : Function.Injective (letterChild (d:=d) P) := by sorry

theorem growth_read_column (h : Covers ν s) (H : SSYT s d)
    (Q : SYT ν) (P : SYT μ) (j : LetterChoices μ d) :
    Canonical.transform (letterColumn P j) ⟨s,H,grow h Q⟩ =
      ∑ G : SSYT ν d, growthScalar h j.2 G H *
        (if (⟨ν,G,Q⟩ : SchurLabel k d) = ⟨μ,j.1,P⟩ then 1 else 0) := by sorry

theorem letterColumn_child (P : SYT μ) (j : LetterChoices μ d) (r : LetterResults μ d) :
    Canonical.transform (letterColumn P j) (letterChild P r) = (letterBranch r j : ℂ) := by sorry

theorem letterColumn_support (P : SYT μ) (j : LetterChoices μ d)
    (l : SchurLabel (k+1) d) (hl : Canonical.transform (letterColumn P j) l ≠ 0) :
    ∃ r : LetterResults μ d, letterChild P r = l := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Inner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if a = j.2 then Canonical.basis ⟨μ,j.1,P⟩ x else 0 := by sorry

theorem sum_withLetter {M : Type} [AddCommMonoid M] (f : Word (k+1) d → M) :
    ∑ y, f y = ∑ a : Fin d, ∑ x : Word k d, f (withLetter a x) := by sorry

theorem letter_column_ip (P : SYT μ) (i j : LetterChoices μ d) :
    Coset.ip (letterColumn P i) (letterColumn P j) = if i=j then 1 else 0 := by sorry

theorem letter_branch_columns (i j : LetterChoices μ d) :
    (∑ r : LetterResults μ d, letterBranch r i * letterBranch r j) =
      if i=j then 1 else 0 := by sorry

theorem real_basis_value (G : SSYT μ d) (P : SYT μ) (x : Word k d) :
    Canonical.basis ⟨μ,G,P⟩ x = (amplitude G P x : ℂ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (∑ x, letterSection P r x * letterSection P t x) = if r=t then 1 else 0 := by sorry

theorem amplitude_product (P : SYT μ) (G H : SSYT μ d) :
    (∑ x, amplitude G P x * amplitude H P x) = if G=H then 1 else 0 := by sorry

theorem section_split (P : SYT μ) (r : LetterResults μ d) (a : Fin d) (x : Word k d) :
    letterSection P r (withLetter a x) =
      ∑ G : SSYT μ d, letterBranch r (G,a) * amplitude G P x := by sorry

theorem section_extract (P : SYT μ) (r : LetterResults μ d) (a : Fin d) (G : SSYT μ d) :
    ∑ x, amplitude G P x * letterSection P r (withLetter a x) = letterBranch r (G,a) := by sorry

theorem section_pair (P : SYT μ) (r t : LetterResults μ d) (a : Fin d) :
    ∑ x, letterSection P r (withLetter a x) * letterSection P t (withLetter a x) =
      ∑ G : SSYT μ d, letterBranch r (G,a) * letterBranch t (G,a) := by sorry

theorem letter_branch_rows (r t : LetterResults μ d) :
    (∑ j : LetterChoices μ d, letterBranch r j * letterBranch t j) =
      if r=t then 1 else 0 := by sorry

end FourierSchur.SmallUniform

end
end
