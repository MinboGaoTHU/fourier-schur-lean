import FourierSchur.Recursion.HodgeMaps

-- Recursive Compiler Mate Order
section

/-! List every cell in the order given by the two fillings.
The order is the unique stable partition of the rectangular grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}

def cell (s : Filling n d v) (i : Fin s.len) := (s.cols i,s.rows i)
def marked (s : Filling n d v) (x : Fin v × Fin d) := decide (∃ j,cell s j = x)
def cells (s r : Filling n d v) := Fin.append (cell s) (cell r)

structure Partition (s r : Filling n d v) : Prop where
  size : s.len+r.len = n
  full : fills s.cols r.cols s.rows r.rows

theorem Partition.flip (p : Partition s r) : Partition r s :=
  ⟨(Nat.add_comm _ _).trans p.size,RectHodge.flip p.full⟩

theorem restrict (s : Filling n d v) :
    StrictMono (toLex ∘ cell s) := HodgeOrbit.strict s.asc s.strict

theorem combine (s r : Filling n d v) :
    cells s r = fun i => (Fin.append s.cols r.cols i,Fin.append s.rows r.rows i) := by
  funext j
  cases j using Fin.addCases <;> simp [cells,cell]

theorem covered (p : Partition s r) : Function.Bijective (cells s r) := by
  rw [combine]
  exact p.full

theorem absent (p : Partition s r) (i : Fin s.len) : marked r (cell s i) = false := by
  apply decide_eq_false
  rintro ⟨j,e⟩
  have eq : cells s r (Fin.natAdd s.len j) = cells s r (Fin.castAdd r.len i) := by
    simpa only [cells,Fin.append_left,Fin.append_right] using e
  have u := congrArg Fin.val ((covered p).1 eq)
  simp only [Fin.val_natAdd,Fin.val_castAdd] at u
  omega

theorem present (r : Filling n d v) (i : Fin r.len) : marked r (cell r i) = true :=
  decide_eq_true ⟨i,rfl⟩

def line (p : Partition s r) := cells s r ∘ finCongr p.size.symm
def enumeration (p : Partition s r) := Equiv.ofBijective (line p)
  ((covered p).comp (Equiv.bijective _))
def order (h : n=v*d) (p : Partition s r) : Perm n :=
  (enumeration p).trans (Grid.cell h).symm

theorem list_spec (p : Partition s r) :
    StrictMono (RectWire.ranked (marked r) ∘ line p) :=
  (RectWire.ranked_strict (marked r) _ _ (restrict s) (restrict r) (absent p) (present r)).comp
    (show StrictMono (finCongr p.size.symm) from fun _ _ e => e)

theorem locate (h : n=v*d) (p : Partition s r) (j : Fin n) :
    Grid.cell h (order h p j) = line p j :=
  (Grid.cell h).apply_symm_apply _

theorem head_cell (p : Partition s r) (j : Fin n) (hj : j.val < s.len) :
    line p j = cell s ⟨j.val,hj⟩ :=
  Fin.append_left (cell s) (cell r) ⟨j.val,hj⟩

theorem dividing (p : Partition s r) (j : Fin n) :
    marked r (line p j) = decide (s.len ≤ j.val) := by
  by_cases h : j.val < s.len
  · rw [head_cell p j h,absent p,decide_eq_false (by omega)]
  · let t : Fin r.len := ⟨j.val-s.len,by have := p.size;omega⟩
    have e : finCongr p.size.symm j = Fin.natAdd s.len t :=
      Fin.ext (by simp [t];omega)
    rw [line,Function.comp_apply,e,cells,Fin.append_right,present,decide_eq_true (by omega)]

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Sign
section

/-! The signs of two concrete grid permutations give the kernel.
Both permutations list the prefix first, without reversing either list. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open HodgeData (Config Index Ordered)
open RectSpec (kernel sign)

def front (c : Config n d v) (x : Ordered c.m d) : Filling n d v :=
  ⟨c.k,c.hk,c.m,x.val,c.hm,x.property⟩
def back (c : Config n d v) (z : Ordered c.u d) : Filling n d v :=
  ⟨c.n,c.hn,c.u,z.val,c.hu,z.property⟩

theorem standard (c : Config n d v) :
    Partition (front c ⟨c.a,c.ha⟩) (back c ⟨c.b,c.hb⟩) := ⟨c.size,c.hf⟩
theorem chosen (c : Config n d v) (z : Ordered c.u d) :
    Partition (front c (c.mate z)) (back c z) := ⟨c.size,c.mate_full z⟩

theorem relative (h : n=v*d) (c : Config n d v) (z : Ordered c.u d) :
    sign (order h (standard c)) * sign (order h (chosen c z)) =
      kernel c.m c.u c.a c.b (c.mate z).val z.val := by
  obtain ⟨g,hg⟩ := RectDet.source c.hf (c.mate_full z).1
  let e := finCongr c.size
  let q := e.permCongr g.val
  have hu : order h (chosen c z) = order h (standard c) * q := by
    apply Equiv.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    apply (Grid.cell h).injective
    rw [Equiv.Perm.mul_apply,show q (e a) = e (g.val a) by simp [q,Equiv.permCongr_apply],
      locate,locate,line,line,Function.comp_apply,Function.comp_apply,combine,combine]
    change (Fin.append c.m c.u a,Fin.append (c.mate z).val z.val a) =
      (Fin.append c.m c.u (g.val a),Fin.append c.a c.b (g.val a))
    rw [hg]
    exact Prod.ext (congrFun g.property a).symm rfl
  rw [hu,RectHodge.sign_mul,← mul_assoc,RectHodge.sign_square,one_mul,kernel,hg,
    RectDet.signed_on c.hf]
  simp only [q,sign,Equiv.Perm.sign_permCongr]

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Cells
section

/-! In the padded alphabet an unused cell has both coordinates
outside the rectangle. Thus no invalid slot can give a positive hit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

abbrev keyWidth (n d v : ℕ) := span (d+n) (v+n)
abbrev inputSize (n d v : ℕ) := post n (d+n) (v+n)
def input (s : Filling n d v) : Bits (inputSize n d v) := pair (Alternating.column s) (values s)
def wide (n : ℕ) (x : Fin v × Fin d) : Fin (v+n) × Fin (d+n) :=
  (Fin.castLE (Nat.le_add_right _ _) x.1,Fin.castLE (Nat.le_add_right _ _) x.2)
def address (x : Fin v × Fin d) : RoutingRecord.Word (span d v) :=
  ⟨field (bits d) x.1 x.2,
    field_bound (LabelRank.letter x.1).isLt (LabelRank.letter x.2).isLt⟩

theorem distinct : Function.Injective (address (v:=v) (d:=d)) := by
  intro x z h
  obtain ⟨a,b⟩ := Grid.faithful (LabelRank.letter x.2).isLt (LabelRank.letter z.2).isLt
    (congrArg Fin.val h)
  exact Prod.ext (Fin.ext a) (Fin.ext b)

def updates (s : Filling n d v) : RoutingRecord.Data (keyWidth n d v) 0 n :=
  fun j => (cellKey (Alternating.column s) (values s) j,0)

def request (h : n=v*d) (j : Fin n) := address (wide n (Grid.cell h j))

theorem member (s : Filling n d v) (x : Fin v × Fin d) :
    (∃ j, (updates s j).1 = address (wide n x)) ↔ ∃ i, cell s i = x := by
  constructor
  · rintro ⟨j,e⟩
    have g : (Alternating.column s j, values s j) = wide n x := by
      apply distinct
      exact e
    have h1 : (pad s.bound s.cols j).val = x.1.val := congrArg (fun p => p.1.val) g
    have h2 : (pad s.bound s.rows j).val = x.2.val := congrArg (fun p => p.2.val) g
    by_cases hj : j.val < s.len
    · rw [CosetPad.pad_lt s.bound _ _ hj] at h1 h2
      exact ⟨⟨j.val,hj⟩,Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
    · rw [CosetPad.pad_ge s.bound _ _ (by omega)] at h1
      omega
  · rintro ⟨i,rfl⟩
    refine ⟨Fin.castLE s.bound i,?_⟩
    change address (Alternating.column s (Fin.castLE s.bound i),values s (Fin.castLE s.bound i)) = _
    apply congrArg address
    exact Prod.ext (Fin.ext (CosetPad.pad_at s.bound s.cols i))
      (Fin.ext (CosetPad.pad_at s.bound s.rows i))

theorem answer (h : n=v*d) (s : Filling n d v) (j : Fin n) :
    (PulseRoute.lookup (updates s) (request h) j).1 = marked s (Grid.cell h j) := by
  have t := member s (Grid.cell h j)
  rcases PulseRoute.lookup_spec (updates s) (request h) j with ⟨a,b⟩ | ⟨l,hl,a⟩
  · rw [a,marked,decide_eq_false (fun z => by
      obtain ⟨r,hr⟩ := t.mpr z
      exact b r hr)]
  · rw [a,marked,decide_eq_true (t.mp ⟨l,hl⟩)]

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Index
section

/-! The address of every query is a quotient and a remainder. All
payloads are the same row and column codes already used by the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

def memory (n d v : ℕ) := Alternating.label n (d+n) (v+n)
def probe (n d v j : ℕ) := joinAt (bits (d+n))
  (fixedWord (inputSize n d v) (j%d)) (fixedWord (inputSize n d v) (j/d))
abbrev beginAt (n d v : ℕ) := inputSize n d v+2
abbrev fee (n d v : ℕ) := GroupQuery.fee n n (keyWidth n d v) 0
abbrev cursor (n d v : ℕ) := beginAt n d v + fee n d v
def ask (n d v : ℕ) := GroupQuery.records (beginAt n d v) n n (keyWidth n d v) 0
  (memory n d v) Grid.blank (probe n d v)
def bit (n d v : ℕ) := GroupQuery.hit (beginAt n d v) n n (keyWidth n d v) 0

theorem banks (n d v : ℕ) :
    GroupQuery.Valid (beginAt n d v) (keyWidth n d v) 0 n n
      (memory n d v) Grid.blank (probe n d v) :=
  ⟨⟨lift_bank (Alternating.label_safe n (d+n) (v+n)) (Nat.le_add_right _ _),
    fun _ _ _ h => by omega⟩,fun _ _ => join_safe (fixedWord_safe _ _ _) (fixedWord_safe _ _ _)⟩

theorem ask_safe (n d v : ℕ) : Live (beginAt n d v) (fee n d v) (ask n d v) :=
  GroupQuery.safe (banks n d v)
theorem available (n d v : ℕ) : Accepts (cursor n d v) n (bit n d v) :=
  (GroupQuery.accessible (banks n d v)).1

theorem probes (h : n=v*d) (hz : FixedPair y (inputSize n d v)) :
    WordBank y (probe n d v) (request h) := by
  intro j
  have r : j.val%d < 2^bits (d+n) :=
    (LabelRank.letter (wide n (Grid.cell h j)).2).isLt
  exact join_value r (fixedWord_run hz _ _) (fixedWord_run hz _ _)

theorem reads (h : n=v*d) (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v)) :
    GroupQuery.Read y (updates r) (request h) (memory n d v) Grid.blank (probe n d v) := by
  obtain ⟨u,w⟩ := at_join.mp hx
  rw [Nat.zero_add] at w
  have hr : storesLetters y (row (d+n)) (values r) := digitLetters_read u
  have hc : storesLetters y (col n (d+n) (v+n)) (Alternating.column r) := digitLetters_read w
  exact ⟨fun i => ⟨Alternating.label_value hr hc i,fun _ g => by omega⟩,probes h hz⟩

theorem lookup (h : n=v*d) (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v))
    (e : Runs (beginAt n d v) (fee n d v) (ask n d v) y) (j : Fin n) :
    y (bit n d v j.val) = marked r (Grid.cell h j) :=
  (GroupQuery.result (reads h hx hz) e j).1.trans (answer h r j)

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Read
section

/-! Sorting on the single hit bit yields the complement first. Stability
gives the exact permutation, including its order within both blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

def flags (n d v i : ℕ) : ℕ → ℕ := fun _ => bit n d v i
def records (h : n=v*d) (r : Filling n d v) : RoutingRecord.Data 1 (keyWidth n d v) n :=
  fun j => (Grid.digit (marked r (Grid.cell h j)),request h j)
def sort (n d v : ℕ) :=
  stableRows (cursor n d v) n 1 (keyWidth n d v) (flags n d v) (probe n d v)
def bank (n d v : ℕ) :=
  stableBank (cursor n d v) n 1 (keyWidth n d v) (flags n d v) (probe n d v)
abbrev price (n d v : ℕ) := stableCost n 1 (keyWidth n d v)
abbrev finish (n d v : ℕ) := cursor n d v + price n d v
def indices (n d v : ℕ) := placeBank (keyWidth n d v) (bank n d v)
def skip (n d v j : ℕ) := keyBank (keyWidth n d v) n (bank n d v) j 0

theorem ready (n d v : ℕ) :
    ReadyRows (cursor n d v) 1 (keyWidth n d v) n (flags n d v) (probe n d v) :=
  ⟨fun i hi _ _ => available n d v i hi,lift_bank (banks n d v).2 (Nat.le_add_right _ _)⟩

theorem sort_safe (n d v : ℕ) : Live (cursor n d v) (price n d v) (sort n d v) :=
  stable_safe (ready n d v)
theorem ranges (n d v : ℕ) :
    Available (finish n d v) n (keyWidth n d v) (bank n d v) ∧
    Available (finish n d v) n (B n) (indices n d v) ∧
    Accepts (finish n d v) n (skip n d v) := by
  have t := stable_ranges (stable_before (ready n d v))
  exact ⟨t.1,t.2.1,fun j hj => t.2.2 j hj 0 (by decide)⟩

theorem order_eq (h : n=v*d) (p : Partition s r) (σ : Perm n)
    (ho : ∀ j l, j ≤ l → (records h r (σ j)).1 ≤ (records h r (σ l)).1)
    (ht : ∀ j l, j ≤ l → (records h r (σ j)).1 = (records h r (σ l)).1 → σ j ≤ σ l) :
    σ = order h p := by
  have a : Grid.cell h ∘ σ = line p := by
    apply Grid.rank_unique _ _ _ (enumeration p).bijective (list_spec p)
    intro j l hj
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (ho _ _ hj.le).eq_or_lt with e|e
    · exact Or.inr ⟨Grid.digit_inj e,Grid.ordered h
        (lt_of_le_of_ne (ht _ _ hj.le e) (σ.injective.ne hj.ne))⟩
    · exact Or.inl (Grid.digit_lt e)
  exact Equiv.ext fun j => (Grid.cell h).injective ((congrFun a j).trans (locate h p j).symm)

theorem read (h : n=v*d) (p : Partition s r)
    (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v))
    (e : Runs (beginAt n d v) (fee n d v) (ask n d v) y)
    (f : Runs (cursor n d v) (price n d v) (sort n d v) y) :
    StableValues y (records h r) (order h p) (bank n d v) := by
  have u : RecordInputs y (records h r) (flags n d v) (probe n d v) := by
    intro j
    have a := Grid.singleton_bit (y:=y) (bit n d v j.val)
    rw [lookup h hx hz e j] at a
    exact ⟨a,probes h hz j⟩
  obtain ⟨σ,_,t,ho,ht⟩ := stable_output u f
  rwa [← order_eq h p σ ho ht]

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Query
section

/-! The common query and stable-sort circuit, with the three output
fields needed for the complement and its relative phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

abbrev work (n d v : ℕ) := 2 + fee n d v + price n d v
def scan (n d v : ℕ) :=
  concatAt (2 + fee n d v) (concatAt 2 firstPair (ask n d v)) (sort n d v)

theorem last (n d v : ℕ) : inputSize n d v + work n d v = finish n d v := by
  unfold work finish cursor beginAt
  simp only [Nat.add_assoc]

theorem scan_safe (n d v : ℕ) : Live (inputSize n d v) (work n d v) (scan n d v) := by
  apply concat_safe (concat_safe (firstPair_safe _) (ask_safe n d v))
  rw [← Nat.add_assoc]
  exact sort_safe n d v

structure Seen (y : ℕ → Bool) (h : n=v*d) (p : Partition s r) : Prop where
  zero : FixedPair y (inputSize n d v)
  sorted : StableValues y (records h r) (order h p) (bank n d v)

theorem scanned (h : n=v*d) (p : Partition s r) (hx : AtBits y 0 (input r))
    (e : Runs (inputSize n d v) (work n d v) (scan n d v) y) : Seen y h p := by
  obtain ⟨i,t⟩ := concat_run e
  obtain ⟨b,g⟩ := concat_run i
  rw [← Nat.add_assoc] at t
  exact ⟨firstPair_run b,read h p hx (firstPair_run b) g t⟩

variable {h : n=v*d} {p : Partition s r}
theorem Seen.at_index (g : Seen y h p) (j : Fin n) :
    Encodes y (B n) (indices n d v j.val) (order h p j).val := (g.sorted j).2.1

theorem Seen.at_bit (g : Seen y h p) (j : Fin n) :
    y (skip n d v j.val) = decide (s.len ≤ j.val) := by
  have t := (g.sorted j).2.2 0 (by decide)
  simp only [records,locate,dividing,Grid.digit] at t
  unfold skip
  rw [t]
  cases decide (s.len ≤ j.val) <;> rfl

theorem Seen.at_cell (g : Seen y h p) (j : Fin n) :
    Encodes y (keyWidth n d v) (bank n d v j.val) (address (wide n (line p j))).val := by
  have t := (g.sorted j).1
  simp only [records,request,locate] at t
  exact t

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Sort
section

/-! Discard the occupied suffix by replacing it with the distinct
padding addresses, so the same circuit can be run again in reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
abbrev stride (n d v : ℕ) := 4*keyWidth n d v
abbrev fillCost (n d v : ℕ) := stride n d v*n
def start (n d v j : ℕ) := finish n d v + stride n d v*j
def filler (n d v j : ℕ) := joinAt (bits (d+n))
  (fixedWord (inputSize n d v) (d+j)) (fixedWord (inputSize n d v) (v+j))
def plug (n d v : ℕ) := tile (stride n d v) (fun j =>
  moveRows (start n d v j) (skip n d v j) (filler n d v j) (bank n d v j))
def result (n d v j : ℕ) := moved (start n d v j)

theorem plug_safe (n d v : ℕ) :
    Live (finish n d v) (fillCost n d v) (plug n d v) := by
  have e : inputSize n d v+2 ≤ finish n d v :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  apply tile_safe
  intro j hj
  exact move_safe ((join_safe (fixedWord_safe _ _ _) (fixedWord_safe _ _ _)).weaken
    (e.trans (Nat.le_add_right _ _)))
    (((ranges n d v).1 j hj).weaken (Nat.le_add_right _ _))
    (((ranges n d v).2.2 j hj).trans_le (Nat.le_add_right _ _))

theorem ready_result (n d v : ℕ) :
    Available (finish n d v+fillCost n d v) n (keyWidth n d v) (result n d v) := by
  intro j hj
  refine (moved_before _ _).weaken ?_
  change finish n d v+stride n d v*j+stride n d v ≤ finish n d v+stride n d v*n
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

theorem plugged {h : n=v*d} {p : Partition s r}
    (g : Seen y h p) (e : Runs (finish n d v) (fillCost n d v) (plug n d v) y) :
    WordBank y (result n d v) (cellKey (Alternating.column s) (values s)) := by
  intro j
  have hlow : d+j.val < 2^bits (d+n) := (LabelRank.letter (Fin.natAdd d j)).isLt
  have u : Encodes y (keyWidth n d v) (filler n d v j.val)
      (field (bits (d+n)) (v+j.val) (d+j.val)) :=
    join_value hlow (fixedWord_run g.zero _ _) (fixedWord_run g.zero _ _)
  have t := move_result (tile_run e _ j.isLt) u (g.at_cell j)
  rw [g.at_bit j] at t
  by_cases hj : j.val < s.len
  · rw [decide_eq_false (by omega : ¬s.len ≤ j.val),head_cell p j hj] at t
    simp only [cellKey,Alternating.column,values,CosetPad.pad_lt s.bound _ _ hj]
    exact t
  · rw [decide_eq_true (by omega : s.len ≤ j.val)] at t
    simp only [cellKey,Alternating.column,values,CosetPad.pad_ge s.bound _ _ (not_lt.mp hj)]
    exact t

end FourierSchur.RecursiveCompiler.Complement

end
end
