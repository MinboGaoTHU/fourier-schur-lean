import FourierSchur.Recursion.MaskPairs
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Uniformity.AlphabetSupport

-- Recursive Compiler Mask Print
section

/-! Random access to every gate of the parallel membership table
on a binary tape, including the quotient and remainder queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

theorem span_fast (hf : Fast f) : Fast (fun q => span (f q)) :=
  nplus (bits_fast hf) (bits_fast hf)
theorem key_fast (hf : Fast f) : Fast (fun q => keySize (f q)) :=
  nplus (span_fast hf) (fast_const 1)
theorem stride_fast (hf : Fast f) : Fast (fun q => stride (f q)) :=
  nplus (fast_const 1) (nprod (fast_const 7) (bits_fast hf))
theorem begin_fast (hf : Fast f) (hu : Fast u) : Fast (fun q => beginAt (f q) (u q)) :=
  nplus (nplus (recordSize_fast.comp hf) (fast_const 2)) (nprod (stride_fast hf) hu)
theorem tags_fast (hf : Fast f) : TableRows (fun q => tags (f q)) := by
  intro j hj
  apply tile_fast (f:=fun q i => compareRows (beginAt (f q) i) (fixedWord (W (f q)) i)
    (header (f q))) (stride_fast hf) hj
  intro i k hi hk
  exact compare_fast (begin_fast hf hi) (fixedWord_fast (recordSize_fast.comp hf) hi)
    (wordAt_fast (fast_const 0) (bits_fast hf) (fast_const 0)) hk

theorem bit_fast (hf : Fast f) (hu : Fast u) : Fast (fun q => liveAt (f q) (u q)) :=
  nplus (begin_fast hf hu) (nprod (fast_const 7) (bits_fast hf))

theorem link_fast (hf : Fast f) (hu : Fast u) :
    TableBits (fun q => joinAt (bits (f q)) (portField (f q) (u q) 1)
      (portField (f q) (u q) 0)) :=
  fun {_} hj => joinAt_fast (bits_fast hf) (portField_fast hf hu (fast_const 1))
    (portField_fast hf hu (fast_const 0)) hj

theorem const_fast (hu : Fast u) : TableBits (fun q _ => u q) := fun {_} _ => hu

theorem input_fast (hf : Fast f) : BinaryBank (fun q => input (f q)) :=
  by
    intro i hi
    unfold input
    apply joinAt_fast (span_fast hf)
    · exact @link_fast f i hf hi
    · apply const_fast
      exact bit_fast hf hi

theorem probe_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => probe (f q) (g q)) := by
  intro i hi j hj
  have hw := recordSize_fast.comp hf
  exact joinAt_fast (span_fast hf)
    (joinAt_fast (bits_fast hf) (fixedWord_fast hw (TMDiv.nat_div.comp (hi.pair hg)))
      (fixedWord_fast hw (TMDiv.nat_mod.comp (hi.pair hg)))) (fixedWord_fast hw (fast_const 1)) hj

theorem fee_fast (hf : Fast f) : Fast (fun q => fee (f q)) :=
  nplus (fast_const 2) (nplus (nprod (stride_fast hf) hf)
    (GroupQuery.fee_fast hf hf (key_fast hf) (fast_const 0)))

theorem cursor_fast (hf : Fast f) : Fast (fun q => cursor (f q)) :=
  nplus (recordSize_fast.comp hf) (fee_fast hf)

theorem list_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => list (f q) (g q)) := by
  have b : BinaryBank (fun _ : ℕ => blank) := fun {_} _ {_} _ => fast_const 0
  have t : TableRows (fun q => GroupQuery.records (boundary (f q)) (f q) (f q)
      (keySize (f q)) 0 (input (f q)) blank (probe (f q) (g q))) :=
    fun {_} hj => GroupQuery.records_fast (begin_fast hf hf) hf hf (key_fast hf)
      (fast_const 0) (input_fast hf) b (probe_fast hf hg) hj
  exact fun {_} hj => concat_fast (fast_const 2) firstPair_fast
    (fun {_} hi => concat_fast (nprod (stride_fast hf) hf) (tags_fast hf) t hi) hj

theorem hit_fast (hf : Fast f) : TableBits (fun q => hit (f q)) :=
  GroupQuery.hit_fast (begin_fast hf hf) hf hf (key_fast hf) (fast_const 0)

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Cell Order
section

/-! Identification of the stable-sort permutation by strict order.
Within each equal-bit class, the original grid index is the tie breaker. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
open RectWire (ranked)

def direction (rev : Bool) (i : Item n d v) (x : Fin v × Fin d) :=
  if rev then marked i x else !marked i x
def sequence (rev : Bool) (i : Item n d v) := if rev then reverseOrder i else order i

theorem rank_unique {α β : Type} [LinearOrder β] (r : α → β) (x z : Fin n → α)
    (hx : Function.Bijective x) (h : StrictMono (r ∘ x)) (g : StrictMono (r ∘ z)) :
    z = x := by
  let S := Finset.univ.image (r ∘ x)
  have c : S.card = n := by rw [Finset.card_image_of_injective _ h.injective,Finset.card_univ,Fintype.card_fin]
  have t : r ∘ x = S.orderEmbOfFin c :=
    Finset.orderEmbOfFin_unique c (fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩) h
  have u : r ∘ z = S.orderEmbOfFin c := by
    refine Finset.orderEmbOfFin_unique c ?_ g
    intro j
    obtain ⟨l,e⟩ := hx.2 (z j)
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ l,congrArg r e⟩
  funext j
  obtain ⟨l,e⟩ := hx.2 (z j)
  have eq : l=j := h.injective ((congrArg r e).trans (congrFun (u.trans t.symm) j))
  exact e.symm.trans (congrArg x eq)

theorem sorted (rev : Bool) (i : Item n d v) :
    Function.Bijective (sequence rev i) ∧ StrictMono (ranked (direction rev i) ∘ sequence rev i) := by
  cases rev
  · exact RectWire.order_spec i
  · exact RectWire.reverseOrder_spec i

def digit (z : Bool) : Word 1 := ⟨z.toNat,by cases z <;> decide⟩
theorem digit_lt {u z : Bool} : digit u < digit z → u < z := by
  cases u <;> cases z <;> decide
theorem digit_inj : Function.Injective digit := by
  intro u z
  cases u <;> cases z <;> decide

def dataset (h : n=v*d) (hd : d≤n) (hv : v≤n) (rev : Bool) (i : Item n d v) :
    RoutingRecord.Data 1 (span n) n := fun j =>
  (digit (direction rev i (cell h j)),
    ⟨location (wide hd hv (cell h j)), location_bound _⟩)

theorem recover (h : n=v*d) (hd : d≤n) (hv : v≤n) (rev : Bool) (i : Item n d v)
    (σ : Equiv.Perm (Fin n))
    (ho : ∀ j l, j ≤ l →
      (dataset h hd hv rev i (σ j)).1 ≤ (dataset h hd hv rev i (σ l)).1)
    (ht : ∀ j l, j ≤ l →
      (dataset h hd hv rev i (σ j)).1 = (dataset h hd hv rev i (σ l)).1 → σ j ≤ σ l) :
    cell h ∘ σ = sequence rev i := by
  apply rank_unique _ _ _ (sorted rev i).1 (sorted rev i).2
  intro j l hj
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (ho _ _ hj.le).eq_or_lt with e|e
  · exact Or.inr ⟨digit_inj e,ordered h (lt_of_le_of_ne (ht _ _ hj.le e) (σ.injective.ne hj.ne))⟩
  · exact Or.inl (digit_lt e)

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Sequence Order
section

/-! A single batch of lookups supplies both stable sorts. Their payloads
are explicit pairs of coordinates, never addresses into a hidden table. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
variable {rev : Bool}

def flips (n j : ℕ) := nand (hit n j) (hit n j)
def flags (n : ℕ) (rev : Bool) : DataBank :=
  fun j _ => if rev then hit n j else cursor n+j
def payload (n d j : ℕ) :=
  joinAt (bits n) (fixedWord (W n) (j/d)) (fixedWord (W n) (j%d))
def sort (p n d : ℕ) (rev : Bool) :=
  stableRows p n 1 (span n) (flags n rev) (payload n d)
def cells (p n d : ℕ) (rev : Bool) :=
  stableBank p n 1 (span n) (flags n rev) (payload n d)
def price (n : ℕ) := stableCost n 1 (span n)

theorem flip_safe (n : ℕ) : Live (cursor n) n (flips n) := by
  intro j hj _
  have t := (accessible n j hj).trans_le (Nat.le_add_right _ j)
  exact ⟨t,t⟩

theorem flag_ready (hp : cursor n+n≤p) (rev : Bool) :
    Available p n 1 (flags n rev) := by
  intro j hj l _
  have := accessible n j hj
  cases rev <;> simp only [flags,if_true,Bool.false_eq_true,if_false] <;> omega

theorem sources (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    ReadyRows p 1 (span n) n (flags n rev) (payload n d) := by
  have e : W n+2≤p := by unfold cursor fee at hp;omega
  exact ⟨flag_ready hp rev,fun _ _ => join_safe ((fixedWord_safe _ _ _).weaken e)
    ((fixedWord_safe _ _ _).weaken e)⟩

theorem sort_safe (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    Live p (price n) (sort p n d rev) :=
  stable_safe (sources hp d rev)
theorem ready_cells (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    Available (p+price n) n (span n) (cells p n d rev) :=
  (stable_ranges (stable_before (sources hp d rev))).1

theorem flags_run (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y)
    (g : Runs (cursor n) n (flips n) y) (rev : Bool) (j : Fin n) :
    y (flags n rev j.val 0) = direction rev i (cell h j) := by
  cases rev
  · change y (cursor n+j.val) = !marked i (cell h j)
    rw [g j.val j.isLt]
    simp only [flips,valueAt,nand,Bool.false_eq_true,if_false,exact_mask h hd hv i hx e j,
      Bool.and_self]
  · exact exact_mask h hd hv i hx e j

theorem read_cells (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y)
    (g : Runs (cursor n) n (flips n) y)
    (s : Runs p (price n) (sort p n d rev) y) (j : Fin n) :
    Encodes y (span n) (cells p n d rev j.val) (location (wide hd hv (sequence rev i j))) := by
  have hz := firstPair_run (concat_run e).1
  have b : RecordInputs y (dataset h hd hv rev i) (flags n rev) (payload n d) := by
    intro l
    let z := wide hd hv (cell h l)
    have a := singleton_bit (y:=y) (flags n rev l.val 0)
    rw [flags_run h hd hv i hx e g rev l] at a
    exact ⟨a,join_value (fits z.1) (fixedWord_run hz z.1.val (bits n))
      (fixedWord_run hz z.2.val (bits n))⟩
  obtain ⟨σ,_,u,ho,ht⟩ := stable_output b s
  rw [← recover h hd hv rev i σ ho ht]
  exact (u j).1

end FourierSchur.RecursiveCompiler.Grid

end
end
