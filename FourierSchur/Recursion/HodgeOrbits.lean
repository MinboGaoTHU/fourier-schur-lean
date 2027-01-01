import FourierSchur.Recursion.HodgeInput

-- Recursive Compiler Hodge Orbits
section

/-! The packed cell ordering makes the stabilizer action free on an
ordered filling. The sort recovers the inverse action and the original word. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}

def cellKey (m : Word n v) (x : Word n d) (i : Fin n) : RoutingRecord.Word (bits d+bits v) :=
  ⟨field (bits d) (m i) (x i),
    field_bound (LabelRank.letter (m i)).isLt (LabelRank.letter (x i)).isLt⟩

theorem cell_order (hp : m ∘ σ = m) (hx : StrictMono (HodgePermute.key m x)) :
    StrictMono (cellKey m (x ∘ σ) ∘ σ.symm) := by
  have hm (j : Fin n) : m (σ.symm j) = m j := by
    simpa using (congrFun hp (σ.symm j)).symm
  intro i j hij
  simp only [Function.comp_apply,cellKey,Equiv.apply_symm_apply,hm,Fin.mk_lt_mk]
  have h := Prod.Lex.toLex_lt_toLex.mp (hx hij)
  exact field_lt (LabelRank.letter (x i)).isLt
    (h.imp id (fun e => ⟨congrArg Fin.val e.1,e.2⟩))

def byKey (r : Fin n → RoutingRecord.Word a) (x : Word n d) :
    RoutingRecord.Data a (bits d) n := fun i => (r i,LabelRank.letter (x i))

theorem order_values {r : Fin n → RoutingRecord.Word a} {τ : Perm n}
    (hr : WordBank y M r) (hx : storesLetters y X x)
    (hτ : StrictMono (r ∘ τ))
    (h : Runs z (stableCost n a (bits d)) (stableRows z n a (bits d) M X) y) :
    let A := stableBank z n a (bits d) M X
    storesLetters y A (x ∘ τ) ∧
    ∀ i : Fin n, Encodes y (B n) (placeBank (bits d) A i.val) (τ i).val := by
  have u : RecordInputs y (byKey r x) M X := fun i => ⟨hr i,hx i⟩
  obtain ⟨p,_,hs,ho,_⟩ := stable_output u h
  have hi : Function.Injective r := by
    intro i j e
    have u : τ.symm i = τ.symm j := hτ.injective (by simpa using e)
    exact τ.symm.injective u
  have e : p = τ := by
    apply Equiv.ext
    apply congrFun
    apply Grid.rank_unique r τ p τ.bijective hτ
    intro i j hij
    exact lt_of_le_of_ne (ho _ _ hij.le) (hi.ne (p.injective.ne hij.ne))
  subst p
  exact ⟨fun i => (hs i).1,fun i => (hs i).2.1⟩

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Tags
section

/-! Read and reconstruct a full Fourier permutation packet at its
actual offset. Output lanes 1, 2, and 3 are reset, including all high bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}

def data (x : Word n d) := code (Packed.mk x)
def frame (m : Word n v) (x : Word n d) (σ : Perm n) :=
  join (data x) (join (data m) (packet n σ))
def pair (m : Word n v) (x : Word n d) := join (data x) (data m)
abbrev pre (n d v : ℕ) := digitLength n d + packedMiddleWidth n v
abbrev post (n d v : ℕ) := digitLength n d + digitLength n v
def row (d : ℕ) := wordAt 0 (bits d)
def col (n d v : ℕ) := wordAt (digitLength n d) (bits v)
def tag (n d v i j : ℕ) := digitLength n d + cosetField n v i j
def label (n d v i : ℕ) := joinAt (bits d) (row d i) (col n d v i)

theorem header (n d v : ℕ) :
    Available (post n d v) n (bits d) (row d) ∧
    Available (post n d v) n (bits v) (col n d v) :=
  ⟨lift_bank (bareWords_ready n d) (Nat.le_add_right _ _),wordAt_before _ _ _⟩

theorem tag_safe (n d v : ℕ) : Available (pre n d v) n (B n) (tag n d v) :=
  fun i hi j hj => Nat.add_lt_add_left (cosetField_safe n v i hi j hj) _

theorem label_safe (n d v : ℕ) :
    Available (post n d v) n (bits d+bits v) (label n d v) :=
  fun i hi => join_safe ((header n d v).1 i hi) ((header n d v).2 i hi)

theorem label_value (hx : storesLetters y (row d) x) (hm : storesLetters y (col n d v) m) :
    WordBank y (label n d v) (cellKey m x) :=
  fun i => join_value (LabelRank.letter (x i)).isLt (hx i) (hm i)

theorem tag_value (h : AtBits y 0 (frame m x σ)) :
    WordBank y (tag n d v) (fun i => LabelRank.letter (σ i).castSucc) := by
  have h' : AtBits y (0+digitLength n d+digitLength n v) (packet n σ) :=
    (at_join.mp (at_join.mp h).2).2
  have e : AtBits (fun j => y (digitLength n d+j)) (0+digitLength n v) (packet n σ) := by
    intro j
    simpa only [Nat.zero_add,Nat.add_assoc] using h' j
  exact cosetField_run e

def positions (z : ℕ) (A : DataBank) (i j : ℕ) :=
  if j=0 then A i else fixedWord z 0
def send (n z : ℕ) (A : DataBank) := recordTaps n n z (positions z A)

theorem send_safe (ha : Available z n (B n) A) : Accepts (z+2) (W n) (send n z A) := by
  apply recordTaps_safe
  intro i hi j _
  unfold positions
  split
  · exact (ha i hi).weaken (Nat.le_add_right _ _)
  · exact fixedWord_safe _ _ _

theorem send_run (hz : FixedPair y z)
    (ha : ∀ i : Fin n, Encodes y (B n) (A i.val) (σ i).val) :
    Reads y (send n z A) (packet n σ) := by
  change Reads y (send n z A) (records (le_refl n) (imageCols σ))
  apply recordTaps_run _ hz
  intro i j
  by_cases h : j=0
  · subst j
    exact ha i
  · have e : j.val ≠ 0 := fun e => h (Fin.ext e)
    simp only [positions,imageCols,if_neg e,if_neg h]
    exact fixedWord_run hz 0 _

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Control
section

/-! Two stable sorts expose both orders and both permutations. All
positions used by the second sort are available after the first. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}

abbrev step (n d a : ℕ) := stableCost n a (bits d)
abbrev charge (n d a : ℕ) := step n d a + step n d (B n)
def first (z n d a : ℕ) (M : DataBank) := stableBank z n a (bits d) M (row d)
def inverse (z n d a : ℕ) (M : DataBank) := placeBank (bits d) (first z n d a M)
def second (z n d a : ℕ) (M : DataBank) :=
  stableBank (z+step n d a) n (B n) (bits d) (inverse z n d a M) (row d)
def direct (z n d a : ℕ) (M : DataBank) := placeBank (bits d) (second z n d a M)
def sorter (z n d a : ℕ) (M : DataBank) := concatAt (step n d a)
  (stableRows z n a (bits d) M (row d))
  (stableRows (z+step n d a) n (B n) (bits d) (inverse z n d a M) (row d))

theorem sorter_safe (hm : Available z n a M) (hx : Available z n (bits d) (row d)) :
    Live z (charge n d a) (sorter z n d a M) ∧
    Available (z+charge n d a) n (bits d) (first z n d a M) ∧
    Available (z+charge n d a) n (bits d) (second z n d a M) ∧
    Available (z+charge n d a) n (B n) (direct z n d a M) := by
  have hi : ReadyRows z a (bits d) n M (row d) := ⟨hm,hx⟩
  have hu := stable_ranges (stable_before hi)
  have hr : ReadyRows (z+step n d a) (B n) (bits d) n (inverse z n d a M) (row d) :=
    ⟨hu.2.1,lift_bank hx (Nat.le_add_right _ _)⟩
  have hv := stable_ranges (stable_before hr)
  refine ⟨concat_safe (stable_safe hi) (stable_safe hr),?_⟩
  rw [charge,← Nat.add_assoc]
  exact ⟨lift_bank hu.1 (Nat.le_add_right _ _),hv.1,hv.2.1⟩

theorem sorter_run {r : Fin n → RoutingRecord.Word a} {τ : Perm n}
    (hr : WordBank y M r) (hx : storesLetters y (row d) x) (hτ : StrictMono (r ∘ τ))
    (h : Runs z (charge n d a) (sorter z n d a M) y) :
    storesLetters y (first z n d a M) (x ∘ τ) ∧
    storesLetters y (second z n d a M) (x ∘ τ.symm) ∧
    ∀ i : Fin n, Encodes y (B n) (direct z n d a M i.val) (τ.symm i).val := by
  obtain ⟨u,w⟩ := concat_run h
  obtain ⟨hs,hi⟩ := order_values hr hx hτ u
  have hx' : WordBank y (row d) (fun i => LabelRank.letter (x i)) := hx
  have he := cosetRestore_result (σ:=τ) (X:=inverse z n d a M) hi hx' w
  exact ⟨hs,fun i => he.1 i,he.2⟩

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Sum
section

/-! The forward map drops the packet after applying its permutation.
The inverse order recovers every wire of the packet from the occupied cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}

theorem embed (n d v : ℕ) : post n d v ≤ pre n d v :=
  Nat.add_le_add_left (Nat.le_add_right _ _) _

def shuffle (hn : 2≤n) (hd : 2≤d) (v : ℕ) : BinaryMap (pre n d v) (post n d v) where
  count := charge n d (B n)
  rows := sorter (pre n d v) n d (B n) (tag n d v)
  out := joinAt (digitLength n d)
    (interleave (bits d) (second (pre n d v) n d (B n) (tag n d v)))
    (interleave (bits v) (col n d v))
  pos := (cosetDigit_pos hn hd).trans_le (Nat.le_add_right _ _)
  safe := (sorter_safe (tag_safe n d v)
    (lift_bank (header n d v).1 (embed n d v))).1
  ready := join_safe (interleave_safe (sorter_safe (tag_safe n d v)
    (lift_bank (header n d v).1 (embed n d v))).2.2.1)
    (interleave_safe (lift_bank (header n d v).2 ((embed n d v).trans (Nat.le_add_right _ _))))

abbrev span (d v : ℕ) := bits d + bits v
abbrev stop (n d v : ℕ) := post n d v + charge n d (span d v)
def recover (hn : 2≤n) (hd : 2≤d) (v : ℕ) : BinaryMap (post n d v) (pre n d v) where
  count := charge n d (span d v) + 2
  rows := concatAt (charge n d (span d v))
    (sorter (post n d v) n d (span d v) (label n d v)) firstPair
  out := joinAt (digitLength n d)
    (interleave (bits d) (first (post n d v) n d (span d v) (label n d v)))
    (joinAt (digitLength n v) (interleave (bits v) (col n d v))
      (send n (stop n d v) (direct (post n d v) n d (span d v) (label n d v))))
  pos := (cosetDigit_pos hn hd).trans_le (Nat.le_add_right _ _)
  safe := concat_safe (sorter_safe (label_safe n d v) (header n d v).1).1 (firstPair_safe _)
  ready := by
    rw [← Nat.add_assoc]
    have h := sorter_safe (label_safe n d v) (header n d v).1
    exact join_safe (interleave_safe (lift_bank h.2.1 (Nat.le_add_right _ _)))
      (join_safe (interleave_safe (lift_bank (header n d v).2
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) (send_safe h.2.2.2))

theorem shuffle_run (hn : 2≤n) (hd : 2≤d) (m : Word n v) (x : Word n d) (σ : Perm n) :
    ComputesBits (shuffle hn hd v) (frame m x σ) (pair m (x ∘ σ)) := by
  intro y hy e
  have hr : storesLetters y (row d) x := digitLetters_read (at_join.mp hy).1
  have hc0 := (at_join.mp (at_join.mp hy).2).1
  rw [Nat.zero_add] at hc0
  have hc : storesLetters y (col n d v) m := digitLetters_read hc0
  have hs : StrictMono ((fun i => LabelRank.letter (σ i).castSucc) ∘ σ.symm) := by
    intro i j hij
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact hij
  have a := sorter_run (tag_value hy) hr hs e
  exact (digitLetters_write a.2.1).joined (digitLetters_write hc)

theorem recover_run (hn : 2≤n) (hd : 2≤d)
    (hp : m ∘ σ = m) (hx : StrictMono (HodgePermute.key m x)) :
    ComputesBits (recover hn hd v) (pair m (x ∘ σ)) (frame m x σ) := by
  intro y hy e
  have hr : storesLetters y (row d) (x ∘ σ) := digitLetters_read (at_join.mp hy).1
  have hc0 := (at_join.mp hy).2
  rw [Nat.zero_add] at hc0
  have hc : storesLetters y (col n d v) m := digitLetters_read hc0
  obtain ⟨hs,hz⟩ := concat_run e
  have a := sorter_run (label_value hr hc) hr (cell_order hp hx) hs
  have b : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
  rw [b] at a
  exact (digitLetters_write a.1).joined ((digitLetters_write hc).joined
    (send_run (σ:=σ) (firstPair_run hz) a.2.2))

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Norm
section

/-! The sort generators use the binary address of a gate or output bit.
All row indices and word offsets are computed uniformly. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u l e : ℕ → ℕ} {R : ℕ → DataBank}

theorem pre_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => pre (f q) (g q) (u q)) :=
  nplus (digitLength_fast hf hg) (packedMiddleWidth_fast hf hu)
theorem post_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => post (f q) (g q) (u q)) :=
  nplus (digitLength_fast hf hg) (digitLength_fast hf hu)
theorem row_fast (hg : Fast g) : BinaryBank (fun q => row (g q)) :=
  wordAt_fast (fast_const 0) (index_fast.comp hg)
theorem col_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => col (f q) (g q) (u q)) :=
  wordAt_fast (digitLength_fast hf hg) (index_fast.comp hu)
theorem tag_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => tag (f q) (g q) (u q)) :=
  fun {_} hi {_} hj => nplus (digitLength_fast hf hg) (cosetField_fast hf hu hi hj)
theorem label_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => label (f q) (g q) (u q)) :=
  fun {_} hi => joinAt_fast (index_fast.comp hg) (row_fast hg hi) (col_fast hf hg hu hi)
theorem send_fast (hf : Fast f) (hl : Fast l) (hr : BinaryBank R) :
    TableBits (fun q => send (f q) (l q) (R q)) := by
  apply recordTaps_fast hf hf hl
  intro i j hi hj b hb
  simp only [positions,ite_apply]
  exact fast_if_eq (z:=0) hj (hr hi hb) (fixedWord_fast hl (fast_const 0) hb)

theorem step_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => step (f q) (g q) (e q)) :=
  stableCost_fast hf he (index_fast.comp hg)
theorem charge_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => charge (f q) (g q) (e q)) :=
  nplus (step_fast hf hg he) (step_fast hf hg (bits_small.binary.comp hf))
theorem first_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => first (l q) (f q) (g q) (e q) (R q)) :=
  stableBank_fast hl hf he (index_fast.comp hg) hr (row_fast hg)
theorem inverse_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => inverse (l q) (f q) (g q) (e q) (R q)) :=
  placeBank_fast (index_fast.comp hg) (first_fast hl hf hg he hr)
theorem second_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => second (l q) (f q) (g q) (e q) (R q)) :=
  stableBank_fast (nplus hl (step_fast hf hg he)) hf (bits_small.binary.comp hf)
    (index_fast.comp hg) (inverse_fast hl hf hg he hr) (row_fast hg)
theorem sorter_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    TableRows (fun q => sorter (l q) (f q) (g q) (e q) (R q)) :=
  concat_fast (step_fast hf hg he)
    (stableRows_fast hl hf he (index_fast.comp hg) hr (row_fast hg))
    (stableRows_fast (nplus hl (step_fast hf hg he)) hf (bits_small.binary.comp hf)
      (index_fast.comp hg) (inverse_fast hl hf hg he hr) (row_fast hg))

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Expansion
section

/-! One reversible circuit generated from the capacity and the two alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Alternating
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
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {σ : Perm n} {x : Word n d} {m : Word n v}
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u l e : ℕ → ℕ} {R : ℕ → DataBank}

theorem shuffle_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    BinaryPrinted (fun q => shuffle (hn q) (hd q) (u q)) := by
  have h := hf.comp TMPair.unpair.fst
  have a := hg.comp TMPair.unpair.fst
  have b := hu.comp TMPair.unpair.fst
  have r : BinaryBank _ := tag_fast h a b
  have p := pre_fast h a b
  have t := bits_small.binary.comp h
  exact ⟨charge_fast hf hg (bits_small.binary.comp hf),sorter_fast p h a t r,
    joinAt_fast (digitLength_fast h a)
      (interleave_fast (index_fast.comp a) (second_fast p h a t r))
      (interleave_fast (index_fast.comp b) (col_fast h a b))⟩

theorem span_fast (hg : Fast g) (hu : Fast u) : Fast (fun q => span (g q) (u q)) :=
  nplus (index_fast.comp hg) (index_fast.comp hu)
theorem recover_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    BinaryPrinted (fun q => recover (hn q) (hd q) (u q)) := by
  have h := hf.comp TMPair.unpair.fst
  have a := hg.comp TMPair.unpair.fst
  have b := hu.comp TMPair.unpair.fst
  have r : BinaryBank _ := label_fast h a b
  have p := post_fast h a b
  have t := span_fast a b
  have w := charge_fast h a t
  have e : BinaryBank _ := placeBank_fast (index_fast.comp a) (second_fast p h a t r)
  exact ⟨nplus (charge_fast hf hg (span_fast hg hu)) (fast_const 2),
    concat_fast w (sorter_fast p h a t r) firstPair_fast,
    joinAt_fast (digitLength_fast h a)
      (interleave_fast (index_fast.comp a) (first_fast p h a t r))
      (joinAt_fast (digitLength_fast h b)
        (interleave_fast (index_fast.comp b) (col_fast h a b)) (send_fast h (nplus p w) e))⟩

def route (hn : 2≤n) (hd : 2≤d) (v : ℕ) : Box :=
  ⟨bridgeRoom (shuffle hn hd v) (recover hn hd v),codec (shuffle hn hd v) (recover hn hd v)⟩

theorem route_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun q => route (hn q) (hd q) (u q)) := by
  have a := pre_fast hf hg hu
  have b := post_fast hf hg hu
  have c := shuffle_print hf hg hu hn hd
  have e := recover_print hf hg hu hn hd
  have p := codec_print a b c e
  exact ⟨bridgeRoom_fast a b c e,p,TMAdjoint.uniform_dagger p⟩

theorem fits (hn : 2≤n) (hd : 2≤d) (v : ℕ) :
    pre n d v ≤ (route hn hd v).1 ∧ post n d v ≤ (route hn hd v).1 :=
  ⟨(Nat.le_add_right _ _).trans (bridgeSpan (shuffle hn hd v) (recover hn hd v)),
    (Nat.le_add_left _ _).trans (bridgeSpan (shuffle hn hd v) (recover hn hd v))⟩

theorem apply_route (hn : 2≤n) (hd : 2≤d) (hp : m ∘ σ = m)
    (hx : StrictMono (HodgePermute.key m x)) :
    run (route hn hd v).2 (ReachPad (fits hn hd v).1 (ket (frame m x σ))) =
      ReachPad (fits hn hd v).2 (ket (pair m (x ∘ σ))) :=
  codec_run (shuffle_run hn hd m x σ) (recover_run hn hd hp hx)

end FourierSchur.RecursiveCompiler.Alternating

end
end
