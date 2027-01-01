import Reference.Recursion.HodgeInput

-- Recursive Compiler Hodge Orbits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    StrictMono (cellKey m (x ∘ σ) ∘ σ.symm) := by sorry

def byKey (r : Fin n → RoutingRecord.Word a) (x : Word n d) :
    RoutingRecord.Data a (bits d) n := fun i => (r i,LabelRank.letter (x i))

theorem order_values {r : Fin n → RoutingRecord.Word a} {τ : Perm n}
    (hr : WordBank y M r) (hx : storesLetters y X x)
    (hτ : StrictMono (r ∘ τ))
    (h : Runs z (stableCost n a (bits d)) (stableRows z n a (bits d) M X) y) :
    let A := stableBank z n a (bits d) M X
    storesLetters y A (x ∘ τ) ∧
    ∀ i : Fin n, Encodes y (B n) (placeBank (bits d) A i.val) (τ i).val := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (post n d v) n (bits v) (col n d v) := by sorry

theorem tag_safe (n d v : ℕ) : Available (pre n d v) n (B n) (tag n d v) := by sorry

theorem label_safe (n d v : ℕ) :
    Available (post n d v) n (bits d+bits v) (label n d v) := by sorry

theorem label_value (hx : storesLetters y (row d) x) (hm : storesLetters y (col n d v) m) :
    WordBank y (label n d v) (cellKey m x) := by sorry

theorem tag_value (h : AtBits y 0 (frame m x σ)) :
    WordBank y (tag n d v) (fun i => LabelRank.letter (σ i).castSucc) := by sorry

def positions (z : ℕ) (A : DataBank) (i j : ℕ) :=
  if j=0 then A i else fixedWord z 0
def send (n z : ℕ) (A : DataBank) := recordTaps n n z (positions z A)

theorem send_safe (ha : Available z n (B n) A) : Accepts (z+2) (W n) (send n z A) := by sorry

theorem send_run (hz : FixedPair y z)
    (ha : ∀ i : Fin n, Encodes y (B n) (A i.val) (σ i).val) :
    Reads y (send n z A) (packet n σ) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (z+charge n d a) n (B n) (direct z n d a M) := by sorry

theorem sorter_run {r : Fin n → RoutingRecord.Word a} {τ : Perm n}
    (hr : WordBank y M r) (hx : storesLetters y (row d) x) (hτ : StrictMono (r ∘ τ))
    (h : Runs z (charge n d a) (sorter z n d a M) y) :
    storesLetters y (first z n d a M) (x ∘ τ) ∧
    storesLetters y (second z n d a M) (x ∘ τ.symm) ∧
    ∀ i : Fin n, Encodes y (B n) (direct z n d a M i.val) (τ.symm i).val := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem embed (n d v : ℕ) : post n d v ≤ pre n d v := by sorry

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
    ComputesBits (shuffle hn hd v) (frame m x σ) (pair m (x ∘ σ)) := by sorry

theorem recover_run (hn : 2≤n) (hd : 2≤d)
    (hp : m ∘ σ = m) (hx : StrictMono (HodgePermute.key m x)) :
    ComputesBits (recover hn hd v) (pair m (x ∘ σ)) (frame m x σ) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => pre (f q) (g q) (u q)) := by sorry

theorem post_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => post (f q) (g q) (u q)) := by sorry

theorem row_fast (hg : Fast g) : BinaryBank (fun q => row (g q)) := by sorry

theorem col_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => col (f q) (g q) (u q)) := by sorry

theorem tag_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => tag (f q) (g q) (u q)) := by sorry

theorem label_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun q => label (f q) (g q) (u q)) := by sorry

theorem send_fast (hf : Fast f) (hl : Fast l) (hr : BinaryBank R) :
    TableBits (fun q => send (f q) (l q) (R q)) := by sorry

theorem step_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => step (f q) (g q) (e q)) := by sorry

theorem charge_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => charge (f q) (g q) (e q)) := by sorry

theorem first_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => first (l q) (f q) (g q) (e q) (R q)) := by sorry

theorem inverse_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => inverse (l q) (f q) (g q) (e q) (R q)) := by sorry

theorem second_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    BinaryBank (fun q => second (l q) (f q) (g q) (e q) (R q)) := by sorry

theorem sorter_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : BinaryBank R) :
    TableRows (fun q => sorter (l q) (f q) (g q) (e q) (R q)) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end

-- Recursive Compiler Hodge Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun q => shuffle (hn q) (hd q) (u q)) := by sorry

theorem span_fast (hg : Fast g) (hu : Fast u) : Fast (fun q => span (g q) (u q)) := by sorry

theorem recover_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    BinaryPrinted (fun q => recover (hn q) (hd q) (u q)) := by sorry

def route (hn : 2≤n) (hd : 2≤d) (v : ℕ) : Box :=
  ⟨bridgeRoom (shuffle hn hd v) (recover hn hd v),codec (shuffle hn hd v) (recover hn hd v)⟩

theorem route_print (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun q => route (hn q) (hd q) (u q)) := by sorry

theorem fits (hn : 2≤n) (hd : 2≤d) (v : ℕ) :
    pre n d v ≤ (route hn hd v).1 ∧ post n d v ≤ (route hn hd v).1 := by sorry

theorem apply_route (hn : 2≤n) (hd : 2≤d) (hp : m ∘ σ = m)
    (hx : StrictMono (HodgePermute.key m x)) :
    run (route hn hd v).2 (ReachPad (fits hn hd v).1 (ket (frame m x σ))) =
      ReachPad (fits hn hd v).2 (ket (pair m (x ∘ σ))) := by sorry

end FourierSchur.RecursiveCompiler.Alternating

end
end
