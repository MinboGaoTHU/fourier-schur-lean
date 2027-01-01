import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.PulseGeneration.MatrixOutside

-- Small Uniform Chronology Coset Middle Circuit
section

/-! # Coherent sorted multiset carried through one Fourier call -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput Spectra)
open GateBounds
open Tableaux (FourierLabel Perm)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {δ g : ℝ}

abbrev cosetMiddleWidth (n d a : ℕ) := digitLength n d + (W n+a)

theorem cosetMiddleFit (n d a : ℕ) : packedMiddleWidth n d ≤ cosetMiddleWidth n d a :=
  Nat.add_le_add_left (Nat.le_add_right _ _) _

def cosetMiddle (d : ℕ) (c : Circuit (W n+a)) : Circuit (cosetMiddleWidth n d a) :=
  carry (digitLength n d) c

theorem cosetMiddle_length (d : ℕ) (c : Circuit (W n+a)) :
    (cosetMiddle d c).length = c.length :=
  place_length _ _

theorem cosetMiddleWidth_fast (hn : Fast n') (hd : Fast d') (ha : Fast w') :
    Fast (fun q => cosetMiddleWidth (n' q) (d' q) (w' q)) :=
  nplus (digitLength_fast hn hd) (nplus (recordSize_fast.comp hn) ha)

theorem cosetMiddle_print {c : ∀ q, Circuit (W (n' q)+w' q)} (hn : Fast n') (hd : Fast d')
    (hc : Uniform parameters (fun q => W (n' q)+w' q) c) :
    Uniform parameters (fun q => cosetMiddleWidth (n' q) (d' q) (w' q))
      (fun q => cosetMiddle (d' q) (c q)) :=
  carry_uniform hc (digitLength_fast hn hd)

theorem cosetMiddle_slices {c : Circuit (W n+a)} (hδ : 0 ≤ δ)
    (v : UnitInput n d)
    (hc : ∀ μ : Sorted n d,
      ‖run c (clean _ a (src v.val μ)) - clean _ a (dst v.val μ)‖ ≤ δ * ‖src v.val μ‖) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ := by
  rw [← packedMiddleHeld_src,← packedMiddleHeld_dst]
  let e := turn (flat (digitLength n d) (W n+a))
  let r (μ : Sorted n d) := run c (clean _ a (src v.val μ)) - clean _ a (dst v.val μ)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have hpad (μ : Sorted n d) (u : Space (W n)) :
      ReachPad (cosetMiddleFit n d a)
        (slot (turn (flat (digitLength n d) (W n))) (packedMiddleLabel μ) u) =
        slot e (packedMiddleLabel μ) (clean _ a u) := by
    exact (Reach.pad_front (Nat.le_add_right (W n) a) (packedMiddleLabel μ) u).trans
      (by rw [ReachPad_add])
  simp only [packedMiddleHeld,map_sum,hpad,← Finset.sum_sub_distrib]
  have hr (μ : Sorted n d) := slot_run e (packedMiddleLabel μ) c (clean _ a (src v.val μ))
  change ‖∑ μ : Sorted n d,
    (run (place e c) (slot e (packedMiddleLabel μ) (clean _ a (src v.val μ))) -
      slot e (packedMiddleLabel μ) (clean _ a (dst v.val μ)))‖^2 ≤ _
  simp only [hr,← map_sub]
  rw [packedMiddleBlocks e r]
  calc
    _ ≤ ∑ μ, δ^2 * ‖src v.val μ‖^2 := by
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc μ) 2
    _ = δ^2 := by rw [← Finset.mul_sum,SchurSlice.norm_sq,v.property,one_pow,mul_one]

end FourierSchur.SmallUniform

end
end

-- Main Payload Diff
section

/-! A parallel first difference on the endpoints of the sorted runs. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

def diff (n z w : ℕ) (X : DataBank) :=
  tile (diffFee w) (fun i => diffRows (n+diffFee w*i) z w (X i) (prepend z X i))

def delta (n w : ℕ) : DataBank := fun i => diffWord (n+diffFee w*i) w

theorem diff_live (hz : z+2 ≤ n) (hx : Available n m w X) :
    Live n (diffFee w*m) (diff n z w X) := by
  apply tile_safe
  intro i hi
  exact diff_safe (hz.trans (Nat.le_add_right ..)) ((hx i hi).weaken (Nat.le_add_right ..))
    ((prepend_before hz hx i (by omega)).weaken (Nat.le_add_right ..))

theorem delta_before (n m w : ℕ) :
    Available (n+diffFee w*m) m w (delta n w) := by
  intro i hi
  apply (diff_before (n+diffFee w*i) w).weaken
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem trailing {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (ends w x)) (i : Fin m) :
    Stores v (prepend z X i.val) (BitVec.ofNat w (cut x i.val)) := by
  rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((TensorRows.cut_le x _).trans_lt hl)]
  by_cases h : i.val = 0
  · rw [h,prepend_zero,TensorRows.cut_zero]
    exact fixedWord_run hz _ _
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.val+1 = i.val := Nat.sub_add_cancel (by omega)
  have h₁ := he j
  rw [ends,hj,TensorRows.num_val ((TensorRows.cut_le x _).trans_lt hl)] at h₁
  rw [← hj,prepend_next,hj]
  exact h₁

theorem delta_read {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (ends w x)) (h : Runs n (diffFee w*m) (diff n z w X) v) :
    ∀ i : Fin m, Stores v (delta n w i.val) (totals w x i) := by
  intro i
  have hx : Stores v (X i.val) (BitVec.ofNat w (cut x (i.val+1))) := he i
  have ho := diff_run hz hx (trailing hz hl he i) (tile_run h i.val i.isLt)
  rw [← TensorRows.cut_add x i,BitVec.ofNat_sub_ofNat_of_le _ _
    ((TensorRows.cut_le x _).trans_lt hl) (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at ho
  exact ho

theorem delta_fast (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => delta (f q) (e q)) :=
  fun {_} hi => diffWord_fast (nplus hf (nprod (diffFee_fast he) hi)) he

theorem diff_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => diff (f q) (g q) (e q) (S q)) := by
  intro j hj
  apply tile_fast (diffFee_fast he) hj
  intro i k hi hk
  exact diffRows_fast (nplus hf (nprod (diffFee_fast he) hi)) hg he
    (hS hi) (prepend_fast hg hS hi) hk

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Scan
section

/-! Prefix sums of multiplicities and the address of every boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

def added (n w : ℕ) : DataBank := fun i => sumWord (n+sumFee w*i)
def scan (n z w : ℕ) (X : DataBank) :=
  tile (sumFee w) (fun i => sumRows (n+sumFee w*i) (prepend z (added n w) i) (X i))

theorem added_before (n m w : ℕ) :
    Available (n+sumFee w*m) m w (added n w) := by
  intro i hi
  apply (sum_before (n+sumFee w*i) w).weaken
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem scan_live (hz : z+2 ≤ n) (hx : Available n m w X) :
    Live n (sumFee w*m) (scan n z w X) := by
  apply tile_safe
  intro i hi
  exact sum_safe
    (prepend_before (hz.trans (Nat.le_add_right ..)) (added_before n i w) i (Nat.lt_succ_self i))
    ((hx i hi).weaken (Nat.le_add_right ..))

theorem scan_read {x : Stream l m} (hz : FixedPair v z)
    (hx : ∀ i : Fin m, Stores v (X i.val) (totals w x i))
    (h : Runs n (sumFee w*m) (scan n z w X) v) :
    WordBank v (prepend z (added n w)) (starts w x) := by
  have hh (i : ℕ) (hi : i ≤ m) :
      Stores v (prepend z (added n w) i) (BitVec.ofNat w (cut x i)) := by
    induction i with
    | zero =>
      rw [TensorRows.cut_zero,prepend_zero,stores_nat,BitVec.toNat_ofNat,Nat.zero_mod]
      exact fixedWord_run hz _ _
    | succ i ih =>
      let j : Fin m := ⟨i,hi⟩
      have hr := sum_run (ih (by omega)) (hx j) (tile_run h i hi)
      rw [totals,← BitVec.ofNat_add] at hr
      rw [prepend_next,show cut x (i+1) = _ from (TensorRows.cut_add x j).symm]
      exact hr
  exact fun j => hh j.val (Nat.le_of_lt_succ j.isLt)

theorem added_fast (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => added (f q) (e q)) :=
  fun {_} hi => sumWord_fast (nplus hf (nprod (sumFee_fast he) hi))

theorem scan_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => scan (f q) (g q) (e q) (S q)) := by
  intro j hj
  apply tile_fast (sumFee_fast he) hj
  intro i k hi hk
  exact sumRows_fast (nplus hf (nprod (sumFee_fast he) hi))
    (prepend_fast hg (added_fast hf he) hi) (hS hi) hk

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Restore
section

/-! # The inverse decoder restores sorted letters without storing a sorting history -/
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

def decodeLetterPorts (n d : ℕ) := packetOutSymbols (pathSpan n) n d
abbrev decodeUndoCost (n d : ℕ) := stableCost n (bits d) 0
def decodeLetterBank (n d : ℕ) :=
  keyBank 0 n (rankSortBank (decodeSpan n d) n (bits d) (decodeLetterPorts n d))

def decodeRestorePorts (n d : ℕ) :=
  joinAt (digitLength n d) (interleave (bits d) (decodeLetterBank n d))
    (joinAt (pathSpan n) (fun i => pathSpan n + compactCellsSize n d + i) id)

theorem decodeLetterPorts_safe (n d : ℕ) :
    ReadyRows (decodeSpan n d) (bits d) 0 n (decodeLetterPorts n d) (decodeLetterPorts n d) :=
  letterRank_init (packetOutSymbols_safe (pathSpan n) n d)

theorem decodeRestorePorts_ready (n d : ℕ) :
    Accepts (decodeSpan n d+decodeUndoCost n d) (decodePairSpan n d) (decodeRestorePorts n d) :=
  join_safe (interleave_safe (stable_ranges (stable_before (decodeLetterPorts_safe n d))).2.2)
    (join_safe ((seq_at _ _).weaken (by unfold decodeSpan; omega))
      ((seq_safe _).weaken (by unfold decodeSpan; omega)))

theorem decodeLetterPorts_read (hx : AtBits v 0 (decodeStage m T)) :
    RecordInputs v (LabelRank.data (symbols (tableau m))) (decodeLetterPorts n d)
      (decodeLetterPorts n d) := by
  have ht : AtBits v (pathSpan n) (output (n:=n) (d:=d) ⟨m.1,m.2.1,T⟩) := by
    rw [decodeOutput_eq]
    have hu := (at_join.mp hx).2
    rw [Nat.zero_add] at hu
    exact hu
  exact fun i => ⟨packetOutSymbols_read ht i,fun j hj => by omega⟩

def decodeRestore (hn : 2≤n) (d : ℕ) : BinaryMap (decodeSpan n d) (decodePairSpan n d) where
  count := decodeUndoCost n d
  rows := stableRows (decodeSpan n d) n (bits d) 0 (decodeLetterPorts n d) (decodeLetterPorts n d)
  out := decodeRestorePorts n d
  pos := Nat.add_pos_right _ (Nat.add_pos_left (standardPath hn) _)
  safe := stable_safe (decodeLetterPorts_safe _ _)
  ready := decodeRestorePorts_ready _ _

theorem decodeRestore_run (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1) :
    ComputesBits (decodeRestore hn d) (decodeStage m T) (decodePair m T) := by
  intro v hx hs
  obtain ⟨σ,_,ht,ho,_⟩ := stable_output (decodeLetterPorts_read hx) hs
  have hl : storesLetters v (decodeLetterBank n d) (letters m.2.1) := by
    intro i
    have he : Encodes v (bits d) (decodeLetterBank n d i.val)
        (symbols (tableau m) (σ i)).val := (ht i).2.2
    rw [decode_letters _ _ ho i] at he
    exact he
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  exact (digitLetters_write hl).joined ((reads_at (at_join.mp hb).2).joined (reads_seq ha))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle
section

/-! # Full and short Fourier calls on a coherent input with packed spectators -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput Spectra)
open GateBounds
open Tableaux (FourierLabel Perm)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {δ g : ℝ}

theorem packedMiddleOutput_pad (v : UnitInput n d) (h : decodeSrcSpan n d ≤ N) :
    ReachPad h (packedMiddleOutput v) =
      ∑ l, Canonical.transform v.val l •
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • basisPad N (decodeSrcBit l T) := by
  rw [packedMiddleOutput_expansion]
  simp only [map_sum,map_smul,basisPad_eq h]

theorem cosetMiddle_run {c : Circuit (W n+a)} (hc : Krovi.Fourier n a c δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ :=
  cosetMiddle_slices hδ v (Krovi.on_slice hc v.val)

theorem cosetMiddle_short {c : Circuit (W n+a)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ :=
  cosetMiddle_slices hδ v (fun μ =>
    SchurMiddle.scaled c hc _ _ (SchurSlice.valid v.val μ))

theorem cosetMiddle_routed (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (@packedMiddleInput n d) packedMiddleOutput g δ := by
  obtain ⟨a,c,hc,he⟩ := h
  change Circuit (W n+a) at c
  refine ⟨cosetMiddleWidth n d a,cosetMiddleFit n d a,cosetMiddleFit n d a,cosetMiddle d c,
    ?_,fun v => cosetMiddle_short he hδ v⟩
  rw [cosetMiddle_length]
  exact hc

theorem cosetMiddle_run_expanded {c : Circuit (W n+a)} (hc : Krovi.Fourier n a c δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ∑ l, Canonical.transform v.val l •
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
          basisPad (cosetMiddleWidth n d a) (decodeSrcBit l T)‖ ≤ δ := by
  rw [← packedMiddleOutput_pad v (cosetMiddleFit n d a)]
  exact cosetMiddle_run hc hδ v

theorem cosetMiddle_full (h : (full Main.data n).has g δ) (d : ℕ) (hδ : 0 ≤ δ) :
    Routed (@packedMiddleInput n d) packedMiddleOutput g δ := by
  obtain ⟨a,c,hc,he⟩ := Krovi.from_full h
  refine ⟨cosetMiddleWidth n d a,cosetMiddleFit n d a,cosetMiddleFit n d a,cosetMiddle d c,
    ?_,fun v => cosetMiddle_run he hδ v⟩
  rw [cosetMiddle_length]
  exact hc

end FourierSchur.SmallUniform

end
end

-- Main Payload Turn
section

/-! Change between row-major and letter-major ordering using static indices. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

def turn (a i : ℕ) := i/a + a*(i%a)
def reorder (a : ℕ) (X : DataBank) : DataBank := fun i => X (turn a i)

theorem turn_flip (i : Fin (a*a)) : turn a i.val = (flip i).val := by
  rfl

theorem reorder_before (h : Available n (a*a) w X) : Available n (a*a) w (reorder a X) := by
  intro i hi
  exact h _ ((turn_flip (a:=a) ⟨i,hi⟩).trans_lt (flip (a:=a) ⟨i,hi⟩).isLt)

theorem reorder_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => reorder (f q) (S q)) :=
  fun {_} hi => hS (nplus (TMDiv.nat_div.comp (hi.pair hf))
    (nprod hf (TMDiv.nat_mod.comp (hi.pair hf))))

theorem write_table {y : TensorRows.Source l a}
    (h : ∀ i : Fin (a*a), Stores v (X i.val)
      (totals (TensorRows.bits (a*a)) (TensorRows.address y) i)) :
    Reads v (interleave (TensorRows.bits (a*a)) (reorder a X))
      (labels (TensorRows.flat (TensorRows.counts y))) := by
  apply reads_packed (x:=Packed.mk (TensorRows.flat (TensorRows.counts y)))
  intro i
  have hh := h (flip i)
  rw [stream_total] at hh
  simp only [reorder,turn_flip]
  exact stores_code.mp hh

theorem read_table {y : TensorRows.Source l a}
    (h : AtBits v 0 (labels (TensorRows.flat (TensorRows.counts y)))) (i : Fin (a*a)) :
    Stores v (reorder a (wordAt 0 (TensorRows.bits (a*a))) i.val)
      (totals (TensorRows.bits (a*a)) (TensorRows.address y) i) := by
  have ht := stream_total y (flip i)
  rw [flip_flip] at ht
  rw [ht,reorder,turn_flip]
  exact stores_code.mpr (packed_at (P:=Packed.mk (TensorRows.flat (TensorRows.counts y))) h (flip i))

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Sort TM
section

/-! # Uniform sorting and address generation in both decoder tables -/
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

theorem decodeSortCost_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeSortCost (f q) (g q)) :=
  stableCost_fast hf (rawStride_fast.comp hf) (index_fast.comp hg)

theorem decodeUndoCost_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeUndoCost (f q) (g q)) :=
  stableCost_fast hf (index_fast.comp hg) (fast_const 0)

theorem decodeBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeBank (f q) (g q)) :=
  fun {_} hi => stableBank_fast (decodePairSpan_fast hf hg) hf (rawStride_fast.comp hf)
    (index_fast.comp hg) (decodeAddress_fast hf hg)
    (wordAt_fast (fast_const 0) (index_fast.comp hg)) hi

theorem decodeCellPorts_fast (hf : Fast f) (hg : Fast g) (hs : BinaryBank S) :
    BinaryBank (fun q => decodeCellPorts (f q) (g q) (S q)) :=
  fun {_} hi {_} hj => joinAt_fast (rawStride_fast.comp hf)
    (decodeFlip_fast hf (keyBank_fast (index_fast.comp hg) hf hs hi)) (hs hi) hj

theorem decodeSortedPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => decodeSortedPorts (f q) (g q)) := by
  have hp := pathSpan_fast.comp hf
  have hd := digitLength_fast hf hg
  intro i hi
  exact joinAt_fast (A:=fun q j => digitLength (f q) (g q)+pathSpan (f q)+j) hp
    (fun {_} hj => nplus (nplus hd hp) hj)
    (joinAt_fast (B:=fun q j => digitLength (f q) (g q)+j) (compactCellsSize_fast hf hg)
      (interleave_fast (packetOutRecord_fast hf hg)
        (decodeCellPorts_fast hf hg (decodeBank_fast hf hg))) (fun {_} hj => nplus hd hj)) hi

theorem decodeArrange_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => decodeArrange (hn q) (g q)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  refine ⟨decodeSortCost_fast hf hg,?_,fun {_} hi => decodeSortedPorts_fast a b hi⟩
  intro i hi
  exact stableRows_fast (decodePairSpan_fast a b) a (rawStride_fast.comp a) (index_fast.comp b)
    (decodeAddress_fast a b) (wordAt_fast (fast_const 0) (index_fast.comp b)) hi

theorem decodeLetterPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeLetterPorts (f q) (g q)) :=
  fun {_} hi => packetOutSymbols_fast (pathSpan_fast.comp hf) hf hg hi

theorem decodeLetterBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeLetterBank (f q) (g q)) :=
  fun {_} hi => keyBank_fast (fast_const 0) hf
    (rankSortBank_fast (decodeSpan_fast hf hg) hf (index_fast.comp hg)
      (decodeLetterPorts_fast hf hg)) hi

theorem decodeRestorePorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => decodeRestorePorts (f q) (g q)) := by
  have hp := pathSpan_fast.comp hf
  intro i hi
  exact joinAt_fast (digitLength_fast hf hg)
    (interleave_fast (index_fast.comp hg) (decodeLetterBank_fast hf hg))
    (joinAt_fast (A:=fun q j => pathSpan (f q)+compactCellsSize (f q) (g q)+j)
      hp (fun {_} hj => nplus (nplus hp (compactCellsSize_fast hf hg)) hj) literalTable) hi

theorem decodeRestore_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => decodeRestore (hn q) (g q)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  refine ⟨decodeUndoCost_fast hf hg,?_,fun {_} hi => decodeRestorePorts_fast a b hi⟩
  intro i hi
  exact stableRows_fast (decodeSpan_fast a b) a (index_fast.comp b) (fast_const 0)
    (decodeLetterPorts_fast a b) (decodeLetterPorts_fast a b) hi

end FourierSchur.SmallUniform

end
end

-- Main Payload Forward
section

/-! Direct transformation from sorted joint letters to the occupation array. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

abbrev size (l a : ℕ) := digitLength l ((a+1)*a)
abbrev prec (a : ℕ) := TensorRows.bits (a*a)
abbrev span (a : ℕ) := a*a*prec a

def input (l a : ℕ) :=
  prepend (size l a) (highBank (size l a) (SmallValid.bits ((a+1)*a))
    (wordAt 0 (SmallValid.bits ((a+1)*a))))

theorem input_before (l a : ℕ) : Available (size l a+2) (l+1) (prec a) (input l a) :=
  prepend_before le_rfl (highBank_safe (show size l a < size l a+2 by omega)
    (lift_bank (bareWords_ready _ _) (Nat.le_add_right ..)) _)

def stop (l a : ℕ) :=
  size l a + 2 + ledgerJoinSize (l+1) (a*a) (prec a) (prec a)

def lastBank (l a : ℕ) :=
  ledgerJoinBank (size l a+2) (l+1) (a*a) (prec a) (prec a) (input l a)
    (fixedWord (size l a)) (fixedWord (size l a))

theorem update_before (l a : ℕ) :
    ReadyRows (size l a+2) (prec a) (prec a) (l+1) (input l a) (fixedWord (size l a)) :=
  ⟨input_before _ _,constants_before le_rfl⟩

theorem last_before (l a : ℕ) : Available (stop l a) (a*a) (prec a) (lastBank l a) :=
  (ledgerJoin_before (update_before l a) (constants_before le_rfl)).2

theorem span_pos (ha : 2 ≤ a) : 0 < span a :=
  Nat.mul_pos (by positivity) (Nat.clog_pos (by decide) (by nlinarith))

def forward (l : ℕ) (ha : 2 ≤ a) : BinaryMap (size l a) (span a) where
  count := 2 + (ledgerJoinSize (l+1) (a*a) (prec a) (prec a) + diffFee (prec a)*(a*a))
  rows := concatAt 2 firstPair (concatAt (ledgerJoinSize (l+1) (a*a) (prec a) (prec a))
    (ledgerJoinRows (size l a+2) (l+1) (a*a) (prec a) (prec a) (input l a)
      (fixedWord (size l a)) (fixedWord (size l a)))
    (diff (stop l a) (size l a) (prec a) (lastBank l a)))
  out := interleave (prec a) (reorder a (delta (stop l a) (prec a)))
  pos := span_pos ha
  safe := concat_safe (firstPair_safe _) (concat_safe
    (ledgerJoin_safe (update_before l a) (constants_before le_rfl))
    (diff_live (Nat.le_add_right ..) (last_before l a)))
  ready := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact interleave_safe (reorder_before (delta_before _ _ _))

end FourierSchur.MainTensor.Payload

end
end

-- Main Shear Types
section

/-! # Explicit row-major layout and fast uniform matrix multiplication -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}

abbrev span (n w : ℕ) := n*(n*w)
def table (x : Words n w) : Bits (span n w) :=
  pack (fun i => pack (fun j => code (x i j)))

structure Family (τ : ℝ) where
  low {n w : ℕ} (hn : 0<n) (hw : 0<w) : BinaryMap (span n w+span n w) (span n w)
  run {n w : ℕ} (hn : 0<n) (hw : 0<w) (x : Inputs n w) :
    ComputesBits (low hn hw) (join (table x.1) (table x.2)) (table (ShearGatesWords.lowProduct x))
  print {f g : ℕ → ℕ} (hf : Fast f) (hg : Small g) (hn : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => low (hn q) (hw q))
  K : ℝ
  pos : 0<K
  bound {n w : ℕ} (hn : 0<n) (hw : 0<w) :
    ((low hn hw).count:ℝ) ≤ K*(n:ℝ)^τ*((w:ℝ)+↑(Nat.clog 2 n)+1)^6

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Coset Back Codec
section

/-! # Composing the Fourier frame reader with the reversible address sort -/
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

def decodePairRoom (n d : ℕ) :=
  decodePairSpan n d + decodeSpan n d + decodeSortCost n d + decodeUndoCost n d + 3

def decodePairCircuit (hn : 2≤n) (d : ℕ) : Circuit (decodePairRoom n d) :=
  codec (decodeArrange hn d) (decodeRestore hn d)

theorem decodePairIn (n d : ℕ) : decodePairSpan n d ≤ decodePairRoom n d := by
  unfold decodePairRoom
  omega

theorem decodePairOut (n d : ℕ) : decodeSpan n d ≤ decodePairRoom n d := by
  unfold decodePairRoom
  omega

theorem decodePair_run (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1) (hT : Refines m.2.1 T) :
    run (decodePairCircuit hn d) (ReachPad (decodePairIn n d) (ket (decodePair m T))) =
      ReachPad (decodePairOut n d) (ket (decodeStage m T)) :=
  codec_run (decodeArrange_run hn hT) (decodeRestore_run hn m T)

theorem decodePairRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodePairRoom (f q) (g q)) :=
  nplus (nplus (nplus (nplus (decodePairSpan_fast hf hg) (decodeSpan_fast hf hg))
    (decodeSortCost_fast hf hg)) (decodeUndoCost_fast hf hg)) (fast_const 3)

theorem decodePair_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    Uniform parameters (fun q => decodePairRoom (f q) (g q))
      (fun q => decodePairCircuit (hn q) (g q)) :=
  codec_print (decodePairSpan_fast hf hg) (decodeSpan_fast hf hg)
    (decodeArrange_print hf hg hn) (decodeRestore_print hf hg hn)

theorem decodePair_fee (hn : 2≤n) (d : ℕ) :
    (decodePairCircuit hn d).length ≤
      12*(decodeSortCost n d+decodeUndoCost n d) + decodePairSpan n d + 2*decodeSpan n d :=
  codec_fee (decodeArrange hn d) (decodeRestore hn d)

theorem decodePair_frame (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1)
    (h : digitLength n d + frameRoom n ≤ N) :
    run (widen h (carry (digitLength n d) (labelCodec hn le_rfl)))
      (basisPad N (decodeSrcBit m T)) = basisPad N (decodePair m T) := by
  let x : Tableaux.FourierLabel n := ⟨m.1,T,m.2.2⟩
  have he := carryWiden_run (labelCodec hn le_rfl) h
    (records le_rfl (FourierCode.coords x)) (code (SmallValid.label x))
    (code (digitInput (letters m.2.1))) frameBound ((labelFits le_rfl).trans frameBound)
    (labelCodec_run hn le_rfl x)
  rw [SmallValid.label,pair_join] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Main Payload Take
section

/-! Correctness of the forward program on every nonzero summand. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

theorem fits (ha : 2 ≤ a) : a*a < 2^prec a :=
  TensorRows.fits _ (by positivity)

variable [NeZero l] [NeZero a]
open TensorPayload (Support source)

theorem input_read (ha : 2 ≤ a) (s : Support l a ha) (hz : FixedPair v (size l a))
    (hv : AtBits v 0 (code (digitInput s.val.2.val))) :
    WordBank v (highBank (size l a) (SmallValid.bits ((a+1)*a))
      (wordAt 0 (SmallValid.bits ((a+1)*a))))
      (entries (prec a) (TensorRows.address (source ha s.val.1 s.val.2))) := by
  intro i
  have hi := (s.val.2.val i).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  have h := zeroPad_read hz (digitLetters_read hv i) hi (prec a)
  rw [stream_number ha s i] at h
  rw [entries, TensorRows.num_val ((Nat.le_of_lt_succ
    (TensorRows.address (source ha s.val.1 s.val.2) i).isLt).trans_lt (fits ha))]
  exact h

theorem forward_run (ha : 2 ≤ a) (hl : l ≤ a^2) (s : Support l a ha) :
    ComputesBits (forward l ha) (code (digitInput s.val.2.val))
      (labels (TensorRows.flat (TensorRows.counts (source ha s.val.1 s.val.2)))) := by
  intro v hv h
  simp only [forward] at h
  obtain ⟨h₀,h₁⟩ := concat_run h
  obtain ⟨h₂,h₃⟩ := concat_run h₁
  have hz := firstPair_run h₀
  rw [sq] at hl
  have hf := hl.trans_lt (fits ha)
  have hm := TensorRows.address_mono (TensorPayload.valid ha s).2
  have hh := (ledgerJoin_action (update_read hz hf (input_read ha s hz hv))
    (constants_read hz (fits ha).le) h₂).1
  rw [TensorRows.collect hm (fits ha)] at hh
  exact write_table (delta_read hz hf hh h₃)

end FourierSchur.MainTensor.Payload

end
end

-- Main Shear Matrix
section

/-! # The tensor-order signed matrix register is exactly the row-major complex register -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result matrix_at component)

def matrixBlock (x : Block n w) : Bits (span n w+span n w) :=
  join (table x.1) (table x.2)

theorem size_eq (n w : ℕ) : span n w+span n w = result n w := by
  unfold span result
  ring

theorem matrix_eq (x : Block n w) (i : Fin (span n w+span n w)) :
    matrix x (Fin.cast (size_eq n w) i) = matrixBlock x i := by
  have ht : (fun i => matrix x (Fin.cast (size_eq n w) i)) = matrixBlock x := by
    apply NandCompiler.bits_ext
    · intro u
      obtain ⟨⟨i,s⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (n*w) ≃ Fin _).surjective u
      obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin _).surjective s
      change matrix x _ = join (table x.1) (table x.2) _
      rw [join_left,table,SchurCode.pack_bit,SchurCode.pack_bit]
      have h : Fin.cast (size_eq n w)
          (left (span n w) (span n w) (finProdFinEquiv (i,finProdFinEquiv (j,t)))) =
          finProdFinEquiv (component n false i j,t) := by
        apply Fin.ext
        change t.val+w*j.val+n*w*i.val=t.val+w*(j.val+n*i.val+n*n*0)
        ring
      rw [h]
      exact matrix_at x (false,i,j) t
    · intro u
      obtain ⟨⟨i,s⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (n*w) ≃ Fin _).surjective u
      obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin _).surjective s
      change matrix x _ = join (table x.1) (table x.2) _
      rw [join_right,table,SchurCode.pack_bit,SchurCode.pack_bit]
      have h : Fin.cast (size_eq n w)
          (right (span n w) (span n w) (finProdFinEquiv (i,finProdFinEquiv (j,t)))) =
          finProdFinEquiv (component n true i j,t) := by
        apply Fin.ext
        change n*(n*w)+(t.val+w*j.val+n*w*i.val)=t.val+w*(j.val+n*i.val+n*n*1)
        ring
      rw [h]
      exact matrix_at x (true,i,j) t
  exact congrFun ht i

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Coset Back Front
section

/-! # Uniform circuit from packed weight and Fourier labels to refinement registers -/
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

def decodeFrontWidth (n d : ℕ) := digitLength n d + frameRoom n + decodePairRoom n d

theorem decodeFrontFirst (n d : ℕ) : digitLength n d + frameRoom n ≤ decodeFrontWidth n d :=
  Nat.le_add_right _ _

theorem decodeFrontLast (n d : ℕ) : decodePairRoom n d ≤ decodeFrontWidth n d :=
  Nat.le_add_left _ _

theorem decodeFrontIn (n d : ℕ) : decodeSrcSpan n d ≤ decodeFrontWidth n d :=
  (Nat.add_le_add_left (frameBound (n:=n)) _).trans (decodeFrontFirst n d)

theorem decodeFrontOut (n d : ℕ) : decodeSpan n d ≤ decodeFrontWidth n d :=
  (decodePairOut n d).trans (decodeFrontLast n d)

def decodeFrontBody (hn : 2≤n) (d : ℕ) : Circuit (decodeFrontWidth n d) :=
  widen (decodeFrontFirst n d) (carry (digitLength n d) (labelCodec hn le_rfl)) ++
  widen (decodeFrontLast n d) (decodePairCircuit hn d)

def decodeFront (n d : ℕ) : Circuit (decodeFrontWidth n d) :=
  if h : 2≤n ∧ 2≤d then decodeFrontBody h.1 d else []

theorem decodeFront_eq (hn : 2≤n) (hd : 2≤d) : decodeFront n d = decodeFrontBody hn d := by
  rw [decodeFront,dif_pos ⟨hn,hd⟩]

theorem decodeFront_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (hT : Refines m.2.1 T) :
    run (decodeFront n d) (basisPad (decodeFrontWidth n d) (decodeSrcBit m T)) =
      basisPad (decodeFrontWidth n d) (decodeStage m T) := by
  rw [decodeFront_eq hn hd,decodeFrontBody,run_append,decodePair_frame hn m T,
    basisPad_eq ((decodePairIn n d).trans (decodeFrontLast n d)),basisPad_eq (decodeFrontOut n d)]
  exact widen_action (decodeFrontLast n d) (decodePairIn n d) (decodePairOut n d) _ _
    (decodePair_run hn m T hT)

theorem decodeFrontWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeFrontWidth (f q) (g q)) :=
  nplus (nplus (digitLength_fast hf hg) (frameRoom_fast.comp hf)) (decodePairRoom_fast hf hg)

theorem decodeFront_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeFrontWidth (f q) (g q))
      (fun q => decodeFront (f q) (g q)) := by
  have he : (fun q => decodeFront (f q) (g q)) = (fun q => decodeFrontBody (hn q) (g q)) :=
    funext fun q => decodeFront_eq (hn q) (hd q)
  rw [he]
  have hw := decodeFrontWidth_fast hf hg
  exact TMAdjoint.uniform_append
    (widen_uniform (carry_uniform (labelCodec_print hf hf hn (fun _ => le_rfl))
      (digitLength_fast hf hg)) hw (fun _ => decodeFrontFirst _ _))
    (widen_uniform (decodePair_print hf hg hn) hw (fun _ => decodeFrontLast _ _))

theorem decodeFrame_fee (hn : 2≤n) : (labelCodec hn le_rfl).length ≤ 48+3*W n := by
  have hh := labelFits (le_rfl : n≤n)
  exact (wireBridge_fee (tapRule (gatherLabel_safe (le_rfl : n≤n)))
    (tapRule (emitTableau_safe n n)) (framePos hn le_rfl) (labelPos hn)
    (labelBound le_rfl)).2.trans (by omega)

theorem decodeFront_fee (hn : 2≤n) (hd : 2≤d) :
    (decodeFront n d).length ≤ 48+3*W n +
      (12*(decodeSortCost n d+decodeUndoCost n d)+decodePairSpan n d+2*decodeSpan n d) := by
  rw [decodeFront_eq hn hd,decodeFrontBody,List.length_append,widen_length,widen_length,SchurControl.length]
  exact Nat.add_le_add (decodeFrame_fee hn) (decodePair_fee hn d)

end FourierSchur.SmallUniform

end
end

-- Main Payload Reverse
section

/-! The inverse restores every row and the entire padded suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

def words (a : ℕ) := reorder a (wordAt 0 (prec a))

def top (a : ℕ) := span a + 2 + sumFee (prec a)*(a*a)
def limits (a : ℕ) := prepend (span a) (added (span a+2) (prec a))

theorem words_before (a : ℕ) : Available (span a+2) (a*a) (prec a) (words a) :=
  reorder_before (lift_bank (wordAt_before 0 (a*a) (prec a)) (by rw [zero_add]; exact Nat.le_add_right ..))

theorem top_ge (a : ℕ) : span a + 2 ≤ top a := Nat.le_add_right ..

theorem limits_before (a : ℕ) :
    ReadyRows (top a) (prec a) (prec a) (a*a+1) (limits a) (fixedWord (span a)) :=
  ⟨prepend_before (top_ge a) (added_before _ _ _),constants_before (top_ge a)⟩

def restored (l a : ℕ) := ledgerJoinBank (top a) (a*a+1) l (prec a) (prec a)
  (limits a) (fixedWord (span a)) (fixedWord (span a))

theorem crop (ha : 2 ≤ a) : SmallValid.bits ((a+1)*a) ≤ prec a :=
  Nat.clog_mono_right 2 (by nlinarith)

theorem restored_before (l : ℕ) (ha : 2 ≤ a) :
    Available (top a+ledgerJoinSize (a*a+1) l (prec a) (prec a))
      l (SmallValid.bits ((a+1)*a)) (restored l a) :=
  fun i hi j hj => (ledgerJoin_before (limits_before a)
    (constants_before (m:=l) (top_ge a))).2 i hi j (hj.trans_le (crop ha))

def recover (hl : 0 < l) (ha : 2 ≤ a) : BinaryMap (span a) (size l a) where
  count := 2 + (sumFee (prec a)*(a*a) + ledgerJoinSize (a*a+1) l (prec a) (prec a))
  rows := concatAt 2 firstPair (concatAt (sumFee (prec a)*(a*a))
    (scan (span a+2) (span a) (prec a) (words a))
    (ledgerJoinRows (top a) (a*a+1) l (prec a) (prec a) (limits a)
      (fixedWord (span a)) (fixedWord (span a))))
  out := interleave (SmallValid.bits ((a+1)*a)) (restored l a)
  pos := Nat.mul_pos hl (Nat.clog_pos (by decide) (by nlinarith))
  safe := concat_safe (firstPair_safe _) (concat_safe
    (scan_live le_rfl (words_before _))
    (ledgerJoin_safe (limits_before _) (constants_before (top_ge _))))
  ready := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact interleave_safe (restored_before _ ha)

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Budget
section

/-! # Register and stable sorting costs with additive letter and address widths -/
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

theorem decodeAddressMass (n d : ℕ) :
    joinMass n (rawStride n) (bits d) ≤ 3*packetInScale n d := by
  have ha : bits n ≤ SmallCycleControl.bits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hb : bits d ≤ SmallCycleControl.bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hh : rawStride n + bits d + SmallCycleControl.bits n + 1 ≤
      3*(SmallCycleControl.bits d+SmallCycleControl.bits n+1) := by
    unfold rawStride
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left n hh)
    (Nat.pow_le_pow_left (Nat.le_succ (SmallCycleControl.bits n)) 2)).trans_eq
      (by unfold packetInScale; rw [Nat.succ_eq_add_one]; ring)

theorem decodeSort_fee (hn : 2≤n) (d : ℕ) :
    decodeSortCost n d + decodeUndoCost n d ≤ 100*packetInScale n d := by
  have ha := (stableCost_bound hn (rawStride n) (bits d)).trans
    (Nat.mul_le_mul_left _ (decodeAddressMass n d))
  have hb := (stableCost_bound hn (bits d) 0).trans
    (Nat.mul_le_mul_left _ (packetInRankMass n d))
  unfold decodeSortCost decodeUndoCost
  omega

theorem decodeFrame_size (hn : 2≤n) (d : ℕ) : W n ≤ 5*packetInScale n d := by
  have ha : n*4+1 ≤ 5*n := by omega
  have hb : SmallCycleControl.bits n ≤ SmallCycleControl.bits d+SmallCycleControl.bits n+1 := by omega
  exact (Nat.mul_le_mul ha hb).trans
    (le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left 5 (packetInScale_base n d)))

theorem decodeFront_sharp (hn : 2≤n) (hd : 2≤d) :
    (decodeFront n d).length ≤ 1270*packetInScale n d ∧
      decodeFrontWidth n d ≤ 135*packetInScale n d := by
  obtain ⟨ha,hb,_,hc,_⟩ := packetInHardware n d
  change compactCellsSize n d + pathSpan n ≤ 5*packetInScale n d at hc
  have hh := decodeSort_fee hn d
  have hu := decodeFrame_size hn d
  constructor
  · refine (decodeFront_fee hn hd).trans ?_
    unfold decodePairSpan decodeSpan
    omega
  · unfold decodeFrontWidth frameRoom decodePairRoom decodePairSpan decodeSpan
    omega

theorem decodeBack_sharp (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤ 39*packetInScale n d ∧
      decodeBackWidth n d ≤ 12*packetInScale n d := by
  obtain ⟨ha,_,_,hb,_⟩ := packetInHardware n d
  constructor
  · exact (decodeBack_fee hn hd).trans (by omega)
  · change compactCellsSize n d + pathSpan n ≤ 5*packetInScale n d at hb
    unfold decodeBackWidth swapWidth
    omega

end FourierSchur.SmallUniform

end
end

-- Main Payload Give
section

/-! Restoring the active address and padding pair on every unused wire. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

theorem boundary_read {x : Stream l m} (hz : FixedPair v z) (hm : m < 2^w)
    (he : WordBank v X (starts w x)) :
    RecordInputs v (boundaries w (ask w (m+1)) x) X (fixedWord z) :=
  fun j => ⟨he j,constants_read hz (Nat.succ_le_of_lt hm) j⟩

variable [NeZero l] [NeZero a]
open TensorPayload (Support source)

theorem recover_run (hl : 0 < l) (ha : 2 ≤ a) (hlt : l ≤ a^2) (s : Support l a ha) :
    ComputesBits (recover hl ha) (labels (TensorRows.flat
      (TensorRows.counts (source ha s.val.1 s.val.2)))) (code (digitInput s.val.2.val)) := by
  intro v hv h
  simp only [recover] at h
  obtain ⟨h₀,h₁⟩ := concat_run h
  obtain ⟨h₂,h₃⟩ := concat_run h₁
  have hz := firstPair_run h₀
  rw [sq] at hlt
  have hf := hlt.trans_lt (fits ha)
  have hm := TensorRows.address_mono (TensorPayload.valid ha s).2
  have hb := scan_read hz (read_table (y:=source ha s.val.1 s.val.2) hv) h₂
  have hh := (ledgerJoin_action (boundary_read hz (fits ha) hb) (constants_read hz hf.le) h₃).1
  rw [TensorRows.expand hm hf] at hh
  apply digitLetters_write (X:=restored l a)
  intro i j hj
  have hi := hh i j (hj.trans_le (crop ha))
  rw [Function.comp_apply,ask,TensorRows.num_val ((Nat.le_of_lt_succ
    (TensorRows.address (source ha s.val.1 s.val.2) i).isLt).trans_lt (fits ha))] at hi
  rw [stream_number ha s i]
  exact hi

end FourierSchur.MainTensor.Payload

end
end
