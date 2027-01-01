import Reference.CircuitAssembly.Dyadic
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.PositiveElementaryValues
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.PulseGeneration.MatrixOutside

-- Small Uniform Chronology Coset Middle Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cosetMiddleFit (n d a : ℕ) : packedMiddleWidth n d ≤ cosetMiddleWidth n d a := by sorry

def cosetMiddle (d : ℕ) (c : Circuit (W n+a)) : Circuit (cosetMiddleWidth n d a) :=
  carry (digitLength n d) c

theorem cosetMiddle_length (d : ℕ) (c : Circuit (W n+a)) :
    (cosetMiddle d c).length = c.length := by sorry

theorem cosetMiddleWidth_fast (hn : Fast n') (hd : Fast d') (ha : Fast w') :
    Fast (fun q => cosetMiddleWidth (n' q) (d' q) (w' q)) := by sorry

theorem cosetMiddle_print {c : ∀ q, Circuit (W (n' q)+w' q)} (hn : Fast n') (hd : Fast d')
    (hc : Uniform parameters (fun q => W (n' q)+w' q) c) :
    Uniform parameters (fun q => cosetMiddleWidth (n' q) (d' q) (w' q))
      (fun q => cosetMiddle (d' q) (c q)) := by sorry

theorem cosetMiddle_slices {c : Circuit (W n+a)} (hδ : 0 ≤ δ)
    (v : UnitInput n d)
    (hc : ∀ μ : Sorted n d,
      ‖run c (clean _ a (src v.val μ)) - clean _ a (dst v.val μ)‖ ≤ δ * ‖src v.val μ‖) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Diff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (diffFee w*m) (diff n z w X) := by sorry

theorem delta_before (n m w : ℕ) :
    Available (n+diffFee w*m) m w (delta n w) := by sorry

theorem trailing {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (ends w x)) (i : Fin m) :
    Stores v (prepend z X i.val) (BitVec.ofNat w (cut x i.val)) := by sorry

theorem delta_read {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (ends w x)) (h : Runs n (diffFee w*m) (diff n z w X) v) :
    ∀ i : Fin m, Stores v (delta n w i.val) (totals w x i) := by sorry

theorem delta_fast (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => delta (f q) (e q)) := by sorry

theorem diff_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => diff (f q) (g q) (e q) (S q)) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (n+sumFee w*m) m w (added n w) := by sorry

theorem scan_live (hz : z+2 ≤ n) (hx : Available n m w X) :
    Live n (sumFee w*m) (scan n z w X) := by sorry

theorem scan_read {x : Stream l m} (hz : FixedPair v z)
    (hx : ∀ i : Fin m, Stores v (X i.val) (totals w x i))
    (h : Runs n (sumFee w*m) (scan n z w X) v) :
    WordBank v (prepend z (added n w)) (starts w x) := by sorry

theorem added_fast (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => added (f q) (e q)) := by sorry

theorem scan_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => scan (f q) (g q) (e q) (S q)) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReadyRows (decodeSpan n d) (bits d) 0 n (decodeLetterPorts n d) (decodeLetterPorts n d) := by sorry

theorem decodeRestorePorts_ready (n d : ℕ) :
    Accepts (decodeSpan n d+decodeUndoCost n d) (decodePairSpan n d) (decodeRestorePorts n d) := by sorry

theorem decodeLetterPorts_read (hx : AtBits v 0 (decodeStage m T)) :
    RecordInputs v (LabelRank.data (symbols (tableau m))) (decodeLetterPorts n d)
      (decodeLetterPorts n d) := by sorry

def decodeRestore (hn : 2≤n) (d : ℕ) : BinaryMap (decodeSpan n d) (decodePairSpan n d) where
  count := decodeUndoCost n d
  rows := stableRows (decodeSpan n d) n (bits d) 0 (decodeLetterPorts n d) (decodeLetterPorts n d)
  out := decodeRestorePorts n d
  pos := Nat.add_pos_right _ (Nat.add_pos_left (standardPath hn) _)
  safe := stable_safe (decodeLetterPorts_safe _ _)
  ready := decodeRestorePorts_ready _ _

theorem decodeRestore_run (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1) :
    ComputesBits (decodeRestore hn d) (decodeStage m T) (decodePair m T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • basisPad N (decodeSrcBit l T) := by sorry

theorem cosetMiddle_run {c : Circuit (W n+a)} (hc : Krovi.Fourier n a c δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ := by sorry

theorem cosetMiddle_short {c : Circuit (W n+a)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput v)‖ ≤ δ := by sorry

theorem cosetMiddle_routed (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (@packedMiddleInput n d) packedMiddleOutput g δ := by sorry

theorem cosetMiddle_run_expanded {c : Circuit (W n+a)} (hc : Krovi.Fourier n a c δ)
    (hδ : 0 ≤ δ) (v : UnitInput n d) :
    ‖run (cosetMiddle d c) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput v)) -
      ∑ l, Canonical.transform v.val l •
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
          basisPad (cosetMiddleWidth n d a) (decodeSrcBit l T)‖ ≤ δ := by sorry

theorem cosetMiddle_full (h : (full Main.data n).has g δ) (d : ℕ) (hδ : 0 ≤ δ) :
    Routed (@packedMiddleInput n d) packedMiddleOutput g δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem turn_flip (i : Fin (a*a)) : turn a i.val = (flip i).val := by sorry

theorem reorder_before (h : Available n (a*a) w X) : Available n (a*a) w (reorder a X) := by sorry

theorem reorder_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => reorder (f q) (S q)) := by sorry

theorem write_table {y : TensorRows.Source l a}
    (h : ∀ i : Fin (a*a), Stores v (X i.val)
      (totals (TensorRows.bits (a*a)) (TensorRows.address y) i)) :
    Reads v (interleave (TensorRows.bits (a*a)) (reorder a X))
      (labels (TensorRows.flat (TensorRows.counts y))) := by sorry

theorem read_table {y : TensorRows.Source l a}
    (h : AtBits v 0 (labels (TensorRows.flat (TensorRows.counts y)))) (i : Fin (a*a)) :
    Stores v (reorder a (wordAt 0 (TensorRows.bits (a*a))) i.val)
      (totals (TensorRows.bits (a*a)) (TensorRows.address y) i) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Sort TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => decodeSortCost (f q) (g q)) := by sorry

theorem decodeUndoCost_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeUndoCost (f q) (g q)) := by sorry

theorem decodeBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeBank (f q) (g q)) := by sorry

theorem decodeCellPorts_fast (hf : Fast f) (hg : Fast g) (hs : BinaryBank S) :
    BinaryBank (fun q => decodeCellPorts (f q) (g q) (S q)) := by sorry

theorem decodeSortedPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => decodeSortedPorts (f q) (g q)) := by sorry

theorem decodeArrange_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => decodeArrange (hn q) (g q)) := by sorry

theorem decodeLetterPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeLetterPorts (f q) (g q)) := by sorry

theorem decodeLetterBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeLetterBank (f q) (g q)) := by sorry

theorem decodeRestorePorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => decodeRestorePorts (f q) (g q)) := by sorry

theorem decodeRestore_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => decodeRestore (hn q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem input_before (l a : ℕ) : Available (size l a+2) (l+1) (prec a) (input l a) := by sorry

def stop (l a : ℕ) :=
  size l a + 2 + ledgerJoinSize (l+1) (a*a) (prec a) (prec a)

def lastBank (l a : ℕ) :=
  ledgerJoinBank (size l a+2) (l+1) (a*a) (prec a) (prec a) (input l a)
    (fixedWord (size l a)) (fixedWord (size l a))

theorem update_before (l a : ℕ) :
    ReadyRows (size l a+2) (prec a) (prec a) (l+1) (input l a) (fixedWord (size l a)) := by sorry

theorem last_before (l a : ℕ) : Available (stop l a) (a*a) (prec a) (lastBank l a) := by sorry

theorem span_pos (ha : 2 ≤ a) : 0 < span a := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem decodePairIn (n d : ℕ) : decodePairSpan n d ≤ decodePairRoom n d := by sorry

theorem decodePairOut (n d : ℕ) : decodeSpan n d ≤ decodePairRoom n d := by sorry

theorem decodePair_run (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1) (hT : Refines m.2.1 T) :
    run (decodePairCircuit hn d) (ReachPad (decodePairIn n d) (ket (decodePair m T))) =
      ReachPad (decodePairOut n d) (ket (decodeStage m T)) := by sorry

theorem decodePairRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodePairRoom (f q) (g q)) := by sorry

theorem decodePair_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    Uniform parameters (fun q => decodePairRoom (f q) (g q))
      (fun q => decodePairCircuit (hn q) (g q)) := by sorry

theorem decodePair_fee (hn : 2≤n) (d : ℕ) :
    (decodePairCircuit hn d).length ≤
      12*(decodeSortCost n d+decodeUndoCost n d) + decodePairSpan n d + 2*decodeSpan n d := by sorry

theorem decodePair_frame (hn : 2≤n) (m : SchurLabel n d) (T : SYT m.1)
    (h : digitLength n d + frameRoom n ≤ N) :
    run (widen h (carry (digitLength n d) (labelCodec hn le_rfl)))
      (basisPad N (decodeSrcBit m T)) = basisPad N (decodePair m T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Take
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fits (ha : 2 ≤ a) : a*a < 2^prec a := by sorry

variable [NeZero l] [NeZero a]
open TensorPayload (Support source)

theorem input_read (ha : 2 ≤ a) (s : Support l a ha) (hz : FixedPair v (size l a))
    (hv : AtBits v 0 (code (digitInput s.val.2.val))) :
    WordBank v (highBank (size l a) (SmallValid.bits ((a+1)*a))
      (wordAt 0 (SmallValid.bits ((a+1)*a))))
      (entries (prec a) (TensorRows.address (source ha s.val.1 s.val.2))) := by sorry

theorem forward_run (ha : 2 ≤ a) (hl : l ≤ a^2) (s : Support l a ha) :
    ComputesBits (forward l ha) (code (digitInput s.val.2.val))
      (labels (TensorRows.flat (TensorRows.counts (source ha s.val.1 s.val.2)))) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Shear Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem size_eq (n w : ℕ) : span n w+span n w = result n w := by sorry

theorem matrix_eq (x : Block n w) (i : Fin (span n w+span n w)) :
    matrix x (Fin.cast (size_eq n w) i) = matrixBlock x i := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Coset Back Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem decodeFrontFirst (n d : ℕ) : digitLength n d + frameRoom n ≤ decodeFrontWidth n d := by sorry

theorem decodeFrontLast (n d : ℕ) : decodePairRoom n d ≤ decodeFrontWidth n d := by sorry

theorem decodeFrontIn (n d : ℕ) : decodeSrcSpan n d ≤ decodeFrontWidth n d := by sorry

theorem decodeFrontOut (n d : ℕ) : decodeSpan n d ≤ decodeFrontWidth n d := by sorry

def decodeFrontBody (hn : 2≤n) (d : ℕ) : Circuit (decodeFrontWidth n d) :=
  widen (decodeFrontFirst n d) (carry (digitLength n d) (labelCodec hn le_rfl)) ++
  widen (decodeFrontLast n d) (decodePairCircuit hn d)

def decodeFront (n d : ℕ) : Circuit (decodeFrontWidth n d) :=
  if h : 2≤n ∧ 2≤d then decodeFrontBody h.1 d else []

theorem decodeFront_eq (hn : 2≤n) (hd : 2≤d) : decodeFront n d = decodeFrontBody hn d := by sorry

theorem decodeFront_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (hT : Refines m.2.1 T) :
    run (decodeFront n d) (basisPad (decodeFrontWidth n d) (decodeSrcBit m T)) =
      basisPad (decodeFrontWidth n d) (decodeStage m T) := by sorry

theorem decodeFrontWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeFrontWidth (f q) (g q)) := by sorry

theorem decodeFront_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeFrontWidth (f q) (g q))
      (fun q => decodeFront (f q) (g q)) := by sorry

theorem decodeFrame_fee (hn : 2≤n) : (labelCodec hn le_rfl).length ≤ 48+3*W n := by sorry

theorem decodeFront_fee (hn : 2≤n) (hd : 2≤d) :
    (decodeFront n d).length ≤ 48+3*W n +
      (12*(decodeSortCost n d+decodeUndoCost n d)+decodePairSpan n d+2*decodeSpan n d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem words_before (a : ℕ) : Available (span a+2) (a*a) (prec a) (words a) := by sorry

theorem top_ge (a : ℕ) : span a + 2 ≤ top a := by sorry

theorem limits_before (a : ℕ) :
    ReadyRows (top a) (prec a) (prec a) (a*a+1) (limits a) (fixedWord (span a)) := by sorry

def restored (l a : ℕ) := ledgerJoinBank (top a) (a*a+1) l (prec a) (prec a)
  (limits a) (fixedWord (span a)) (fixedWord (span a))

theorem crop (ha : 2 ≤ a) : SmallValid.bits ((a+1)*a) ≤ prec a := by sorry

theorem restored_before (l : ℕ) (ha : 2 ≤ a) :
    Available (top a+ledgerJoinSize (a*a+1) l (prec a) (prec a))
      l (SmallValid.bits ((a+1)*a)) (restored l a) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    joinMass n (rawStride n) (bits d) ≤ 3*packetInScale n d := by sorry

theorem decodeSort_fee (hn : 2≤n) (d : ℕ) :
    decodeSortCost n d + decodeUndoCost n d ≤ 100*packetInScale n d := by sorry

theorem decodeFrame_size (hn : 2≤n) (d : ℕ) : W n ≤ 5*packetInScale n d := by sorry

theorem decodeFront_sharp (hn : 2≤n) (hd : 2≤d) :
    (decodeFront n d).length ≤ 1270*packetInScale n d ∧
      decodeFrontWidth n d ≤ 135*packetInScale n d := by sorry

theorem decodeBack_sharp (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤ 39*packetInScale n d ∧
      decodeBackWidth n d ≤ 12*packetInScale n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Give
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    RecordInputs v (boundaries w (ask w (m+1)) x) X (fixedWord z) := by sorry

variable [NeZero l] [NeZero a]
open TensorPayload (Support source)

theorem recover_run (hl : 0 < l) (ha : 2 ≤ a) (hlt : l ≤ a^2) (s : Support l a ha) :
    ComputesBits (recover hl ha) (labels (TensorRows.flat
      (TensorRows.counts (source ha s.val.1 s.val.2)))) (code (digitInput s.val.2.val)) := by sorry

end FourierSchur.MainTensor.Payload

end
end
