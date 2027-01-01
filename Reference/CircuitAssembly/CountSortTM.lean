import Reference.Uniformity.PositiveDrive
import Reference.MatrixMultiplication.Bill
import Reference.Arithmetic.ModularOperations
import Reference.Uniformity.PositiveLoad
import Reference.Uniformity.PositiveOracleStable
import Reference.Uniformity.PositiveReindex
import Reference.Uniformity.LetterEncoding
import Reference.Uniformity.RefineLookup

-- Main Count Sort TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform binary printers for both directions of the mode permutation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

theorem src_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => src (f q) (g q)) := by sorry

theorem body_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => body (f q) (g q) (h q)) := by sorry

theorem part_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => part (f q) (g q) (h q)) := by sorry

theorem dst_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => dst (f q) (g q) (h q)) := by sorry

theorem forward_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hm : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => forward (hm q) (g q) (h q)) := by sorry

theorem backward_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hm : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => backward (hm q) (g q) (h q)) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Stitch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation on the final shared width -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place)
variable {x : ℕ → ℕ}

theorem stitch_print (hn : Fast f) (ht : Fast g) (hb : Fast h) (ha : Fast l) (hr : Fast e)
    (hw : Fast s) (hp : Fast j)
    {A : ∀ i, Circuit (f i+g i+(h i+l i))} {T : ∀ i, Circuit (h i+l i+x i)}
    {C : ∀ i, Circuit (f i)} (hA : Uniform parameters _ A) (hT : Uniform parameters _ T)
    (hC : Uniform parameters _ C) (hm : ∀ i, 0<g i) (hz : ∀ i, f i+g i+6≤e i)
    (hu : ∀ i, x i≤e i) (he : ∀ i, f i+g i+e i+l i=f i+s i) :
    Uniform parameters (fun i => f i+s i+h i)
      (fun i => stitch (A i) (T i) (C i) (hm i) (hz i) (hu i) (he i) (j i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Chronological left corrections and amplitudes at each occupied prefix -/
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

def psTrack (T : psBand m r w) (k : ℕ) (z : Bits m) (l : ℕ) : Bits (pmWidth r w) :=
  if l≤k then pmBits (psLeft T z l) else zeros _

def psTape (T : psBand m r w) (k e : ℕ) (z : Bits m) :=
  psRecords (psTrack T k z) (psSite T) z e

def psAmplitude (T : psBand m r w) (L : ℕ) (a b : Fin r) (z : Bits m) (i : Fin m) : Bool → ℂ :=
  psAmp (psCurrent T i L a b (psLeft T z i.val))

def psWave (T : psBand m r w) (L : ℕ) (a b : Fin r) (e k : ℕ) :=
  ∑ z : Bits k, COneTree.branch (psAmplitude T L a b) k z • ket (psTape T k e (extend z))

theorem psBits_zero (r w : ℕ) :
    pmBits (CTwoBase.zero (Fin r) w) = zeros (pmWidth r w) := by sorry

theorem psTape_zero (T : psBand m r w) (z : Bits m) (e : ℕ) :
    psTape T 0 e z = psRackBits (pmWidth r w) e (psSite T) z := by sorry

theorem psWave_zero (T : psBand m r w) (L : ℕ) (a b : Fin r) (e : ℕ) :
    psWave T L a b e 0 = ket (psRackBits (pmWidth r w) e (psSite T) (zeros m)) := by sorry

theorem psLeft_previous (T : psBand m r w) (z : Bits m) (i : Fin m) (f : Bool)
    (hk : k≤ i.val) :
    psLeft T (Function.update z i f) k = psLeft T z k := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Regrouping clean scratch without moving the retained register -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

theorem mdBranch_zero (v : Space n) : branch (zeroBits 0) v = v := by sorry

theorem mdTransport (e : n+3=N) (c : Circuit (n+3+b)) (i : Bits b) (v : Space n)
    (h : ‖run c (branch i (clean n 3 v)) - branch (zeroBits b) (clean n 3 v)‖ ≤ δ)
    (hl : n≤N) :
    ‖run (cast (congrArg Circuit (congrArg (· + b) e)) c) (branch i (ReachPad hl v)) -
      branch (zeroBits b) (ReachPad hl v)‖ ≤ δ := by sorry

def mdWrap (c : Circuit (n+a+3+b)) : Circuit (n+(a+3)+b) :=
  cast (congrArg Circuit (congrArg (· + b) (Nat.add_assoc n a 3))) c

theorem mdWrap_run (c : Circuit (n+a+3+b)) (i : Bits b) (v : Space n)
    (h : ‖run c (branch i (clean (n+a) 3 (clean n a v))) -
      branch (zeroBits b) (clean (n+a) 3 (clean n a v))‖ ≤ δ) :
    ‖run (mdWrap (n:=n) (a:=a) c) (branch i (clean n (a+3) v)) -
      branch (zeroBits b) (clean n (a+3) v)‖ ≤ δ := by sorry

theorem mdWrap_length (c : Circuit (n+a+3+b)) : (mdWrap (n:=n) (a:=a) c).length = c.length := by sorry

theorem mdWrap_print {A : ℕ → ℕ} {C : ∀ q, Circuit (W q+A q+3+B q)}
    (h : Uniform parameters (fun q => W q+A q+3+B q) C) :
    Uniform parameters (fun q => W q+(A q+3)+B q)
      (fun q => mdWrap (n:=W q) (a:=A q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible extension of the keys by one sorted column of bits -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (join)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys order)
open RefineKeys (append)
open PSOrder (readsKey readsFlag flagFits readsJoint readsPack packAt)
open scoped Classical
variable {n d h m N : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}
variable {f g e : ℕ → ℕ}

open PSAppend (restore extract restore_run extract_run restore_print extract_print)

def psAppend (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h+n) (psSpan n d (h+1)) :=
  (PSAppend.zip n d h hn).comp
    ((BinaryMap.fst (psSpan_pos hn d h) n).pair
      ((restore n d h hn).comp ((psOrder n d h c hn).pair
        (BinaryMap.snd (psSpan n d h) (by omega : 0<n)))))

def psUnappend (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d (h+1)) (psSpan n d h+n) :=
  ((BinaryMap.fst (psSpan_pos hn d h) n).pair
    ((extract n d h hn).comp (psOrder n d h c hn))).comp (PSAppend.unzip n d h hn)

theorem psAppend_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psAppend n d h c hn)
      (join (psSource J K) (Z ∘ order (psOrderSites c J) K)) (psSource J (append K Z)) := by sorry

theorem psUnappend_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psUnappend n d h c hn)
      (psSource J (append K Z)) (join (psSource J K) (Z ∘ order (psOrderSites c J) K)) := by sorry

theorem psAppend_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psAppend (f q) (g q) (e q) c (hn q)) := by sorry

theorem psUnappend_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psUnappend (f q) (g q) (e q) c (hn q)) := by sorry

theorem psAppend_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psAppend n d h c hn).count ≤ 75*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

theorem psUnappend_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psUnappend n d h c hn).count ≤ 50*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Ticks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform two-operation circuit for the two shifted coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def tick (n d h L : ℕ) (b : Bool) : BinaryMap (psOrderWidth n d h) (L+2) where
  count := 2+exprFee (L+2) (shift b)
  rows := concatAt 2 firstPair
    (exprRows (psOrderWidth n d h) (L+2) (env n d h) (psOrderWidth n d h+2) (shift b))
  out := exprPort (psOrderWidth n d h) (L+2) (env n d h) (psOrderWidth n d h+2) (shift b)
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (expr_safe _ (Nat.succ_pos _) le_rfl (env_safe _ _ _ _))
  ready := by
    rw [← Nat.add_assoc]
    exact expr_before _ le_rfl (env_safe _ _ _ _)

theorem tick_run (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i : Fin n) (b : Bool) :
    ComputesBits (tick n d h L b) (psOrderEntry c J K Z i)
      (code ((CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i).1 b)) := by sorry

theorem env_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (r : Arg) :
    TableBits (fun q => env (f q) (g q) (e q) r) := by sorry

theorem tick_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (b : Bool) :
    BinaryPrinted (fun q => tick (f q) (g q) (e q) (a q) b) := by sorry

theorem tick_bound (n d h L : ℕ) (b : Bool) :
    (tick n d h L b).count ≤ 2+48*(L+3)^2 := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform reversible sorter on complete refinement keys -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

variable {L : ℕ}

def psSortMass (n d L : ℕ) := n*(bits n + bits d + 4*L + 1)*bits n^2

def psSortRoom (n d L : ℕ) :=
  psSpan n d (4*L) + psSortedWidth n d (4*L) + 203*psSortMass n d L + 3

theorem psSortRoom_fit (n d L : ℕ) :
    psSpan n d (4*L) + n*bits n ≤ psSortRoom n d L := by sorry

theorem psSort_counts (hn : 2≤n) (hd : 2≤d) (L : ℕ) :
    (psSort (4*L) hn hd).count + (psUnsort (4*L) hn hd).count ≤ 203*psSortMass n d L := by sorry

theorem psSort_bridge (hn : 2≤n) (hd : 2≤d) (L : ℕ) :
    bridgeRoom (psSort (4*L) hn hd) (psUnsort (4*L) hn hd) ≤ psSortRoom n d L := by sorry

theorem psSortRoom_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psSortRoom (f q) (g q) (e q)) := by sorry

def psSortCodec (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N) : Circuit N :=
  widen ((psSort_bridge hn hd L).trans hN) (codec _ _)

theorem psSortCodec_run (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N) :
    psSortExact n d (4*L) (psSortCodec hn hd L hN) := by sorry

theorem psSortCodec_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hN : ∀ q, psSortRoom (f q) (g q) (e q) ≤ l q) :
    Uniform parameters l (fun q => psSortCodec (hn q) (hd q) (e q) (hN q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete inverse refinement decoder on all Schur labels -/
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

theorem rfInitial (J : Tableau n d) (T : SYT J.1) :
    rfPrefixBits J 0 T = join (decodeData J) (zeros (n*bits n)) := by sorry

def rfDecode (n d q : ℕ) :=
  rfDecoder (rfRoom_fit n d (rfBudget n q)) (rfPrepare n d (rfBudget n q))

abbrev rfDecodeWidth (n d q : ℕ) := rfDecoderWidth n d (rfRoom n d (rfBudget n q))

theorem rfDecode_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    ∃ R : BlockFlow (rfDecodeWidth n d q), R.Implements (rfDecode n d q) (1/(q:ℝ)) ∧
      JoinerColumns n d R := by sorry

theorem rfDecodeWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => rfDecodeWidth (n' i) (d' i) (t' i)) := by sorry

theorem rfDecode_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn' : ∀ i,2≤n' i) (hd' : ∀ i,2≤d' i) :
    Uniform parameters (fun i => rfDecodeWidth (n' i) (d' i) (t' i))
      (fun i => rfDecode (n' i) (d' i) (t' i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Permutation circuit on the common register and sorted sector -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

abbrev extra (m n : ℕ) := stableCost m (bits m) n + stableCost m (ix m) n + 3
abbrev room (m n t : ℕ) := src m n + dst m n t + extra m n

theorem fit (hm : 2 ≤ m) (n t : ℕ) :
    bridgeRoom (forward hm n t) (backward hm n t) ≤ room m n t := by sorry

def circuit (hm : 2 ≤ m) (n t : ℕ) :=
  widen (fit hm n t) (codec (forward hm n t) (backward hm n t))

theorem fitLeft (m n t : ℕ) : src m n ≤ room m n t := by sorry

theorem fitRight (m n t : ℕ) : dst m n t ≤ room m n t := by sorry

theorem act (hm : 2 ≤ m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    Model.run (circuit hm n t) (ReachPad (fitLeft m n t) (ket (source x y))) =
      ReachPad (fitRight m n t) (ket (dest t x y)) := by sorry

abbrev spectator (m n t : ℕ) := m*bits m + m*ix m + (room m n t - dst m n t)

def layout (m n t : ℕ) : Model.Layout (room m n t) (body m n t) (spectator m n t) :=
  nest (widenLayout (fitRight m n t))
    (nest (flat (part m n t) (m*ix m)) (flat (body m n t) (m*bits m)))

def key (n t : ℕ) (x : Labels m) : Bits (spectator m n t) :=
  pack (flat (m*bits m + m*ix m) (room m n t - dst m n t)) (zeros _)
    (pack (flat (m*bits m) (m*ix m)) (imageBits (ix m) (Tuple.sort x)) (label x))

theorem key_inj (n t : ℕ) : Function.Injective (key (m:=m) n t) := by sorry

theorem pad_pack (h : n ≤ N) (x : Bits n) :
    ReachPad h (ket x) = ket (pack (widenLayout h) (zeros _) x) := by sorry

open LinearOccupationTransport (sector sector_ket)

theorem action (hm : 2≤m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    Model.run (circuit hm n t)
      (LinearOccupationTransport.src (dst m n t) (extra m n) (label x) (ket (data y))) =
        sector (layout m n t) (key n t x)
          (branch (label (sorted x)) (clean (m*n) t (ket (data (y ∘ Tuple.sort x))))) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Work
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A shared polynomial workspace independent of label length -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

abbrev planeSize (κ : ℕ) := 2*κ+2*κ

def resultSize (κ : ℕ) := width (C (precision κ))

theorem resultSize_eq (κ : ℕ) :
    resultSize κ = (2*precision κ+4)+(2*precision κ+4) := by sorry

theorem tableBits_eq (κ : ℕ) : tableBits κ = 2*precision κ+4+resultSize κ := by sorry

theorem addr_pos (κ b : ℕ) : 0<b+tableBits κ := by sorry

abbrev work (κ b : ℕ) := b+tableBits κ +
  scratch (resultSize κ) ((mgEval κ b).count+3) (mgDyadWork (precision κ))

def cap (κ : ℕ) := κ+1+tableBits κ +
  scratch (resultSize κ) (mgEvalFee κ+3) (mgDyadWork (precision κ))

def reserve (κ : ℕ) := cap κ + (planeSize κ + cap κ + 6) + mgTableWork κ (κ+1)
def share (κ b : ℕ) := reserve κ - work κ b

theorem work_le (κ b : ℕ) (h : b≤κ+1) : work κ b ≤ cap κ := by sorry

theorem work_pos (κ b : ℕ) : 0<work κ b := by sorry

theorem share_signal (h : b≤κ+1) : planeSize κ+work κ b+6 ≤ share κ b := by sorry

theorem share_table (h : b≤κ+1) : mgTableWork κ b ≤ share κ b := by sorry

theorem share_eq (h : b≤κ+1) :
    planeSize κ+work κ b+share κ b+tableBits κ = planeSize κ+(reserve κ+tableBits κ) := by sorry

def core (κ b : ℕ) : Circuit (planeSize κ+work κ b+(b+tableBits κ)) :=
  place (flat (planeSize κ+work κ b) (b+tableBits κ))
    (place (flat (planeSize κ) (work κ b)) (mgInit κ b)) ++
  signal (n:=planeSize κ) (m:=resultSize κ) (u:=(mgEval κ b).count+3)
    (q:=mgDyadWork (precision κ)) (addr_pos κ b) (binary (mgEval κ b)) (mgDyad (precision κ))

def prep (κ b : ℕ) (h : b≤κ+1) : Circuit (planeSize κ+(reserve κ+tableBits κ)+b) :=
  stitch (core κ b) (mgTable κ b) (mgFlip (2*κ)) (work_pos κ b)
    (share_signal h) (share_table h) (share_eq h) (LinearOccupationSampling.count κ b)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Oracle Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transporting the exact two sweeps to the explicitly indexed lanes -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
variable {m n L r w k : ℕ}

def positiveA (L : ℕ) : Fin (positiveLanes L) := (positiveLaneEnum L).symm (u false)
def positiveB (L : ℕ) : Fin (positiveLanes L) := (positiveLaneEnum L).symm v

def positiveBandKernel (L : ℕ) :=
  positiveReindex (positiveLaneEnum L) (precision L)

namespace PositiveFixed

theorem pull_diag (x : Fin m → Context L) (i : Fin m) (q : Option Bool) :
    positivePull (positiveLaneEnum L) (diag (pack x) i q) = diag (positiveBandData x) i q := by sorry

theorem pull_side (x : Fin m → Context L) (d : Bool) (i : Fin m) :
    positivePull (positiveLaneEnum L) (side (pack x) d i) = side (positiveBandData x) d i := by sorry

theorem pull_run (x : Fin m → Context L) (z : Bits m) (d : Bool) (k : ℕ) :
    positivePull (positiveLaneEnum L) (CTwoBase.run (positiveBandKernel L) (pack x) z d k) =
      CTwoBase.run (CTwoRound.kernel (Fin (positiveLanes L)) (precision L)) (positiveBandData x) z d k := by sorry

theorem pull_corr (x : Fin m → Context L) (z : Bits m) (d : Bool) (i : Fin m) :
    positivePull (positiveLaneEnum L) (corr (positiveBandKernel L) (pack x) z d i) =
      corr (CTwoRound.kernel (Fin (positiveLanes L)) (precision L)) (positiveBandData x) z d i := by sorry

end PositiveFixed

theorem positiveRun_left (T : psBand m r w) (z : Bits m) (hk : k < m) :
    CTwoBase.run (CTwoRound.kernel (Fin r) w) T z false k = psLeft T z k := by sorry

theorem positiveCorr_right (T : psBand m r w) (z : Bits m) (i : Fin m) :
    corr (CTwoRound.kernel (Fin r) w) T z true i = psRight T i := by sorry

theorem positiveGuess_eq (x : Fin m → Context L) (z : Bits m) (Q : ℕ) (i : Fin m) :
    guess (positiveBandKernel L) (PositiveFixed.pack x) z Q (u false) v i =
      psCurrent (positiveBandData x) i Q (positiveA L) (positiveB L) (psLeft (positiveBandData x) z i.val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent left-to-right matrix evolution on all occupied prefixes -/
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
abbrev psStepSize (r w e : ℕ) :=
  psStride (pmWidth r w) (psSiteWidth r w) e + pmWidth r w

abbrev psVolume (m r w e : ℕ) := psRack m (pmWidth r w) (psSiteWidth r w) e

theorem psTrack_here (T : psBand m r w) (k : ℕ) (z : Bits m) :
    psTrack T k z k=pmBits (psLeft T z k) := by sorry

theorem psTrack_blank (T : psBand m r w) (k : ℕ) (z : Bits m) :
    psTrack T k z (k+1)=zeros _ := by sorry

theorem psTrack_next (T : psBand m r w) (i : Fin m) (z : Bits m) :
    psTrack T (i.val+1) z (i.val+1) =
      pmBits (psAdvance T i (psLeft T z i.val) (z i)) := by sorry

theorem psTrack_preserved (T : psBand m r w) (i : Fin m) (z : Bits m) (f : Bool)
    (l : ℕ) (hl : l≠i.val+1) :
    psTrack T i.val z l = psTrack T (i.val+1) (Function.update z i f) l := by sorry

theorem psLift_one (hg : (psAdvanceMap hr w).count+3≤e)
    (i : Fin m) (T : psBand m r w) (z : Bits m) :
    run (psLoadAt hg i) (ket (psTape T i.val e z)) = ket (psTape T (i.val+1) e z) := by sorry

theorem psWave_bit (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ (T : psBand m r w) (x : Bits i.val),
    R.step (ket (psTape T i.val e (extend x))) (∑ f : Bool,
      psAmplitude T L a₀ b₀ (extend x) i f •
        ket (psTape T (i.val+1) e (extend (snoc i.val (x,f))))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean reversible circuit and explicit resource bounds for a refinement column -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (join)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys order)
open RefineKeys (append)
open PSOrder (readsKey readsFlag flagFits readsJoint readsPack packAt)
open scoped Classical
variable {n d h m N : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}
variable {f g e : ℕ → ℕ}

open GridFlagAux Control ShuffleLift SmallEraseTM

def psAppendRoom (n d h : ℕ) := 129 * joinMass n (psKeyWidth n d h) (psPayloadWidth n)

theorem psAppend_width (hn : 2≤n) (d h : ℕ) :
    psSpan n d h+n ≤ joinMass n (psKeyWidth n d h) (psPayloadWidth n) ∧
    psSpan n d (h+1) ≤ joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

theorem psAppend_fit (hn : 2≤n) (d h : ℕ) (c : Bool) :
    bridgeRoom (psAppend n d h c hn) (psUnappend n d h c hn) ≤ psAppendRoom n d h := by sorry

def psAppendCodec (n d h : ℕ) (c : Bool) (hn : 2≤n) (hN : psAppendRoom n d h ≤ N) : Circuit N :=
  widen ((psAppend_fit hn d h c).trans hN) (codec _ _)

theorem psAppendCodec_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (hN : psAppendRoom n d h ≤ N) :
    run (psAppendCodec n d h c hn hN)
      (basisPad N (join (psSource J K) (Z ∘ order (psOrderSites c J) K))) =
    basisPad N (psSource J (append K Z)) := by sorry

theorem psAppendCodec_print {l : ℕ → ℕ} (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (c : Bool) (hn : ∀ q, 2≤f q) (hN : ∀ q, psAppendRoom (f q) (g q) (e q) ≤ l q) :
    Uniform parameters l (fun q => psAppendCodec (f q) (g q) (e q) c (hn q) (hN q)) := by sorry

theorem psAppendCodec_cost (hn : 2≤n) (d h : ℕ) (c : Bool) (hN : psAppendRoom n d h ≤ N) :
    (psAppendCodec n d h c hn hN).length ≤ 1503*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Equal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Comparing the symbol and key across adjacent sorted records -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

theorem block_eq (P : Sites n d) (K : Keys n h) (i j : Fin n) :
    (blockKey P K i).val = (blockKey P K j).val ↔
    (P.letter i,K i) = (P.letter j,K j) := by sorry

abbrev pairWidth (n d h : ℕ) := psOrderWidth n d h+psOrderWidth n d h

def equal (n d h : ℕ) (active : Bool) : BinaryMap (pairWidth n d h) 1 where
  count := 2+exactCost (psBlockWidth d h)
  rows := concatAt 2 firstPair (exactRows (pairWidth n d h+2) (psBlockWidth d h)
    (blockAt n id) (blockAt n (fun i => psOrderWidth n d h+i)) (bitAddr (pairWidth n d h) active))
  out := fun _ => exactAddr (pairWidth n d h+2) (psBlockWidth d h)
  pos := Nat.succ_pos _
  safe := by
    have he : psOrderWidth n d h ≤ pairWidth n d h + 2 :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact concat_safe (firstPair_safe _)
      (exact_safe ((blockAt_safe (seq_safe (psOrderWidth n d h))).weaken he)
        ((blockAt_safe (seq_at (psOrderWidth n d h) (psOrderWidth n d h))).weaken
          (Nat.le_add_right _ _)) (by unfold bitAddr; split <;> omega))
  ready := by
    rw [← Nat.add_assoc]
    exact fun _ _ => exact_before _ _

theorem equal_run (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i j : Fin n) (active : Bool) :
    ComputesBits (equal n d h active) (join (psOrderEntry c J K Z i) (psOrderEntry c J K Z j))
      (positiveBool (active && decide ((RefineInput.sorted (psOrderSites c J) K L i).1 =
        (RefineInput.sorted (psOrderSites c J) K L j).1))) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end
