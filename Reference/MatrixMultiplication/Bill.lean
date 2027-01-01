import Reference.Uniformity.RefineSlotPrefix
import Reference.Uniformity.PositiveScanIter
import Reference.Uniformity.RefineSlotCircuit
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.PositiveElementaryArgsPorts
import Reference.MatrixMultiplication.Cost

-- Main Shear Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate count of the padded matrix multiplier -/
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

def layer (d m w k : ℕ) := (linearFee d w*m + 4*(m*w))*k

theorem passes_count (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w) :
    (passes hR hv a b c k hw).count =
      2*layer (v^2) (R^k) w k + (atom .times hw).count*(R^k) + layer R (R^k) w k := by sorry

theorem scaled_count (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (scaledMap hR hv a b c k hn hp hw).count =
      4*(R^k) + (2*layer (v^2) (R^k) w k + (atom .times hw).count*(R^k) +
        layer R (R^k) w k) := by sorry

theorem restore_count (D : Divisor d) (k : ℕ) (hp : 0<p) :
    (restore D k hp).count = 2 + (atom .times (work_pos d k hp)).count := by sorry

theorem layer_mono (hd : d≤R) (m w k : ℕ) : layer d m w k ≤ layer R m w k := by sorry

theorem charge (h : n^2≤M) (hr : v^2≤R) (hm : t≤26*(w+1)^2) (k : ℕ) :
    4*M + (2*layer (v^2) M w k + t*M + layer R M w k) + (2+t)*n*n ≤
      M * (1000*(R+1)*(w+1)^2*(k+1)) := by sorry

theorem Scheme.charge (S : Scheme) (hn : 0<n) (hp : 0<p) :
    (S.low hn hp).count ≤ S.volume n *
      (1000*(S.R+1)*(S.width n p+1)^2*(S.depth n+1)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Cursor TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing the traversal cursor independently of the number of sites -/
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
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

open CFourKernel (rank)
open CBuildScan (position)
theorem input_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => widthIn (f q) (g q)) := by sorry

theorem stateIn_print (hf : Fast f) : BinaryPrinted (fun q => stateIn (f q)) := by sorry

theorem rank_fast (hf : Fast f) (hg : Fast g) (b : Bool) :
    Fast (fun q => if b then g q else f q-1-g q) := by sorry

theorem position_fast (hf : Fast f) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    Fast (fun q => (CBuildScan.position b (positiveClamp (hm q) (h q))).val) := by sorry

theorem cursor_print (hf : Fast f) (hg : Fast g) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => cursor (hm q) (g q) b (h q)) := by sorry

theorem iteration_print (hf : Fast f) (hg : Fast g) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => iteration (hm q) (g q) b (h q)) := by sorry

theorem rate_fast (hf : Fast f) (b : Bool) : Fast (fun q => rate (f q) b) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual backwards matrix sweep, with one program per site and no recomputation -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

def psBackwardMap (hm : 0<m) (hr : 0<r) (w : ℕ) :
    BinaryMap (m*psDataWidth r w) (m*psSiteWidth r w) where
  count := 2+psBackFee m r w
  rows := concatAt 2 firstPair (psBackRows m r w)
  out := interleave (psSiteWidth r w) (psBackOut m r w)
  pos := Nat.mul_pos hm ((pmWidth_pos hr w).trans_le (Nat.le_add_right ..))
  safe := concat_safe (firstPair_safe _) (psBackRows_safe _ _ _)
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (psBackOut_safe _ _ _)

theorem psBackwardMap_run (hm : 0<m) (hr : 0<r) (Q : psBand m r w) :
    ComputesBits (psBackwardMap hm hr w) (psDeck Q) (psSites Q) := by sorry

theorem psBackwardMap_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hm : ∀ q, 0<l q) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psBackwardMap (hm q) (hr q) (e q)) := by sorry

theorem psBackwardMap_bound (hm : 0<m) (hr : 0<r) (w : ℕ) :
    (psBackwardMap hm hr w).count ≤ 170000000*m*(r+w+1)^8 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two comparison matrices and one output pass -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

variable {H L R C : DataBank}

def stripFirst (z : ℕ) (H : DataBank) (j i : ℕ) :=
  rfFields (H i) (fixedWord z j) (fixedWord z j)

def stripSecond (U L : DataBank) (j i : ℕ) := rfFields (U i) (L i) (L j)

def stripThird (z n : ℕ) (U V R C : DataBank) (j : ℕ) :=
  stripFields (U j) (V j) (R j) (C j) (fixedWord z n)

def stripMidBase (N n w : ℕ) := N+stripMatrixFee n w stripHit
def stripFinal (N n w : ℕ) := stripMidBase N n w+stripMatrixFee n w stripEarlier
def stripUsedBank (N z n w : ℕ) := stripMatrixPort N z n w stripHit
def stripLessBank (N z n w : ℕ) := stripMatrixPort (stripMidBase N n w) z n w stripEarlier
def stripLast (N z n w : ℕ) (R C : DataBank) :=
  stripThird z n (stripUsedBank N z n w) (stripLessBank N z n w) R C

def stripPlanFee (n w : ℕ) :=
  stripMatrixFee n w stripHit + (stripMatrixFee n w stripEarlier + eUnit w stripWrite*n)

def stripPlan (N z n w : ℕ) (H L R C : DataBank) :=
  concatAt (stripMatrixFee n w stripHit) (stripMatrixRows N z n w stripHit (stripFirst z H))
    (concatAt (stripMatrixFee n w stripEarlier)
      (stripMatrixRows (stripMidBase N n w) z n w stripEarlier
        (stripSecond (stripUsedBank N z n w) L))
      (eRows (stripFinal N n w) z w stripWrite (stripLast N z n w R C)))

def stripPlanOut (N z n w s : ℕ) (R C : DataBank) :=
  interleave s (eItem (stripFinal N n w) z w stripWrite (stripLast N z n w R C))

theorem stripPlan_bounds (N n w : ℕ) : N≤stripMidBase N n w ∧ stripMidBase N n w≤stripFinal N n w := by sorry

theorem stripLast_before (hz : z+2≤N) (hr : Available N n w R) (hc : Available N n w C) :
    ∀ i<n, ∀ x, Accepts (stripFinal N n w) w (stripLast N z n w R C i x) := by sorry

theorem stripPlan_before (hz : z+2≤N) (hs : s≤w)
    (hr : Available N n w R) (hc : Available N n w C) :
    Accepts (N+stripPlanFee n w) (n*s) (stripPlanOut N z n w s R C) := by sorry

theorem stripPlan_safe (hz : z+2≤N) (hw : 0<w) (hh : Available N n w H)
    (hl : Available N n w L) (hr : Available N n w R) (hc : Available N n w C) :
    Live N (stripPlanFee n w) (stripPlan N z n w H L R C) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Near-linear gate and width bounds for terminal refinement conversion -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open RoutingRecord (Word)
open LabelConversion (Updates Queries Packed Tableau)
open BitCircuit (width code)
open NandCompiler (ket join zeros)
open Tableaux (Shape SSYT SYT Cell)
open SchurCode (rowMajor)
open scoped Classical
variable {n m N k t u w z i j d a b c : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S R : ℕ → DataBank}

theorem rtBits_le (n : ℕ) : SmallValid.bits n ≤ bits n := by sorry

theorem rtCost_le (hn : 0<n) (hd : bits n+1≤w)
    (ha : a+b≤bits n+rawStride n) :
    rtCost n a b ≤ 1302*n*w^3 := by sorry

theorem rtLen_le (hn : 0<n) (hd : bits d+bits n+1≤w) (ha : a≤2*w) :
    rtLen (compactCellsSize n d) n a ≤ 5*n*w^3 := by sorry

theorem rfTerminal_bound (hn : 0<n) (d : ℕ) :
    (rfTerminal n d).length ≤ 32000*n*(bits d+bits n+1)^3 ∧
    rfTerminalWidth n d ≤ 32000*n*(bits d+bits n+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation including all reflections and amplification rounds -/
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

def rfLoad (n a p : ℕ) := sampleWidth (rfControl n a p) a p
def rfSampleRoom (n a p : ℕ) :=
  rfLoad n a p + (2+(2+rfTestPrice n (rfPrecision a p)+3)) + rfLoad n a p
def rfSignalRoom (n a p : ℕ) := rfSampleRoom n a p + (2*a+1)
abbrev rfTagWidth (n a p : ℕ) := rfControl n a p + a
def rfChannelRoom (n a p : ℕ) :=
  rfSignalRoom n a p + (1+vacuumWork (rfTagWidth n a p) (rfSignalRoom n a p))

theorem rfKickBound (n a p : ℕ) :
    kickRoom (rfTest n a p) ≤ rfSampleRoom n a p := by sorry

theorem rfMirrorBound (n a p : ℕ) :
    mirrorBound (rfControl n a p) a p (rfSampleRoom n a p) := by sorry

theorem rfTagBound (n a p : ℕ) : rfTagWidth n a p < rfSignalRoom n a p := by sorry

theorem rfChannelTag (n a p : ℕ) : rfTagWidth n a p ≤ rfChannelRoom n a p := by sorry

def rfSignal (n a p : ℕ) : Circuit (rfSignalRoom n a p) :=
  rfCalibrated (rfKickBound n a p) (rfMirrorBound _ _ _)

def rfChannel (n a p : ℕ) : Circuit (rfChannelRoom n a p) :=
  let t := vacuumTest (rfTagBound n a p)
  boost (rfSignal n a p) t t (2^a)

theorem rfSampleRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfSampleRoom (n' q) (a' q) (p' q)) := by sorry

theorem rfSignalRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfSignalRoom (n' q) (a' q) (p' q)) := by sorry

theorem rfTagWidth_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfTagWidth (n' q) (a' q) (p' q)) := by sorry

theorem rfChannelRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfChannelRoom (n' q) (a' q) (p' q)) := by sorry

theorem rfSignal_print (hn : Fast n') (ha : Small a') (hp : Fast p') :
    Uniform parameters (fun q => rfSignalRoom (n' q) (a' q) (p' q))
      (fun q => rfSignal (n' q) (a' q) (p' q)) := by sorry

theorem rfChannel_print (hn : Fast n') (ha : Small a') (hp : Fast p') :
    Uniform parameters (fun q => rfChannelRoom (n' q) (a' q) (p' q))
      (fun q => rfChannel (n' q) (a' q) (p' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parallel symbol pairing on arbitrary nonempty lengths -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

def mbJoined (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) : Bits (mbOutput l a) :=
  code (Packed.mk (TensorBundle.put u y))

def mbJoinAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  let left := (positiveAt (mbLetter_pos ha) hl i).comp
    (BinaryMap.fst (Nat.mul_pos hl (mbLetter_pos ha)) (digitLength l (a+1)))
  let right := (positiveAt (mbTag_pos ha) hl i).comp
    (BinaryMap.snd (digitLength l a) (Nat.mul_pos hl (mbTag_pos ha)))
  (mbJoin ha).comp (left.pair right)

def mbLetterAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  (mbLetter ha).comp (positiveAt (mbSymbol_pos ha) hl i)
def mbTagAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  (mbTag ha).comp (positiveAt (mbSymbol_pos ha) hl i)

theorem mbJoinAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbJoinAt hl ha i).count≤(mbJoin ha).count := by sorry

theorem mbLetterAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbLetterAt hl ha i).count≤(mbLetter ha).count := by sorry

theorem mbTagAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbTagAt hl ha i).count≤(mbTag ha).count := by sorry

def mbZip (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInput l a) (mbOutput l a) :=
  BinaryMap.tab (mbJoinAt hl ha) (mbJoin ha).count (mbJoinAt_count hl ha) hl
def mbUnzip (hl : 0<l) (ha : 2≤a) : BinaryMap (mbOutput l a) (mbInput l a) :=
  (BinaryMap.tab (mbLetterAt hl ha) (mbLetter ha).count (mbLetterAt_count hl ha) hl).pair
    (BinaryMap.tab (mbTagAt hl ha) (mbTag ha).count (mbTagAt_count hl ha) hl)

theorem mbZip_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbZip hl ha) (mbRow y u) (mbJoined y u) := by sorry

theorem mbUnzip_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbUnzip hl ha) (mbJoined y u) (mbRow y u) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End Printed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary generator for encoding, application, and adjoint decoding -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainShear (Family)
open MainHorner (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem sweep_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => sweep F (hn z) (h₁ z) (hk z) (l z) (J z)) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform multiplication over binary words for every exponent strictly above omega -/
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

abbrev clock (n p : ℕ) := p+Nat.clog 2 n+1

theorem Scheme.rate (S : Scheme) (hn : 0<n) (hp : 0<p) :
    (S.low hn hp).count ≤ S.volume n *
      ((1000*(S.R+1)*(S.d+1)^2)*(clock n p)^6) := by sorry

theorem arithmetic_zero (v R k : ℕ) :
    Rank.arithmetic v R 0 k = R^k := by sorry

theorem uniform_product (hτ : Rank.omega < τ) : Nonempty (Family τ) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One shared fold with all intermediate records retained in site order -/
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
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

def seed (m L : ℕ) := positiveZeros (widthIn m L) (half_pos L)
def walk (hm : 0<m) (L : ℕ) (b : Bool) :=
  (seed m L).fold (iteration hm L b) (rate L b) m (fun i => (iteration_count hm L b i).le)
def stage (m : ℕ) (b : Bool) (i : ℕ) := (if b then i else m-1-i)+1
def stageBank (m L : ℕ) (b : Bool) (i : ℕ) := (seed m L).foldOut (rate L b) (stage m b i)
def sweepFee (m L : ℕ) (b : Bool) := 2+BinaryMap.foldFee (rate L b) (positiveHalfWidth L)*m

theorem stage_at (b : Bool) (i : Fin m) :
    stage m b i.val = CFourKernel.rank b i+1 := by sorry

theorem stage_before (b : Bool) (hi : i<m) : stage m b i ≤ m := by sorry

theorem stageBank_ready (m L : ℕ) (b : Bool) :
    Available (widthIn m L+sweepFee m L b) m (positiveHalfWidth L) (stageBank m L b) := by sorry

def sweep (hm : 0<m) (L : ℕ) (b : Bool) : BinaryMap (widthIn m L) (m*positiveHalfWidth L) where
  count := sweepFee m L b
  rows := (walk hm L b).rows
  out := interleave (positiveHalfWidth L) (stageBank m L b)
  pos := Nat.mul_pos hm (half_pos L)
  safe := (walk hm L b).safe
  ready := interleave_safe (stageBank_ready _ _ _)

def sweepBits (x : RawInput m L) (b : Bool) :=
  pack (fun i => positiveHalfBits (positiveContexts x i b))

theorem sweep_run (hm : 0<m) (x : RawInput m L) (b : Bool) :
    ComputesBits (sweep hm L b) (positiveInputBits x) (sweepBits x b) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading the remaining strip from either physical prefix -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

variable {H L R C : DataBank} {A D : ℕ → ℕ}

theorem stripFirst_run (hz : FixedPair v z) (hw : 0<w) (hn : n<2^(w-1))
    (hx : ∀ i<n, stripPast n k X i ≤ n)
    (hh : stripStores v n w H (stripPast n k X))
    (hr : Runs N (stripMatrixFee n w stripHit)
      (stripMatrixRows N z n w stripHit (stripFirst z H)) v) :
    stripStores v n w (stripUsedBank N z n w) (stripUsed n k X) := by sorry

theorem stripSecond_run (hz : FixedPair v z) (hw : 0<w) (hn : n<2^(w-1))
    (ha : ∀ i<n, A i ≤ n) (hd : ∀ i<n, D i < 2^(w-1))
    (hu : stripStores v n w (stripUsedBank N z n w) A) (hl : stripStores v n w L D)
    (hr : Runs (stripMidBase N n w) (stripMatrixFee n w stripEarlier)
      (stripMatrixRows (stripMidBase N n w) z n w stripEarlier
        (stripSecond (stripUsedBank N z n w) L)) v) :
    stripStores v n w (stripLessBank N z n w) (stripLess n A D) := by sorry

theorem stripPlan_run (hT : Refines G T) (ht : l.val ≤ t) (hz : FixedPair v z) (hw : 0<w)
    (hn : n<2^(w-1)) (hd : d<2^(w-1)) (hs : s≤w)
    (hh : stripStores v n w H (stripPast n l.val (rfHistory t T)))
    (hl : stripStores v n w L (stripDigit G))
    (hr : stripStores v n w R (stripRow μ)) (hc : stripStores v n w C (stripCol μ))
    (hu : Runs N (stripPlanFee n w) (stripPlan N z n w H L R C) v) :
    Reads v (stripPlanOut N z n w s R C) (rfWord n s (rfTape (StripLaw.pool G T l))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Carrying the preparation with coherent spectator registers and the same error -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

theorem rfBeside_ok (hc : R.Implements C η) (a : ℕ) :
    (R.beside a).Implements (carry a C) η := by sorry

variable {α : Type} [Fintype α]

theorem rfLiftBeside {x : Bits m} {y : α → Bits m} (p : Bits a) (f : α → ℂ)
    (hn : m≤N) (hw : a+N≤w)
    (h : R.step (basisPad N x) (∑ i, f i • basisPad N (y i))) :
    ((R.beside a).lift hw).step (basisPad w (join p x))
      (∑ i, f i • basisPad w (join p (y i))) := by sorry

theorem rfCarry_run {x : Bits m} {y : Bits k} (p : Bits a)
    (hx : m≤N) (hy : k≤N) (hw : a+N≤w)
    (h : run C (basisPad N x) = basisPad N y) :
    run (widen hw (carry a C)) (basisPad w (join p x)) = basisPad w (join p y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Expect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The signed threshold average has only one nonzero column -/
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

theorem rfWeight_sum (hv : StripColumn n a V) (i j : Fin (2^a)) (p : ℕ) :
    ∑ t : Fin (2^p), ∑ f : Bool, rfWeight (rfKey n a p V) j i t f =
      if j=0 then (rfMean V n a p i.val : ℂ) * ((2:ℂ)^p*2) else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Pair Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform production of all paired symbols in parallel -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

theorem mbJoinAt_print (hf : Fast f) (hg : Fast g) (hk : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbJoinAt (hl i) (ha i) (h i)) := by sorry

theorem mbZip_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbZip (hl i) (ha i)) := by sorry

theorem mbUnzip_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbUnzip (hl i) (ha i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The scalar register is exactly the one by one complex shear register. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}
open MainHorner
open NandCompiler (join ket)
open BitCircuit (code)
open CountGate (lift expand)
open ShearGatesWords (Block)
open MainShear (table)

theorem pair_pos (h : 0<q) : 0<q+q := by sorry

theorem data_pos (h : 0<q) : 0<CountGate.size q := by sorry

theorem q_fast (hf : Fast f) : Fast (fun i => CountGate.size (f i)) := by sorry

def singleton (h : 0<q) : BinaryMap q (MainShear.span 1 q) :=
  grid (by decide : 0<1) (fun _ _ => positiveId h) 0 (fun _ _ => le_rfl)
def inlet (h : 0<q) := duo h h (singleton h) (singleton h)
def liftMap (h : 0<q) := duo (pair_pos h) (pair_pos h) (inlet h) (inlet h)
def outlet (h : 0<q) :=
  duo (sp (by decide : 0<1) h) (sp (by decide : 0<1) h) (cell h 0 0) (cell h 0 0)
def dropMap (h : 0<q) := duo (sz (by decide : 0<1) h) (sz (by decide : 0<1) h) (outlet h) (outlet h)

theorem singleton_run (h : 0<q) (x : BitVec q) :
    ComputesBits (singleton h) (code x) (table (n:=1) (fun _ _ => x)) := by sorry

theorem inlet_run (h : 0<q) (x : CountGate.Word q) :
    ComputesBits (inlet h) (code x) (block (lift q x)) := by sorry

theorem outlet_run (h : 0<q) (x : Block 1 q) :
    ComputesBits (outlet h) (block x) (code ((lift q).symm x)) := by sorry

theorem lift_run (h : 0<q) (x : CountGate.Data q) :
    ComputesBits (liftMap h) (code x) (join (block (expand q x).1) (block (expand q x).2)) := by sorry

theorem drop_run (h : 0<q) (x : ShearGatesPhysical.Plane 1 q) :
    ComputesBits (dropMap h) (join (block x.1) (block x.2)) (code ((expand q).symm x)) := by sorry

end FourierSchur.MainReadout

end
end
