import Reference.Uniformity.PositiveScanIter
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.BranchLevelProduct
import Reference.SchurTransform.RefinementCircuit
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Hecke.InitialState

-- Small Uniform Chronology Refinement Sweep Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The compiled sweep returns the prescribed floor at every step -/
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

variable {B : ℕ → ℕ → ℕ}

theorem rfRows_run (hv : StripTape n V) (hz : FixedPair v z) (hw : StripWidth n b w)
    (hy : r≤2*n) (hB : ∀ j<n, Stores v (B j) (BitVec.ofNat w (V j)))
    (hY : Stores v Y (BitVec.ofNat w r)) (hr : Runs N (rfUnit w*n) (rfRows N z w b B Y) v) :
    Stores v (rfPort N z w b n) (BitVec.ofNat w (rfAcc V r b n)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Table TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generator for every block with varying size and indices -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

variable {i' j' : ℕ → ℕ}

namespace PositiveWeights
variable (B : PositiveWeights) (b₀ : PositiveBlock)

theorem entry_print (hl : Small l) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => B.entry b₀ (l q) (i' q) (j' q)) := by sorry

theorem row_print (hl : Small l) (hi : Fast i') :
    BinaryPrinted (fun q => B.row b₀ (l q) (i' q)) := by sorry

theorem matrix_print (hl : Small l) :
    BinaryPrinted (fun q => B.matrix b₀ (l q)) := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Complex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complex arithmetic on the two little-endian fixed-point fields. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def subC (p : ℕ) : BinaryMap (span p+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) (span p)
  let b := BinaryMap.snd (span p) (span_pos p)
  let l := realMap p
  let r := imagMap p
  let d := subMap p
  (d.comp ((l.comp a).pair (l.comp b))).pair (d.comp ((r.comp a).pair (r.comp b)))

def timesC (p : ℕ) : BinaryMap (span p+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) (span p)
  let b := BinaryMap.snd (span p) (span_pos p)
  let l := realMap p
  let r := imagMap p
  let d := wordMul p
  let ac := d.comp ((l.comp a).pair (l.comp b))
  let bd := d.comp ((r.comp a).pair (r.comp b))
  let ad := d.comp ((l.comp a).pair (r.comp b))
  let bc := d.comp ((r.comp a).pair (l.comp b))
  ((subMap p).comp (ac.pair bd)).pair ((addMap p).comp (ad.pair bc))

def starC (p : ℕ) : BinaryMap (span p) (span p) :=
  (realMap p).pair ((subMap p).comp ((constant (span p) p 0).pair (imagMap p)))

theorem subC_run (x y : C p) :
    ComputesBits (subC p) (join (code x) (code y)) (code (LinearOccupationError.csub x y)) := by sorry

theorem timesC_run (x y : C p) :
    ComputesBits (timesC p) (join (code x) (code y)) (code (cmul x y)) := by sorry

theorem starC_run (x : C p) :
    ComputesBits (starC p) (code x) (code (LinearOccupationError.starWord x)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Summand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selecting moment registers and multiplying by the reciprocal degree -/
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

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveFixed

def argPair (L : ℕ) : BinaryMap (evalWidth L) (doubleWidth L) :=
  (BinaryMap.fst (width_pos L) (tailWidth L)).pair
    ((BinaryMap.fst (width_pos L) (unitsWidth L)).comp
      (BinaryMap.snd (widthOf L) (tailWidth_pos L)))

def unitMap (L a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  (BinaryMap.entry (width_pos L) (CBuildFixed.index L a)).comp
    ((BinaryMap.snd (widthOf L) (unitsWidth_pos L)).comp
      (BinaryMap.snd (widthOf L) (tailWidth_pos L)))

theorem argPair_run (x : evalInput L) :
    ComputesBits (argPair L) (evalBits x) (join (code x.1) (code x.2.1)) := by sorry

theorem unitMap_run (x : evalInput L) (a : ℕ) :
    ComputesBits (unitMap L a) (evalBits x) (code (x.2.2 (CBuildFixed.index L a))) := by sorry

theorem argPair_print (hL : Small L') : WordPrinted (fun q => argPair (L' q)) := by sorry

theorem unitMap_print (hL : Small L') (ha : Fast A') :
    WordPrinted (fun q => unitMap (L' q) (A' q)) := by sorry

def summandMap (L k a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let m := (monoMap L (k+1) a).comp (argPair L)
  let r := constant (evalWidth L) L (quant (p L) (1/((k:ℝ)+1)))
  let u := (positiveMul L).comp ((unitMap L a).pair r)
  (positiveMul L).comp (m.pair u)

theorem summandMap_run (x : evalInput L) (k a : ℕ) :
    ComputesBits (summandMap L k a) (evalBits x) (code (summand L x k a)) := by sorry

theorem summandMap_print (hL : Small L') (hk : Small K') (ha : Small A') :
    WordPrinted (fun q => summandMap (L' q) (K' q) (A' q)) := by sorry

def summandFee (L : ℕ) := (0+monoFee L)+(0+2+(positiveMul L).count)+(positiveMul L).count

theorem summandMap_bound (hk : k < CFourNumeric.degree L) (a : ℕ) :
    (summandMap L k a).count ≤ summandFee L := by sorry

theorem summandFee_cost : IsPolynomial summandFee := by sorry

theorem summandFee_fast (hL : Small L') : Fast (fun q => summandFee (L' q)) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Shear Atom
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform arithmetic on arbitrary nonempty binary words -/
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

def atom (op : WordOp) (hw : 0<w) : BinaryMap (w+w) w where
  count := 2 + wordOpFee op w
  rows := concatAt 2 firstPair (wordOpRows op (w+w+2) (w+w) w id (fun i => w+i))
  out := wordOpPort op (w+w+2) (w+w) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (wordOp_safe op hw le_rfl
    (fun i hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
    ((seq_at w w).weaken (Nat.le_add_right ..)))
  ready := by rw [← Nat.add_assoc]; exact wordOp_before op w le_rfl

theorem atom_run (op : WordOp) (hw : 0<w) (x y : BitVec w) :
    ComputesBits (atom op hw) (join (code x) (code y)) (code (wordOpEval op x y)) := by sorry

theorem atom_print (op : WordOp) (hg : Fast g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => atom op (hw q)) := by sorry

theorem atom_bound (op : WordOp) (hw : 0<w) :
    (atom op hw).count ≤ 26*(w+1)^2 := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Widths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Register sizes and arithmetic for the two scan directions -/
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

abbrev tick (L : ℕ) := L+2
abbrev powers (L : ℕ) := positiveDegrees L*positivePowerWidth L
abbrev feed (L : ℕ) := positiveSiteWidth L + (1+positiveStateWidth L)
abbrev frame (L : ℕ) := positiveSiteWidth L+positiveStateWidth L
abbrev joinSize (L : ℕ) := positiveStateWidth L+positiveSiteWidth L

theorem tick_pos (L : ℕ) : 0<tick L := by sorry

theorem degree_pos (L : ℕ) : 0<positiveDegrees L := by sorry

theorem pow_pos (L : ℕ) : 0<positivePowerWidth L := by sorry

theorem codes_pos (L : ℕ) : 0<positiveCodes L := by sorry

theorem powers_pos (L : ℕ) : 0<powers L := by sorry

theorem site_pos (L : ℕ) : 0<positiveSiteWidth L := by sorry

theorem slot_pos (L : ℕ) : 0<positiveSlotWidth L := by sorry

theorem state_pos (L : ℕ) : 0<positiveStateWidth L := by sorry

theorem route_pos (L : ℕ) : 0<positiveRouteWidth L := by sorry

theorem half_pos (L : ℕ) : 0<positiveHalfWidth L := by sorry

theorem raw_pos (L : ℕ) : 0<positiveRawWidth L := by sorry

theorem frame_pos (L : ℕ) : 0<frame L := by sorry

theorem tick_fast (hf : Fast f) : Fast (fun q => tick (f q)) := by sorry

theorem degree_fast (hf : Fast f) : Fast (fun q => positiveDegrees (f q)) := by sorry

theorem pow_fast (hf : Fast f) : Fast (fun q => positivePowerWidth (f q)) := by sorry

theorem powers_fast (hf : Fast f) : Fast (fun q => powers (f q)) := by sorry

theorem site_fast (hf : Fast f) : Fast (fun q => positiveSiteWidth (f q)) := by sorry

theorem slot_fast (hf : Fast f) : Fast (fun q => positiveSlotWidth (f q)) := by sorry

theorem state_fast (hf : Fast f) : Fast (fun q => positiveStateWidth (f q)) := by sorry

theorem route_fast (hf : Fast f) : Fast (fun q => positiveRouteWidth (f q)) := by sorry

theorem frame_fast (hf : Fast f) : Fast (fun q => frame (f q)) := by sorry

theorem feed_fast (hf : Fast f) : Fast (fun q => feed (f q)) := by sorry

theorem half_fast (hf : Fast f) : Fast (fun q => positiveHalfWidth (f q)) := by sorry

theorem raw_fast (hf : Fast f) : Fast (fun q => positiveRawWidth (f q)) := by sorry

theorem context_fast (hf : Fast f) : Fast (fun q => positiveContextWidth (f q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Programs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # BinaryMap implementations on the precise right-associated register layout -/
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

def pmThreeWidth (r w : ℕ) := pmWidth r w+(pmWidth r w+pmWidth r w)
def pmFourWidth (r w : ℕ) := pmWidth r w+pmThreeWidth r w
noncomputable def pmBase (r w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pmBase r w i + pmWidth r w

def pmInput (r w i : ℕ) := pmPorts (pmBase r w i) r w

theorem pmBase_eq (r w i : ℕ) : pmBase r w i = i*pmWidth r w := by sorry

theorem pmInput_safe (hh : pmBase r w i + pmWidth r w ≤ n) :
    PMReady n r (2*w+4) (pmInput r w i) := by sorry

theorem pmThree_safe (hi : i<3) (r w : ℕ) :
    PMReady (pmThreeWidth r w+2) r (2*w+4) (pmInput r w i) := by sorry

theorem pmFour_safe (hi : i<4) (r w : ℕ) :
    PMReady (pmFourWidth r w+2) r (2*w+4) (pmInput r w i) := by sorry

def pmProduct (hr : 0<r) (w : ℕ) : BinaryMap (pmFourWidth r w) (pmWidth r w) where
  count := 2+pmCFee r w
  rows := concatAt 2 firstPair
    (pmCombine (pmFourWidth r w+2) (pmFourWidth r w) r w
      (pmInput r w 0) (pmInput r w 1) (pmInput r w 2) (pmInput r w 3))
  out := pmWrite r w (pmCBank (pmFourWidth r w+2) r w)
  pos := pmWidth_pos hr _
  safe := concat_safe (firstPair_safe _) (pmCombine_safe le_rfl
    (pmFour_safe (by decide) _ _) (pmFour_safe (by decide) _ _)
    (pmFour_safe (by decide) _ _) (pmFour_safe (by decide) _ _))
  ready := by
    rw [← Nat.add_assoc]
    exact pmWrite_safe (pmCombine_before _ _ _)

def pmFinish (w L : ℕ) (a b : Fin r) : BinaryMap (pmThreeWidth r w) (12*L+2) where
  count := 2+pmAFee r w L
  rows := concatAt 2 firstPair
    (pmAnswer (pmThreeWidth r w+2) (pmThreeWidth r w) r w L a.val b.val
      (pmInput r w 0) (pmInput r w 1) (pmInput r w 2))
  out := pmAWord (pmThreeWidth r w+2) r w L
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (pmAnswer_safe le_rfl
    (pmThree_safe (by decide) _ _) (pmThree_safe (by decide) _ _)
    (pmThree_safe (by decide) _ _) _ a b)
  ready := by
    rw [← Nat.add_assoc]
    exact pmAnswer_before _ _ _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sweep TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The sweep is printable with linear dependence on the number of cells -/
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

variable {l f e g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {B : ℕ → ℕ → ℕ → ℕ}

theorem rfUnit_fast (he : Fast e) : Fast (fun q => rfUnit (e q)) := by sorry

theorem rfBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => rfBase (l q) (e q) (i q)) := by sorry

theorem rfPart_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => rfPart (l q) (f q) (e q) (i q)) := by sorry

theorem rfPort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hi : Fast i) : TableBits (fun q => rfPort (l q) (f q) (e q) (g q) (i q)) := by sorry

theorem rfRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S) :
    TableRows (fun q => rfRows (l q) (f q) (e q) (g q) (B q) (S q)) := by sorry

def rfUnitCost := exprCap rfTop+exprCap rfBottom+1000000

theorem rfQuotient_bound (w : ℕ) : quotientFee w 0 ≤ 1000000*(w+1)^4 := by sorry

theorem rfUnit_bound (w : ℕ) : rfUnit w ≤ rfUnitCost*(w+1)^4 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retaining all five matrices in the sweep data layout -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

def positiveBandData (x : Fin m → Context L) :
    psBand m (positiveLanes L) (CTwoSystem.precision L) :=
  fun i => PositiveFixed.encoded (x i)

def positiveOracleBits (x : Context L) : Bits (positiveOracleWidth L) :=
  join (pmBits (PositiveFixed.encoded x).1) (pmFour (PositiveFixed.encoded x).2)

theorem positiveOracleBits_eq (x : Fin m → Context L) (i : Fin m) :
    positiveOracleBits (x i) = psData (positiveBandData x) i := by sorry

theorem positiveOracleWidth_fast (hl : Fast l) :
    Fast (fun q => positiveOracleWidth (l q)) := by sorry

theorem positiveOracleWidth_eq (L : ℕ) :
    positiveOracleWidth L = 5 * pmWidth (positiveLanes L) (CTwoSystem.precision L) := by sorry

namespace PositiveWeights
variable (B : PositiveWeights)

def oracle (L : ℕ) : BinaryMap (positiveContextWidth L) (positiveOracleWidth L) :=
  (B.matrix (.diagonal none) L).pair
    ((B.matrix (.diagonal (some false)) L).pair
      ((B.matrix (.diagonal (some true)) L).pair
        ((B.matrix (.edge true) L).pair (B.matrix (.edge false) L))))

theorem oracle_run (x : Context L) :
    ComputesBits (B.oracle L) (positiveContextBits x) (positiveOracleBits x) := by sorry

theorem oracle_print (hl : Small l) :
    BinaryPrinted (fun q => B.oracle (l q)) := by sorry

def fee (L : ℕ) := 5*((B.cap L+2)*positiveLanes L*positiveLanes L)

theorem oracle_count (L : ℕ) : (B.oracle L).count = B.fee L := by sorry

theorem fee_fast (hl : Small l) : Fast (fun q => B.fee (l q)) := by sorry

open ElementarySize (IsPolynomial const index)

theorem fee_poly : IsPolynomial B.fee := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Complex Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Address machines and exact resource polynomials for the complex arithmetic blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

theorem subC_print (hp : Small P) : WordPrinted (fun q => subC (P q)) := by sorry

theorem timesC_print (hp : Small P) : WordPrinted (fun q => timesC (P q)) := by sorry

theorem starC_print (hp : Small P) : WordPrinted (fun q => starC (P q)) := by sorry

theorem span_cost : IsPolynomial span := by sorry

theorem subC_cost : IsPolynomial (fun p => (subC p).count) := by sorry

theorem timesC_cost : IsPolynomial (fun p => (timesC p).count) := by sorry

theorem starC_cost : IsPolynomial (fun p => (starC p).count) := by sorry

theorem substitute {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun n => f (g n)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Rows of the triangular coefficient array -/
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

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveFixed

def rowCell (L k a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  if k < CFourNumeric.degree L then summandMap L k (min a (CFourNumeric.degree L))
  else constant (evalWidth L) L 0

def rowCellFee (L : ℕ) := 2+summandFee L

theorem rowCell_bound (L k a : ℕ) : (rowCell L k a).count ≤ rowCellFee L := by sorry

theorem rowCell_print (hL : Small L') (hk : Small K') (ha : Fast A') :
    WordPrinted (fun q => rowCell (L' q) (K' q) (A' q)) := by sorry

def rowMap (L k : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  sumMap (evalWidth_pos L) (rowCell L k) (rowCellFee L) (k+2) (rowCell_bound L k)

theorem rowMap_run (x : evalInput L) (hk : k < CFourNumeric.degree L) :
    ComputesBits (rowMap L k) (evalBits x)
      (code (∑ a ∈ Finset.range (k+2), summand L x k a)) := by sorry

theorem rowMap_print (hL : Small L') (hk : Small K') :
    WordPrinted (fun q => rowMap (L' q) (K' q)) := by sorry

def rowFee (L : ℕ) := sumCost L (rowCellFee L) (CFourNumeric.degree L+2)

theorem rowMap_bound (L k : ℕ) :
    (rowMap L (min k (CFourNumeric.degree L))).count ≤ rowFee L := by sorry

theorem rowFee_cost : IsPolynomial rowFee := by sorry

theorem rowFee_fast (hL : Small L') : Fast (fun q => rowFee (L' q)) := by sorry

def rowsMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  sumMap (evalWidth_pos L) (fun k => rowMap L (min k (CFourNumeric.degree L)))
    (rowFee L) (CFourNumeric.degree L) (rowMap_bound L)

theorem rowsMap_run (x : evalInput L) :
    ComputesBits (rowsMap L) (evalBits x)
      (code (∑ k ∈ Finset.range (CFourNumeric.degree L),
        ∑ a ∈ Finset.range (k+2), summand L x k a)) := by sorry

theorem rowsMap_print (hL : Small L') : WordPrinted (fun q => rowsMap (L' q)) := by sorry

theorem rowsMap_cost : IsPolynomial (fun L => (rowsMap L).count) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform row-major tables of word maps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform MainShear
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

abbrev size (n w : ℕ) := span n w + span n w
def block (x : Block n w) : Bits (size n w) := join (table x.1) (table x.2)

theorem sp (hn : 0<n) (hw : 0<w) : 0<span n w := by sorry

theorem sz (hn : 0<n) (hw : 0<w) : 0<size n w := by sorry

theorem sf (hf : Fast f) (hg : Fast g) : Fast (fun a => span (f a) (g a)) := by sorry

theorem zf (hf : Fast f) (hg : Fast g) : Fast (fun a => size (f a) (g a)) := by sorry

def cell (hw : 0<w) (i j : Fin n) : BinaryMap (span n w) w :=
  (BinaryMap.entry hw j).comp (BinaryMap.entry (Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) hw) i)

theorem cell_run (hw : 0<w) (i j : Fin n) (x : Words n w) :
    ComputesBits (cell hw i j) (table x) (code (x i j)) := by sorry

theorem cell_print (hf : Fast f) (hg : Fast g) (hw : ∀ a, 0<g a)
    {i j : ∀ a, Fin (f a)} (hi : Fast (fun a => (i a).val)) (hj : Fast (fun a => (j a).val)) :
    WordPrinted (fun a => cell (hw a) (i a) (j a)) := by sorry

def tab (hn : 0<n) (D : Fin n → BinaryMap m w) (k : ℕ) (hk : ∀ i, (D i).count ≤ k) :=
  BinaryMap.tab (fun i => D ⟨i%n,Nat.mod_lt i hn⟩) k (fun _ => hk _) hn

theorem tab_run {D : Fin n → BinaryMap m w} (hn : 0<n) (hk : ∀ i, (D i).count ≤ k)
    {x : Bits m} {Z : Fin n → Bits w} (hp : ∀ i, ComputesBits (D i) x (Z i)) :
    ComputesBits (tab hn D k hk) x (SchurCode.pack Z) := by sorry

theorem tab_print {D : ∀ a, Fin (f a) → BinaryMap (h a) (g a)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hk : ∀ a i, (D a i).count ≤ l a)
    (hp : ∀ {a : ℕ → ℕ} {i : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → WordPrinted (fun x => D (a x) (i x))) :
    WordPrinted (fun a => tab (hn a) (D a) (l a) (hk a)) := by sorry

def grid (hn : 0<n) (D : Fin n → Fin n → BinaryMap m w) (k : ℕ)
    (hk : ∀ i j, (D i j).count ≤ k) : BinaryMap m (span n w) :=
  tab hn (fun i => tab hn (D i) k (hk i)) (k*n) (fun _ => le_rfl)

theorem grid_run {D : Fin n → Fin n → BinaryMap m w} (hn : 0<n)
    (hk : ∀ i j, (D i j).count ≤ k) {x : Bits m} {Y : Words n w}
    (hp : ∀ i j, ComputesBits (D i j) x (code (Y i j))) :
    ComputesBits (grid hn D k hk) x (table Y) := by sorry

theorem grid_print {D : ∀ a, Fin (f a) → Fin (f a) → BinaryMap (h a) (g a)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hk : ∀ a i j, (D a i j).count ≤ l a)
    (hp : ∀ {a : ℕ → ℕ} {i j : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → Fast (fun x => (j x).val) → WordPrinted (fun x => D (a x) (i x) (j x))) :
    WordPrinted (fun a => grid (hn a) (D a) (l a) (hk a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform linear forms on a packed array of arbitrary size -/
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

abbrev Bank (m w : ℕ) := Fin m → BitVec w
def frame (X : Bank m w) : Bits (m*w) := pack (fun i => code (X i))
def clip (hm : 0<m) (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt _ hm⟩

@[simp] theorem clip_val (hm : 0<m) (i : Fin m) : clip hm i.val = i := by sorry

theorem dispatch {n : ℕ} {x : ℕ → Fin n} {α : Type} [Data α]
    (hx : Fast (fun q => (x q).val)) (D : Fin n → ℕ → α) (hd : ∀ i, Fast (D i)) :
    Fast (fun q => D (x q) q) := by sorry

theorem clip_fast (hf : Fast f) (he : Fast e) (hm : ∀ q, 0<f q) :
    Fast (fun q => (clip (hm q) (e q)).val) := by sorry

def residue (w : ℕ) (x : ℤ) := (BitVec.ofInt w x).toNat

theorem residue_fast (hg : Small g) (ha : Fast a) :
    Fast (fun q => residue (g q) (a q)) := by sorry

noncomputable def combine (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :
    List I → BinaryMap (m*w) w
  | [] => positiveConst _ hw 0
  | i::l =>
    let prod := (atom .times hw).comp
      ((positiveConst _ hw (residue w (a i))).pair (BinaryMap.entry hw (clip hm (s i))))
    (atom .plus hw).comp (prod.pair (combine hm hw a s l))

theorem combine_run (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (X : Bank m w) (l : List I) :
    ComputesBits (combine hm hw a s l) (frame X)
      (code ((l.map fun i => (a i : BitVec w) * X (clip hm (s i))).sum)) := by sorry

def lin [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :=
  combine hm hw a s Finset.univ.toList

theorem lin_run [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (X : Bank m w) :
    ComputesBits (lin hm hw a s) (frame X)
      (code (ModularProduct.linear a (fun i => X (clip hm (s i))))) := by sorry

theorem combine_print {A : ℕ → I → ℤ} {S : ℕ → I → ℕ}
    (hf : Fast f) (hg : Small g) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q)
    (ha : ∀ i, Fast (fun q => A q i)) (hs : ∀ i, Fast (fun q => S q i)) (l : List I) :
    BinaryPrinted (fun q => combine (hm q) (hw q) (A q) (S q) l) := by sorry

def linearFee (d w : ℕ) := 2 + d*(2+52*(w+1)^2)

theorem combine_bound (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (l : List I) :
    (combine hm hw a s l).count ≤ linearFee l.length w := by sorry

theorem lin_bound [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :
    (lin hm hw a s).count ≤ linearFee (Fintype.card I) w := by sorry

theorem linearFee_fast (d : ℕ) (hg : Fast g) :
    Fast (fun q => linearFee d (g q)) := by sorry

end FourierSchur.MainShear

end
end
