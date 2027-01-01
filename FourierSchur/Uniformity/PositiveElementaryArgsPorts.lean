import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.Uniformity.PositiveFixedAtoms
import FourierSchur.Uniformity.RefinementSweepRun
import FourierSchur.Uniformity.PositiveScanIter
import FourierSchur.Uniformity.CosetBack
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Uniformity.PositiveMatrixDifference

-- Small Uniform Chronology Positive Elementary Args Ports
section

/-! # Direction, tick, slot and moment projections from the two-sided context -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (join)
open BitCircuit (code)
open CBuildFixed (p Word evalInput)
open CBuildLists (Context)
open CBuildPower (evalArgs evalZero bottom offset units)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (ofNatWord)
open ElementarySize (IsPolynomial const)
open PositiveFixed
open SchurCode (pack)
open scoped Classical
variable {L : ℕ} {L' : ℕ → ℕ} {u' c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveArgs

def side (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (positiveHalfWidth L) :=
  if b then BinaryMap.snd (positiveHalfWidth L) (PS.half_pos L)
  else BinaryMap.fst (PS.half_pos L) (positiveHalfWidth L)

def lane (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (PS.frame L) :=
  (BinaryMap.fst (PS.frame_pos L) (positiveRouteWidth L)).comp (side L b)

def tick (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (PS.tick L) :=
  (BinaryMap.fst (PS.tick_pos L) (PS.powers L)).comp
    ((BinaryMap.fst (PS.site_pos L) (positiveStateWidth L)).comp (lane L b))

def slot (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) (positiveSlotWidth L) :=
  (BinaryMap.entry (PS.slot_pos L) (positiveIndex s)).comp
    ((BinaryMap.snd (positiveSiteWidth L) (PS.state_pos L)).comp (lane L b))

def coord (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) (PS.tick L) :=
  (BinaryMap.fst (PS.tick_pos L) (PS.powers L)).comp
    ((BinaryMap.snd 1 (PS.site_pos L)).comp (slot L b s))

def moment (L : ℕ) (b : Bool) (s : Code L) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (positivePowerWidth L) :=
  (BinaryMap.entry (PS.pow_pos L) a).comp
    ((BinaryMap.snd (PS.tick L) (PS.powers_pos L)).comp
      ((BinaryMap.snd 1 (PS.site_pos L)).comp (slot L b s)))

def active (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  (BinaryMap.fst (by decide : 0 < 1) (positiveSiteWidth L)).comp (slot L b s)

theorem side_run (x : Context L) (b : Bool) :
    ComputesBits (side L b) (positiveContextBits x) (positiveHalfBits (x b)) := by
  cases b
  · exact ComputesBits.fst (PS.half_pos L) _ _
  · exact ComputesBits.snd (PS.half_pos L) _ _

theorem lane_run (x : Context L) (b : Bool) :
    ComputesBits (lane L b) (positiveContextBits x)
      (join (positiveSiteBits (x b).1.1) (positiveStateBits (x b).1.2)) :=
  (ComputesBits.fst (PS.frame_pos L) _ _).comp (side_run x b)

theorem tick_run (x : Context L) (b : Bool) :
    ComputesBits (tick L b) (positiveContextBits x) (code (x b).1.1.1) :=
  (ComputesBits.fst (PS.tick_pos L) _ _).comp
    ((ComputesBits.fst (PS.site_pos L) _ _).comp (lane_run x b))

theorem slot_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (slot L b s) (positiveContextBits x) (positiveSlotBits ((x b).1.2 s)) := by
  have h := ComputesBits.entry (PS.slot_pos L) (positiveIndex s)
    (fun i => positiveSlotBits ((x b).1.2 (positiveCode i)))
  rw [positiveCode_index] at h
  exact h.comp ((ComputesBits.snd (PS.state_pos L) _ _).comp (lane_run x b))

theorem coord_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (coord L b s) (positiveContextBits x) (code ((x b).1.2 s).2.1) :=
  (ComputesBits.fst (PS.tick_pos L) _ _).comp
    ((ComputesBits.snd (PS.site_pos L) _ _).comp (slot_run x b s))

theorem moment_run (x : Context L) (b : Bool) (s : Code L) (a : Deg L) :
    ComputesBits (moment L b s a) (positiveContextBits x) (code (((x b).1.2 s).2.2 a)) :=
  (ComputesBits.entry (PS.pow_pos L) a (fun i => code (((x b).1.2 s).2.2 i))).comp
    ((ComputesBits.snd (PS.powers_pos L) _ _).comp
      ((ComputesBits.snd (PS.site_pos L) _ _).comp (slot_run x b s)))

theorem active_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (active L b s) (positiveContextBits x) (positiveBool ((x b).1.2 s).1) :=
  (ComputesBits.fst (by decide : 0 < 1) _ _).comp (slot_run x b s)

theorem side_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => side (L' q) (b' q)) := by
  have hv := PS.half_fast hL
  refine ⟨PS.context_fast hL,hv,?_⟩
  have he : Fast (fun q => decide (b' q = true)) := by simpa only [Bool.decide_eq_true] using hb
  exact BinaryPrinted.choose he (BinaryPrinted.snd hv (fun _ => PS.half_pos _))
    (BinaryPrinted.fst (fun _ => PS.half_pos _) _)

theorem lane_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => lane (L' q) (b' q)) :=
  (WordPrinted.fst (PS.frame_fast hL) (PS.route_fast hL) (fun _ => PS.frame_pos _)).comp
    (side_print hL hb)

theorem tick_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => tick (L' q) (b' q)) :=
  (WordPrinted.fst (PS.tick_fast hL) (PS.powers_fast hL) (fun _ => PS.tick_pos _)).comp
    ((WordPrinted.fst (PS.site_fast hL) (PS.state_fast hL) (fun _ => PS.site_pos _)).comp
      (lane_print hL hb))

theorem slot_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => slot (L' q) (b' q) (s' q)) :=
  (WordPrinted.entry (i:=fun q => positiveIndex (s' q)) (positiveCodes_fast hL)
    (PS.slot_fast hL) (fun _ => PS.slot_pos _) hs).comp
    ((WordPrinted.snd (PS.site_fast hL) (PS.state_fast hL) (fun _ => PS.state_pos _)).comp
      (lane_print hL hb))

theorem coord_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => coord (L' q) (b' q) (s' q)) :=
  (WordPrinted.fst (PS.tick_fast hL) (PS.powers_fast hL) (fun _ => PS.tick_pos _)).comp
    ((WordPrinted.snd (fast_const 1) (PS.site_fast hL) (fun _ => PS.site_pos _)).comp
      (slot_print hL hb hs))

theorem moment_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => moment (L' q) (b' q) (s' q) (a' q)) :=
  (WordPrinted.entry (i:=a') (PS.degree_fast hL) (PS.pow_fast hL) (fun _ => PS.pow_pos _) ha).comp
    ((WordPrinted.snd (PS.tick_fast hL) (PS.powers_fast hL) (fun _ => PS.powers_pos _)).comp
      ((WordPrinted.snd (fast_const 1) (PS.site_fast hL) (fun _ => PS.site_pos _)).comp
        (slot_print hL hb hs)))

theorem active_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => active (L' q) (b' q) (s' q)) :=
  (WordPrinted.fst (fast_const 1) (PS.site_fast hL) (fun _ => by decide)).comp
    (slot_print hL hb hs)

end PositiveArgs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Power
section

/-! # Uniform modular powering on occupied site coordinates -/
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

def tickMul (n : ℕ) (hw : 0<w) : BinaryMap (n+w) w where
  count := 2+mulFee w
  rows := concatAt 2 firstPair (mulRows (n+w+2) (n+w) w
    (positiveShift (n+w) n (fun i => 0+i) 0) (fun i => n+i))
  out := mulWord (n+w+2) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (mul_safe (by omega)
    (positiveShift_safe (by omega) ((seq_at 0 n).weaken (by omega)) 0 _)
    ((seq_at _ _).weaken (by omega)))
  ready := by rw [← Nat.add_assoc];exact mul_before _ _

theorem tickMul_run (x : BitVec n) (y : BitVec w) (hw : 0<w) :
    ComputesBits (tickMul n hw) (join (code x) (code y)) (code (BitVec.ofNat w x.toNat * y)) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  obtain ⟨hu,hv⟩ := concat_run (show Runs (n+w) (2+mulFee w) _ v from hr)
  have hz := firstPair_run hu
  have he := positiveShift_read hz (stores_code.mpr (reads_at ha)) 0 w
  rw [pow_zero,Nat.div_one] at he
  exact stores_code.mp (mul_run hz he (stores_code.mpr (reads_at hb)) hv)

theorem tickMul_print (hf : Fast f) (hg : Fast g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => tickMul (f q) (hw q)) := by
  have hn := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  have hz := nplus hn hu
  have hs : TableBits (fun q : ℕ => positiveShift (f q.unpair.1+g q.unpair.1)
      (f q.unpair.1) (fun i => 0+i) 0) := by
    intro i hi
    exact zeroHigh_fast (S:=fun _ x => 0+x) hz hn (fun {_} hr => nplus (fast_const 0) hr)
      (nplus (fast_const 0) hi)
  have ht : TableBits (fun (q : ℕ) i => f q.unpair.1+i) := fun {_} hi => nplus hn hi
  refine ⟨nplus (fast_const 2) (mulFee_fast hg),?_,mulWord_fast (nplus hz (fast_const 2)) hu⟩
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (mulRows_fast (nplus hz (fast_const 2)) hz hu hs ht) hi

def onePower (L : ℕ) := positiveConst (tick L) (pow_pos L) 1
def tickPower (L j : ℕ) :=
  positiveLoop (onePower L) (fun _ => tickMul (tick L) (pow_pos L)) j

theorem tickPower_run (x : Tick L) (j : ℕ) :
    ComputesBits (tickPower L j) (code x) (code (BitVec.ofNat (positivePowerWidth L) (x.toNat^j))) := by
  refine positiveLoop_run (u':=fun i => code (BitVec.ofNat (positivePowerWidth L) (x.toNat^i))) ?_ ?_ _
  · rw [pow_zero]
    exact positiveConst_run (code x) (pow_pos L) 1
  intro i _
  rw [pow_succ',BitVec.ofNat_mul]
  exact tickMul_run _ _ _

theorem tickPower_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => tickPower (f q) (g q)) := by
  apply positiveLoop_print (tick_fast hf) (pow_fast hf) hg
  · exact positiveConst_print (tick_fast hf) (fun _ => pow_pos _) (fast_const 1)
  intro a b ha _
  exact tickMul_print (tick_fast (hf.comp ha)) (pow_fast (hf.comp ha)) (fun _ => pow_pos _)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Correct
section

/-! # The exact CTwoRound kernel on the specified bit tapes -/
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

theorem pmProduct_run (hr : 0<r) (Q : CTwoRoundMatrix.Data (Fin r) w) :
    ComputesBits (pmProduct hr w) (pmFour Q)
      (pmBits ((CTwoRound.kernel (Fin r) w).product Q)) := by
  intro v hv hh
  obtain ⟨h₁,h₂⟩ := at_join.mp hv
  obtain ⟨h₃,h₄⟩ := at_join.mp h₂
  obtain ⟨h₅,h₆⟩ := at_join.mp h₄
  obtain ⟨ha,hb⟩ := concat_run hh
  exact pmWrite_read (pmCombine_run Q hr (firstPair_run ha) (pmPorts_read h₁) (pmPorts_read h₃)
    (pmPorts_read h₅) (pmPorts_read h₆) hb)

theorem pmFinish_run (w L : ℕ) (a b : Fin r) (Q : CTwoRoundMatrix.Last (Fin r) w) :
    ComputesBits (pmFinish w L a b) (pmThree Q)
      (code ((CTwoRound.kernel (Fin r) w).finish L a b Q)) := by
  intro v hv hh
  obtain ⟨h₁,h₂⟩ := at_join.mp hv
  obtain ⟨h₃,h₄⟩ := at_join.mp h₂
  obtain ⟨ha,hb⟩ := concat_run hh
  exact stores_code.mp (pmAnswer_run Q L a b (firstPair_run ha)
    (pmPorts_read h₁) (pmPorts_read h₃) (pmPorts_read h₄) hb)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Lookup
section

/-! # Two scans for the selected content and the number of surviving cells -/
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

def rfLook : WordExpr RfArg := eEq (.var .probe) (.var .prior) * .var .value
def rfPop : WordExpr RfArg := eLess 0 (.var .value)
def rfSelect (V : ℕ → ℕ) (i j : ℕ) : ℤ := if i=j then (V j:ℤ) else 0
def rfCell (V : ℕ → ℕ) (j : ℕ) : ℤ := if V j=0 then 0 else 1

theorem rfSelect_sum (hv : StripColumn n a V) (i : ℕ) :
    ∑ j ∈ Finset.range n,rfSelect V i j = (V i:ℤ) := by
  simp only [rfSelect,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  next h =>
    rw [hv.outside i (Nat.le_of_not_lt h),Int.natCast_zero]

theorem rfCell_sum (V : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n,rfCell V j = (rfCount V n:ℤ) := by
  simp [rfCell,rfCount,apply_ite Nat.cast]

theorem rfLook_value (hw : 0<w) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprVal (rfInputs (V j) i j w) rfLook (rfSelect V i j) := by
  let U := rfInputs (V j) i j w
  have hv : ExprVal U (.var .value) (V j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hp : ExprVal U (.var .probe) (i:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hm : ExprVal U (.var .prior) (j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have he := eMul (eNat_eq hw hp hm hi hj) hv
  unfold rfLook rfSelect
  convert he using 1
  split <;> simp

theorem rfPop_value (hw : 0<w) (i : ℕ) (hx : V j<2^(w-1)) :
    ExprVal (rfInputs (V j) i j w) rfPop (rfCell V j) := by
  let U := rfInputs (V j) i j w
  have hv : ExprVal U (.var .value) (V j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have he := eNat_lt (I:=0) hw (eZero U) hv (by positivity) hx
  unfold rfPop rfCell
  unfold ExprFlag at he
  convert he using 1
  split_ifs <;> omega

variable {B : ℕ → ℕ → ℕ}
def rfRead (z : ℕ) (B : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (j : ℕ) :=
  rfFields (B j) Y (fixedWord z j)

theorem rfRead_safe (hz : z+2≤N) (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    ∀ j<n, ∀ u, Accepts N w (rfRead z B Y j u) := by
  intro j hj u
  cases u
  · exact hB j hj
  · exact hY
  · exact (fixedWord_safe _ _ _).weaken hz

theorem rfRead_values (hz : FixedPair v z)
    (hB : ∀ j<n, Stores v (B j) (BitVec.ofNat w (V j))) (hY : Stores v Y (BitVec.ofNat w i)) :
    ∀ j<n, ∀ u, Stores v (rfRead z B Y j u) (rfInputs (V j) i j w u) := by
  intro j hj u
  cases u
  · exact hB j hj
  · exact hY
  · exact const_stores hz _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Deck
section

/-! # Uniform preparation of the complete array of site matrices -/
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

theorem poContext_pos (L : ℕ) : 0 < positiveContextWidth L := by
  unfold positiveContextWidth positiveHalfWidth positiveSiteWidth
  omega

def poClip (hm : 0<m) (i : ℕ) : Fin m := ⟨min i (m-1),by omega⟩

theorem poClip_val (hm : 0<m) (i : Fin m) : poClip hm i.val = i :=
  Fin.ext (Nat.min_eq_left (by omega))

theorem poClip_fast (hf : Fast f) (he : Fast e) (hm : ∀ q, 0<f q) :
    Fast (fun q => (poClip (hm q) (e q)).val) :=
  min_binary he (nat_sub.comp (hf.pair (fast_const 1)))

namespace PositiveWeights
variable (B : PositiveWeights)

def pick (hm : 0<m) (L i : ℕ) : BinaryMap (m*positiveContextWidth L) (positiveOracleWidth L) :=
  (B.oracle L).comp (BinaryMap.entry (poContext_pos L) (poClip hm i))

theorem pick_count (hm : 0<m) (L i : ℕ) : (B.pick hm L i).count = B.fee L := by
  change 0+(B.oracle L).count = _
  rw [zero_add,B.oracle_count]

def deck (hm : 0<m) (L : ℕ) :
    BinaryMap (m*positiveContextWidth L) (m*positiveOracleWidth L) :=
  BinaryMap.tab (B.pick hm L) (B.fee L) (fun i => (B.pick_count hm L i).le) hm

theorem deck_count (hm : 0<m) (L : ℕ) : (B.deck hm L).count = B.fee L*m := rfl

theorem pick_run (hm : 0<m) (x : Fin m → Context L) (i : Fin m) :
    ComputesBits (B.pick hm L i.val) (positiveContextsBits x)
      (psData (positiveBandData x) i) := by
  unfold pick
  rw [poClip_val]
  exact (B.oracle_run (x i)).comp (ComputesBits.entry (poContext_pos L) i (fun j => positiveContextBits (x j)))

theorem deck_run (hm : 0<m) (x : Fin m → Context L) :
    ComputesBits (B.deck hm L) (positiveContextsBits x) (psDeck (positiveBandData x)) :=
  ComputesBits.tab (fun i => (B.pick_count hm L i).le) hm (B.pick_run hm x)

theorem pick_print (hf : Fast f) (hl : Small l) (he : Fast e) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => B.pick (hm q) (l q) (e q)) := by
  have ht := poContextWidth_fast hl.binary
  exact (B.oracle_print hl).comp
    (BinaryPrinted.entry (fun _ => poContext_pos _) ht (poClip_fast hf he hm)) (nprod hf ht) ht

theorem deck_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => B.deck (hm q) (l q)) :=
  BinaryPrinted.tab (D:=fun q => B.pick (hm q) (l q))
    (nprod hf (poContextWidth_fast hl.binary)) (positiveOracleWidth_fast hl.binary)
    (B.fee_fast hl) hf (fun q i => (B.pick_count (hm q) (l q) i).le) hm
    (B.pick_print (hf.comp TMPair.unpair.fst) (hl.comp TMPair.unpair.fst) TMPair.unpair.snd
      (fun q => hm q.unpair.1))

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Step
section

/-! One step of the exponentiation ladder, reading the exponent from most to least significant bit. -/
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

theorem bit_room (p b i : ℕ) : span p + (b-1-i) + 1 ≤ span p + b + span p := by
  have := span_pos p
  omega

def bit (p b i : ℕ) : BinaryMap (span p+b+span p) 1 :=
  BinaryMap.slice (Nat.succ_pos 0) _ (bit_room p b i)

theorem bit_run (x y : C p) (u : BitVec b) (hi : i<b) :
    ComputesBits (bit p b i) (join (join (code x) (code u)) (code y))
      (positiveBool (u.getLsbD (b-1-i))) := by
  intro v hx _ j
  have h := (at_join.mp (at_join.mp hx).1).2
  rw [Nat.zero_add] at h
  have hj : j.val = 0 := by omega
  change v (span p+(b-1-i)+j.val) = _
  rw [hj,Nat.add_zero]
  exact h ⟨b-1-i,by omega⟩

def advance (p b i : ℕ) : BinaryMap (span p+b+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) b
  let f := BinaryMap.fst (Nat.add_pos_left (span_pos p) b) (span p)
  let x := a.comp f
  let y := BinaryMap.snd (span p+b) (span_pos p)
  let yy := (timesC p).comp (y.pair y)
  let yyx := (timesC p).comp (yy.pair x)
  (positiveMux (span_pos p)).comp ((bit p b i).pair (yyx.pair yy))

theorem advance_run (x y : C p) (u : BitVec b) (hi : i<b) :
    ComputesBits (advance p b i) (join (join (code x) (code u)) (code y))
      (code (ElementaryPower.step x y (u.getLsbD (b-1-i)))) := by
  have hx := (ComputesBits.fst (span_pos p) (code x) (code u)).comp
    (ComputesBits.fst (Nat.add_pos_left (span_pos p) b) (join (code x) (code u)) (code y))
  have hy := ComputesBits.snd (span_pos p) (join (code x) (code u)) (code y)
  have hyy := (timesC_run y y).comp (hy.pair hy)
  have ht := (timesC_run (cmul y y) x).comp (hyy.pair hx)
  have hr := (positiveMux_run (span_pos p) (u.getLsbD (b-1-i))
    (code (cmul (cmul y y) x)) (code (cmul y y))).comp ((bit_run x y u hi).pair (ht.pair hyy))
  rw [ElementaryPower.step,apply_ite BitCircuit.code]
  exact hr

def advanceFee (p : ℕ) :=
  let a := (timesC p).count
  0 + ((0+a+0+a)+(0+a)) + 4*span p

theorem advance_count (p b i : ℕ) : (advance p b i).count = advanceFee p := rfl

theorem advance_cost : IsPolynomial advanceFee := by
  have h := (const 0).add timesC_cost
  exact ((const 0).add (((h.add (const 0)).add timesC_cost).add h)).add ((const 4).mul span_cost)

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Eval
section

/-! # Fixed-point evaluation of a single bucket -/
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

def logMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let d := (BinaryMap.snd (widthOf L) (width_pos L)).comp (argPair L)
  (positiveLogMap L).comp d

theorem logMap_run (x : evalInput L) :
    ComputesBits (logMap L) (evalBits x) (code (positiveLogWord L x.2.1)) :=
  (positiveLogMap_run L x.2.1).comp
    ((ComputesBits.snd (width_pos L) (code x.1) (code x.2.1)).comp (argPair_run x))

theorem logMap_print (hL : Small L') : WordPrinted (fun q => logMap (L' q)) := by
  have hw := (width_small hL).binary
  have hl : WordPrinted (fun q => positiveLogMap (L' q)) := ⟨hw,hw,positiveLogMap_print hL⟩
  exact hl.comp ((WordPrinted.snd hw hw (fun _ => width_pos _)).comp (argPair_print hL))

def evalMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let u := (positiveMul L).comp ((logMap L).pair (unitMap L 0))
  (subMap L).comp (u.pair (rowsMap L))

theorem evalMap_run (x : evalInput L) :
    ComputesBits (evalMap L) (evalBits x) (code (evaluate L x)) := by
  have hu := (positiveMul_run L _ _).comp ((logMap_run x).pair (unitMap_run x 0))
  exact (subMap_run _ _).comp (hu.pair (rowsMap_run x))

theorem evalMap_print (hL : Small L') : WordPrinted (fun q => evalMap (L' q)) := by
  have hu := (mul_print hL).comp ((logMap_print hL).pair (unitMap_print hL (fast_const 0)))
  exact (subMap_print hL).comp (hu.pair (rowsMap_print hL))

theorem evalMap_cost : IsPolynomial (fun L => (evalMap L).count) := by
  have h := const 0
  have hl : IsPolynomial (fun L => (logMap L).count) := h.add positiveLogMap_cost
  have hu := (hl.add h).add positiveMul_cost
  exact (hu.add rowsMap_cost).add subMap_cost

theorem codes_small (hL : Small L') : Small (fun q => positiveCodes (L' q)) :=
  ((hL.add (Small.const 1)).mul (Small.const 3)).add (Small.const 1)

theorem codes_cost : IsPolynomial positiveCodes :=
  ((ElementarySize.index.add (const 1)).mul (const 3)).add (const 1)

def slotAt (L i : ℕ) : Code L :=
  positiveCode (L:=L) ⟨min i ((L+1)*3),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem slotAt_fast (hL : Small L') (hi : Fast f) :
    Fast (fun q => (positiveIndex (slotAt (L' q) (f q))).val) := by
  simp only [slotAt,positiveIndex_code]
  exact min_fast hi (((hL.add (Small.const 1)).mul (Small.const 3)).binary)

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Cells
section

/-! # Uniform signed extension, transpose, constants and rounded extraction -/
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

def widen (hp : 0<p) (hw : 0<w) : BinaryMap p w :=
  BinaryMap.wiring hw (signHigh p id) (signHigh_safe hp (fun _ h => h) w)

theorem widen_run (hp : 0<p) (hw : 0<w) (x : BitVec p) :
    ComputesBits (widen hp hw) (code x) (code (BitVec.ofInt w x.toInt)) :=
  fun _ hx _ => stores_code.mp (signHigh_stores hp (stores_code.mpr (reads_seq hx)) w)

theorem widen_print (hf : Fast f) (hg : Fast g) (hp : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => widen (hp a) (hw a)) :=
  ⟨hf,hg,fast_const 0,firstPair_fast,signHigh_fast (hf.comp TMPair.unpair.fst)
    (S:=fun _ => id) (fun {_} hi => hi)⟩

def extend (hn : 0<n) (hp : 0<p) (hw : 0<w) : BinaryMap (span n p) (span n w) :=
  grid hn (fun i j => (widen hp hw).comp (cell hp i j)) 0 (fun _ _ => le_rfl)

theorem extend_run (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Words n p) :
    ComputesBits (extend hn hp hw) (table x) (table (ModularProduct.bits w (ModularProduct.signed x))) := by
  apply grid_run
  exact fun i j => (widen_run hp hw _).comp (cell_run hp i j x)

theorem extend_print (hf : Fast f) (hp : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => extend (hn a) (h₁ a) (h₂ a)) := by
  apply grid_print hf hw (sf hf hp) (fast_const 0)
  intro a i j ha hi hj
  exact ((widen_print hp hw h₁ h₂).reindex ha).comp
    (cell_print (hf.comp ha) (hp.comp ha) (fun _ => h₁ _) hi hj)

def transpose (hn : 0<n) (hw : 0<w) : BinaryMap (span n w) (span n w) :=
  grid hn (fun i j => cell hw j i) 0 (fun _ _ => le_rfl)

theorem transpose_run (hn : 0<n) (hw : 0<w) (x : Words n w) :
    ComputesBits (transpose hn hw) (table x) (table (fun i j => x j i)) := by
  apply grid_run
  exact fun i j => cell_run hw j i x

theorem transpose_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => transpose (hn a) (hw a)) := by
  apply grid_print hf hg (sf hf hg) (fast_const 0)
  intro a i j ha hi hj
  exact cell_print (hf.comp ha) (hg.comp ha) (fun _ => hw _) hj hi

def fill (hn : 0<n) (hw : 0<w) (m : ℕ) (a : Fin n → Fin n → ℕ) : BinaryMap m (span n w) :=
  grid hn (fun i j => positiveConst m hw (a i j)) 2 (fun _ _ => le_rfl)

theorem fill_run (hn : 0<n) (hw : 0<w) (x : Bits m) (a : Fin n → Fin n → ℕ) :
    ComputesBits (fill hn hw m a) x (table (fun i j => BitVec.ofNat w (a i j))) := by
  apply grid_run
  exact fun i j => positiveConst_run x hw _

theorem fill_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a)
    {A : ∀ a, Fin (f a) → Fin (f a) → ℕ}
    (hp : ∀ {a : ℕ → ℕ} {i j : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → Fast (fun x => (j x).val) → Fast (fun x => A (a x) (i x) (j x))) :
    WordPrinted (fun a => fill (hn a) (hw a) (h a) (A a)) := by
  apply grid_print hf hg hh (fast_const 2)
  intro a i j ha hi hj
  exact ⟨hh.comp ha,hg.comp ha,positiveConst_print (hh.comp ha) (fun _ => hw _) (hp ha hi hj)⟩

end FourierSchur.MainHorner

end
end

-- Main Shear End Wires
section

/-! # Row-major physical wires for the occupation and shear arrays -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux BitCircuit ModularProduct
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesFactors ShearGatesPhysical
open GridTensorCore GridTensor FiniteShears LinearOccupationParallel
open LinearOccupationSort OccupationSigned
open MainShear (table span)
open MainHorner (block)
open NandCompiler (join)

variable {n p q κ : ℕ}

abbrev modes (n : ℕ) := 2*n^2
abbrev controlWidth (n p : ℕ) := MainHorner.size n p
abbrev dataWidth (n q : ℕ) := modes n * (q+q)
abbrev planeSize (n q : ℕ) := controlWidth n q + controlWidth n q
abbrev regSize (n p q : ℕ) := controlWidth n p + planeSize n q

def plane (z : Plane n q) : Bits (planeSize n q) :=
  join (block z.1) (block z.2)

def reg (x : ShearGatesCost.Reg n p q) : Bits (regSize n p q) :=
  join (block x.1) (plane x.2)

def addresses (n : ℕ) : Coordinate n ≃ Fin (n*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def order (n : ℕ) : Fin (modes n) ≃ Signals (Fin n) :=
  ((Equiv.sumCongr (addresses n) (addresses n)).trans
    (finSumFinEquiv.trans (finCongr (by simp [modes,two_mul,sq])))).symm

theorem order_left (i : Coordinate n) :
    ((order n).symm (.inl i)).val = i.1.val + n*i.2.val := by
  rfl

theorem order_right (i : Coordinate n) :
    ((order n).symm (.inr i)).val = n*n+(i.1.val + n*i.2.val) := by
  rfl

def words (n q : ℕ) : Wires (fun _ : Coordinate n => q) (span n q) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem words_read (x : Words n q) (i : Coordinate n) :
    read (words n q) (table x) i = code (x i.2 i.1) := by
  funext j
  exact (SchurCode.pack_bit (fun r => SchurCode.pack (fun c => code (x r c)))
    i.2 (finProdFinEquiv (i.1,j))).trans (SchurCode.pack_bit (fun c => code (x i.2 c)) i.1 j)

def blocks (n q : ℕ) : Wires (fun _ : Coordinate n => q+q) (controlWidth n q) :=
  merge (words n q) (words n q)

theorem block_read (x : Block n q) (i : Coordinate n) :
    read (blocks n q) (block x) i =
      pack (flat q q) (code (x.2 i.2 i.1)) (code (x.1 i.2 i.1)) := by
  obtain ⟨x,y⟩ := x
  change read (merge (words n q) (words n q)) (pack (flat _ _) (table y) (table x)) i = _
  rw [read_pack,words_read,words_read]

def planes (n q : ℕ) : Wires (fun _ : Signals (Fin n) => q+q) (planeSize n q) :=
  (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr (blocks n q) (blocks n q)).trans (flat _ _))

theorem left_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (plane z) (Sum.inl i) = read (blocks n q) (block z.1) i := by
  obtain ⟨x,y⟩ := z
  funext k
  exact pack_left (flat _ _) (block y) (block x) (blocks n q ⟨i,k⟩)

theorem right_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (plane z) (Sum.inr i) = read (blocks n q) (block z.2) i := by
  obtain ⟨x,y⟩ := z
  funext k
  exact pack_right (flat _ _) (block y) (block x) (blocks n q ⟨i,k⟩)

def route (n q : ℕ) : Fin (dataWidth n q) ≃ Fin (planeSize n q) :=
  (MainCount.array (modes n) (q+q)).symm.trans <|
    (Equiv.sigmaCongr (order n) (fun _ => Equiv.refl _)).trans (planes n q)

def present (z : Plane n q) : Bits (dataWidth n q) := plane z ∘ route n q

theorem read_present (z : Plane n q) (i : Fin (modes n)) :
    read (MainCount.array _ (q+q)) (present z) i = read (planes n q) (plane z) (order n i) := by
  funext j
  rw [read_at, present, Function.comp_apply, route, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def arrange (n p q : ℕ) : Fin (regSize n p q) ≃ Fin (dataWidth n q + controlWidth n p) :=
  (flat (controlWidth n p) (planeSize n q)).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (route n q).symm).trans (turn (flat _ _))

theorem aligned (h : Block n p) (z : Plane n q) :
    (pack (flat _ _) (block h) (present z)) ∘ arrange n p q = reg (h,z) := by
  change _ = pack (flat _ _) (plane z) (block h)
  funext i
  obtain ⟨i,rfl⟩ := (flat (controlWidth n p) (planeSize n q)).surjective i
  rw [Function.comp_apply, arrange, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    exact (pack_right (flat _ _) (block h) (present z) i).trans
      (pack_left (flat _ _) (plane z) (block h) i).symm
  | inr i =>
    refine (pack_left (flat _ _) (block h) (present z) ((route n q).symm i)).trans ?_
    rw [present, Function.comp_apply, Equiv.apply_symm_apply, pack_right]

def label (u : Levels n) : Labels (modes n) :=
  fun i => BitVec.ofNat (bits (modes n)) (u (order n i))

theorem label_nat (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) (i : Fin (modes n)) :
    (label u i).toNat = u (order n i) := by
  have hi := (Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (order n i))).trans hu
  have hb := bits_bound (modes n)
  rw [label, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold modes at *
  nlinarith

theorem label_valid (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) :
    valid (label u) := by
  unfold valid
  simp_rw [label_nat hn u hu]
  rw [Equiv.sum_comp]
  exact hu.trans (by unfold modes; omega)

theorem label_inj (hn : 1 ≤ n) (u v : Levels n) (hu : ∑ i, u i ≤ n^2)
    (hv : ∑ i, v i ≤ n^2) (h : label u = label v) : u = v := by
  funext j
  obtain ⟨i,rfl⟩ := (order n).surjective j
  rw [← label_nat hn u hu i, ← label_nat hn v hv i,h]

def out (κ : ℕ) (u : Levels n) : Space (dataWidth n (2*κ)) :=
  MainCount.output κ (label u)

theorem scalar (u : ℕ) (x : Block n q) (i : Coordinate n) :
    signedState q u (read (blocks n q) (block x) i) = CountCells.one u (grid n q x i) := by
  rw [block_read,signed_at,CountCoordinates.binary,CountCoordinates.binary]
  rfl

theorem output_at (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2)
    (z : Plane n (2*κ)) :
    out κ u (present z) = ShearCells.amplitude (identify n (2*κ) z)
      (fun p => Shears.array u (ShearTranslation.join p)) := by
  have hr (i : Fin (modes n)) : LinearOccupationParallel.target κ (label u) i =
      signedState (2*κ) (u (order n i)) := by
    rw [LinearOccupationParallel.target, signedFamily, ← bitvec_toNat, bitvec_code,
      label_nat hn u hu]
  rw [out, MainCount.output, state_at]
  simp_rw [hr,read_present]
  rw [Equiv.prod_comp (order n) (fun j => signedState (2*κ) (u j)
    (read (planes n (2*κ)) (plane z) j)), Fintype.prod_sum_type]
  simp_rw [left_read,right_read,scalar]
  have he : (fun p => Shears.array u (ShearTranslation.join p)) =
      (fun p => Shears.array (u ∘ Sum.inl) p.1 * Shears.array (u ∘ Sum.inr) p.2) := by
    funext p
    rw [Shears.array,Fintype.prod_sum_type]
    rfl
  rw [he,CountCells.tensor_amplitude]
  rfl

end FourierSchur.MainShearEnd

end
end

-- Main Readout Words
section

/-! Signed dyadic approximations in the scalar shear's physical word format. -/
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

open ShearGatesWords ShearGatesNumbers ShearGatesDigits CountScalar
open ElementaryFixed FiniteShears
open scoped Matrix.Norms.L2Operator
abbrev span (q : ℕ) := 2*q+4
def words (q : ℕ) (j : Fin b) : Block 1 (span q) :=
  (fun _ _ => BitVec.ofInt (span q) (numerator q j false),
   fun _ _ => BitVec.ofInt (span q) (numerator q j true))
def rounded (q : ℕ) (j : Fin b) := decode q (words q j)

theorem span_small (hf : Small f) : Small (fun i => span (f i)) :=
  ((Small.const 2).mul hf).add (Small.const 4)

theorem residue_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    Fast (fun i => (BitVec.ofInt (span (f i)) (numerator (f i) (j i) im)).toNat) :=
  MainShear.residue_fast (span_small hf) (numerator_fast hf hg hj im)

theorem scalar_error (q : ℕ) (j : Fin b) (im : Bool) :
    |ElementaryFixed.val (p:=q) (BitVec.ofInt (span q) (numerator q j im)) - part (b-j.val-1) im| ≤ 1/2^q := by
  have he := numerator_error q j im
  have hp : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have hs : |part (b-j.val-1) im| ≤ 1 := by
    cases im
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  rw [val_int]
  · exact he
  · have h := abs_sub_abs_le_abs_sub ((numerator q j im:ℝ)/2^q) (part (b-j.val-1) im)
    linarith

theorem words_value (q : ℕ) (j : Fin b) :
    rounded q j = cv (p:=q) ((words q j).1 0 0,(words q j).2 0 0) • (1 : Mat 1) := by
  ext i k
  rw [Subsingleton.elim k i]
  simp only [rounded,ShearGatesNumbers.decode,scaled,Matrix.smul_apply,smul_eq_mul,gauss,Matrix.of_apply,
    Matrix.one_apply_eq,mul_one,complexInteger,words,ShearGatesWords.read,ModularProduct.signed]
  have he : ((2:ℂ)^q)⁻¹ = (↑(((2:ℝ)^q)⁻¹):ℂ) := by push_cast; rfl
  rw [he]
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    simp [cv,span,ElementaryFixed.val,div_eq_mul_inv,mul_comm]
  · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    simp [cv,span,ElementaryFixed.val,div_eq_mul_inv,mul_comm]

theorem error (q : ℕ) (j : Fin b) :
    ‖rounded q j - op (CountPhase.root j)‖ ≤ Grid.spacing (2^q) ^ 2 := by
  have h₁ := scalar_error q j false
  have h₂ := scalar_error q j true
  rw [part_eq] at h₁ h₂
  rw [words_value,op,← sub_smul,norm_smul,norm_one,mul_one]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  rw [Grid.spacing,Real.sq_sqrt (by positivity), Nat.cast_pow,Nat.cast_ofNat,
    one_div,div_eq_mul_inv,← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)

end FourierSchur.MainReadout

end
end

-- Main Shear Parallel
section

/-! # Register arrays of a fixed width with a uniform sequence of linear layers -/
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

structure Row (I : Type) where
  coeff : I → ℤ
  source : I → ℕ

structure RowsFast (D : ℕ → Row I) : Prop where
  coeff : ∀ i, Fast (fun q => (D q).coeff i)
  source : ∀ i, Fast (fun q => (D q).source i)

variable [Fintype I]

def parallel (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) : BinaryMap (m*w) (m*w) :=
  BinaryMap.tab (fun i => lin hm hw (D i).coeff (D i).source) (linearFee (Fintype.card I) w)
    (fun _ => lin_bound ..) hm

def applyRows (hm : 0<m) (D : ℕ → Row I) (X : Bank m w) : Bank m w :=
  fun i => ModularProduct.linear (D i.val).coeff (fun j => X (clip hm ((D i.val).source j)))

theorem parallel_run (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) (X : Bank m w) :
    ComputesBits (parallel hm hw D) (frame X) (frame (applyRows hm D X)) :=
  ComputesBits.tab (D:=fun i => lin hm hw (D i).coeff (D i).source)
    (fun _ => lin_bound ..) hm (fun i => lin_run hm hw (D i.val).coeff (D i.val).source X)

theorem parallel_print (hf : Fast f) (hg : Small g)
    (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => parallel (hm q) (hw q) (D q)) := by

  refine BinaryPrinted.tab (D:=fun q i => lin (hm q) (hw q) (D q i).coeff (D q i).source)
    (nprod hf hg.binary) hg.binary (linearFee_fast (Fintype.card I) hg.binary) hf
    (fun _ _ => lin_bound ..) hm ?_
  exact combine_print (A:=fun q : ℕ => (D q.unpair.1 q.unpair.2).coeff)
    (S:=fun q : ℕ => (D q.unpair.1 q.unpair.2).source)
    (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
    (fun q => hm q.unpair.1) (fun q => hw q.unpair.1) hd.coeff hd.source Finset.univ.toList

def roundMap (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) : BinaryMap (m*w+m*w) (m*w) :=
  (parallel hm hw D).comp (BinaryMap.snd (m*w) (Nat.mul_pos hm hw))

theorem roundFee (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) :
    (roundMap hm hw D).count ≤ linearFee (Fintype.card I) w*m := by
  change 0+linearFee (Fintype.card I) w*m ≤ _
  omega

def stack (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) :
    BinaryMap (m*w) (m*w) :=
  (positiveId (Nat.mul_pos hm hw)).fold (fun j => roundMap hm hw (D j))
    (linearFee (Fintype.card I) w*m) k (fun _ => roundFee ..)

noncomputable def iterateRows (hm : 0<m) (D : ℕ → ℕ → Row I) (X : Bank m w) : ℕ → Bank m w
  | 0 => X
  | k+1 => applyRows hm (D k) (iterateRows hm D X k)

theorem stack_run (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) (X : Bank m w) :
    ComputesBits (stack hm hw D k) (frame X) (frame (iterateRows hm D X k)) := by
  refine ComputesBits.fold (u:=fun j => frame (iterateRows hm D X j))
    (D:=fun j => roundMap hm hw (D j)) (positiveId_run (Nat.mul_pos hm hw) (frame X))
    (fun j _ => ?_) (fun _ => roundFee ..)
  exact (parallel_run hm hw (D j) (iterateRows hm D X j)).comp
    (ComputesBits.snd (Nat.mul_pos hm hw) (frame X) _)

theorem stack_print (hf : Fast f) (hg : Small g) (hl : Fast l)
    (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2)) :
    BinaryPrinted (fun q => stack (hm q) (hw q) (D q) (l q)) := by
  have hn := nprod hf hg.binary
  have hh := TMPair.unpair.fst
  refine BinaryPrinted.fold (D:=fun q j => roundMap (hm q) (hw q) (D q j))
    (positiveId_print (fun q => Nat.mul_pos (hm q) (hw q))) hn hn
    (nprod (linearFee_fast (Fintype.card I) hg.binary) hf) hl (fun _ _ => roundFee ..) ?_
  have hp := parallel_print (D:=fun q : ℕ => D q.unpair.1 q.unpair.2)
    (hf.comp hh) (hg.comp hh) (fun q => hm q.unpair.1) (fun q => hw q.unpair.1) hd
  exact hp.comp (BinaryPrinted.snd (hn.comp hh)
    (fun q => Nat.mul_pos (hm q.unpair.1) (hw q.unpair.1)))
    ((nplus hn hn).comp hh) (hn.comp hh)

theorem stack_count (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) :
    (stack hm hw D k).count = (linearFee (Fintype.card I) w*m+4*(m*w))*k := by
  change 0 + _ = _
  rw [Nat.zero_add];rfl

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args Scalar
section

/-! # Live nonempty slots, signed grid offsets, and endpoints for each dyadic cell -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (join)
open BitCircuit (code)
open CBuildFixed (p Word evalInput)
open CBuildLists (Context)
open CBuildPower (evalArgs evalZero bottom offset units)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (ofNatWord)
open ElementarySize (IsPolynomial const)
open PositiveFixed
open SchurCode (pack)
open scoped Classical
variable {L : ℕ} {L' : ℕ → ℕ} {u' c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveArgs
open EffectiveLibraryBinary (nat_cast int_mul int_sub int_neg)

theorem empty_iff (s : Code L) : s = none ↔ (positiveIndex s).val = (L+1)*3 := by
  rcases s with _|⟨i,j⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by simp) (by simp only [positiveIndex]; omega)

theorem empty_fast (hL : Fast L') (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    Fast (fun q => decide (s' q = none)) := by
  simp only [empty_iff]
  exact nat_eq.comp (hs.pair (nprod (nplus hL (fast_const 1)) (fast_const 3)))

theorem numerator_fast (hL : Small L') :
    Fast (fun q => CBuildPower.numerator (L' q)) := by
  have ha := hL.mul (Small.const 12)
  have hd := (p_small hL).sub (ha.add (Small.const 1))
  have h := int_mul.comp ((int_sub.comp ((nat_cast.comp (A2TMSqrt.power ha)).pair
    (fast_const 1))).pair (nat_cast.comp (A2TMSqrt.power hd)))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem offset_fast (hL : Small L') (hc : Fast c') (hb : Fast b') :
    Fast (fun q => (CBuildPower.offset (L' q) (c' q) (b' q)).toNat) := by
  have he : Fast (fun q => decide (c' q = b' q)) := by
    have hh (b c : Bool) : decide (c = b) = !(c ^^ b) := by cases c <;> cases b <;> rfl
    simp only [hh]
    exact (hc.xor hb).not
  have hn := numerator_fast hL
  exact intWord_fast (width_small hL) (A2TM.choose he hn (int_neg.comp hn))

end PositiveArgs

def positiveEnabledFee (_ : ℕ) := 2

def positiveEnabled (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  if s = none then positiveFlag (positiveContextWidth L) false
  else (PositiveArgs.active L b s).pad 2 (by cases b <;> exact Nat.zero_le _)

theorem positiveEnabled_run (L : ℕ) (b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (positiveEnabled L b s) (positiveContextBits x)
      (fun _ : Fin 1 => if s = none then false else ((x b).1.2 s).1) := by
  unfold positiveEnabled
  by_cases h : s = none
  · simp only [if_pos h]
    exact positiveFlag_run _ _
  · simp only [if_neg h]
    exact (PositiveArgs.active_run x b s).pad _

theorem positiveEnabled_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => positiveEnabled (L' q) (b' q) (s' q)) := by
  have hn := PS.context_fast hL.binary
  have hp := (PositiveArgs.active_print hL.binary hb hs).pad (fast_const 2)
    (fun q => by cases b' q <;> exact Nat.zero_le _)
  exact ⟨hn,fast_const 1,BinaryPrinted.choose (PositiveArgs.empty_fast hL.binary hs)
    (positiveFlag_print hn false) hp.printed⟩

theorem positiveEnabled_count (L : ℕ) (b : Bool) (s : Code L) :
    (positiveEnabled L b s).count = positiveEnabledFee L := by
  unfold positiveEnabled
  split <;> rfl

theorem positiveEnabled_cost : IsPolynomial positiveEnabledFee := const 2

def positiveOffsetFee (_ : ℕ) := 2

def positiveOffset (L : ℕ) (c b : Bool) : BinaryMap (positiveContextWidth L) (widthOf L) :=
  constant (positiveContextWidth L) L (CBuildPower.offset L c b)

theorem positiveOffset_run (L : ℕ) (c b : Bool) (x : Context L) :
    ComputesBits (positiveOffset L c b) (positiveContextBits x) (code (CBuildPower.offset L c b)) :=
  constant_run _ _

theorem positiveOffset_print (hL : Small L') (hc : Fast c') (hb : Fast b') :
    WordPrinted (fun q => positiveOffset (L' q) (c' q) (b' q)) :=
  constant_print (PS.context_fast hL.binary) hL (PositiveArgs.offset_fast hL hc hb)

theorem positiveOffset_count (L : ℕ) (c b : Bool) :
    (positiveOffset L c b).count = positiveOffsetFee L := rfl

theorem positiveOffset_cost : IsPolynomial positiveOffsetFee := const 2

namespace PositiveArgs

def lowerMap (L : ℕ) (b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (widthOf L) :=
  (positiveLift (PS.tick L) L).comp
    (((positiveCellBase L).pad (positiveCellBound L) (positiveCellBase_bound L)).comp
      ((tick L b).pair (coord L b s)))

theorem lowerMap_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (lowerMap L b s) (positiveContextBits x) (code (bottom L s (x b).1)) :=
  (positiveLift_run L _).comp (((positiveCellBase_run _ _).pad (positiveCellBase_bound L)).comp
    ((tick_run x b).pair (coord_run x b s)))

theorem lift_print {n : ℕ → ℕ} (hn : Fast n) (hL : Small L') :
    WordPrinted (fun q => positiveLift (n q) (L' q)) :=
  ⟨hn,(width_small hL).binary,positiveLift_print hn hL⟩

theorem lowerMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => lowerMap (L' q) (b' q) (s' q)) := by
  have hc : WordPrinted (fun q => positiveCellBase (L' q)) :=
    ⟨positiveTimeWidth_fast hL.binary,PS.tick_fast hL.binary,positiveCellBase_print hL.binary⟩
  exact (lift_print (PS.tick_fast hL.binary) hL).comp
    ((hc.pad (positiveCellBound_fast hL.binary) (fun _ => positiveCellBase_bound _)).comp
      ((tick_print hL.binary hb).pair (coord_print hL.binary hb hs)))

def lowerFee (L : ℕ) := positiveCellBound L+2

theorem lowerMap_count (L : ℕ) (b : Bool) (s : Code L) :
    (lowerMap L b s).count = lowerFee L := by
  cases b <;> change 0+positiveCellBound L+2 = _ <;> rw [Nat.zero_add] <;> rfl

theorem lowerFee_cost : IsPolynomial lowerFee := by
  have hc := (((ElementarySize.index.add (const 1)).mul (const 3)).add (const 1))
  have hs := (ElementarySize.index.add (const 7)).pow 2
  have hb := ((const (exprCap positiveHotExpr+10)).mul hs).mul hc
  exact ((const 2).add hb).add (const 2)

end PositiveArgs

end FourierSchur.SmallUniform

end
end
