import FourierSchur.Uniformity.PositiveElementaryArgsPorts
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.Uniformity.PositiveFixedValidity
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.Uniformity.RefinementSweepRun

-- Small Uniform Chronology Positive Scan Site
section

/-! # Parallel powers of each explicitly encoded tick -/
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

def siteRate (L : ℕ) := (tickPower L (positiveDegrees L)).count
def sitePart (L i : ℕ) := tickPower L (min i (positiveDegrees L))
theorem sitePart_bound (L i : ℕ) : (sitePart L i).count ≤ siteRate L :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _

def siteTable (L : ℕ) :=
  BinaryMap.tab (sitePart L) (siteRate L) (sitePart_bound L) (degree_pos L)

def site (L : ℕ) := (positiveId (tick_pos L)).pair (siteTable L)

theorem siteTable_run (x : Tick L) :
    ComputesBits (siteTable L) (code x) (pack (fun a : Deg L => code ((CBuildPower.site L x).2 a))) := by
  apply ComputesBits.tab
  intro i
  rw [sitePart,min_eq_left i.isLt.le]
  exact tickPower_run x i.val

theorem site_run (x : Tick L) :
    ComputesBits (site L) (code x) (positiveSiteBits (CBuildPower.site L x)) :=
  (positiveId_run (tick_pos L) (code x)).pair (siteTable_run x)

theorem siteTable_print (hf : Fast f) :
    BinaryPrinted (fun q => siteTable (f q)) := by
  have hd := degree_fast hf
  apply BinaryPrinted.tab (D:=fun q => sitePart (f q)) (tick_fast hf) (pow_fast hf)
    (tickPower_print hf hd).count hd
  exact tickPower_print (hf.comp TMPair.unpair.fst)
    (min_binary TMPair.unpair.snd (hd.comp TMPair.unpair.fst))

theorem site_print (hf : Fast f) : BinaryPrinted (fun q => site (f q)) :=
  (positiveId_print (fun q => tick_pos (f q))).pair (siteTable_print hf) (tick_fast hf) (tick_fast hf)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Print
section

/-! # Definition 2.1 binary printing of the full gate tables and port maps -/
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

theorem pmThreeWidth_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmThreeWidth (f q) (e q)) :=
  nplus (pmWidth_fast hf he) (nplus (pmWidth_fast hf he) (pmWidth_fast hf he))

theorem pmFourWidth_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmFourWidth (f q) (e q)) :=
  nplus (pmWidth_fast hf he) (pmThreeWidth_fast hf he)

theorem pmBase_fast (hf : Fast f) (he : Fast e) (i : ℕ) :
    Fast (fun q => pmBase (f q) (e q) i) := by
  simp only [pmBase_eq]
  exact nprod (fast_const _) (pmWidth_fast hf he)

theorem pmInput_fast (hf : Fast f) (he : Fast e) (i : ℕ) :
    PMFast (fun q => pmInput (f q) (e q) i) :=
  fun {_} hi {_} hj {_} hb => pmPorts_fast (pmBase_fast hf he i) hf he hi hj hb

theorem pmProduct_print (hf : Fast f) (he : Fast e) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => pmProduct (hr q) (e q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hw := he.comp TMPair.unpair.fst
  have hz := pmFourWidth_fast ht hw
  have hn := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (pmCFee_fast hf he),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (pmCombine_fast hn hz ht hw (pmInput_fast ht hw 0) (pmInput_fast ht hw 1)
        (pmInput_fast ht hw 2) (pmInput_fast ht hw 3)) hi
  · intro i hi
    exact pmWrite_fast ht hw (pmCBank_fast hn ht hw) hi

theorem pmFinish_print {a b : ∀ q, Fin (f q)}
    (hf : Fast f) (he : Fast e) (hu : Fast u)
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    BinaryPrinted (fun q => pmFinish (e q) (u q) (a q) (b q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hw := he.comp TMPair.unpair.fst
  have hp := hu.comp TMPair.unpair.fst
  have hz := pmThreeWidth_fast ht hw
  have hn := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (pmAFee_fast hf he hu),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (pmAnswer_fast hn hz ht hw hp (ha.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
        (pmInput_fast ht hw 0) (pmInput_fast ht hw 1) (pmInput_fast ht hw 2)) hi
  · intro i hi
    exact pmAWord_fast hn ht hw hp hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Meter
section

/-! # The two scans and product use one contiguous scratch area -/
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

def rfCountBase (N w n : ℕ) := N+eUnit w rfLook*n
def rfRoundBase (N w n : ℕ) := rfCountBase N w n+eUnit w rfPop*n
def rfFinal (N w n : ℕ) := rfRoundBase N w n+rfUnit w*n

def rfProbe (N z w n : ℕ) := ePort N z w rfLook n
def rfSize (N z w n : ℕ) := ePort (rfCountBase N w n) z w rfPop n
def rfAmount (N z w n b : ℕ) := rfPort (rfRoundBase N w n) z w b n

def rfMeterFee (n w : ℕ) := eUnit w rfLook*n + (eUnit w rfPop*n + rfUnit w*n)
def rfMeter (N z w n b : ℕ) (B : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) :=
  concatAt (eUnit w rfLook*n) (eRows N z w rfLook (rfRead z B Y))
    (concatAt (eUnit w rfPop*n) (eRows (rfCountBase N w n) z w rfPop (rfRead z B Y))
      (rfRows (rfRoundBase N w n) z w b B (rfProbe N z w n)))

theorem rfMeter_end (N n w : ℕ) : N+rfMeterFee n w=rfFinal N w n := by
  simp only [rfMeterFee,rfFinal,rfRoundBase,rfCountBase,Nat.add_assoc]

theorem rfMeter_bounds (N n w : ℕ) :
    N≤rfCountBase N w n ∧ rfCountBase N w n≤rfRoundBase N w n ∧
    rfRoundBase N w n≤rfFinal N w n :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem rfMeter_ready (hz : z+2≤N) (n w b : ℕ) :
    Accepts (rfFinal N w n) w (rfProbe N z w n) ∧
    Accepts (rfFinal N w n) w (rfSize N z w n) ∧
    Accepts (rfFinal N w n) w (rfAmount N z w n b) := by
  obtain ⟨h₁,h₂,h₃⟩ := rfMeter_bounds N n w
  exact ⟨(ePort_before hz w rfLook n).weaken (h₂.trans h₃),
    (ePort_before (hz.trans h₁) w rfPop n).weaken h₃,rfPort_before (hz.trans (h₁.trans h₂)) _ _ _⟩

theorem rfMeter_safe (hz : z+2≤N) (hw : 0<w) (b : ℕ)
    (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    Live N (rfMeterFee n w) (rfMeter N z w n b B Y) := by
  obtain ⟨h₁,h₂,h₃⟩ := rfMeter_bounds N n w
  have hr := rfRead_safe hz hB hY
  apply concat_safe (eRows_safe rfLook hz hw hr)
  apply concat_safe (eRows_safe rfPop (hz.trans h₁) hw (fun i h j => (hr i h j).weaken h₁))
  exact rfRows_safe (hz.trans (h₁.trans h₂)) hw b
    (fun i h => (hB i h).weaken (h₁.trans h₂))
    ((ePort_before hz w rfLook n).weaken h₂)

theorem StripColumn.small_any (hv : StripColumn n a V) (i : ℕ) : V i≤2*n := by
  rcases lt_or_ge i n with hi|hi
  · exact hv.small i hi
  rw [hv.outside i hi]
  exact Nat.zero_le _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Test
section

/-! # A reversible integer test for the two complementary positive amplitudes -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitCoin (join_eq)
variable {x u : BitVec w} {t : Word p} {f c : Bool} {v : ℕ → Bool}

def pcHalf (w : ℕ) := 2^(w-1)
def pcClip (x : BitVec w) := min x.toNat (pcHalf w)
def pcNumer (x : BitVec w) (f : Bool) := if f then pcClip x else pcHalf w - pcClip x
def pcDenom (w : ℕ) := 2*pcHalf w

theorem pcHalf_pos (w : ℕ) : 0<pcHalf w := by unfold pcHalf; positivity
theorem pcNumer_le (x : BitVec w) (f : Bool) : pcNumer x f ≤ pcHalf w := by
  unfold pcNumer pcClip
  split <;> omega

def pcBit (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) :=
  if radicalTest (pcNumer x f) (pcDenom w) (2^p) t.val then false else c

def pcValues (m : ℕ) (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) : FisherArg → BitVec m
  | .limit => BitVec.ofNat m x.toNat
  | .mask => BitVec.ofNat m (pcHalf w)
  | .choice => BitVec.ofNat m f.toNat
  | .sample => BitVec.ofNat m t.val
  | .range => BitVec.ofNat m (2^p)
  | .coin => BitVec.ofNat m c.toNat

def pcClipExpr : WordExpr FisherArg :=
  ePick (eLess (.var .limit) (.var .mask)) (.var .limit) (.var .mask)
def pcNumerExpr : WordExpr FisherArg :=
  ePick (.var .choice) pcClipExpr (.var .mask - pcClipExpr)
def pcExpr : WordExpr FisherArg :=
  ePick (eLess ((WordExpr.var .sample * .var .sample) * (.num 2 * .var .mask))
    ((WordExpr.var .range * .var .range) * pcNumerExpr)) 0 (.var .coin)

theorem pcExpr_eval (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) :
    ExprFlag (pcValues (fisherBits w p) x f t c) pcExpr (pcBit x f t c) := by
  let m := fisherBits w p
  let V := pcValues m x f t c
  have hw : 0<m := fisherBits_pos _ _
  have hx : ExprVal V (.var .limit) x.toNat := (BitVec.ofInt_natCast _ _).symm
  have hm : ExprVal V (.var .mask) (pcHalf w) := (BitVec.ofInt_natCast _ _).symm
  have hf : ExprFlag V (.var .choice) f := by
    have he : ExprVal V (.var .choice) f.toNat := (BitVec.ofInt_natCast _ _).symm
    cases f <;> exact he
  have ht : ExprVal V (.var .sample) t.val := (BitVec.ofInt_natCast _ _).symm
  have hq : ExprVal V (.var .range) ((2^p:ℕ):ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hc : ExprVal V (.var .coin) c.toNat := (BitVec.ofInt_natCast _ _).symm
  have hr : 2^w ≤ (2:ℕ)^((w+2)*1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : pcHalf w ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : pcDenom w ≤ 2^((w+2)*1) := by
    unfold pcDenom
    rw [Nat.mul_one,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul hl (by decide)
  have h₂ := (pcNumer_le x f).trans (hl.trans hr)
  have hi (i : ℕ) (hi : i≤2^w) : SmallInt m i := by
    simpa [m,fisherBits] using judge_small (hi.trans hr) (show 1≤(2:ℕ)^p from one_le_pow₀ (by decide))
  have hu : ExprVal V pcClipExpr (pcClip x) := by
    have he := eChoose (eLt hw hx hm (hi _ x.isLt.le) (hi _ hl)) hx hm
    unfold pcClipExpr pcClip
    convert he using 1
    split <;> omega
  have hN : ExprVal V pcNumerExpr (pcNumer x f) := by
    have he := eChoose hf hu (eSub hm hu)
    unfold pcNumerExpr pcNumer
    convert he using 1
    have hh : pcClip x ≤ pcHalf w := min_le_right _ _
    split <;> omega
  have hd : ExprVal V (.num 2*(.var .mask)) (pcDenom w) :=
    by simpa [pcDenom] using eMul (eNat V 2) hm
  have he := eChoose (eLt hw (eMul (eMul ht ht) hd) (eMul (eMul hq hq) hN)
    (judge_small h₁ t.isLt.le) (judge_small h₂ (le_refl _))) (eZero _) hc
  unfold ExprFlag pcExpr
  convert he using 1
  have hv : (t.val:ℤ)*t.val*↑(pcDenom w) <
      (↑(2^p:ℕ):ℤ)*↑(2^p:ℕ)*↑(pcNumer x f) ↔
      radicalTest (pcNumer x f) (pcDenom w) (2^p) t.val := by
    unfold radicalTest
    rw [and_iff_right (by have := pcHalf_pos w; unfold pcDenom;omega),sq,sq]
    norm_cast
  simp only [hv,pcBit]
  split <;> cases c <;> simp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Decode
section

/-! # The explicit fixed-point words decode to the intended perturbed band -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed

open CBuildBase CBuildBand CBuildFixed CBuildBlocks
open CBuildDecode (grid neg_power adjacent boundary)
open CBuildLists (Context)
open CFourSlots CFourKernel
open CFourCoeff (Deg)
open ElementaryFixed (val ofNatWord)
open CFourNumeric (L_pos)
variable {m L : ℕ} {A : Sites m L} {y : Fin m → Context L} {i : Fin m}

theorem neg_base (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c : Bool) :
    val (0 - base L c (y i)) = -val (base L c (y i)) := by
  apply neg_eq
  apply le_trans _ (grid L)
  have h := valid A y hy
  exact CBuildModel.bound_perturb (CFourNumeric.budget_two A.large)
    (h.exp i c) (CFourCoeff.exp_budget A i c)

theorem neg_coeff (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c b : Bool)
    (s : Code L) (a : Deg L) :
    val (0 - coeff L c b s a (y i)) = -val (coeff L c b s a (y i)) := by
  apply neg_eq
  apply le_trans _ (grid L)
  let j : (↑(Finset.univ : Finset (Fin m))) := ⟨i,Finset.mem_univ _⟩
  have h := CBuildModel.tap_bound A (weights y) Finset.univ (valid A y hy)
    (j,c) (j,b,s,a)
  simp only [CBuildModel.taps,Matrix.of_apply,if_true,pow_one] at h
  exact h

theorem home_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (h : Option Bool) :
    CTwoRound.decode (home L h (y i)) = (band A (weights y)).diag i h := by
  ext x z
  rcases x with (_|c|⟨b,s,a⟩) <;> rcases z with (_|d|⟨b',t,a'⟩) <;>
    simp only [CTwoRound.decode,band,Matrix.of_apply,home,localEntry,weights,
      neg_base hy,neg_coeff hy,zero_eq] <;>
    split_ifs <;> simp only [neg_power hy,one_eq,half_eq (L_pos A.large),zero_eq,neg_zero]

theorem lower_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L true (y i)) =
      if i.val = 0 then 0 else (band A (weights y)).lo i := by
  split
  · exact boundary (hy i) true (by simp [rank]; omega)
  simp only [band,dif_pos (show 0 < i.val by omega)]
  apply CBuildDecode.adjacent (hy i)
  intro c
  cases c <;> simp [rank] <;> omega

theorem upper_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L false (y i)) =
      if i.val + 1 = m then 0 else (band A (weights y)).hi i := by
  split
  · exact boundary (hy i) false (by simp [rank]; omega)
  simp only [band,dif_pos (show i.val + 1 < m by omega)]
  apply CBuildDecode.adjacent (hy i)
  intro c
  cases c <;> simp [rank] <;> omega

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Dag Step Print
section

/-! Uniform printer for an arbitrary bit position of the ladder. -/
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

theorem bit_print (hp : Small P) (hb : Fast B) (hi : Fast J) :
    WordPrinted (fun q => bit (P q) (B q) (J q)) := by
  have hw := span_fast hp
  have hd := nat_sub.comp ((nat_sub.comp (hb.pair (fast_const 1))).pair hi)
  exact ⟨nplus (nplus hw hb) hw,fast_const 1,BinaryPrinted.slice (fun _ => Nat.succ_pos 0)
    (fun _ => bit_room _ _ _) (nplus hw hd)⟩

theorem mux_print (hp : Small P) :
    WordPrinted (fun q => positiveMux (span_pos (P q))) := by
  have h := span_fast hp
  exact ⟨nplus (fast_const 1) (nplus h h),h,positiveMux_print h (fun _ => span_pos _)⟩

theorem advance_print (hp : Small P) (hb : Fast B) (hi : Fast J) :
    WordPrinted (fun q => advance (P q) (B q) (J q)) := by
  have hw := span_fast hp
  have ha := WordPrinted.fst hw hb (fun _ => span_pos _)
  have hf := WordPrinted.fst (nplus hw hb) hw (fun _ => Nat.add_pos_left (span_pos _) _)
  have hx := ha.comp hf
  have hy := WordPrinted.snd (nplus hw hb) hw (fun _ => span_pos _)
  have hy₂ := (timesC_print hp).comp (hy.pair hy)
  have ht := (timesC_print hp).comp (hy₂.pair hx)
  exact (mux_print hp).comp ((bit_print hp hb hi).pair (ht.pair hy₂))

theorem advance_fast (hp : Small P) : Fast (fun q => advanceFee (P q)) :=
  (advance_print hp (fast_const 0) (fast_const 0)).printed.count

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Slots
section

/-! # Accumulation over the directional slot registers -/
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

theorem context_pos (L : ℕ) : 0 < positiveContextWidth L :=
  Nat.add_pos_right _ (PS.half_pos L)

theorem sum_slotAt (u : Code L → Word L) :
    (∑ i ∈ Finset.range (positiveCodes L), u (slotAt L i)) = ∑ s, u s := by
  rw [Finset.sum_range,← (positiveEnum L).sum_comp u]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg u (congrArg (positiveCode (L:=L)) ?_)
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

abbrev localMap (L : ℕ) := BinaryMap (positiveContextWidth L) (widthOf L)
abbrev slotFamily (L : ℕ) := Bool → Code L → localMap L

def slots (D : slotFamily L) (k : ℕ) (hk : ∀ b s, (D b s).count ≤ k) (b : Bool) :
    localMap L :=
  sumMap (context_pos L) (fun i => D b (slotAt L i)) k (positiveCodes L) (fun _ => hk b _)

def slotsMap (D : slotFamily L) (k : ℕ) (hk : ∀ b s, (D b s).count ≤ k) : localMap L :=
  (addMap L).comp ((slots D k hk true).pair (slots D k hk false))

def slotsFee (L k : ℕ) :=
  sumCost L k (positiveCodes L)+sumCost L k (positiveCodes L)+(addMap L).count

theorem slotsMap_count (D : slotFamily L) (k : ℕ) (hk : ∀ b s, (D b s).count ≤ k) :
    (slotsMap D k hk).count = slotsFee L k := rfl

theorem slotsFee_cost (hf : IsPolynomial f) :
    IsPolynomial (fun L => slotsFee L (f L)) :=
  ((sumCost_poly hf codes_cost).add (sumCost_poly hf codes_cost)).add addMap_cost

theorem slotsMap_run {D : slotFamily L} {u : Bool × Code L → Word L}
    {x : Context L} (hk : ∀ b s, (D b s).count ≤ k)
    (hd : ∀ b s, ComputesBits (D b s) (positiveContextBits x) (code (u (b,s)))) :
    ComputesBits (slotsMap D k hk) (positiveContextBits x) (code (∑ t, u t)) := by
  have h (b : Bool) :
      ComputesBits (slots D k hk b) (positiveContextBits x) (code (∑ s, u (b,s))) := by
    rw [← sum_slotAt (fun s => u (b,s))]
    exact sumMap_run (u:=fun i => u (b,slotAt L i)) _ _ (fun i _ => hd _ _)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  exact (addMap_run _ _).comp ((h true).pair (h false))

theorem slotsMap_print {D : ∀ q, slotFamily (L' q)} (hL : Small L') (hk : Fast f)
    (hb : ∀ q b s, (D q b s).count ≤ f q)
    (hd : ∀ b, WordPrinted (fun q : ℕ =>
      D q.unpair.1 b (slotAt (L' q.unpair.1) q.unpair.2))) :
    WordPrinted (fun q => slotsMap (D q) (f q) (hb q)) := by
  have h (b : Bool) : WordPrinted (fun q => slots (D q) (f q) (hb q) b) :=
    sumMap_print (D:=fun q i => D q b (slotAt (L' q) i))
      hL (PS.context_fast hL.binary) (fun _ => context_pos _) hk (codes_small hL).binary
      _ (hd b)
  exact (addMap_print hL).comp ((h true).pair (h false))

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Arithmetic
section

/-! # Parallel word arithmetic with uniform cost -/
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

def arith (op : WordOp) (hn : 0<n) (hw : 0<w) : BinaryMap (size n w) (span n w) :=
  grid hn (fun i j => (atom op hw).comp
    (((cell hw i j).comp (BinaryMap.fst (sp hn hw) _)).pair
      ((cell hw i j).comp (BinaryMap.snd _ (sp hn hw))))) (atom op hw).count (by
        intro i j; change 0+ (atom op hw).count ≤ _; rw [zero_add])

theorem arith_run (op : WordOp) (hn : 0<n) (hw : 0<w) (x y : Words n w) :
    ComputesBits (arith op hn hw) (join (table x) (table y))
      (table (fun i j => wordOpEval op (x i j) (y i j))) := by
  apply grid_run
  intro i j
  exact (atom_run op hw _ _).comp (((cell_run hw i j x).comp
    (ComputesBits.fst (sp hn hw) _ _)).pair ((cell_run hw i j y).comp (ComputesBits.snd (sp hn hw) _ _)))

theorem arith_print (op : WordOp) (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => arith op (hn a) (hw a)) := by
  have hs := sf hf hg
  have he : WordPrinted (fun a => atom op (hw a)) := ⟨nplus hg hg,hg,atom_print op hg hw⟩
  apply grid_print hf hg (zf hf hg) he.printed.count
  intro a i j ha hi hj
  have hu := cell_print (hf.comp ha) (hg.comp ha) (fun _ => hw _) hi hj
  exact (he.reindex ha).comp
    ((hu.comp ((WordPrinted.fst hs hs (fun x => sp (hn x) (hw x))).reindex ha)).pair
     (hu.comp ((WordPrinted.snd hs hs (fun x => sp (hn x) (hw x))).reindex ha)))

def power (hw : 0<w) (b : ℕ) : BinaryMap w w :=
  ⟨2,firstPair,powerWord w b,hw,firstPair_safe w,power_safe le_rfl b w⟩

theorem power_run (hw : 0<w) (b : ℕ) (x : Bits w) :
    ComputesBits (power hw b) x (code (BitVec.ofInt w (2^b))) := by
  rw [show (2:ℤ)^b = ((2^b:ℕ):ℤ) by simp,BitVec.ofInt_natCast]
  exact fun _ _ hr => stores_code.mp (power_stores (firstPair_run hr) _ _)

def down (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) : BinaryMap w q :=
  (BinaryMap.slice hq (b+1) hb).comp
    ((atom .plus hw).comp ((positiveId hw).pair (power hw b)))

theorem down_run (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (x : BitVec w) :
    ComputesBits (down hw hq hb) (code x) (code (ShearGatesDigits.select q b x)) := by
  apply ComputesBits.comp _ ((atom_run .plus hw x _).comp
    ((positiveId_run hw (code x)).pair (power_run hw b (code x))))
  apply ComputesBits.wiring
  intro j
  change (x + BitVec.ofInt w (2^b)).getLsbD (b+1+j.val) = (ShearGatesDigits.select q b x).getLsbD j
  rw [ShearGatesDigits.select,BitVec.getLsbD_extractLsb',decide_eq_true j.isLt,Bool.true_and]
  <;> simp [Nat.add_comm]

theorem down_print (hg : Fast g) (hh : Fast h) (hl : Fast l) (hw : ∀ a, 0<g a)
    (hq : ∀ a, 0<h a) (hb : ∀ a, l a + 1 + h a ≤ g a) :
    WordPrinted (fun a => down (hw a) (hq a) (hb a)) := by
  have he : WordPrinted (fun a => atom .plus (hw a)) := ⟨nplus hg hg,hg,atom_print .plus hg hw⟩
  have hp : WordPrinted (fun a => power (hw a) (l a)) :=
    ⟨hg,hg,fast_const 2,firstPair_fast,powerWord_fast (hg.comp TMPair.unpair.fst) (hl.comp TMPair.unpair.fst)⟩
  have hi : WordPrinted (fun a => positiveId (hw a)) := ⟨hg,hg,positiveId_print hw⟩
  have hs : WordPrinted (fun a => BinaryMap.slice (hq a) (l a+1) (hb a)) :=
    ⟨hg,hh,BinaryPrinted.slice hq hb (nplus hl (fast_const 1))⟩
  exact hs.comp (he.comp (hi.pair hp))

def trim (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) : BinaryMap (span n w) (span n q) :=
  grid hn (fun i j => (down hw hq hb).comp (cell hw i j)) (down hw hq hb).count (by
    intro i j; change 0+ (down hw hq hb).count ≤ _; rw [zero_add])

theorem trim_run (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (x : Words n w) :
    ComputesBits (trim hn hw hq hb) (table x) (table (fun i j => ShearGatesDigits.select q b (x i j))) := by
  apply grid_run
  exact fun i j => (down_run hw hq hb _).comp (cell_run hw i j x)

theorem trim_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a) (hb : ∀ a, l a + 1 + h a ≤ g a) :
    WordPrinted (fun a => trim (hn a) (hw a) (hq a) (hb a)) := by
  have he := down_print hg hh hl hw hq hb
  apply grid_print hf hh (sf hf hg) he.printed.count
  intro a i j ha hi hj
  exact (he.reindex ha).comp (cell_print (hf.comp ha) (hg.comp ha) (fun _ => hw _) hi hj)

end FourierSchur.MainHorner

end
end

-- Main Shear End Index
section

/-! # Physical row-major permutations and control blocks -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux BitCircuit
open ModularProduct (Words)
open MainShear (table span)
open MainHorner (block)
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesPhysical
open ShearGatesCost (Reg)
open NandCompiler (quantum)

variable {n q p : ℕ}

theorem table_inj : Function.Injective (table (n:=n) (w:=q)) := by
  intro a b hab
  have he := SchurCode.pack_injective hab
  exact funext fun i => funext fun j =>
    Encoding.inj (congrFun (SchurCode.pack_injective (congrFun he i)) j)

theorem block_inj : Function.Injective (block (n:=n) (w:=q)) := by
  intro x y h
  obtain ⟨h₂,h₁⟩ := (pack_eq (flat _ _) (table x.2) (table y.2)
    (table x.1) (table y.1)).mp h
  exact Prod.ext (table_inj h₁) (table_inj h₂)

theorem controls_bijective (n p : ℕ) :
    Function.Bijective (block : Block n p → Bits (controlWidth n p)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨block_inj, ?_⟩
  rw [card_block, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [Block, ModularProduct.Inputs, Words, width_product, width_function, width_bitvec,
    Fintype.card_fin, MainHorner.size, span]

def controls (n p : ℕ) : Block n p ≃ Bits (controlWidth n p) :=
  Equiv.ofBijective block (controls_bijective n p)

def planeEquiv (n q : ℕ) : Plane n q ≃ Bits (planeSize n q) :=
  (Equiv.prodCongr (controls n q) (controls n q)).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans (splitBits (flat _ _)).symm))

def regs (n p q : ℕ) : Reg n p q ≃ Bits (regSize n p q) :=
  (Equiv.prodCongr (controls n p) (planeEquiv n q)).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans (splitBits (flat _ _)).symm))

theorem present_onto (n q : ℕ) :
    Function.Surjective (present (n:=n) (q:=q)) := by
  intro i
  obtain ⟨z,h⟩ := (planeEquiv n q).surjective (i ∘ (route n q).symm)
  change plane z = _ at h
  refine ⟨z,?_⟩
  rw [present,h]
  exact funext fun j => by simp

def bitPerm (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Bits (regSize n p q)) :=
  ((regs n p q).symm.trans (relative F q)).trans (regs n p q)

theorem regs_apply (x : Reg n p q) : regs n p q x = reg x := rfl

theorem bitPerm_code (F : Block n p → Mat n) (x : Reg n p q) :
    bitPerm F q (reg x) = reg (relative F q x) := by
  rw [← regs_apply, ← regs_apply,bitPerm,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem bitPerm_inverse (F : Block n p → Mat n) (x : Reg n p q) :
    (bitPerm F q).symm (reg x) = reg ((relative F q).symm x) := by
  apply (bitPerm F q).injective
  rw [Equiv.apply_symm_apply,bitPerm_code,Equiv.apply_symm_apply]

end FourierSchur.MainShearEnd

end
end

-- Main Shear Layer
section

/-! # Addressing blocks and merging children in the rank decomposition -/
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

def addr (m b i j : ℕ) := m*(m*b+i)+j
def board (m x : ℕ) := x/m/m
def row (m x : ℕ) := x/m%m
def col (m x : ℕ) := x%m

@[simp] theorem board_eq (b : ℕ) (i j : Fin m) :
    board m (addr m b i.val j.val) = b := by
  have h := Nat.zero_lt_of_lt i.isLt
  rw [board,addr,Nat.mul_add_div h,Nat.div_eq_of_lt j.isLt,Nat.add_zero,
    Nat.mul_add_div h,Nat.div_eq_of_lt i.isLt,Nat.add_zero]

@[simp] theorem row_eq (b : ℕ) (i j : Fin m) :
    row m (addr m b i.val j.val) = i.val := by
  rw [row,addr,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

@[simp] theorem col_eq (b : ℕ) (i j : Fin m) :
    col m (addr m b i.val j.val) = j.val := by
  rw [col,addr,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem addr_lt {b B : ℕ} (hb : b<B) (i j : Fin m) :
    addr m b i.val j.val < B*m^2 := by
  have lt (x N : ℕ) (y : Fin m) (h : x<N) : m*x+y.val < m*N := by
    refine (Nat.add_lt_add_left y.isLt (m*x)).trans_le ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  rw [show B*m^2=m*(m*B) by ring]
  exact lt _ _ j (lt _ _ i hb)

def view (hM : 0<M) (m b : ℕ) (X : Bank M w) : Words m w :=
  fun i j => X (clip hM (addr m b i.val j.val))

theorem lookup {b B : ℕ} (hM : 0<M) (hb : b<B) (h : B*m^2≤M) (i j : Fin m) :
    (clip hM (addr m b i.val j.val)).val = addr m b i.val j.val :=
  Nat.mod_eq_of_lt ((addr_lt hb i j).trans_le h)

def branch (hR : 0<R) (a : Fin R → ZMat v) (m x : ℕ) : Row (Fin v × Fin v) where
  coeff u := a (clip hR (board m x)) u.1 u.2
  source u := addr (m*v) (board m x/R) (row m x + m*u.1.val) (col m x + m*u.2.val)

def collect (hv : 0<v) (c : Fin R → ZMat v) (m x : ℕ) : Row (Fin R) where
  coeff r := c r (clip hv (row (m*v) x/m)) (clip hv (col (m*v) x/m))
  source r := addr m (R*board (m*v) x+r.val) (row (m*v) x%m) (col (m*v) x%m)

theorem prod_value (r : Fin v) (i : Fin (v^t)) :
    (Rank.indexEquiv v t (r,i)).val = i.val + v^t*r.val := rfl

theorem branch_apply {b B : ℕ} (hM : 0<M) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank M w) (hb : b<B) (h : (R*B)*(v^t)^2 ≤ M) (r : Fin R) :
    view hM (v^t) (R*b+r.val) (applyRows hM (branch hR a (v^t)) X) =
      ModularProduct.block (a r) (view hM (v^(t+1)) b X) := by
  have ht : R*b+r.val < R*B :=
    (Nat.add_lt_add_left r.isLt (R*b)).trans_le (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left R hb)
  funext i j
  simp only [view,applyRows,branch,lookup hM ht h,board_eq,row_eq,col_eq,Nat.mul_add_div hR,
    Nat.div_eq_of_lt r.isLt,Nat.add_zero,ModularProduct.block,prod_value]
  simp only [clip,Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt,pow_succ]

theorem collect_apply {b B : ℕ} (hM : 0<M) (hv : 0<v) (c : Fin R → ZMat v)
    (X : Bank M w) (hb : b<B) (h : B*(v^(t+1))^2 ≤ M) :
    view hM (v^(t+1)) b (applyRows hM (collect hv c (v^t)) X) =
      ModularProduct.merge c (fun r => view hM (v^t) (R*b+r.val) X) := by
  funext i j
  obtain ⟨⟨s,i⟩,rfl⟩ := (Rank.indexEquiv v t).surjective i
  obtain ⟨⟨u,j⟩,rfl⟩ := (Rank.indexEquiv v t).surjective j
  simp only [view,applyRows,collect,lookup hM hb h,← pow_succ,board_eq,row_eq,col_eq,
    ModularProduct.merge,Equiv.symm_apply_apply]
  have ht : 0<v^t := pow_pos hv _
  simp only [prod_value,Nat.add_comm i.val,Nat.add_comm j.val,Nat.mul_add_div ht,
    Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,Nat.add_zero,clip_val,Nat.mul_add_mod,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args Moments
section

/-! # Loading every moment into a common-width word, including empty and inactive slots -/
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

def unitMap (L : ℕ) (b : Bool) (s : Code L) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (widthOf L) :=
  (positiveGridGuard L).comp ((positiveEnabled L b s).pair
    ((positiveLift (positivePowerWidth L) L).comp (moment L b s a)))

theorem unitMap_run (x : Context L) (b : Bool) (s : Code L) (a : Deg L) :
    ComputesBits (unitMap L b s a) (positiveContextBits x) (code (units L s (x b).1 a)) := by
  let active := if s = none then false else ((x b).1.2 s).1
  have h : units L s (x b).1 a =
      if active then ofNatWord (p L) (((x b).1.2 s).2.2 a) else 0 := by
    unfold active units
    by_cases hs : s = none <;> simp [hs]
  rw [h]
  exact (positiveGridGuard_run L active _).comp ((positiveEnabled_run L b s x).pair
    ((positiveLift_run L _).comp (moment_run x b s a)))

def unitFee (L : ℕ) := 2+2+(positiveGridGuard L).count

theorem unitMap_count (L : ℕ) (b : Bool) (s : Code L) (a : Deg L) :
    (unitMap L b s a).count = unitFee L := by
  change (positiveEnabled L b s).count + ((moment L b s a).count+2) +
    (positiveGridGuard L).count = _
  rw [positiveEnabled_count]
  cases b <;> rfl

theorem unitMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => unitMap (L' q) (b' q) (s' q) (a' q)) := by
  have hw := (width_small hL).binary
  have hg : WordPrinted (fun q => positiveGridGuard (L' q)) :=
    ⟨nplus (fast_const 1) hw,hw,positiveGridGuard_print hL⟩
  exact hg.comp ((positiveEnabled_print hL hb hs).pair
    ((lift_print (PS.pow_fast hL.binary) hL).comp (moment_print (a':=a') hL.binary hb hs ha)))

def unitsMap (L : ℕ) (b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (unitsWidth L) :=
  BinaryMap.tab (fun i => unitMap L b s (CBuildFixed.index L i)) (unitFee L)
    (fun _ => (unitMap_count L b s _).le) (PS.degree_pos L)

theorem unitsMap_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (unitsMap L b s) (positiveContextBits x)
      (pack (fun a : Deg L => code (units L s (x b).1 a))) := by
  apply ComputesBits.tab
  intro a
  have he : CBuildFixed.index L a.val = a :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ a.isLt))
  rw [he]
  exact unitMap_run _ _ _ _

theorem unitsMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => unitsMap (L' q) (b' q) (s' q)) := by
  have hn := PS.context_fast hL.binary
  have hw := (width_small hL).binary
  have hf : Fast (fun q => unitFee (L' q)) :=
    nplus (fast_const (2+2)) (positiveGridGuard_print hL).count
  have hu := TMPair.unpair.fst
  have hv := TMPair.unpair.snd
  have h₀ := hL.comp hu
  refine ⟨hn,unitsWidth_fast hL,BinaryPrinted.tab
    (D:=fun q i => unitMap (L' q) (b' q) (s' q) (CBuildFixed.index (L' q) i))
    hn hw hf (PS.degree_fast hL.binary) (fun _ _ => (unitMap_count ..).le)
    (fun _ => PS.degree_pos _) ?_⟩
  exact (unitMap_print (s':=fun q => s' q.unpair.1)
    (a':=fun q => CBuildFixed.index (L' q.unpair.1) q.unpair.2) h₀ (hb.comp hu)
      (hs.comp hu) (PositiveFixed.min_fast hv (degree_small h₀).binary)).printed

theorem unitsMap_count (L : ℕ) (b : Bool) (s : Code L) :
    (unitsMap L b s).count = unitFee L * positiveDegrees L := rfl

theorem unitsMap_cost : IsPolynomial (fun L => unitFee L * positiveDegrees L) :=
  ((const (2+2)).add positiveGridGuard_cost).mul degrees_cost

end PositiveArgs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Add
section

/-! # Componentwise modular sums of moments -/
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

def plus (hw : 0<w) : BinaryMap (w+w) w :=
  ⟨sumFee w,sumRows (w+w) (fun i => 0+i) (fun i => w+i),sumWord (w+w),hw,
    sum_safe ((seq_at 0 _).weaken (by omega)) (seq_at w w),sum_before _ _⟩

theorem plus_run (hw : 0<w) (x y : BitVec w) :
    ComputesBits (plus hw) (join (code x) (code y)) (code (x+y)) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  exact stores_code.mp (sum_run (stores_code.mpr (reads_at ha)) (stores_code.mpr (reads_at hb)) hr)

theorem plus_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => plus (hw q)) := by
  have hh := hf.comp TMPair.unpair.fst
  refine ⟨sumFee_fast hf,?_,sumWord_fast (nplus hh hh)⟩
  have hx : TableBits (fun (_ : ℕ) i => 0+i) := fun {_} hi => nplus (fast_const 0) hi
  have hy : TableBits (fun (q : ℕ) i => f q.unpair.1+i) := fun {_} hi => nplus hh hi
  intro i hi
  exact sumRows_fast (nplus hh hh) hx hy hi

def plusOne (L i : ℕ) :=
  let p := positiveAt (pow_pos L) (degree_pos L) i
  (plus (pow_pos L)).comp ((p.comp (BinaryMap.fst (powers_pos L) (powers L))).pair
    (p.comp (BinaryMap.snd (powers L) (powers_pos L))))

def plusAll (L : ℕ) := positiveTab (plusOne L) (degree_pos L)
def powBits (x : Powers L) := pack (fun a => code (x a))

theorem plusOne_run (x y : Powers L) (i : Deg L) :
    ComputesBits (plusOne L i.val) (join (powBits x) (powBits y)) (code (x i+y i)) :=
  (plus_run (pow_pos L) (x i) (y i)).comp
    (((positiveAt_run (pow_pos L) (degree_pos L) i (fun a => code (x a))).comp
      (ComputesBits.fst (powers_pos L) (powBits x) (powBits y))).pair
     ((positiveAt_run (pow_pos L) (degree_pos L) i (fun a => code (y a))).comp
      (ComputesBits.snd (powers_pos L) (powBits x) (powBits y))))

theorem plusAll_run (x y : Powers L) :
    ComputesBits (plusAll L) (join (powBits x) (powBits y)) (powBits (fun i => x i+y i)) :=
  positiveTab_run _ (plusOne_run x y) _

theorem plusOne_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => plusOne (f q) (h q)) := by
  have hs := powers_fast hf
  have hu := nplus hs hs
  have hm := pow_fast hf
  have ha := positiveAt_print (degree_fast hf) hm hi
    (fun q => pow_pos (f q)) (fun q => degree_pos (f q))
  exact (plus_print hm (fun _ => pow_pos _)).comp
    ((ha.comp (BinaryPrinted.fst (fun _ => powers_pos _) _) hu hs).pair
      (ha.comp (BinaryPrinted.snd hs (fun _ => powers_pos _)) hu hs) hu hm) hu (nplus hm hm)

theorem plusAll_print (hf : Fast f) : BinaryPrinted (fun q => plusAll (f q)) := by
  apply positiveTab_print (nplus (powers_fast hf) (powers_fast hf)) (pow_fast hf) (degree_fast hf)
  intro a b ha hb
  exact plusOne_print (hf.comp ha) hb

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Cost
section

/-! # Ordinary polynomial charging of the fixed-width arithmetic routines -/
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

structure PMCharge (q x c d : ℕ) : Prop where
  pos : 0<q
  le : x≤c*q^d

namespace PMCharge
variable {q x y a b : ℕ}

theorem num (hq : 0<q) (a : ℕ) : PMCharge q a a 0 := ⟨hq,by simp⟩
theorem arg (hq : 0<q) (ha : x≤q) : PMCharge q x 1 1 := ⟨hq,by simpa using ha⟩

theorem add (hx : PMCharge q x a b) (hy : PMCharge q y c d) :
    PMCharge q (x+y) (a+c) (max b d) := by
  refine ⟨hx.pos,?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (hx.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx.pos (le_max_left ..))))
    (hy.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx.pos (le_max_right ..))))

theorem mul (hx : PMCharge q x a b) (hy : PMCharge q y c d) :
    PMCharge q (x*y) (a*c) (b+d) :=
  ⟨hx.pos,(Nat.mul_le_mul hx.le hy.le).trans_eq (by rw [pow_add];ring)⟩

theorem mulNum (hx : PMCharge q x a b) (i : ℕ) : PMCharge q (i*x) (i*a) b :=
  ⟨hx.pos,(Nat.mul_le_mul_left i hx.le).trans_eq (Nat.mul_assoc ..).symm⟩

theorem more (hx : PMCharge q x a b) (ha : a≤c) (hb : b≤d) : PMCharge q x c d :=
  ⟨hx.pos,hx.le.trans (Nat.mul_le_mul ha (Nat.pow_le_pow_right hx.pos hb))⟩

theorem sum (hx : PMCharge q x a b) : PMCharge q (sumFee x) (1+9*a) b :=
  ⟨hx.pos,by
    rw [sumFee,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hx.pos) (hx.mulNum 9).le⟩

theorem diff (hx : PMCharge q x a b) :
    PMCharge q (diffFee x) (a+(1+9*a+(1+9*a))) (max b (max b b)) :=
  hx.add (hx.sum.add hx.sum)

theorem prod (hx : PMCharge q x a b) :
    PMCharge q (mulFee x) ((4*a+(1+9*a))*(a+1)) (max b b+max b 0) :=
  ((hx.mulNum 4).add hx.sum).mul (hx.add (num hx.pos 1))

theorem slt (hx : PMCharge q x a b) :
    PMCharge q (sltFee x) (1+7*a+9) (max (max 0 b) 0) :=
  ((num hx.pos 1).add (hx.mulNum 7)).add (num hx.pos 9)

end PMCharge

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Meter Run
section

/-! # Reading the selected numerator, divisor count and activity flag -/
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

theorem rfMeter_run (hv : StripColumn n a V) (hz : FixedPair v z)
    (hw : StripWidth n b w) (hi : i<2^(w-1))
    (hB : ∀ j<n, Stores v (B j) (BitVec.ofNat w (V j))) (hY : Stores v Y (BitVec.ofNat w i))
    (hr : Runs N (rfMeterFee n w) (rfMeter N z w n b B Y) v) :
    Stores v (rfProbe N z w n) (BitVec.ofNat w (V i)) ∧
    Stores v (rfSize N z w n) (BitVec.ofNat w (rfCount V n)) ∧
    Stores v (rfAmount N z w n b) (BitVec.ofNat w (rfAcc V (V i) b n)) := by
  obtain ⟨h₁,h₂⟩ := concat_run hr
  obtain ⟨h₃,h₄⟩ := concat_run h₂
  have he := rfRead_values hz hB hY
  have hp : 0<w := by have := hw.size;omega
  have hs := hw.short
  have ht := (eRows_run (Z:=rfSelect V i) rfLook hz hp he
    (fun j hj => rfLook_value hp hi (by omega)) h₁).2
  have hu := (eRows_run (Z:=rfCell V) rfPop hz hp he
    (fun j hj => rfPop_value hp i ((hv.small j hj).trans_lt (by omega))) h₃).2
  rw [rfSelect_sum hv,BitVec.ofInt_natCast] at ht
  rw [rfCell_sum,BitVec.ofInt_natCast] at hu
  exact ⟨ht,hu,rfRows_run hv.toStripTape hz hw (hv.small_any i) hB ht h₄⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Map
section

/-! # Physical binary ports and sign oracle for the positive coin -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitCoin (join_eq)
variable {x u : BitVec w} {t : Word p} {f c : Bool} {v : ℕ → Bool}

abbrev pcPortWidth (w p : ℕ) := w+1+(p+1)

def pcLabel (x : BitVec w) (f : Bool) : Bits (w+1) :=
  join (code x) (fun _ : Fin 1 => f)

def pcDeck (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) : Bits (pcPortWidth w p) :=
  join (pcLabel x f) (join (code (BitVec.ofFin t)) (fun _ : Fin 1 => c))

def pcPorts (w p : ℕ) : FisherArg → ℕ → ℕ
  | .limit => zeroHigh (pcPortWidth w p) w (fun i => 0+i)
  | .mask => powerWord (pcPortWidth w p) (w-1)
  | .choice => zeroHigh (pcPortWidth w p) 1 (fun i => w+i)
  | .sample => zeroHigh (pcPortWidth w p) p (fun i => w+1+i)
  | .range => powerWord (pcPortWidth w p) p
  | .coin => zeroHigh (pcPortWidth w p) 1 (fun i => w+1+p+i)

theorem pcPorts_safe (w p : ℕ) (r : FisherArg) :
    Accepts (pcPortWidth w p+2) (fisherBits w p) (pcPorts w p r) := by
  have hz : pcPortWidth w p < pcPortWidth w p + 2 := by omega
  cases r with
  | limit => exact zeroHigh_safe hz ((seq_at 0 w).weaken (by unfold pcPortWidth;omega)) _
  | mask => exact power_safe le_rfl _ _
  | choice => exact zeroHigh_safe hz ((seq_at w 1).weaken (by unfold pcPortWidth;omega)) _
  | sample => exact zeroHigh_safe hz ((seq_at (w+1) p).weaken (by unfold pcPortWidth;omega)) _
  | range => exact power_safe le_rfl _ _
  | coin => exact zeroHigh_safe hz ((seq_at (w+1+p) 1).weaken (by unfold pcPortWidth;omega)) _

theorem pcPorts_run (h : AtBits v 0 (pcDeck x f t c))
    (hz : FixedPair v (pcPortWidth w p)) (r : FisherArg) :
    Stores v (pcPorts w p r) (pcValues (fisherBits w p) x f t c r) := by
  obtain ⟨hx,ht⟩ := at_join.mp h
  obtain ⟨hx,hf⟩ := at_join.mp hx
  obtain ⟨ht,hc⟩ := at_join.mp ht
  rw [Nat.zero_add] at hf ht hc
  have he {i j : ℕ} {b : BitVec j} (h : AtBits v i (code b)) :
      Stores v (zeroHigh (pcPortWidth w p) j (fun k => i+k))
        (BitVec.ofNat (fisherBits w p) b.toNat) := by
    rw [BitVec.ofNat_toNat]
    exact zeroHigh_stores hz (stores_code.mpr h) _
  have hb {i : ℕ} {c : Bool} (h : AtBits v i (fun _ : Fin 1 => c)) :
      Stores v (zeroHigh (pcPortWidth w p) 1 (fun k => i+k))
        (BitVec.ofNat (fisherBits w p) c.toNat) := by
    have hh : AtBits v i (code (BitVec.ofNat 1 c.toNat)) := by
      intro j
      change Fin 1 at j
      obtain rfl := Subsingleton.elim j 0
      cases c <;> exact h 0
    have hu := he hh
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases c <;> decide)] at hu
    exact hu
  cases r with
  | limit => exact he hx
  | mask => exact power_stores hz _ _
  | choice => exact hb hf
  | sample => exact he ht
  | range => exact power_stores hz _ _
  | coin => exact hb hc

def pcMap (w p : ℕ) : BinaryMap (pcPortWidth w p) 2 where
  count := 2+exprFee (fisherBits w p) pcExpr
  rows := concatAt 2 firstPair (exprRows (pcPortWidth w p) (fisherBits w p)
    (pcPorts w p) (pcPortWidth w p+2) pcExpr)
  out := fun _ => exprPort (pcPortWidth w p) (fisherBits w p)
    (pcPorts w p) (pcPortWidth w p+2) pcExpr 0
  pos := by decide
  safe := concat_safe (firstPair_safe _)
    (expr_safe pcExpr (fisherBits_pos _ _) le_rfl (pcPorts_safe w p))
  ready := fun _ _ => by
    rw [← Nat.add_assoc]
    exact expr_before pcExpr le_rfl (pcPorts_safe w p) 0 (fisherBits_pos _ _)

theorem pcMap_run (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) :
    ComputesBits (pcMap w p) (pcDeck x f t c) (fun _ => pcBit x f t c) := by
  intro v hv hr i
  obtain ⟨h₁,h₂⟩ := concat_run hr
  have hz := firstPair_run h₁
  have hs := expr_run pcExpr (fisherBits_pos _ _) hz (pcPorts_run hv hz) h₂
  have he := flagAt (fisherBits_pos _ _) (pcExpr_eval x f t c) hs
  rw [Bool.decide_eq_true] at he
  exact he

end FourierSchur.SmallUniform

end
end
