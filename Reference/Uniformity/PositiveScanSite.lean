import Reference.Uniformity.PositiveElementaryArgsPorts
import Reference.Uniformity.BranchBchRate
import Reference.Uniformity.PositiveFixedValidity
import Reference.Hecke.PhaseCorrection
import Reference.Uniformity.RefinementSweepRun

-- Small Uniform Chronology Positive Scan Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem sitePart_bound (L i : ℕ) : (sitePart L i).count ≤ siteRate L := by sorry

def siteTable (L : ℕ) :=
  BinaryMap.tab (sitePart L) (siteRate L) (sitePart_bound L) (degree_pos L)

def site (L : ℕ) := (positiveId (tick_pos L)).pair (siteTable L)

theorem siteTable_run (x : Tick L) :
    ComputesBits (siteTable L) (code x) (pack (fun a : Deg L => code ((CBuildPower.site L x).2 a))) := by sorry

theorem site_run (x : Tick L) :
    ComputesBits (site L) (code x) (positiveSiteBits (CBuildPower.site L x)) := by sorry

theorem siteTable_print (hf : Fast f) :
    BinaryPrinted (fun q => siteTable (f q)) := by sorry

theorem site_print (hf : Fast f) : BinaryPrinted (fun q => site (f q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => pmThreeWidth (f q) (e q)) := by sorry

theorem pmFourWidth_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmFourWidth (f q) (e q)) := by sorry

theorem pmBase_fast (hf : Fast f) (he : Fast e) (i : ℕ) :
    Fast (fun q => pmBase (f q) (e q) i) := by sorry

theorem pmInput_fast (hf : Fast f) (he : Fast e) (i : ℕ) :
    PMFast (fun q => pmInput (f q) (e q) i) := by sorry

theorem pmProduct_print (hf : Fast f) (he : Fast e) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => pmProduct (hr q) (e q)) := by sorry

theorem pmFinish_print {a b : ∀ q, Fin (f q)}
    (hf : Fast f) (he : Fast e) (hu : Fast u)
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    BinaryPrinted (fun q => pmFinish (e q) (u q) (a q) (b q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rfMeter_end (N n w : ℕ) : N+rfMeterFee n w=rfFinal N w n := by sorry

theorem rfMeter_bounds (N n w : ℕ) :
    N≤rfCountBase N w n ∧ rfCountBase N w n≤rfRoundBase N w n ∧
    rfRoundBase N w n≤rfFinal N w n := by sorry

theorem rfMeter_ready (hz : z+2≤N) (n w b : ℕ) :
    Accepts (rfFinal N w n) w (rfProbe N z w n) ∧
    Accepts (rfFinal N w n) w (rfSize N z w n) ∧
    Accepts (rfFinal N w n) w (rfAmount N z w n b) := by sorry

theorem rfMeter_safe (hz : z+2≤N) (hw : 0<w) (b : ℕ)
    (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    Live N (rfMeterFee n w) (rfMeter N z w n b B Y) := by sorry

theorem StripColumn.small_any (hv : StripColumn n a V) (i : ℕ) : V i≤2*n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pcHalf_pos (w : ℕ) : 0<pcHalf w := by sorry

theorem pcNumer_le (x : BitVec w) (f : Bool) : pcNumer x f ≤ pcHalf w := by sorry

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
    ExprFlag (pcValues (fisherBits w p) x f t c) pcExpr (pcBit x f t c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    val (0 - base L c (y i)) = -val (base L c (y i)) := by sorry

theorem neg_coeff (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c b : Bool)
    (s : Code L) (a : Deg L) :
    val (0 - coeff L c b s a (y i)) = -val (coeff L c b s a (y i)) := by sorry

theorem home_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (h : Option Bool) :
    CTwoRound.decode (home L h (y i)) = (band A (weights y)).diag i h := by sorry

theorem lower_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L true (y i)) =
      if i.val = 0 then 0 else (band A (weights y)).lo i := by sorry

theorem upper_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L false (y i)) =
      if i.val + 1 = m then 0 else (band A (weights y)).hi i := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Dag Step Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    WordPrinted (fun q => bit (P q) (B q) (J q)) := by sorry

theorem mux_print (hp : Small P) :
    WordPrinted (fun q => positiveMux (span_pos (P q))) := by sorry

theorem advance_print (hp : Small P) (hb : Fast B) (hi : Fast J) :
    WordPrinted (fun q => advance (P q) (B q) (J q)) := by sorry

theorem advance_fast (hp : Small P) : Fast (fun q => advanceFee (P q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem context_pos (L : ℕ) : 0 < positiveContextWidth L := by sorry

theorem sum_slotAt (u : Code L → Word L) :
    (∑ i ∈ Finset.range (positiveCodes L), u (slotAt L i)) = ∑ s, u s := by sorry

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
    (slotsMap D k hk).count = slotsFee L k := by sorry

theorem slotsFee_cost (hf : IsPolynomial f) :
    IsPolynomial (fun L => slotsFee L (f L)) := by sorry

theorem slotsMap_run {D : slotFamily L} {u : Bool × Code L → Word L}
    {x : Context L} (hk : ∀ b s, (D b s).count ≤ k)
    (hd : ∀ b s, ComputesBits (D b s) (positiveContextBits x) (code (u (b,s)))) :
    ComputesBits (slotsMap D k hk) (positiveContextBits x) (code (∑ t, u t)) := by sorry

theorem slotsMap_print {D : ∀ q, slotFamily (L' q)} (hL : Small L') (hk : Fast f)
    (hb : ∀ q b s, (D q b s).count ≤ f q)
    (hd : ∀ b, WordPrinted (fun q : ℕ =>
      D q.unpair.1 b (slotAt (L' q.unpair.1) q.unpair.2))) :
    WordPrinted (fun q => slotsMap (D q) (f q) (hb q)) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (table (fun i j => wordOpEval op (x i j) (y i j))) := by sorry

theorem arith_print (op : WordOp) (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => arith op (hn a) (hw a)) := by sorry

def power (hw : 0<w) (b : ℕ) : BinaryMap w w :=
  ⟨2,firstPair,powerWord w b,hw,firstPair_safe w,power_safe le_rfl b w⟩

theorem power_run (hw : 0<w) (b : ℕ) (x : Bits w) :
    ComputesBits (power hw b) x (code (BitVec.ofInt w (2^b))) := by sorry

def down (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) : BinaryMap w q :=
  (BinaryMap.slice hq (b+1) hb).comp
    ((atom .plus hw).comp ((positiveId hw).pair (power hw b)))

theorem down_run (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (x : BitVec w) :
    ComputesBits (down hw hq hb) (code x) (code (ShearGatesDigits.select q b x)) := by sorry

theorem down_print (hg : Fast g) (hh : Fast h) (hl : Fast l) (hw : ∀ a, 0<g a)
    (hq : ∀ a, 0<h a) (hb : ∀ a, l a + 1 + h a ≤ g a) :
    WordPrinted (fun a => down (hw a) (hq a) (hb a)) := by sorry

def trim (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) : BinaryMap (span n w) (span n q) :=
  grid hn (fun i j => (down hw hq hb).comp (cell hw i j)) (down hw hq hb).count (by
    intro i j; change 0+ (down hw hq hb).count ≤ _; rw [zero_add])

theorem trim_run (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (x : Words n w) :
    ComputesBits (trim hn hw hq hb) (table x) (table (fun i j => ShearGatesDigits.select q b (x i j))) := by sorry

theorem trim_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a) (hb : ∀ a, l a + 1 + h a ≤ g a) :
    WordPrinted (fun a => trim (hn a) (hw a) (hq a) (hb a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem table_inj : Function.Injective (table (n:=n) (w:=q)) := by sorry

theorem block_inj : Function.Injective (block (n:=n) (w:=q)) := by sorry

theorem controls_bijective (n p : ℕ) :
    Function.Bijective (block : Block n p → Bits (controlWidth n p)) := by sorry

def controls (n p : ℕ) : Block n p ≃ Bits (controlWidth n p) :=
  Equiv.ofBijective block (controls_bijective n p)

def planeEquiv (n q : ℕ) : Plane n q ≃ Bits (planeSize n q) :=
  (Equiv.prodCongr (controls n q) (controls n q)).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans (splitBits (flat _ _)).symm))

def regs (n p q : ℕ) : Reg n p q ≃ Bits (regSize n p q) :=
  (Equiv.prodCongr (controls n p) (planeEquiv n q)).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans (splitBits (flat _ _)).symm))

theorem present_onto (n q : ℕ) :
    Function.Surjective (present (n:=n) (q:=q)) := by sorry

def bitPerm (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Bits (regSize n p q)) :=
  ((regs n p q).symm.trans (relative F q)).trans (regs n p q)

theorem regs_apply (x : Reg n p q) : regs n p q x = reg x := by sorry

theorem bitPerm_code (F : Block n p → Mat n) (x : Reg n p q) :
    bitPerm F q (reg x) = reg (relative F q x) := by sorry

theorem bitPerm_inverse (F : Block n p → Mat n) (x : Reg n p q) :
    (bitPerm F q).symm (reg x) = reg ((relative F q).symm x) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    board m (addr m b i.val j.val) = b := by sorry

@[simp] theorem row_eq (b : ℕ) (i j : Fin m) :
    row m (addr m b i.val j.val) = i.val := by sorry

@[simp] theorem col_eq (b : ℕ) (i j : Fin m) :
    col m (addr m b i.val j.val) = j.val := by sorry

theorem addr_lt {b B : ℕ} (hb : b<B) (i j : Fin m) :
    addr m b i.val j.val < B*m^2 := by sorry

def view (hM : 0<M) (m b : ℕ) (X : Bank M w) : Words m w :=
  fun i j => X (clip hM (addr m b i.val j.val))

theorem lookup {b B : ℕ} (hM : 0<M) (hb : b<B) (h : B*m^2≤M) (i j : Fin m) :
    (clip hM (addr m b i.val j.val)).val = addr m b i.val j.val := by sorry

def branch (hR : 0<R) (a : Fin R → ZMat v) (m x : ℕ) : Row (Fin v × Fin v) where
  coeff u := a (clip hR (board m x)) u.1 u.2
  source u := addr (m*v) (board m x/R) (row m x + m*u.1.val) (col m x + m*u.2.val)

def collect (hv : 0<v) (c : Fin R → ZMat v) (m x : ℕ) : Row (Fin R) where
  coeff r := c r (clip hv (row (m*v) x/m)) (clip hv (col (m*v) x/m))
  source r := addr m (R*board (m*v) x+r.val) (row (m*v) x%m) (col (m*v) x%m)

theorem prod_value (r : Fin v) (i : Fin (v^t)) :
    (Rank.indexEquiv v t (r,i)).val = i.val + v^t*r.val := by sorry

theorem branch_apply {b B : ℕ} (hM : 0<M) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank M w) (hb : b<B) (h : (R*B)*(v^t)^2 ≤ M) (r : Fin R) :
    view hM (v^t) (R*b+r.val) (applyRows hM (branch hR a (v^t)) X) =
      ModularProduct.block (a r) (view hM (v^(t+1)) b X) := by sorry

theorem collect_apply {b B : ℕ} (hM : 0<M) (hv : 0<v) (c : Fin R → ZMat v)
    (X : Bank M w) (hb : b<B) (h : B*(v^(t+1))^2 ≤ M) :
    view hM (v^(t+1)) b (applyRows hM (collect hv c (v^t)) X) =
      ModularProduct.merge c (fun r => view hM (v^t) (R*b+r.val) X) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args Moments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (unitMap L b s a) (positiveContextBits x) (code (units L s (x b).1 a)) := by sorry

def unitFee (L : ℕ) := 2+2+(positiveGridGuard L).count

theorem unitMap_count (L : ℕ) (b : Bool) (s : Code L) (a : Deg L) :
    (unitMap L b s a).count = unitFee L := by sorry

theorem unitMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => unitMap (L' q) (b' q) (s' q) (a' q)) := by sorry

def unitsMap (L : ℕ) (b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (unitsWidth L) :=
  BinaryMap.tab (fun i => unitMap L b s (CBuildFixed.index L i)) (unitFee L)
    (fun _ => (unitMap_count L b s _).le) (PS.degree_pos L)

theorem unitsMap_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (unitsMap L b s) (positiveContextBits x)
      (pack (fun a : Deg L => code (units L s (x b).1 a))) := by sorry

theorem unitsMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => unitsMap (L' q) (b' q) (s' q)) := by sorry

theorem unitsMap_count (L : ℕ) (b : Bool) (s : Code L) :
    (unitsMap L b s).count = unitFee L * positiveDegrees L := by sorry

theorem unitsMap_cost : IsPolynomial (fun L => unitFee L * positiveDegrees L) := by sorry

end PositiveArgs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Add
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (plus hw) (join (code x) (code y)) (code (x+y)) := by sorry

theorem plus_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => plus (hw q)) := by sorry

def plusOne (L i : ℕ) :=
  let p := positiveAt (pow_pos L) (degree_pos L) i
  (plus (pow_pos L)).comp ((p.comp (BinaryMap.fst (powers_pos L) (powers L))).pair
    (p.comp (BinaryMap.snd (powers L) (powers_pos L))))

def plusAll (L : ℕ) := positiveTab (plusOne L) (degree_pos L)
def powBits (x : Powers L) := pack (fun a => code (x a))

theorem plusOne_run (x y : Powers L) (i : Deg L) :
    ComputesBits (plusOne L i.val) (join (powBits x) (powBits y)) (code (x i+y i)) := by sorry

theorem plusAll_run (x y : Powers L) :
    ComputesBits (plusAll L) (join (powBits x) (powBits y)) (powBits (fun i => x i+y i)) := by sorry

theorem plusOne_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => plusOne (f q) (h q)) := by sorry

theorem plusAll_print (hf : Fast f) : BinaryPrinted (fun q => plusAll (f q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem num (hq : 0<q) (a : ℕ) : PMCharge q a a 0 := by sorry

theorem arg (hq : 0<q) (ha : x≤q) : PMCharge q x 1 1 := by sorry

theorem add (hx : PMCharge q x a b) (hy : PMCharge q y c d) :
    PMCharge q (x+y) (a+c) (max b d) := by sorry

theorem mul (hx : PMCharge q x a b) (hy : PMCharge q y c d) :
    PMCharge q (x*y) (a*c) (b+d) := by sorry

theorem mulNum (hx : PMCharge q x a b) (i : ℕ) : PMCharge q (i*x) (i*a) b := by sorry

theorem more (hx : PMCharge q x a b) (ha : a≤c) (hb : b≤d) : PMCharge q x c d := by sorry

theorem sum (hx : PMCharge q x a b) : PMCharge q (sumFee x) (1+9*a) b := by sorry

theorem diff (hx : PMCharge q x a b) :
    PMCharge q (diffFee x) (a+(1+9*a+(1+9*a))) (max b (max b b)) := by sorry

theorem prod (hx : PMCharge q x a b) :
    PMCharge q (mulFee x) ((4*a+(1+9*a))*(a+1)) (max b b+max b 0) := by sorry

theorem slt (hx : PMCharge q x a b) :
    PMCharge q (sltFee x) (1+7*a+9) (max (max 0 b) 0) := by sorry

end PMCharge

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Meter Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stores v (rfAmount N z w n b) (BitVec.ofNat w (rfAcc V (V i) b n)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (pcPortWidth w p+2) (fisherBits w p) (pcPorts w p r) := by sorry

theorem pcPorts_run (h : AtBits v 0 (pcDeck x f t c))
    (hz : FixedPair v (pcPortWidth w p)) (r : FisherArg) :
    Stores v (pcPorts w p r) (pcValues (fisherBits w p) x f t c r) := by sorry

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
    ComputesBits (pcMap w p) (pcDeck x f t c) (fun _ => pcBit x f t c) := by sorry

end FourierSchur.SmallUniform

end
end
