import Reference.Uniformity.PositiveScanSite

-- Small Uniform Chronology Positive Oracle Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stability and conditional probabilities for the explicit distribution oracle -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed

open COneLaw CBuildBase CBuildLists CBuildBand
open CBuildBlank
open CBuild (band_ext slice change_bounds)
open Finset Interpolation
variable {m n L : ℕ} (s : Lists m n)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L))) = fuse s (systems s hN) := by sorry

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) := by sorry

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) := by sorry

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L := by sorry

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by sorry

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L)))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by sorry

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (CTwoBase.band (pack (contexts m L (CBuildLists.encoded s L)))) p U J)
      (CTwoSystem.scale L) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Dag Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A printed fixed-point powering family for every exponent width, including the zero-bit exponent. -/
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

open ElementaryPower (ladder cpow)

def power (p b : ℕ) : BinaryMap (span p+b) (span p) :=
  (constC (span p+b) p (ElementaryPower.one p)).fold (advance p b)
    (advanceFee p) b (fun i => (advance_count p b i).le)

theorem ladder_next (x : C p) (u : BitVec b) (hi : i < b) :
    ladder (i+1) x (u >>> (b-(i+1))) =
      ElementaryPower.step x (ladder i x (u >>> (b-i))) (u.getLsbD (b-1-i)) := by sorry

theorem power_run (x : C p) (u : BitVec b) :
    ComputesBits (power p b) (join (code x) (code u)) (code (cpow x u)) := by sorry

theorem power_print (hp : Small P) (hb : Fast B) :
    WordPrinted (fun q => power (P q) (B q)) := by sorry

def powerFee (p b : ℕ) := 4+(advanceFee p + 4*span p)*b

theorem power_count (p b : ℕ) : (power p b).count = powerFee p b := by sorry

theorem power_cost (hp : IsPolynomial P) (hb : IsPolynomial B) :
    IsPolynomial (fun q => powerFee (P q) (B q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complex block maps and componentwise arithmetic -/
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

def duo (hp : 0<p) (hq : 0<q) (A : BinaryMap p m) (B : BinaryMap q k) : BinaryMap (p+q) (m+k) :=
  (A.comp (BinaryMap.fst hp q)).pair (B.comp (BinaryMap.snd p hq))

theorem duo_run {A : BinaryMap p m} {B : BinaryMap q k} {x : Bits p} {y : Bits q}
    {s : Bits m} {t : Bits k} (hp : 0<p) (hq : 0<q) (ha : ComputesBits A x s) (hb : ComputesBits B y t) :
    ComputesBits (duo hp hq A B) (join x y) (join s t) := by sorry

theorem duo_print {A : ∀ a, BinaryMap (f a) (g a)} {B : ∀ a, BinaryMap (h a) (l a)}
    (hp : ∀ a, 0<f a) (hq : ∀ a, 0<h a) (ha : WordPrinted A) (hb : WordPrinted B) :
    WordPrinted (fun a => duo (hp a) (hq a) (A a) (B a)) := by sorry

def combo (hn : 0<n) (hw : 0<w) (P Q : BinaryMap (size n w) (span n w)) :
    BinaryMap (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  (P.comp (duo (sz hn hw) (sz hn hw) R R)).pair (Q.comp (duo (sz hn hw) (sz hn hw) I I))

theorem combo_run (hn : 0<n) (hw : 0<w) {P Q : BinaryMap (size n w) (span n w)}
    {x y v : Block n w}
    (hr : ComputesBits P (join (table x.1) (table y.1)) (table v.1))
    (hi : ComputesBits Q (join (table x.2) (table y.2)) (table v.2)) :
    ComputesBits (combo hn hw P Q) (join (block x) (block y)) (block v) := by sorry

theorem combo_print {A B : ∀ a, BinaryMap (size (f a) (g a)) (span (f a) (g a))}
    (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a)
    (ha : WordPrinted A) (hb : WordPrinted B) :
    WordPrinted (fun a => combo (hn a) (hw a) (A a) (B a)) := by sorry

def vector (op : WordOp) (hn : 0<n) (hw : 0<w) :=
  combo hn hw (arith op hn hw) (arith op hn hw)

theorem plus_run (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (vector .plus hn hw) (join (block x) (block y)) (block (x+y)) := by sorry

theorem diff_run (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (vector .diff hn hw) (join (block x) (block y)) (block (x-y)) := by sorry

theorem vector_print (op : WordOp) (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => vector op (hn a) (hw a)) := by sorry

def mult (F : Family τ) (hn : 0<n) (hw : 0<w) : BinaryMap (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  let J := fun A B => (F.low hn hw).comp (duo (sz hn hw) (sz hn hw) A B)
  ((arith .diff hn hw).comp ((J R R).pair (J I I))).pair
    ((arith .plus hn hw).comp ((J R I).pair (J I R)))

theorem mult_run (F : Family τ) (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    ComputesBits (mult F hn hw) (join (block x) (block y)) (block (bmul x y)) := by sorry

theorem mult_print (F : Family τ) (hf : Fast f) (hg : Small g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => mult F (hn a) (hw a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reference-stable estimate on the packed binary grids -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd
open scoped ShearGatesPhysical

open Model NandCompiler Finset Matrix
open ShearGatesWords ShearGatesNumbers
open ShearGatesPhysical (Label identify relative)
open ShearGatesReference (Levels)
open ShearCells FiniteShears
open scoped Matrix.Norms.L2Operator

variable {n q p l : ℕ}

def index (n p q : ℕ) : Block n p × Label n q ≃ Bits (regSize n p q) :=
  (Equiv.prodCongr (Equiv.refl _) (identify n q).symm).trans (regs n p q)

def vector (v : Block n p → Label n q → ℂ) : Space (regSize n p q) :=
  WithLp.toLp 2 (fun i => v ((index n p q).symm i).1 ((index n p q).symm i).2)

theorem at_index (v : Block n p → Label n q → ℂ) (x : Block n p) (r : Label n q) :
    vector v (index n p q (x,r)) = v x r := by sorry

theorem inverse_index (F : Block n p → Mat n) (x : Block n p) (r : Label n q) :
    (bitPerm F q).symm (index n p q (x,r)) =
      index n p q (x,(finitePermutation (2^q) (F x)).symm r) := by sorry

theorem vector_error (F : Block n p → Mat n) (v w : Block n p → Label n q → ℂ) :
    ‖quantum (bitPerm F q) (vector v) - vector w‖ ^ 2 =
      ∑ x, ∑ r, ‖v x ((finitePermutation (2^q) (F x)).symm r) - w x r‖ ^ 2 := by sorry

variable {R : Type*} [Fintype R]

def prepared (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) : Space (regSize n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (input s (x r h))

def transformed (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) (r : R) :
    Space (regSize n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (ideal (U h) s (x r h))

theorem reference (hq : 2 ≤ q)
    (F U : Block n p → Mat n)
    (s : Finset (Levels n)) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖ ^ 2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^q) ^ 2) :
    ∑ r, ‖quantum (bitPerm F q) (prepared q s α x r) -
      transformed q s α x U r‖ ^ 2 ≤
        squaredBound n l (Grid.spacing (2^q)) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Layer TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generation of the register addresses of both passes -/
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

theorem addr_fast (hf : Fast f) (hg : Fast g) (hi : Fast l) (hj : Fast h) :
    Fast (fun q => addr (f q) (g q) (l q) (h q)) := by sorry

theorem board_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => board (f q) (g q)) := by sorry

theorem row_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => row (f q) (g q)) := by sorry

theorem col_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => col (f q) (g q)) := by sorry

theorem branch_fast (hR : 0<R) (a : Fin R → ZMat v) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => branch hR a (f q) (g q)) := by sorry

theorem collect_fast (hv : 0<v) (c : Fin R → ZMat v) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => collect hv c (f q) (g q)) := by sorry

theorem small_le (hf : Fast f) (hg : Small g) (hh : ∀ q, f q ≤ g q) : Small f := by sorry

def down (hR : 0<R) (a : Fin R → ZMat v) (k t : ℕ) :=
  branch hR a (v^(k-(t+1)))

def up (hv : 0<v) (c : Fin R → ZMat v) (k t : ℕ) :=
  collect hv c (v^(min t k))

theorem down_fast (hR : 0<R) (a : Fin R → ZMat v) (hl : Small l) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => down hR a (l q) (f q) (g q)) := by sorry

theorem up_fast (hv : 0<v) (c : Fin R → ZMat v) (hl : Small l) (hf : Fast f) (hg : Fast g) :
    RowsFast (fun q => up hv c (l q) (f q) (g q)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Assembly of either shifted or unshifted evaluation input from a packed context -/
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

def delta (L : ℕ) (shift c b : Bool) : Word L :=
  if shift then CBuildPower.offset L c b else 0

def gapMap (L : ℕ) (shift c b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (widthOf L) :=
  let z := constant (positiveContextWidth L) L (delta L shift c b)
  let t := (positiveLift (PS.tick L) L).comp (tick L b)
  (subMap L).comp (((addMap L).comp (t.pair z)).pair (lowerMap L b s))

theorem gapMap_run (x : Context L) (shift c b : Bool) (s : Code L) :
    ComputesBits (gapMap L shift c b s) (positiveContextBits x)
      (code (ofNatWord (p L) (x b).1.1.1 + delta L shift c b - bottom L s (x b).1)) := by sorry

theorem gapMap_print (hL : Small L') (hu : Fast u') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => gapMap (L' q) (u' q) (c' q) (b' q) (s' q)) := by sorry

def gapFee (L : ℕ) := (2+2+(addMap L).count)+lowerFee L+(subMap L).count

theorem gapMap_count (L : ℕ) (shift c b : Bool) (s : Code L) :
    (gapMap L shift c b s).count = gapFee L := by sorry

theorem gapFee_cost : IsPolynomial gapFee := by sorry

end PositiveArgs

open PositiveArgs (lowerMap gapMap unitsMap lowerFee gapFee unitFee)

def positiveEvalArgs (L : ℕ) (shift c b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (evalWidth L) :=
  (lowerMap L b s).pair ((PositiveArgs.gapMap L shift c b s).pair (unitsMap L b s))

theorem positiveEvalArgs_run (L : ℕ) (shift c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (positiveEvalArgs L shift c b s) (positiveContextBits x)
      (evalBits (if shift then evalArgs L c b s (x b).1 else evalZero L b s (x b).1)) := by sorry

theorem positiveEvalArgs_print (hL : Small L') (hu : Fast u') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => positiveEvalArgs (L' q) (u' q) (c' q) (b' q) (s' q)) := by sorry

def positiveEvalArgsFee (L : ℕ) := lowerFee L + (PositiveArgs.gapFee L + unitFee L * positiveDegrees L)

theorem positiveEvalArgs_count (L : ℕ) (shift c b : Bool) (s : Code L) :
    (positiveEvalArgs L shift c b s).count = positiveEvalArgsFee L := by sorry

theorem positiveEvalArgs_cost : IsPolynomial positiveEvalArgsFee := by sorry

theorem positiveEvalArgsFee_fast (hL : Small L') :
    Fast (fun q => positiveEvalArgsFee (L' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Merging a live source slot into an accumulating target register -/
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

def live (L : ℕ) := BinaryMap.fst (Nat.succ_pos 0) (positiveSiteWidth L)
def info (L : ℕ) := BinaryMap.snd 1 (site_pos L)
def readTick (L : ℕ) := BinaryMap.fst (tick_pos L) (powers L)
def readPowers (L : ℕ) := BinaryMap.snd (tick L) (powers_pos L)

theorem live_run (z : PositiveSlot L) :
    ComputesBits (live L) (positiveSlotBits z) (positiveBool z.1) := by sorry

theorem info_run (z : PositiveSlot L) :
    ComputesBits (info L) (positiveSlotBits z) (positiveSiteBits z.2) := by sorry

theorem readTick_run (z : SiteInfo L) :
    ComputesBits (readTick L) (positiveSiteBits z) (code z.1) := by sorry

theorem readPowers_run (z : SiteInfo L) :
    ComputesBits (readPowers L) (positiveSiteBits z) (powBits z.2) := by sorry

def mergeNew (L : ℕ) :=
  let x := (info L).comp (BinaryMap.fst (slot_pos L) (positiveSlotWidth L))
  let y := (info L).comp (BinaryMap.snd (positiveSlotWidth L) (slot_pos L))
  (positiveFlag (positiveSlotWidth L + positiveSlotWidth L) true).pair
    (((readTick L).comp x).pair ((plusAll L).comp
      (((readPowers L).comp y).pair ((readPowers L).comp x))))

theorem mergeNew_run (x y : PositiveSlot L) :
    ComputesBits (mergeNew L) (join (positiveSlotBits x) (positiveSlotBits y))
      (positiveSlotBits (positiveMerge true x y)) := by sorry

def merge (L : ℕ) :=
  let s := positiveSlotWidth L
  let p := BinaryMap.snd 1 (Nat.add_pos_left (slot_pos L) s)
  positiveChoose (BinaryMap.fst (Nat.succ_pos 0) (s+s))
    ((mergeNew L).comp p) ((BinaryMap.snd s (slot_pos L)).comp p)

theorem merge_run (b : Bool) (x y : PositiveSlot L) :
    ComputesBits (merge L) (join (positiveBool b) (join (positiveSlotBits x) (positiveSlotBits y)))
      (positiveSlotBits (positiveMerge b x y)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Operation Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dimension-dependent precision, division and determinant estimates -/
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

open PMCharge (num arg)
variable {q : ℕ}

theorem pmP_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmP r w) 36 2 := by sorry

theorem pmV_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmV r w) 59 2 := by sorry

theorem pmDiv_bound (hw : PMCharge q w 59 2) (hp : PMCharge q p 13 1) :
    PMCharge q (pmDivFee w p) 169299949 6 := by sorry

theorem pmDet_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 36 2) :
    PMCharge q (pmDetFee r w) 106104 8 := by sorry

theorem pmInverse_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (pmIFee r w) 106488 8 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Exam
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The single Boolean test used for the positive one-column phase oracle -/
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

inductive RfExam where
  | probe | prior | count | base | register | trial | limit | coin

def rfExamInputs (V : ℕ → ℕ) (n a b p i j t : ℕ) (f : Bool) :
    RfExam → BitVec (rfWidth a b p)
  | .probe => BitVec.ofNat _ (V i)
  | .prior => BitVec.ofNat _ (rfAcc V (V i) b n)
  | .count => BitVec.ofNat _ (rfCount V n)
  | .base => BitVec.ofNat _ (2^b)
  | .register => BitVec.ofNat _ j
  | .trial => BitVec.ofNat _ t
  | .limit => BitVec.ofNat _ (2^p)
  | .coin => BitVec.ofNat _ (if f then 1 else 0)

def rfTestNum : WordExpr RfExam :=
  ePick (eEq (.var .probe) 0) 0 (.var .prior)
def rfTestDen : WordExpr RfExam := .var .count * .var .base
def rfAccept : WordExpr RfExam :=
  eAnd (eLess 0 rfTestDen)
    (eLess ((WordExpr.var .trial * .var .trial) * rfTestDen)
      ((WordExpr.var .limit * .var .limit) * rfTestNum))
def rfFlag : WordExpr RfExam :=
  eAnd (.var .coin) (eNot (eAnd (eEq (.var .register) 0) rfAccept))

def rfAccepted (V : ℕ → ℕ) (n b p i j t : ℕ) :=
  j=0 ∧ radicalTest (rfNum V n (V i) b) (rfDen V n b) (2^p) t

def rfBit (V : ℕ → ℕ) (n b p i j t : ℕ) (f : Bool) :=
  if rfAccepted V n b p i j t then false else f

theorem rfExam_size (hv : StripColumn n a V) (i b : ℕ) :
    rfNum V n (V i) b ≤ 2^(rfSpan a b*1) ∧
    rfDen V n b ≤ 2^(rfSpan a b*1) := by sorry

theorem rfExam_num (hv : StripColumn n a V) (i b p j t : ℕ) (f : Bool) :
    ExprVal (rfExamInputs V n a b p i j t f) rfTestNum (rfNum V n (V i) b) := by sorry

theorem rfExam_den (V : ℕ → ℕ) (n a b p i j t : ℕ) (f : Bool) :
    ExprVal (rfExamInputs V n a b p i j t f) rfTestDen (rfDen V n b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated sampling circuit and constant-pass amplitude amplification -/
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

theorem pcPortWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcPortWidth (W z) (P z)) := by sorry

theorem pcPorts_fast (hw : Fast W) (hp : Fast P) (r : FisherArg) :
    TableBits (fun z => pcPorts (W z) (P z) r) := by sorry

theorem pcRows_fast (hw : Fast W) (hp : Fast P) :
    TableRows (fun z => (pcMap (W z) (P z)).rows) := by sorry

theorem pcMap_print (hw : Fast W) (hp : Fast P) :
    BinaryPrinted (fun z => pcMap (W z) (P z)) := by sorry

abbrev pcRoom (w p : ℕ) := kickRoom (pcMap w p)
theorem pcDataFit (w p : ℕ) : w+1 < pcRoom w p := by sorry

theorem pcSrcFit (w p : ℕ) : w < pcRoom w p := by sorry

def pcDraw (w p : ℕ) : Circuit (pcRoom w p) :=
  widen (Nat.le_add_right _ _) (carry (w+1) (BinaryQFT.transform (p+1)))

def pcWave (w p : ℕ) : Circuit (pcRoom w p) :=
  widen (pcDataFit w p).le (carry w (BinaryQFT.transform 1)) ++
    pcDraw w p ++ kick (pcMap w p) ++ dagger (pcDraw w p)

abbrev pcWidth (w p : ℕ) := pcRoom w p + (1+fisherWork (pcRoom w p))

def pcScale (w p : ℕ) : Circuit (pcWidth w p) :=
  boost (pcWave w p) (fisherMirror (pcDataFit w p)) (fisherMirror (pcSrcFit w p)) 1

abbrev positiveCoinWidth (w p : ℕ) := pcWidth w (p+4)
def positiveCoin (w p : ℕ) : Circuit (positiveCoinWidth w p) := pcScale w (p+4)

theorem positiveCoin_fit (w p : ℕ) : w+1 ≤ positiveCoinWidth w p := by sorry

theorem pcRoom_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcRoom (W z) (P z)) := by sorry

theorem pcWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => pcWidth (W z) (P z)) := by sorry

theorem positiveCoinWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => positiveCoinWidth (W z) (P z)) := by sorry

theorem pcScale_print (hw : Fast W) (hp : Fast P) :
    Uniform parameters (fun z => pcWidth (W z) (P z)) (fun z => pcScale (W z) (P z)) := by sorry

theorem positiveCoin_print (hw : Fast W) (hp : Fast P) :
    Uniform parameters (fun z => positiveCoinWidth (W z) (P z))
      (fun z => positiveCoin (W z) (P z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Offset addressing admits empty input fields. The exponent is passed directly to the power block. -/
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

variable {F : BinaryMap n m} {f : ∀ q, BinaryMap (N q) (M q)}
variable {x : Bits n} {y : Bits m} {z : Bits k}

def embed (F : BinaryMap n m) (i : ℕ) (h : i+n ≤ k) : BinaryMap k m :=
  let a := fun j => i+j
  let ha : Accepts k n a := fun _ hj => (Nat.add_lt_add_left hj i).trans_le h
  ⟨F.count,F.pushRows k a,F.pushOut k a,F.pos,F.push_safe ha,F.push_ready ha⟩

theorem embed_run (hf : ComputesBits F x y) (h : i+n ≤ k)
    (hz : ∀ v, AtBits v 0 z → AtBits v i x) :
    ComputesBits (embed F i h) z y := by sorry

theorem embed_print (hf : WordPrinted f) (hk : Fast K) (hi : Fast J) (h : ∀ q, J q+N q≤K q) :
    WordPrinted (fun q => embed (f q) (J q) (h q)) := by sorry

def appendField (F : BinaryMap n m) (i : ℕ) (h : i+b ≤ n) : BinaryMap n (m+b) where
  count := F.count
  rows := F.rows
  out := joinAt m F.out (fun j => i+j)
  pos := Nat.add_pos_left F.pos b
  safe := F.safe
  ready := join_safe F.ready ((seq_at i b).weaken (h.trans (Nat.le_add_right ..)))

theorem appendField_run (hf : ComputesBits F x y) (h : i+k ≤ n)
    (hz : ∀ v, AtBits v 0 x → AtBits v i z) :
    ComputesBits (appendField F i h) x (join y z) := by sorry

theorem appendField_print (hf : WordPrinted f) (hb : Fast B) (hi : Fast J)
    (h : ∀ q, J q+B q≤N q) :
    WordPrinted (fun q => appendField (f q) (J q) (h q)) := by sorry

def identity (hn : 0<n) := BinaryMap.wiring hn id (n:=n) (fun _ h => h)

theorem identity_run (hn : 0<n) (x : Bits n) :
    ComputesBits (identity hn) x x := by sorry

theorem identity_print (hn : Fast N) (h : ∀ i, 0<N i) :
    WordPrinted (fun q => identity (h q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Constants
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform diagonal coefficients for the rounded Horner recursion -/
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

def diagonal (hn : 0<n) (hw : 0<w) (m : ℕ) (a : ℤ) : BinaryMap m (size n w) :=
  (fill hn hw m (fun i j => if i.val = j.val then a.toNat else 0)).pair
    (fill hn hw m (fun _ _ => 0))

theorem diagonal_run (hn : 0<n) (hw : 0<w) (x : Bits m) (a : ℤ) (ha : 0≤a) :
    ComputesBits (diagonal hn hw m a) x (block (pack w (constant n a))) := by sorry

theorem diagonal_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ a, 0<f a)
    (hw : ∀ a, 0<g a) {y : ℕ → ℤ} (hy : Fast y) :
    WordPrinted (fun a => diagonal (hn a) (hw a) (h a) (y a)) := by sorry

def coef (κ d i : ℕ) := A2TMHorner.word κ d (depth κ - (i+1))

theorem coef_nonneg (κ d i : ℕ) : 0 ≤ coef κ d i := by sorry

theorem coef_fast (hκ : Small f) (hd : Small g) (hi : Fast h) :
    Fast (fun a => coef (f a) (g a) (h a)) := by sorry

def minus (hn : 0<n) (hw : 0<w) : BinaryMap (span n w) (span n w) :=
  (arith .diff hn hw).comp ((fill hn hw _ (fun _ _ => 0)).pair (positiveId (sp hn hw)))

theorem minus_run (hn : 0<n) (hw : 0<w) (x : Words n w) :
    ComputesBits (minus hn hw) (table x) (table (-x)) := by sorry

theorem minus_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => minus (hn a) (hw a)) := by sorry

def imaginary (hn : 0<n) (hp : 0<p) (hw : 0<w) : BinaryMap (size n p) (size n w) :=
  let A := extend hn hp hw
  ((minus hn hw).comp (A.comp (BinaryMap.snd _ (sp hn hp)))).pair
    (A.comp (BinaryMap.fst (sp hn hp) _))

theorem imaginary_run (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Block n p) :
    ComputesBits (imaginary hn hp hw) (block x) (block (pack w (timesI (read x)))) := by sorry

theorem imaginary_print (hf : Fast f) (hp : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => imaginary (hn a) (h₁ a) (h₂ a)) := by sorry

end FourierSchur.MainHorner

end
end
