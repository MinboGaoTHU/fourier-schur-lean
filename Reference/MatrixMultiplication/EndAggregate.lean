import Reference.Uniformity.PositiveOracleStable
import Reference.Uniformity.PositiveScanSite
import Reference.CircuitAssembly.Dyadic
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.PositiveFixedValidity

-- Main Shear End Aggregate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sampled cell amplitudes on the packed count and control registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd
open scoped ShearGatesPhysical

open Model Control GridFlagAux MeasureTheory Finset
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesReference (Levels)
open ShearGatesPhysical (Plane Label identify)
open ShearEndLayout FiniteShears
open ExactThree (zeroBits ket)
open MainHorner (block)

variable {n p q κ t : ℕ}

abbrev N (m κ : ℕ) := m * MainCount.planeWidth κ
abbrev B (m : ℕ) := m * LinearOccupationSort.bits m

abbrev SumWidth (n κ t : ℕ) := N (modes n) κ + t + B (modes n)

def start (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  ∑ u ∈ s, x u • branch (MainCount.label (label u)) (ket (zeroBits (N (modes n) κ + t)))

def sampled (κ : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (N (modes n) κ) :=
  ∑ u ∈ s, x u • out κ u

def stored (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  branch (zeroBits (B (modes n))) (clean (N (modes n) κ) t (sampled κ s x))

theorem cell (s : Finset (Levels n)) (x : Levels n → ℂ) (j : Label n q) :
    ShearCells.amplitude j (input s x) = ∑ u ∈ s,
      x u * ShearCells.amplitude j (fun p => Shears.array u (ShearTranslation.join p)) := by sorry

theorem sample_at (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (x : Levels n → ℂ) (z : Plane n (2*κ)) :
    sampled κ s x (present z) = ShearCells.amplitude (identify n (2*κ) z) (input s x) := by sorry

def atCell (q : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (regSize n p q) :=
  vector (q:=q) (fun h j => μ h * ShearCells.amplitude j (input s (x h)))

theorem index_identify (h : Block n p) (z : Plane n q) :
    index n p q (h, identify n q z) = reg (h,z) := by sorry

theorem match_cells (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (μ : Block n p → ℂ) (x : Block n p → Levels n → ℂ)
    (h : Block n p) :
    split (flat (N (modes n) κ) (controlWidth n p))
      (rearrange (arrange n p (2*κ)) (atCell (2*κ) s μ x)) (block h) =
      μ h • sampled κ s (x h) := by sorry

abbrev widthAll (n p κ t : ℕ) := SumWidth n κ t + controlWidth n p

def register (κ t : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (widthAll n p κ t) :=
  (split (flat _ _)).symm (WithLp.toLp 2 (fun i =>
    μ ((controls n p).symm i) • start κ t s (x ((controls n p).symm i))))

theorem read_register (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) (h : Block n p) :
    split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t s μ x) (block h) =
      μ h • start κ t s (x h) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Evaluation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The simultaneous linear passes compute the recursive rank product -/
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

theorem capacity (hr : v^2 ≤ R) (ht : t≤k) :
    R^(k-t)*(v^t)^2 ≤ R^k := by sorry

theorem lanes (hR : 0<R) (k : ℕ) : 0<R^k := by sorry

def below (hR : 0<R) (a : Fin R → ZMat v) (k : ℕ) (X : Bank (R^k) w) :=
  iterateRows (lanes hR k) (down hR a k) X

def bottom (hR : 0<R) (a b : Fin R → ZMat v) (k : ℕ) (X Y : Bank (R^k) w) : Bank (R^k) w :=
  fun i => below hR a k X k i * below hR b k Y k i

def above (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (X Y : Bank (R^k) w) :=
  iterateRows (lanes hR k) (up hv c k) (bottom hR a b k X Y)

theorem child (hr : v^2 ≤ R) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (R^k) w) (ht : t+1≤k) (hj : j < R^(k-(t+1))) (r : Fin R) :
    view (lanes hR k) (v^t) (R*j+r.val) (below hR a k X (k-t)) =
      ModularProduct.block (a r)
        (view (lanes hR k) (v^(t+1)) j (below hR a k X (k-(t+1)))) := by sorry

theorem induction_layer (hr : v^2 ≤ R) (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (X Y : Bank (R^k) w) (ht : t≤k) (hj : j < R^(k-t)) :
    view (lanes hR k) (v^t) j (above hR hv a b c k X Y t) =
      ModularProduct.recursive a b c w t
        (view (lanes hR k) (v^t) j (below hR a k X (k-t)),
         view (lanes hR k) (v^t) j (below hR b k Y (k-t))) := by sorry

theorem evaluation (hr : v^2 ≤ R) (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (X Y : Bank (R^k) w) :
    view (lanes hR k) (v^k) 0 (above hR hv a b c k X Y k) =
      ModularProduct.recursive a b c w k
        (view (lanes hR k) (v^k) 0 X,view (lanes hR k) (v^k) 0 Y) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Fixed Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit local diagonal values from the directional contexts -/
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

def deltaMap (L : ℕ) (c : Bool) : slotFamily L := fun b s =>
  (subMap L).comp (((evalMap L).comp (positiveEvalArgs L true c b s)).pair
    ((evalMap L).comp (positiveEvalArgs L false c b s)))

def deltaFee (L : ℕ) :=
  (positiveEvalArgsFee L+(evalMap L).count)+(positiveEvalArgsFee L+(evalMap L).count)+(subMap L).count

theorem deltaMap_count (L : ℕ) (c b : Bool) (s : Code L) :
    (deltaMap L c b s).count = deltaFee L := by sorry

theorem deltaMap_run (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (deltaMap L c b s) (positiveContextBits x)
      (code (shifted L c (b,s) x - center L (b,s) x)) := by sorry

theorem deltaMap_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => deltaMap (L' q) (c' q) (b' q) (s' q)) := by sorry

theorem deltaFee_cost : IsPolynomial deltaFee := by sorry

theorem deltaFee_fast (hL : Small L') : Fast (fun q => deltaFee (L' q)) := by sorry

def logsMap (L : ℕ) (c : Bool) : localMap L :=
  slotsMap (deltaMap L c) (deltaFee L) (fun b s => (deltaMap_count L c b s).le)

theorem logsMap_run (L : ℕ) (c : Bool) (x : Context L) :
    ComputesBits (logsMap L c) (positiveContextBits x) (code (logs L c x)) := by sorry

theorem logsMap_print (hL : Small L') (hc : Fast c') :
    WordPrinted (fun q => logsMap (L' q) (c' q)) := by sorry

end PositiveFixed

open PositiveFixed

def positiveBase (L : ℕ) (c : Bool) : BinaryMap (positiveContextWidth L) (CBuildFixed.w L) :=
  (positiveExpMap L).comp (logsMap L c)

def positiveBaseFee (L : ℕ) := PositiveFixed.slotsFee L (PositiveFixed.deltaFee L)+(positiveExpMap L).count

theorem positiveBase_count (L : ℕ) (c : Bool) : (positiveBase L c).count = positiveBaseFee L := by sorry

theorem positiveBase_cost : IsPolynomial positiveBaseFee := by sorry

theorem positiveBase_run (L : ℕ) (c : Bool) (x : Context L) :
    ComputesBits (positiveBase L c) (positiveContextBits x) (code (PositiveFixed.base L c x)) := by sorry

theorem positiveBase_print (hL : Small L') (hc : Fast c') :
    BinaryPrinted (fun q => positiveBase (L' q) (c' q)) := by sorry

theorem positiveBaseFee_fast (hL : Small L') : Fast (fun q => positiveBaseFee (L' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Merge TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform merge operations with explicit moment and coordinate projections -/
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

theorem live_print (f : ℕ → ℕ) : BinaryPrinted (fun q => live (f q)) := by sorry

theorem info_print (f : ℕ → ℕ) : BinaryPrinted (fun q => info (f q)) := by sorry

theorem readTick_print (f : ℕ → ℕ) : BinaryPrinted (fun q => readTick (f q)) := by sorry

theorem readPowers_print (hf : Fast f) : BinaryPrinted (fun q => readPowers (f q)) := by sorry

theorem mergeNew_print (hf : Fast f) : BinaryPrinted (fun q => mergeNew (f q)) := by sorry

theorem merge_print (hf : Fast f) : BinaryPrinted (fun q => merge (f q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit degree-eight polynomial gate bounds for both local kernel circuits -/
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

theorem pmCombine_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) :
    PMCharge q (2+pmCFee r w) 170000000 8 := by sorry

theorem pmAnswer_bound (hr : PMCharge q r 1 1) (hw : PMCharge q w 1 1) (hl : PMCharge q L 1 1) :
    PMCharge q (2+pmAFee r w L) 170000000 8 := by sorry

theorem pmProduct_bound (hr : 0<r) (w : ℕ) :
    (pmProduct hr w).count ≤ 170000000*(r+w+1)^8 := by sorry

theorem pmFinish_bound (w L : ℕ) (a b : Fin r) :
    (pmFinish w L a b).count ≤ 170000000*(r+w+L+1)^8 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Accept
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Signed arithmetic and the real acceptance predicate agree for every coin -/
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

theorem rfExam_accept (hv : StripColumn n a V) (i b j : ℕ) (f : Bool) (ht : t<2^p) :
    ExprFlag (rfExamInputs V n a b p i j t f) rfAccept
      (radicalTest (rfNum V n (V i) b) (rfDen V n b) (2^p) t) := by sorry

theorem rfReg_fits (a b p : ℕ) : a≤rfWidth a b p-1 := by sorry

theorem rfFlag_value (hv : StripColumn n a V) (i b : ℕ) (f : Bool) (ht : t<2^p) (hj : j<2^a) :
    ExprFlag (rfExamInputs V n a b p i j t f) rfFlag (rfBit V n b p i j t f) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact clean entries after the coherent threshold test -/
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
theorem pcPortFit (w p : ℕ) : pcPortWidth w p ≤ pcRoom w p := by sorry

theorem pcDraw_run (u : Bits (w+1)) (p : ℕ) :
    run (pcDraw w p) (basisPad (pcRoom w p) u) =
      drawScale (p+1) • ∑ z : Word p × Bool, basisPad (pcRoom w p)
        (join u (fisherDrawCode p z)) := by sorry

theorem pcDraw_point (u : Bits (w+1)) (d : Word p × Bool) (z : Space (w+1)) :
    ⟪basisPad (pcRoom w p) (join u (fisherDrawCode p d)),run (pcDraw w p)
      (ReachPad (pcDataFit w p).le z)⟫_ℂ = drawScale (p+1) * z u := by sorry

theorem pcKick (x : BitVec w) (f : Bool) (t : Word p) (c : Bool) :
    run (kick (pcMap w p)) (basisPad (pcRoom w p) (pcDeck x f t c)) =
      (boolPhase (pcBit x f t c):ℂ) • basisPad (pcRoom w p) (pcDeck x f t c) := by sorry

def pcRad (x : BitVec w) (f : Bool) (p : ℕ) :=
  radicalAverage (pcNumer x f) (pcDenom w) (2^p)

theorem pcMean (x : BitVec w) (f : Bool) (p : ℕ) :
    ((2:ℂ)^(p+1))⁻¹ * (∑ t : Word p, ∑ c : Bool, (boolPhase (pcBit x f t c):ℂ)) =
      (pcRad x f p:ℂ) := by sorry

theorem pcKick_entry (x : BitVec w) (f : Bool) (t : Word p) (c : Bool)
    (z : Space (w+1)) :
    ⟪basisPad (pcRoom w p) (pcDeck x f t c),run (kick (pcMap w p))
      (run (pcDraw w p) (ReachPad (pcDataFit w p).le z))⟫_ℂ =
    (boolPhase (pcBit x f t c):ℂ) * (drawScale (p+1) *
      z (pcLabel x f)) := by sorry

theorem pcBlock (x : BitVec w) (f : Bool) (p : ℕ) (z : Space (w+1)) :
    let u := pcLabel x f
    ⟪basisPad (pcRoom w p) u,
      run (dagger (pcDraw w p)) (run (kick (pcMap w p))
        (run (pcDraw w p) (ReachPad (pcDataFit w p).le z)))⟫_ℂ =
    (pcRad x f p:ℂ) * z u := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The input coordinates are doubled and centred on the exact unsigned grid. -/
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

open LinearOccupationDAG (digit digits)
open PositiveElementary (initial_safe initial_fast)

def liftWord (n p : ℕ) : BinaryMap n (widthOf p) where
  count := 2
  rows := firstPair
  out := shifted n p (zeroHigh n n id)
  pos := width_pos p
  safe := firstPair_safe n
  ready := shifted_safe (by omega : n < n+2)
    (zeroHigh_safe (by omega) (initial_safe n) (widthOf p)) p

theorem liftWord_run (p : ℕ) (x : BitVec n) :
    ComputesBits (liftWord n p) (code x) (code (ofNatWord p x)) := by sorry

theorem liftWord_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => liftWord (N q) (P q)) := by sorry

def center (n p : ℕ) := ofNatWord p (BitVec.ofNat n (2^n-1))

theorem center_fast (hn : Small N) (hp : Small P) :
    Fast (fun q => (center (N q) (P q)).toNat) := by sorry

def digitMap (n p : ℕ) : BinaryMap n (widthOf p) :=
  let w := liftWord n p
  (subMap p).comp (((addMap p).comp (w.pair w)).pair (constant n p (center n p)))

theorem digitMap_run (p : ℕ) (x : BitVec n) :
    ComputesBits (digitMap n p) (code x) (code (digit p x)) := by sorry

theorem digitMap_print (hn : Small N) (hp : Small P) :
    WordPrinted (fun q => digitMap (N q) (P q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Dag Gaussian
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Gaussian seed is formed from the physical input and exact two-field constants. The selected exponent is the binary word for the repeated squaring count. -/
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

open LinearOccupationEval (rep seed gaussian factor)
open LinearOccupationError (round starWord)

def seedMap (p l : ℕ) : BinaryMap (span p) (span p) :=
  let a := identity (span_pos p)
  let t := timesC p
  let z := t.comp (a.pair (starC p))
  let y := t.comp (z.pair (constC (span p) p (LinearOccupationError.round p (factor l))))
  (subC p).comp ((constC (span p) p (ElementaryPower.one p)).pair y)

theorem seedMap_run (l : ℕ) (x : C p) :
    ComputesBits (seedMap p l) (code x) (code (seed l x)) := by sorry

theorem seedMap_print (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => seedMap (P q) (L q)) := by sorry

def gauss (p l : ℕ) : BinaryMap (span p) (span p) :=
  (power p (l+1)).comp ((seedMap p l).pair
    (positiveConst (span p) (Nat.succ_pos l) (2^l)))

theorem gauss_run (l : ℕ) (x : C p) :
    ComputesBits (gauss p l) (code x) (code (gaussian l x)) := by sorry

theorem gauss_print (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => gauss (P q) (L q)) := by sorry

def seedFee (p : ℕ) :=
  let a := (timesC p).count
  let z := 0+(starC p).count+a
  4+(z+4+a)+(subC p).count

def gaussFee (p l : ℕ) := seedFee p+2+powerFee p (l+1)

theorem seedMap_count (p l : ℕ) : (seedMap p l).count = seedFee p := by sorry

theorem gauss_count (p l : ℕ) : (gauss p l).count = gaussFee p l := by sorry

theorem seedFee_cost : IsPolynomial seedFee := by sorry

theorem gauss_cost (hp : IsPolynomial P) (hl : IsPolynomial L) :
    IsPolynomial (fun q => gaussFee (P q) (L q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Input-preserving Horner iterations with printed coefficients -/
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

def step (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    BinaryMap (size n p + size n w) (size n w) :=
  (vector .plus hn hw).comp ((diagonal hn hw _ (coef κ d i)).pair
    ((mult F hn hw).comp ((imaginary hn hp hw).comp (BinaryMap.fst (sz hn hp) _) |>.pair
      (BinaryMap.snd _ (sz hn hw)))))

def process (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) :
    BinaryMap (size n p) (size n w) :=
  (diagonal hn hw _ 0).fold (step F hn hp hw κ d)
    (step F hn hp hw κ d 0).count (depth κ) (fun _ => le_rfl)

def partialValue (κ d : ℕ) (x : Block n p) (i : ℕ) :=
  horner κ d (read x) i (depth κ - i)

theorem step_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) (hi : i < depth κ)
    (x : Block n p) :
    ComputesBits (step F hn hp hw κ d i) (join (block x) (block (pack w (partialValue κ d x i))))
      (block (pack w (partialValue κ d x (i+1)))) := by sorry

theorem process_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) (x : Block n p) :
    ComputesBits (process F hn hp hw κ d) (block x) (block (prepare κ d w x)) := by sorry

theorem step_print (F : Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    WordPrinted (fun a => step F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) := by sorry

theorem process_print (F : Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) :
    WordPrinted (fun a => process F (hn a) (h₁ a) (h₂ a) (e a) (l a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Encoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reindexing actual count inputs without padding over labels -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Finset Real
open ShearGatesReference (Levels)
open LinearOccupationParallel
open ShearEndEncoder (threshold threshold_bound room spare)

variable {n κ t : ℕ} {A c L : ℝ}

def Tested (s : Finset (Levels n)) (δ : ℝ) (J : Circuit (SumWidth n κ t)) : Prop :=
  ∀ x : Levels n → ℂ, ‖run J (start κ t s x) - stored κ t s x‖ ≤
    δ * Real.sqrt (∑ u ∈ s, ‖x u‖^2)

def extendBy (s : Finset (Levels n)) (x : Levels n → ℂ) (v : Labels (modes n)) :=
  ∑ u ∈ s, if label u = v then x u else 0

theorem inject (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    Set.InjOn (label (n:=n)) s := by sorry

theorem extension (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (u : Levels n) (hu : u ∈ s) : extendBy s x (label u) = x u := by sorry

theorem reindex {X : Type} [AddCommMonoid X] (hn : 1 ≤ n)
    {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (f : Labels (modes n) → ℂ → X) :
    ∑ v ∈ s.image label, f v (extendBy s x v) = ∑ u ∈ s, f (label u) (x u) := by sorry

theorem tested_of_run (hn : 1 ≤ n) (hL : 1 ≤ L)
    (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t))
    (he : ∀ α : Labels (modes n) → ℂ,
      ‖run J (∑ x ∈ s.image label, α x • GridFlagAux.branch (MainCount.label x)
          (ExactThree.ket (ExactThree.zeroBits (N (modes n) κ+t)))) -
        GridFlagAux.branch (ExactThree.zeroBits (B (modes n)))
          (clean (N (modes n) κ) t (∑ x ∈ s.image label, α x • MainCount.output κ x))‖ ≤
          exp (-(A+2)*L) * Real.sqrt (∑ x ∈ s.image label, ‖α x‖^2)) :
    Tested (κ:=κ) (t:=t) s (exp (-A*L)/5) J := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Resizing a packed occupation array while inserting and removing vacuum coordinates -/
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
variable {v R d n w p m k t i j L A Z N M a κ b s r : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {F : ℕ → ℕ} {V : ℕ → Bool}
open MainShearEnd (modes controlWidth widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}

def stretch (s z n b d i : ℕ) :=
  if i/d < n then if i%d < b then s+(b*(i/d)+i%d) else z else z

theorem stretch_safe (hs : s+n*b≤N) (hz : Z<N) (d m : ℕ) :
    Accepts N (m*d) (stretch s Z n b d) := by sorry

theorem stretch_fast (hs : Fast f) (hz : Fast g) (hn : Fast l) (hb : Fast e) (hd : Fast h) :
    TableBits (fun q => stretch (f q) (g q) (l q) (e q) (h q)) := by sorry

theorem stretch_run (X : Fin n → BitVec b) (Y : Fin m → BitVec d)
    (he : ∀ i : Fin m, Y i = if h : i.val < n then (X ⟨i.val,h⟩).setWidth d else 0)
    (hx : AtBits V s (pack (fun i => code (X i)))) (hz : V Z=false) :
    Reads V (stretch s Z n b d) (pack (fun i => code (Y i))) := by sorry

theorem index_eq (r j : Fin a) :
    ((MainShearEnd.order a).symm (.inl (r,j))).val = (LabelConversion.slot j r).val := by sorry

theorem forward_label (ha : 2≤a) (hL : L≤a^2) (u : ↥(cutoff a L)) (i : Fin (modes a)) :
    MainShearEnd.label u.val i =
      if h : i.val < a*a then
        (TensorShear.label u ⟨i.val,h⟩).setWidth (bits (modes a)) else 0 := by sorry

theorem backward_label (ha : 2≤a) (hL : L≤a^2) (u : ↥(cutoff a L)) (i : Fin (a*a)) :
    TensorShear.label u i =
      if h : i.val < modes a then
        (MainShearEnd.label u.val ⟨i.val,h⟩).setWidth (bits (a*a)) else 0 := by sorry

theorem countWidth_pos (ha : 2≤a) : 0<a*a*bits (a*a) := by sorry

theorem labelWidth_pos (ha : 2≤a) : 0<modes a*bits (modes a) := by sorry

end FourierSchur.MainShear

end
end

-- Main Shear Passes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two linear descents, pointwise multiplication, and the common ascent -/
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

def atLane (hm : 0<m) (hw : 0<w) (i : ℕ) : BinaryMap (m*w+m*w) w :=
  let cell := BinaryMap.entry hw (clip hm i)
  let x := cell.comp (BinaryMap.fst (Nat.mul_pos hm hw) (m*w))
  let y := cell.comp (BinaryMap.snd (m*w) (Nat.mul_pos hm hw))
  (atom .times hw).comp (x.pair y)

def point (hm : 0<m) (hw : 0<w) : BinaryMap (m*w+m*w) (m*w) :=
  BinaryMap.tab (atLane hm hw) (atom .times hw).count
    (fun _ => by change 0+(atom .times hw).count ≤ _; rw [Nat.zero_add]) hm

theorem point_run (hm : 0<m) (hw : 0<w) (X Y : Bank m w) :
    ComputesBits (point hm hw) (join (frame X) (frame Y)) (frame (fun i => X i*Y i)) := by sorry

theorem point_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => point (hm q) (hw q)) := by sorry

def passes (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w) :
    BinaryMap (R^k*w+R^k*w) (R^k*w) :=
  let hm := lanes hR k
  let z := Nat.mul_pos hm hw
  let x := (stack hm hw (down hR a k) k).comp (BinaryMap.fst z (R^k*w))
  let y := (stack hm hw (down hR b k) k).comp (BinaryMap.snd (R^k*w) z)
  (stack hm hw (up hv c k) k).comp ((point hm hw).comp (x.pair y))

theorem passes_run (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w)
    (X Y : Bank (R^k) w) :
    ComputesBits (passes hR hv a b c k hw) (join (frame X) (frame Y))
      (frame (above hR hv a b c k X Y k)) := by sorry

theorem passes_print (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v)
    (hl : Small l) (hg : Small g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => passes hR hv a b c (l q) (hw q)) := by sorry

end FourierSchur.MainShear

end
end
