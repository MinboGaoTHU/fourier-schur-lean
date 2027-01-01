import Reference.Uniformity.PositiveMatchNorm
import Reference.Uniformity.RefineSlotCircuit
import Reference.MatrixMultiplication.Cost
import Reference.Interactions.LedgerChosen
import Reference.CircuitAssembly.CountRates

-- Small Uniform Chronology Refine Slot Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact action of the slot addresses on a padded refinement prefix -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

def rfSlotBit (n d : ℕ) (l : Fin n) (i : Fin (bits n)) : Fin (rfPrefixSpan n d) :=
  right (compactCellsSize n d) (n*bits n) (finProdFinEquiv (l,i))

theorem rfSlotBit_val (n d : ℕ) (l : Fin n) (i : Fin (bits n)) :
    (rfSlotBit n d l i).val = rfSlotBase n d l.val+i.val := by sorry

theorem rfSlotBit_mem (n d : ℕ) (l j : Fin n) (i : Fin (bits n)) :
    (rfSlotBase n d l.val ≤ (rfSlotBit n d j i).val ∧
      (rfSlotBit n d j i).val < rfSlotBase n d l.val+bits n) ↔ j=l := by sorry

theorem rfPrefixBits_bit (J : Tableau n d) (k : ℕ) (T : SYT J.1)
    (l : Fin n) (i : Fin (bits n)) :
    rfPrefixBits J k T (rfSlotBit n d l i) =
      code (BitVec.ofNat (bits n) (rfHistory k T l.val)) i := by sorry

theorem rfHistory_prior (l : Fin n) {μ : Shape n} (T : SYT μ) :
    rfHistory l.val T l.val = 0 := by sorry

theorem rfHistory_next (l : Fin n) {μ : Shape n} (T : SYT μ) :
    rfHistory (l.val+1) T l.val = rfIndex (T.val.symm l) := by sorry

theorem rfHistory_other (l j : Fin n) (h : j≠l) {μ : Shape n} (T : SYT μ) :
    rfHistory (l.val+1) T j.val = rfHistory l.val T j.val := by sorry

theorem rfSelected_read (J : Tableau n d) (l : Fin n) (k : ℕ) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J k T) =
      code (BitVec.ofNat (bits n) (rfHistory k T l.val)) := by sorry

theorem rfSelected_prefix (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J l.val T) = zeros (bits n) := by sorry

theorem rfSelected_next (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J (l.val+1) T) =
      code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical reversible conversion of a completed refinement to the decoder register -/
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

def rfTerminalWidth (n d : ℕ) :=
  rtFirst n d + rtLast n d + rtCost n (bits n) (rawStride n) + rtCost n (rawStride n) (bits n) + 3

def rfTerminal (n d : ℕ) : Circuit (rfTerminalWidth n d) :=
  codec (rtForward n d) (rtInverse n d)

theorem rfTerminal_fit (n d : ℕ) :
    rfPrefixSpan n d ≤ rfTerminalWidth n d ∧
    compactCellsSize n d + pathSpan n ≤ rfTerminalWidth n d := by sorry

theorem rfTerminal_run (J : Tableau n d) (T : SYT J.1) :
    run (rfTerminal n d) (basisPad (rfTerminalWidth n d) (rfPrefixBits J n T)) =
      basisPad (rfTerminalWidth n d) (join (decodeData J) (decodeTab T)) := by sorry

theorem rfTerminal_reverse (J : Tableau n d) (T : SYT J.1) :
    run (dagger (rfTerminal n d))
      (basisPad (rfTerminalWidth n d) (join (decodeData J) (decodeTab T))) =
    basisPad (rfTerminalWidth n d) (rfPrefixBits J n T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Guarded precision and exact kickback on legal and illegal rows -/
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

def rfPrecision (a p : ℕ) := rfWidth a (rfGuard a p) p
def rfControl (n a p : ℕ) := n*rfPrecision a p
def rfKey (n a p : ℕ) (V : ℕ → ℕ) : Bits (rfControl n a p) :=
  rfWord n (rfPrecision a p) V
theorem rfPrecision_pos (a p : ℕ) : 0<rfPrecision a p := by sorry

def rfTest (n a p : ℕ) : BinaryMap (sampleWidth (rfControl n a p) a p) 2 :=
  rfMap n a p (rfGuard a p) (rfPrecision_pos a p)

theorem rfGuard_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfGuard (a' q) (p' q)) := by sorry

theorem rfPrecision_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfPrecision (a' q) (p' q)) := by sorry

theorem rfControl_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfControl (n' q) (a' q) (p' q)) := by sorry

theorem rfTest_print (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    BinaryPrinted (fun q => rfTest (n' q) (a' q) (p' q)) := by sorry

def rfPhase (x : Bits (sampleWidth (rfControl n a p) a p)) : Bool :=
  let F := rfTest n a p
  sampleTape x F.rows F.count (F.out 0)
theorem rfPhase_result (x : Bits (sampleWidth (rfControl n a p) a p)) :
    ComputesBits (rfTest n a p) x (fun _ => rfPhase x) := by sorry

theorem rfPhase_exact (hv : StripColumn n a V) :
    rfPhase (sampleBits (rfKey n a p V) j₁ i₁ s₁ coin) =
      rfBit V n (rfGuard a p) p i₁.val j₁.val s₁.val coin := by sorry

theorem rfPhase_run (x : Bits (sampleWidth (rfControl n a p) a p))
    (h : kickRoom (rfTest n a p) ≤ N) :
    run (widen h (kick (rfTest n a p))) (basisPad N x) =
      (boolPhase (rfPhase x):ℂ) • basisPad N x := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pairing two ordinary binary digits and generating the division multiplier -/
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

def mbJoin (ha : 2≤a) : BinaryMap (bits a + bits (a+1)) (bits ((a+1)*a)) :=
  let hw := mbWidth_pos a
  let d := bits a + bits (a+1)
  let fst := (mbTap (bits a) hw 0).comp (BinaryMap.fst (mbLetter_pos ha) (bits (a+1)))
  let snd := (mbTap (bits (a+1)) hw 0).comp (BinaryMap.snd (bits a) (mbTag_pos ha))
  let row := (mbOp .times hw).comp ((positiveConst d hw a).pair snd)
  (mbTap (mbWidth a) (mbSymbol_pos ha) 0).comp ((mbOp .plus hw).comp (fst.pair row))

theorem mbJoin_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbJoin ha) (join (code j) (code i)) (code (finProdFinEquiv (i,j))) := by sorry

theorem mbShift_fast (hg : Fast g) : Fast (fun i => mbShift (g i)) := by sorry

theorem mbRadix_fast (hg : Fast g) : Fast (fun i => mbRadix (g i)) := by sorry

theorem mbWidth_fast (hg : Fast g) : Fast (fun i => mbWidth (g i)) := by sorry

theorem mbScale_fast (hg : Fast g) : Fast (fun i => mbScale (g i)) := by sorry

theorem mbHigh_print (hg : Fast g) : BinaryPrinted (fun i => mbHigh (g i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A polynomial bound covering every active bit, scratch bit and elementary gate -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd

open Model ElementarySize
open MainShear (Family)
open MainHorner (room program program_cost programFee)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p d κ t : ℕ} {τ : ℝ} {P : ℕ → ℕ}

def toll (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+⌈programFee F⌉₊*z^22

theorem toll_poly (F : Family τ) (hP : IsPolynomial P) : IsPolynomial (toll F P) := by sorry

theorem width_eq (n p κ : ℕ) :
    N (modes n) κ + controlWidth n p = regSize n p (2*κ) := by sorry

theorem sweep_eq (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (room F hn hp hk d + (program F hn hp hk d).length) := by sorry

theorem charge (hP : IsPolynomial P) {j : ℕ} (hv : bits (modes n) ≤ κ+1)
    (hc : t+j ≤ modes n*P κ) :
    B (modes n)+(t+2*j) ≤ modes n*(parameter n p κ+2*P (parameter n p κ)) := by sorry

theorem sweep_cost (F : Family τ) (hτ : Rank.omega<τ) (hP : IsPolynomial P)
    (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n*P κ) :
    ((widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (toll F P (parameter n p κ):ℝ) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Address TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary Turing machine for all gate wire addresses -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span Family)

abbrev Bundle := ℕ × ℕ × ℕ × ℕ
abbrev Request := Bundle × ℕ

variable {f g j : Request → ℕ}

theorem scalar_fast (hg : Fast g) (hj : Fast j) :
    Fast (fun z => scalarAddress (g z) (j z)) := by sorry

theorem block_fast (hf : Fast f) (hg : Fast g) (hj : Fast j) :
    Fast (fun z => blockAddress (f z) (g z) (j z)) := by sorry

theorem plane_fast (hf : Fast f) (hg : Fast g) (hj : Fast j) :
    Fast (fun z => planeAddress (f z) (g z) (j z)) := by sorry

def position (s : Bundle) (j : ℕ) := address s.1 s.2.1 s.2.2.1 s.2.2.2 j

variable {u b : Request → ℕ}

theorem control_fast (hf : Fast f) (hu : Fast u) :
    Fast (fun z => controlWidth (f z) (u z)) := by sorry

theorem reg_fast (hf : Fast f) (hu : Fast u) (hg : Fast g) (hb : Fast b) (hj : Fast j) :
    Fast (fun z => regAddress (f z) (u z) (g z) (b z) (j z)) := by sorry

theorem address_fast (hf : Fast f) (hu : Fast u) (hg : Fast g) (hb : Fast b) (hj : Fast j) :
    Fast (fun z => address (f z) (u z) (g z) (b z) (j z)) := by sorry

theorem position_fast : Fast (fun z : Request => position z.1 z.2) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Scheme
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single fixed rank decomposition multiplies all matrix sizes and word widths -/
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

structure Scheme where
  v : ℕ
  R : ℕ
  d : ℕ
  rad : 2 ≤ v
  capacity : v^2 ≤ R
  D : Divisor d
  a : Fin R → ZMat v
  b : Fin R → ZMat v
  c : Fin R → ZMat v
  exact_mul : Rank.ZIdentity d a b c

namespace Scheme
variable (S : Scheme)

theorem hv : 0<S.v := by sorry

theorem hR : 0<S.R := by sorry

abbrev depth (n : ℕ) := Nat.clog S.v n
abbrev size (n : ℕ) := S.v ^ S.depth n
abbrev volume (n : ℕ) := S.R ^ S.depth n
abbrev width (n p : ℕ) := work S.d (S.depth n) p

theorem big (n : ℕ) : (S.size n)^2 ≤ S.volume n := by sorry

theorem fits (n : ℕ) : n^2 ≤ S.volume n := by sorry

def low (hn : 0<n) (hp : 0<p) : BinaryMap (span n p+span n p) (span n p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  let raw := scaledMap S.hR S.hv S.a S.b S.c k hn hp hw
  (outlet S.D k (S.size n) hn hp (lanes S.hR k)).comp raw

theorem scaled (x : Inputs n p) (i j : Fin n) :
    scaledResult S.hR S.hv S.a S.b S.c (S.depth n) (S.width n p) x
      (clip (lanes S.hR (S.depth n)) (addr (S.size n) 0 i.val j.val)) =
      BitVec.ofInt (S.width n p) ((S.d:ℤ)^(S.depth n) *
        (ModularProduct.signed x.1 * ModularProduct.signed x.2) i j) := by sorry

theorem run (hn : 0<n) (hp : 0<p) (x : Inputs n p) :
    ComputesBits (S.low hn hp) (join (table x.1) (table x.2)) (table (ShearGatesWords.lowProduct x)) := by sorry

theorem print (hf : Fast f) (hg : Small g) (hn : ∀ q, 0<f q) (hp : ∀ q, 0<g q) :
    BinaryPrinted (fun q => S.low (hn q) (hp q)) := by sorry

end Scheme

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Cursor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One exact transition of a shared left or right pass -/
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

open CBuildScan (position)
abbrev widthIn (m L : ℕ) := m*positiveRawWidth L
def stateIn (L : ℕ) :=
  (BinaryMap.snd (positiveSiteWidth L) (state_pos L)).comp
    (BinaryMap.fst (frame_pos L) (positiveRouteWidth L))

theorem stateIn_run (x : Half L) :
    ComputesBits (stateIn L) (positiveHalfBits x) (positiveStateBits x.1.2) := by sorry

def cursor (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :=
  (BinaryMap.entry (raw_pos L) (CBuildScan.position b (positiveClamp hm i))).comp
    (BinaryMap.fst (Nat.mul_pos hm (raw_pos L)) (positiveHalfWidth L))

theorem cursor_run (hm : 0<m) (x : RawInput m L) (b : Bool) (y : Half L) (hi : i<m) :
    ComputesBits (cursor hm L b i) (join (positiveInputBits x) (positiveHalfBits y))
      (positiveRawBits (x (CBuildScan.position b ⟨i,hi⟩))) := by sorry

def iteration (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :=
  let c := cursor hm L b i
  let s := (stateIn L).comp (BinaryMap.snd (widthIn m L) (half_pos L))
  (advance L).comp (((localFlag L b).comp c).pair (((localSite L b).comp c).pair s))

theorem iteration_run (hm : 0<m) (x : RawInput m L) (b : Bool) (hi : i<m) :
    ComputesBits (iteration hm L b i)
      (join (positiveInputBits x) (positiveHalfBits (positiveHistory x b i)))
      (positiveHalfBits (positiveHistory x b (i+1))) := by sorry

def rate (L : ℕ) (b : Bool) :=
  (0+(localFlag L b).count+(0+(localSite L b).count+0))+(advance L).count

theorem iteration_count (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :
    (iteration hm L b i).count = rate L b := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Back TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generation in reverse chronological order -/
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

theorem psBackwardReverse_fast (hl : Fast l) (hu : Fast u) :
    Fast (fun q => psBackwardReverse (l q) (u q)) := by sorry

theorem psBackFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => psBackFee (l q) (f q) (e q)) := by sorry

theorem psBackAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => psBackAt (l q) (f q) (e q) (u q)) := by sorry

theorem psHistory_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => psHistory (l q) (f q) (e q) (u q)) := by sorry

theorem psBackRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => psBackRows (l q) (f q) (e q)) := by sorry

theorem psNextLo_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => psNextLo (l q) (f q) (e q) (u q)) := by sorry

theorem psBackOut_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => psBackOut (l q) (f q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit letter, coordinate and history ports with masked tail -/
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

def stripDigits (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits d) (symbolPorts n d)
def stripRows (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits n) (cellPorts n d)
def stripCols (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits n)
    (placeBank (SmallValid.bits n) (cellPorts n d))
def stripPrior (n d k i : ℕ) :=
  if i<k then zeroHigh (rfPrefixSpan n d) (bits n)
    (wordAt (compactCellsSize n d) (bits n) i)
  else fixedWord (rfPrefixSpan n d) n

theorem stripPorts_safe (n d k w : ℕ) :
    Available (rfPrefixSpan n d+2) n w (stripPrior n d k) ∧
    Available (rfPrefixSpan n d+2) n w (stripDigits n d) ∧
    Available (rfPrefixSpan n d+2) n w (stripRows n d) ∧
    Available (rfPrefixSpan n d+2) n w (stripCols n d) := by sorry

theorem stripExtend {x : ℕ} (hx : x<2^m) (hz : FixedPair v z) (he : Encodes v m X x) (w : ℕ) :
    Stores v (zeroHigh z m X) (BitVec.ofNat w x) := by sorry

theorem stripData_read (h : AtBits v 0 (decodeData J)) (hz : FixedPair v (rfPrefixSpan n d))
    (w : ℕ) :
    stripStores v n w (stripDigits n d) (stripDigit J.2) ∧
    stripStores v n w (stripRows n d) (stripRow J.1) ∧
    stripStores v n w (stripCols n d) (stripCol J.1) := by sorry

theorem stripPrior_read (T : SYT μ) (k w : ℕ)
    (h : AtBits v (compactCellsSize n d) (rfWord n (bits n) (rfHistory t T)))
    (hz : FixedPair v (rfPrefixSpan n d)) :
    stripStores v n w (stripPrior n d k) (stripPast n k (rfHistory t T)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Resetting the slot erases exactly the last stored index -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

theorem rfMasked_read (J : Tableau n d) (l : Fin n) (k : ℕ) (T : SYT J.1)
    (hk : k=l.val ∨ k=l.val+1) :
    rfMasked n d l.val (rfPrefixBits J k T) = rfPrefixBits J l.val T := by sorry

theorem rfMasked_prefix (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfMasked n d l.val (rfPrefixBits J l.val T) = rfPrefixBits J l.val T := by sorry

theorem rfMasked_next (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfMasked n d l.val (rfPrefixBits J (l.val+1) T) = rfPrefixBits J l.val T := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 printers for both orientations of the terminal conversion -/
set_option autoImplicit false
set_option maxHeartbeats 120000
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

theorem rtLen_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtLen (l q) (f q) (g q)) := by sorry

theorem rtMap_print (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hs : BinaryBank (fun q : ℕ => S q.unpair.1))
    (hr : BinaryBank (fun q : ℕ => R q.unpair.1))
    (hh : ∀ q, ReadyRows (rtLen (l q) (f q) (g q)+2) (g q) (e q) (f q) (S q) (R q)) :
    BinaryPrinted (fun q => rtMap (hh q)) := by sorry

theorem rtFirst_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtFirst (f q) (g q)) := by sorry

theorem rtLast_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtLast (f q) (g q)) := by sorry

theorem rtForward_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => rtForward (f q) (g q)) := by sorry

theorem rtInverse_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => rtInverse (f q) (g q)) := by sorry

theorem rfTerminalWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rfTerminalWidth (f q) (g q)) := by sorry

theorem rfTerminal_print (hf : Fast f) (hg : Fast g) :
    Uniform parameters (fun q => rfTerminalWidth (f q) (g q)) (fun q => rfTerminal (f q) (g q)) := by sorry

theorem rfTerminal_reverse_print (hf : Fast f) (hg : Fast g) :
    Uniform parameters (fun q => rfTerminalWidth (f q) (g q)) (fun q => dagger (rfTerminal (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sampler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical zero-work entries including every off-control sector -/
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
def rfWeight (v : Bits (rfControl n a p)) (j i : Fin (2^a))
    (t : Fin (2^p)) (coin : Bool) : ℂ :=
  boolPhase (rfPhase (sampleBits v j i t coin))

def rfSignedMirror (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :=
  widen hu (kick (rfTest n a p)) ++ mirrorPair hm

theorem rfSignedMirror_run (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    run (rfSignedMirror hu hm) (basisPad N (sampleBits v₀ j₁ i₁ s₁ coin)) =
      rfWeight v₀ j₁ i₁ s₁ coin • basisPad N (sampleBits v₀ i₁ j₁ s₁ coin) := by sorry

def rfSampled (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :=
  let c := widen (draw_room hm) (draw (rfControl n a p) a p)
  c ++ rfSignedMirror hu hm ++ dagger c

theorem rfSampled_state (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    run (widen (draw_room hm) (draw (rfControl n a p) a p))
        (run (rfSampled hu hm) (sampleTag N v₀ j₁)) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        rfWeight v₀ j₁ i t coin • basisPad N (sampleBits v₀ i j₁ t coin) := by sorry

theorem rfSampled_entry (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    ⟪sampleTag N v₁ i₁,run (rfSampled hu hm) (sampleTag N v₀ j₁)⟫_ℂ =
      if v₁=v₀ then ((2:ℂ)^drawWidth a p)⁻¹ *
        ∑ t : Fin (2^p), ∑ coin : Bool, rfWeight v₀ j₁ i₁ t coin else 0 := by sorry

def rfCalibrated (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) : Circuit (N+(2*a+1)) :=
  widen (Nat.le_add_right _ _) (rfSampled hu hm) ++ carry N [tilt (2*a)]

theorem rfCalibrated_entry (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    ⟪sampleTag (N+(2*a+1)) v₁ i₁,
      run (rfCalibrated hu hm) (sampleTag (N+(2*a+1)) v₀ j₁)⟫_ℂ =
      if v₁=v₀ then (sin (angle (2^a)):ℂ) *
        (∑ t : Fin (2^p), ∑ coin : Bool, rfWeight v₀ j₁ i₁ t coin) / ((2:ℂ)^p * 2)
        else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Join Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform printed NAND circuits on the row, data and paired alphabets -/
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

theorem mbTag_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbTag (ha i)) := by sorry

theorem mbLetter_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbLetter (ha i)) := by sorry

theorem mbJoin_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbJoin (ha i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End Gate TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation of the relabeled Horner gates and the enclosing circuit -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span Family)

open Control (place)
open MainHorner (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem modes_fast (hf : Fast f) : Fast (fun z => modes (f z)) := by sorry

theorem sum_fast (hf : Fast f) (he : Fast e) (hb : Fast b) :
    Fast (fun z => SumWidth (f z) (e z) (b z)) := by sorry

theorem width_fast (hf : Fast f) (hu : Fast u) (he : Fast e) (hb : Fast b) :
    Fast (fun z => widthAll (f z) (u z) (e z) (b z)) := by sorry

theorem difference_fast {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun z => x z - y z) := by sorry

theorem regSize_fast (hf : Fast f) (hp : Fast u) (hκ : Fast e) :
    Fast (fun z => regSize (f z) (u z) (2*e z)) := by sorry

theorem extra_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) :
    Fast (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) := by sorry

theorem gate_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => gate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by sorry

end FourierSchur.MainShearEnd

end
end
