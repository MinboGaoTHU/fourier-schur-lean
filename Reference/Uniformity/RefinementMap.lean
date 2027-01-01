import Reference.Uniformity.PositiveForwardSite
import Reference.CircuitAssembly.StablePrint
import Reference.Uniformity.PositiveVariableMiddleDecode

-- Small Uniform Chronology Refinement Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit sample and trial ports on the translated-content register -/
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

def rfBus (z a l : ℕ) := zeroHigh z a (fun i => l+i)

theorem rfBus_safe {l : ℕ} (h : l+a≤N) (hz : z<N) (w : ℕ) : Accepts N w (rfBus z a l) := by sorry

theorem rfBus_read {l : ℕ} {x : BitVec a}
    (hz : FixedPair v z) (hx : AtBits v l (code x)) (hw : a≤w) :
    Stores v (rfBus z a l) (BitVec.ofNat w x.toNat) := by sorry

def rfMapRows (n w a p b : ℕ) :=
  let l := n*w
  let z := sampleWidth l a p
  concatAt 2 firstPair (rfTestRows (z+2) z w n b p (wordAt 0 w)
    (rfBus z a (l+a)) (rfBus z a l) (rfBus z p (l+a+a)) (rfBus z 1 (l+a+a+p)))

def rfMapOut (n w a p b : ℕ) :=
  let l := n*w
  let z := sampleWidth l a p
  rfTestOutput (z+2) z w n b p (rfBus z a l) (rfBus z p (l+a+a)) (rfBus z 1 (l+a+a+p))

theorem rfMap_valid (n a p b : ℕ) (hw : 0<w) :
    Live (sampleWidth (n*w) a p) (2+rfTestPrice n w) (rfMapRows n w a p b) ∧
    rfMapOut n w a p b < sampleWidth (n*w) a p + (2+rfTestPrice n w) := by sorry

def rfMap (n a p b : ℕ) (hw : 0<w) : BinaryMap (sampleWidth (n*w) a p) 2 where
  count := 2+rfTestPrice n w
  rows := rfMapRows n w a p b
  out := fun _ => rfMapOut n w a p b
  pos := by decide
  safe := (rfMap_valid n a p b hw).1
  ready := fun _ _ => (rfMap_valid n a p b hw).2
end FourierSchur.SmallUniform

end
end

-- Main Bundle Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact constant division for splitting a paired symbol -/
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

def mbShift (a : ℕ) := bits (a+1)*3
def mbRadix (a : ℕ) := 2^mbShift a
def mbScale (a : ℕ) := mbRadix a / a + 1
def mbWidth (a : ℕ) := mbShift a + mbShift a + 1

theorem mbRadix_bound (a : ℕ) : (a+1)^3 ≤ mbRadix a := by sorry

theorem mbWidth_pos (a : ℕ) : 0<mbWidth a := by sorry

theorem mbPair_bound (a : ℕ) : (a+1)*a ≤ mbRadix a := by sorry

theorem mbScale_bound (a : ℕ) : mbScale a ≤ 2*mbRadix a := by sorry

theorem mbProduct_bound {z : ℕ} (hz : z<(a+1)*a) : z*mbScale a < 2^mbWidth a := by sorry

theorem mbQuotient (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    (finProdFinEquiv (i,j)).val * mbScale a / 2^mbShift a = i.val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Connect Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading component descriptions back from a common-width gate listing -/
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

open NandCompiler (zeros)
open SchurCode (pack)

open SchurSlice (W)
open Control GridFlagAux ShuffleLift
variable {n d m N w b a j k t u z q p : ℕ} {f g h l e : ℕ → ℕ}
variable {n' d' q' a' N' : ℕ → ℕ}

namespace PositiveConnect

theorem empty_print (hf : Fast f) :
    Uniform parameters f (fun _ => []) := by sorry

theorem narrow (h : n ≤ N) {c : Circuit n} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (widen h c) rows) :
    List.Forall₂ (Describes p) c rows := by sorry

theorem splitRows {A B : Circuit n} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (A ++ B) rows) :
    ∃ a b, rows = a ++ b ∧ List.Forall₂ (Describes p) A a ∧ List.Forall₂ (Describes p) B b := by sorry

theorem untie {A : Circuit n} {B : Circuit m} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) (pvTie A B) rows) :
    ∃ a b, rows = a ++ b ∧ List.Forall₂ (Describes p) A a ∧ List.Forall₂ (Describes p) B b := by sorry

theorem transfer {C D : ∀ i, Circuit (f i)} (hc : Uniform parameters f C)
    (hl : ∀ i, (C i).length = (D i).length)
    (hr : ∀ i p rows, List.Forall₂ (Describes p) (C i) rows →
      List.Forall₂ (Describes p) (D i) rows) : Uniform parameters f D := by sorry

end PositiveConnect

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform forward and adjoint projection errors -/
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

def pcTarget (N : ℕ) (x : BitVec w) :=
  ∑ f : Bool, (pcAmp x f:ℂ) • basisPad N (pcLabel x f)

theorem pcNorm (x : BitVec w) :
    (∑ f : Bool, (pcAmp x f:ℂ) * pcAmp x f) = 1 := by sorry

theorem pcInput_norm (b : Bits n) : ‖basisPad N b‖ = 1 := by sorry

theorem pcTarget_norm (h : w+1≤N) (x : BitVec w) : ‖pcTarget N x‖ = 1 := by sorry

theorem pcAngle : (Real.sin (GridAmplification.angle 1):ℂ) = ((1/2:ℝ):ℂ) := by sorry

theorem pcRate_vector (x : BitVec w) (f : Bool) (p : ℕ) (b : Bits n) :
    ‖(pcRate x f p:ℂ) • basisPad N b - ((1/2:ℝ):ℂ) • ((pcAmp x f:ℂ) • basisPad N b)‖ ≤
      ((2:ℝ)^p)⁻¹ := by sorry

theorem pcForward_error (x : BitVec w) (p : ℕ) :
    ‖tagProject (w+1) (pcRoom w p) (run (pcWave w p) (basisPad (pcRoom w p) (code x))) -
      (Real.sin (GridAmplification.angle 1):ℂ) • pcTarget (pcRoom w p) x‖ ≤ 2*((2:ℝ)^p)⁻¹ := by sorry

theorem pcReverse_error (x : BitVec w) (p : ℕ) :
    let N := pcRoom w p
    ‖tagProject w N ((run (pcWave w p)).symm (pcTarget N x)) -
      (Real.sin (GridAmplification.angle 1):ℂ) • basisPad N (code x)‖ ≤ 2*((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Program Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact row count is affine in the exponent length. Its coefficients are polynomial in the precision and radial depth. -/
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

def fee (p l b : ℕ) :=
  let t := (timesC p).count
  let g := scaledFee p + gaussFee p l
  let base := (scaledFee p+4+t)+g+t
  (0+g+t)+(base+powerFee p b)+t

theorem program_count (n b p l : ℕ) : (program n b p l).count = fee p l b := by sorry

theorem fee_mono (p l : ℕ) {a b : ℕ} (h : a ≤ b) : fee p l a ≤ fee p l b := by sorry

theorem fee_cost (hp : IsPolynomial P) (hl : IsPolynomial L) (hb : IsPolynomial B) :
    IsPolynomial (fun q => fee (P q) (L q) (B q)) := by sorry

theorem fee_fast (hp : Small P) (hl : Small L) (hb : Fast B) :
    Fast (fun q => fee (P q) (L q) (B q)) := by sorry

theorem precision_small (hk : Small K) : Small (fun q => precision (K q)) := by sorry

theorem depth_small (hk : Small K) : Small (fun q => depth (K q)) := by sorry

theorem precision_cost : IsPolynomial precision := by sorry

theorem depth_cost : IsPolynomial depth := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact program charges for a three-shear pass -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

def cap (F : Family τ) (hn : 0<n) (hw : 0<w) :=
  30*(w+1)^2*n*n + (F.low hn hw).count

theorem cap_base (hc : k ≤ 30*(w+1)^2) : k*n*n ≤ cap F hn hw := by sorry

theorem cap_three : 3 ≤ cap F hn hw := by sorry

theorem cap_span (hq : q≤w) : span n q ≤ cap F hn hw := by sorry

theorem cap_atom (op : WordOp) (hq : 0<q) (h : q≤w) :
    (arith op hn hq).count ≤ cap F hn hw := by sorry

theorem cap_fill (m : ℕ) (a : Fin n → Fin n → ℕ) :
    (fill hn hw m a).count ≤ cap F hn hw := by sorry

theorem cap_trim (hq : 0<q) (hb : b+1+q≤w) :
    (trim hn hw hq hb).count ≤ cap F hn hw := by sorry

theorem charge_c (A : BinaryMap p q) (B : BinaryMap q m) :
    (B.comp A).count = A.count+B.count := by sorry

theorem charge_p (A : BinaryMap p q) (B : BinaryMap p m) :
    (A.pair B).count = A.count+B.count := by sorry

theorem charge_d (A : BinaryMap p m) (B : BinaryMap q k) :
    (duo hp hq A B).count = 0+A.count+(0+B.count) := by sorry

theorem charge_i (hp : 0<p) : (positiveId hp).count = 0 := by sorry

theorem charge_l (hp : 0<p) (q : ℕ) : (BinaryMap.fst hp q).count = 0 := by sorry

theorem charge_r (p : ℕ) (hq : 0<q) : (BinaryMap.snd p hq).count = 0 := by sorry

theorem charge_e (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (extend hn hp hw).count = 0 := by sorry

theorem charge_t (hn : 0<n) (hw : 0<w) :
    (transpose hn hw).count = 0 := by sorry

theorem cap_mul : (mult F hn hw).count ≤ 6*cap F hn hw := by sorry

theorem cap_vec (op : WordOp) (hq : 0<q) (h : q≤w) :
    (vector op hn hq).count ≤ 2*cap F hn hw := by sorry

theorem cap_minus : (minus hn hw).count ≤ 2*cap F hn hw := by sorry

theorem cap_turn (t : Bool) : (turnMap hn hw t).count ≤ 2*cap F hn hw := by sorry

theorem cap_center (hq : 0<q) : (center hn hq hw).count ≤ 6*cap F hn hw := by sorry

theorem cap_shift (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (shift F hn hw hq hb t).count ≤ 16*cap F hn hw := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Placement of the actual Horner gate list on the packed registers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux CountLayout ShearEndLayout
open NandCompiler (ket join zeros quantum quantum_ket clean_ket expand)
open SmallUniform (basisPad basisPad_trailing)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainShear (Family)
open MainHorner (room program reg_fit program_run)
open scoped Classical ShearGatesPhysical

variable {n p κ t a r w s m : ℕ} {τ : ℝ}

def pads (L : Layout m w (s+a)) (e : w+a = r) : Layout m r s :=
  adjust (promote L (turn (flat s a))) (finCongr e.symm)

theorem pads_embed (L : Layout m w (s+a)) (e : w+a = r) (x : Bits w) :
    embed L (ket x) = embed (pads L e) (basisPad r x) := by sorry

def programLayout (n p κ t a : ℕ) (e : regSize n p (2*κ)+a=r) :
    Layout (widthAll n p κ t+a) r (t+B (modes n)) :=
  pads (activeLayout n p κ t a) e

theorem placed {F : Block n p → Mat n} (t : ℕ) (e : regSize n p (2*κ)+a=r)
    (C : Circuit r) (hc : ∀ x : ShearGatesCost.Reg n p (2*κ),
      run C (basisPad r (reg x)) =
        basisPad r (reg (ShearGatesPhysical.relative F (2*κ) x))) :
    Applied (κ:=κ) (a:=a) (t:=t) F (place (programLayout n p κ t a e) C) := by sorry

def extra (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  room F hn hp hk d - regSize n p (2*κ)

theorem total (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regSize n p (2*κ) + extra F hn hp hk d = room F hn hp hk d := by sorry

def gate (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (program F hn hp hk d)

theorem gate_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    (gate F hn hp hk d t).length = (program F hn hp hk d).length := by sorry

theorem gate_applied (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=extra F hn hp hk d) (t:=t) (control κ d (work p κ d)) (gate F hn hp hk d t) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible layout change on the full reference and control superposition -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
open MainShearEnd (modes widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)
open SchurControl (carry)
open TensorShear (embed)
open SchurFront (VariableInput)
open TensorCall (controlled state Sample)
variable [NeZero L]

abbrev extra (a κ t : ℕ) := MainShearEnd.N (modes a) κ+t
abbrev visible (L a p : ℕ) := shell a p (width (Header L))
abbrev innerSpan (L a p κ t b : ℕ) := width (Header L)+(widthAll a p κ t+b)

def exposed (v : State (T L a) a p L) : Space (visible L a p) :=
  ∑ h, ∑ r : T L a, ∑ u : ↥(cutoff a L),
    v r h u • ket (exterior h (code (header r.val)) u)

theorem exposed_eq (ha : 2≤a) (μ : Block a p → ℂ) (x : Block a p → VariableInput L a) :
    exposed (state ha μ x) = controlled matrix (MainTensor.counts ha ∘ x) μ := by sorry

theorem embedded_eq (κ t b : ℕ) (v : State (T L a) a p L) :
    embed (MainShearEnd.encode κ t b v) =
      ∑ h : Block a p, ∑ r : T L a, ∑ u : ↥(cutoff a L),
        v r h u • ket (interior h (code (header r.val)) u (extra a κ t) b) := by sorry

abbrev layoutSpan (L a p κ t b : ℕ) := visible L a p + innerSpan L a p κ t b + 2 + 2 + 3

theorem leftFit (L a p κ t b : ℕ) : visible L a p ≤ layoutSpan L a p κ t b := by sorry

theorem rightFit (L a p κ t b : ℕ) : innerSpan L a p κ t b ≤ layoutSpan L a p κ t b := by sorry

def layout (ha : 2≤a) (L p κ t b : ℕ) : Circuit (layoutSpan L a p κ t b) :=
  codec (incoming ha p (width (Header L)) (extra a κ t) b)
    (outgoing ha p (width (Header L)) (extra a κ t) b)

theorem layout_run (ha : 2≤a) (hL : L≤a^2) (κ t b : ℕ) (v : State (T L a) a p L) :
    run (layout ha L p κ t b) (ReachPad (leftFit L a p κ t b) (exposed v)) =
      ReachPad (rightFit L a p κ t b) (embed (MainShearEnd.encode κ t b v)) := by sorry

theorem layout_inverse (ha : 2≤a) (hL : L≤a^2) (κ t b : ℕ) (v : State (T L a) a p L) :
    run (dagger (layout ha L p κ t b))
      (ReachPad (rightFit L a p κ t b) (embed (MainShearEnd.encode κ t b v))) =
      ReachPad (leftFit L a p κ t b) (exposed v) := by sorry

theorem layout_fee (ha : 2≤a) (L p κ t b : ℕ) :
    (layout ha L p κ t b).length ≤ 12*(2+2) + visible L a p + 2*innerSpan L a p κ t b := by sorry

end FourierSchur.MainShear

end
end

-- Main Shear Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary generator for both changes of layout -/
set_option autoImplicit false
set_option maxHeartbeats 84000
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
open MainShearEnd (modes widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)

theorem modes_fast (hf : Fast f) : Fast (fun q => modes (f q)) := by sorry

theorem field_fast (hf : Fast f) : Fast (fun q => bits (f q)) := by sorry

theorem labelSpan_fast (hf : Fast f) : Fast (fun q => labelSpan (f q)) := by sorry

theorem fullSpan_fast (hf : Fast f) : Fast (fun q => fullSpan (f q)) := by sorry

theorem control_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => MainShearEnd.controlWidth (f q) (g q)) := by sorry

theorem header_fast (hf : Fast f) : Fast (fun q => width (Header (f q))) := by sorry

theorem result_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => result (f q) (g q)) := by sorry

theorem shell_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => shell (f q) (g q) (e q)) := by sorry

theorem core_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) (hu : Fast u) :
    Fast (fun q => core (f q) (g q) (e q) (z q) (u q)) := by sorry

def paddedLayer (a p A Z : ℕ) :=
  joinAt Z (fun _ => shell a p A)
    (stretch (result a p+A) (shell a p A) (a*a) (bits (a*a)) (bits (modes a)))

def registerLayer (a p A Z : ℕ) :=
  joinAt (Z+fullSpan a) (paddedLayer a p A Z) id

def scratchLayer (a p A Z : ℕ) :=
  joinAt (Z+fullSpan a+MainShearEnd.controlWidth a p) (registerLayer a p A Z)
    (fun _ => shell a p A)

def plugs (a p A Z : ℕ) :=
  joinAt A (offset (result a p)) (scratchLayer a p A Z)

theorem plugs_out (ha : 2≤a) (p A Z b : ℕ) :
    (incoming ha p A Z b).out = plugs a p A Z := by sorry

theorem constBits_fast (hf : Fast f) : TableBits (fun q _ => f q) := by sorry

set_option diagnostics true in
theorem pad_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => paddedLayer (f q) (g q) (e q) (z q)) := by sorry

theorem register_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => registerLayer (f q) (g q) (e q) (z q)) := by sorry

theorem scratch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => scratchLayer (f q) (g q) (e q) (z q)) := by sorry

theorem plugs_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) :
    TableBits (fun q => plugs (f q) (g q) (e q) (z q)) := by sorry

theorem incoming_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z)
    (ha : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => incoming (ha q) (g q) (e q) (z q) (u q)) := by sorry

theorem outgoing_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hz : Fast z) (hu : Fast u)
    (ha : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => outgoing (ha q) (g q) (e q) (z q) (u q)) := by sorry

end FourierSchur.MainShear

end
end

-- Main Horner Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer budget from one arithmetic pass to the reversible circuit -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

theorem cap_diag (m : ℕ) (a : ℤ) : (diagonal hn hw m a).count ≤ 2*cap F hn hw := by sorry

theorem cap_step (hp : 0<p) (κ d i : ℕ) :
    (step F hn hp hw κ d i).count ≤ 12*cap F hn hw := by sorry

theorem cap_process (hp : 0<p) (κ d : ℕ) :
    (process F hn hp hw κ d).count ≤ (2+20*depth κ)*cap F hn hw := by sorry

theorem cap_push (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (pushMap F hn hw hq hb t).count ≤ 18*cap F hn hw := by sorry

theorem cap_forward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    (forward F hn hp hk d).count ≤ (56+20*depth κ)*cap F hn (work_pos p κ d) := by sorry

theorem cap_pull (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    (pullMap F hn hw hq hb t).count ≤ 18*cap F hn hw := by sorry

theorem cap_backward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    (backward F hn hp hk d).count ≤ (56+20*depth κ)*cap F hn (work_pos p κ d) := by sorry

theorem cap_program (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    room F hn hp hk d + (program F hn hp hk d).length ≤
      (1600+520*depth κ)*cap F hn (work_pos p κ d) := by sorry

end FourierSchur.MainHorner

end
end
