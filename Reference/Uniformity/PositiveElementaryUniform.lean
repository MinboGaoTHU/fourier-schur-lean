import Reference.Uniformity.PositiveElementaryValues
import Reference.CircuitAssembly.Dyadic
import Reference.ExteriorPowers.WireOperations
import Reference.PulseCircuits.WireRows
import Reference.Uniformity.DenseIOLayoutMap
import Reference.Gaussian.CutoffCircuit
import Reference.AlphabetCircuits.ActiveKeysAmplitude
import Reference.PulseCircuits.VisitAlgorithm
import Reference.AlphabetCircuits.ActiveKeysJoint

-- Small Uniform Chronology Positive Elementary Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean reversible circuits and Definition 2.1 printers for the four grid operations

Even for a binary input L, the output gate count pays for materializing a unary
copy of L. This permits the exact rational coefficients to be computed by the
uniform machine without extra advice. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open BitCircuit (code)
open NandCompiler (join)
open CBuildFixed (w Word)

namespace PositiveElementary
variable {n m : ℕ} {X : Bits n} {Y : Bits m}

def gateRoom (F : BinaryMap n m) := n+m+F.count+3
def gridCircuit (F : BinaryMap n m) : Circuit (gateRoom F) := mapEmit F le_rfl

theorem physical_fee (F : BinaryMap n m) :
    m ≤ (gridCircuit F).length ∧ (gridCircuit F).length ≤ 12*F.count+m := by sorry

theorem physical_clean {F : BinaryMap n m} (h : ComputesBits F X Y) :
    run (gridCircuit F) (basisPad (gateRoom F) X) = basisPad (gateRoom F) (join X Y) := by sorry

theorem physical_print {u v : ℕ → ℕ} {F : ∀ a, BinaryMap (u a) (v a)}
    (hu : Fast u) (hv : Fast v) (hf : BinaryPrinted F) :
    Uniform parameters (fun a => gateRoom (F a)) (fun a => gridCircuit (F a)) := by sorry

theorem unary_print {F : ∀ L, BinaryMap (w L) (w L)}
    (hf : ∀ {L : ℕ → ℕ}, Small L → BinaryPrinted (fun a => F (L a))) :
    Uniform parameters (fun L => gateRoom (F L)) (fun L => gridCircuit (F L)) := by sorry

open ElementarySize (IsPolynomial const)

theorem physical_cost {u v : ℕ → ℕ} {F : ∀ L, BinaryMap (u L) (v L)}
    (hu : IsPolynomial u) (hv : IsPolynomial v)
    (hf : IsPolynomial (fun L => (F L).count)) :
    IsPolynomial (fun L => gateRoom (F L)) ∧
      ∃ P : Polynomial ℕ, ∀ L, (gridCircuit (F L)).length ≤ P.eval L := by sorry

end PositiveElementary

open PositiveElementary (gateRoom gridCircuit physical_fee physical_cost physical_clean physical_print
  unary_print grid_poly grid_fast)

theorem positiveLog_uniform :
    Uniform parameters (fun L => gateRoom (positiveLogMap L)) (fun L => gridCircuit (positiveLogMap L)) := by sorry

theorem positiveExp_uniform :
    Uniform parameters (fun L => gateRoom (positiveExpMap L)) (fun L => gridCircuit (positiveExpMap L)) := by sorry

theorem positiveInv_uniform :
    Uniform parameters (fun L => gateRoom (positiveInv L)) (fun L => gridCircuit (positiveInv L)) := by sorry

theorem positiveMul_uniform :
    Uniform parameters (fun L => gateRoom (positiveMul L)) (fun L => gridCircuit (positiveMul L)) := by sorry

theorem positiveLog_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveLogMap L)) (basisPad (gateRoom (positiveLogMap L)) (code x)) =
      basisPad (gateRoom (positiveLogMap L)) (join (code x) (code (positiveLogWord L x))) := by sorry

theorem positiveExp_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveExpMap L)) (basisPad (gateRoom (positiveExpMap L)) (code x)) =
      basisPad (gateRoom (positiveExpMap L)) (join (code x) (code (positiveExpWord L x))) := by sorry

theorem positiveInv_clean (L : ℕ) (x : Word L) :
    run (gridCircuit (positiveInv L)) (basisPad (gateRoom (positiveInv L)) (code x)) =
      basisPad (gateRoom (positiveInv L)) (join (code x) (code (CBuildFixed.invWord L x))) := by sorry

theorem positiveMul_clean (L : ℕ) (x y : Word L) :
    run (gridCircuit (positiveMul L)) (basisPad (gateRoom (positiveMul L)) (join (code x) (code y))) =
      basisPad (gateRoom (positiveMul L)) (join (join (code x) (code y)) (code (ElementaryFixed.mul x y))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Deploy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Correctness for exactly the circuits emitted at the paired public key, including both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

variable {U : Bool → ℕ → ℕ}
def good (Z : Circuit s) (A : ℝ) (r z : ℕ)
    (V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)) : Prop :=
  let K := sites z
  let L := height z
  let D := ambient z
  let a := budget A r
  allSizes a 1 ≤ L ∧
  dataWidth K (high z) (low z) ≤ bound K L a 1 ∧
  ∃ hc : Restrict.Fits (high z) (low z) K (cutoff z) D,
    ∀ i, valid (u:=U i z) (b:=supplyBits A r z) Z (Visit.controls K L D-1)
      (count K L D a 1 i) (bound K L a 1)
      (cutoff_fits z) (ambient_fits z) hc i (Real.exp (-(a+1+1)*L)) (fun j => V i z j.val)

theorem output_valid (hA : 0 ≤ A) {z : ℕ}
    {V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)}
    (h : good (U:=U) Z A r z V) :
    inOrder Z (output (U:=U) hA r V z) (precision A r z)
      (sites z) (ambient z) (cutoff z) (height z) (budget A r) 1 := by sorry

theorem retarget {z : ℕ} {F : Circuit N}
    (h : inOrder Z F (precision A r z) (sites z) (ambient z) (cutoff z)
      (height z) (budget A r) 1)
    (e : height z = L ∧ ambient z = D ∧ sites z = K ∧ cutoff z = j) :
    inOrder Z F (callBits L (A+4+6) 1 r) K D j L (budget A r) 1 := by sorry

theorem output_key (hA : 0 ≤ A) (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D)
    {V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)}
    (h : good (U:=U) Z A r (Nat.pair (key (0,0,K,D,L-1)) j) V) :
    inOrder Z (output (U:=U) hA r V (Nat.pair (key (0,0,K,D,L-1)) j))
      (callBits L (A+4+6) 1 r) K D j L (budget A r) 1 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse Zero
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform output for zero-bit words, including the singleton permutation -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open Polynomial (eval_add eval_X eval_C)
open NandCompiler (join)

theorem fsZero_extend {W : ℕ → ℕ} {D : ∀ w, Circuit (W w)}
    (h0 : D 0 = []) (hg : Small g)
    (hu : ∀ f : ℕ → ℕ, Small f → (∀ q, 0<f q) →
      Uniform parameters (fun q => W (f q)) (fun q => D (f q))) :
    Uniform parameters (fun q => W (g q)) (fun q => D (g q)) := by sorry

theorem fsZero_run {x y : Bits 0} {C : Circuit N} (h : C = []) :
    run C (basisPad N x) = basisPad N y := by sorry

theorem fisherSparse_zero : fisherSparse 0 = [] := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Literal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared physical device at the selected accuracy for both the state model and the contiguous machine layout. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

open Visit.Printer (Outputs)
variable {σ : ℝ}

theorem literal (hσ : Rank.omega < σ) (hA : 0 ≤ A) (r : ℕ) :
    let a := budget A r
    ∃ Q : Bool → All.clocks (Tape.inner (requested (A+4) r+1)) (growth 1),
      (∀ i, Outputs a 1 i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let K := upper x
           let L := All.L x
           let D := All.d x
           allSizes a 1 ≤ L → ∀ hx : 0 < K, 1 ≤ D →
        (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp L →
        receipts a 1 Q x hx ∧
        ∃ s, ∃ Z : Circuit s, installed Z K L D a 1 σ F G t E ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ D →
            ∃ N, ∃ V : Circuit N, inOrder Z V (callBits L (A+4+6) 1 r) K D j L a 1 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Full binary shift parameters, including the zero-width permutation -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join)

theorem fsCodec_lower (F : BinaryMap n m) (G : BinaryMap m n) : m ≤ (codec F G).length := by sorry

theorem fisherSparse_run_all (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val)))) =
    basisPad (fisherSparseWidth w) (join (cosetVector s.val)
      (cosetVector (fun i => (Fisher.permute s.val s.property y).val i))) := by sorry

theorem fisherSparse_reverse_all (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (dagger (fisherSparse w)) (basisPad (fisherSparseWidth w)
      (join (cosetVector s.val) (cosetVector (fun i => (Fisher.permute s.val s.property y).val i)))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val))) := by sorry

theorem fisherSparse_lower (w : ℕ) : w ≤ (fisherSparse w).length := by sorry

theorem fisherSparse_print_all (hw : Fast g) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => fisherSparse (g q)) := by sorry

theorem fisherSparse_reverse_print_all (hw : Fast g) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => dagger (fisherSparse (g q))) := by sorry

theorem fisherSparse_bound_all (w : ℕ) :
    (fisherSparse w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherSparseWidth w ≤ 1000000*2^w*(w+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Literal Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared physical device at the selected accuracy for both the state model and the contiguous machine layout. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

open Visit.Printer (Outputs)
variable {σ : ℝ}

def bothPresent (K L D r : ℕ) (A σ F G : ℝ) (t E : ℕ) :=
  ∃ s, ∃ Z : Circuit s, installed Z K L D (budget A r) 1 σ F G t E ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ D →
      ∃ N, ∃ V : Circuit N, inOrder Z V (callBits L (A+4+6) 1 r) K D j L (budget A r) 1

theorem literal_key (hσ : Rank.omega < σ) (hA : 0 ≤ A) (r : ℕ) :
    let a := budget A r
    ∃ Q : Bool → All.clocks (Tape.inner (requested (A+4) r+1)) (growth 1),
      (∀ i, Outputs a 1 i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes a 1, ∀ K D : ℕ, 0 < K → 1 ≤ D →
        (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp L →
        (∃ hx, receipts a 1 Q (key (0,0,K,D,L-1)) hx) ∧
        bothPresent K L D r A σ F G t E := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Small Uniform Chronology Fisher Sparse Product Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A standalone single-register realization of the Fisher–Yates product -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join zeros)

def fsBare (w : ℕ) := fsSize w + 1

theorem fsBare_inputs (w : ℕ) : Available (fsBare w+2) (2^w) w (wordAt 0 w) := by sorry

def fsOutPort (w : ℕ) (X : DataBank) :=
  joinAt (fsSize w) (interleave w X) (fixedWord (fsBare w) 0)

theorem fsOutPort_before (hz : fsBare w+2≤n) (ha : Available n (2^w) w X) :
    Accepts n (fsBare w) (fsOutPort w X) := by sorry

theorem fsOutPort_read {y : Vec w} (hz : FixedPair v (fsBare w)) (hy : WordBank v X y) :
    Reads v (fsOutPort w X) (join (cosetVector y) (zeros 1)) := by sorry

def fsDirect (w : ℕ) : BinaryMap (fsBare w) (fsBare w) where
  count := 2 + fsFwdPrice w
  rows := concatAt 2 firstPair (fsFwd (fsBare w+2) w (fsBare w) (wordAt 0 w))
  out := fsOutPort w (fsFwdBank (fsBare w+2) w (fsBare w) (wordAt 0 w))
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (fsFwd_safe le_rfl (fsBare_inputs w))
  ready := by
    rw [← Nat.add_assoc]
    exact fsOutPort_before (Nat.le_add_right ..) (fsFwd_before le_rfl (fsBare_inputs w))

def fsRetract (w : ℕ) : BinaryMap (fsBare w) (fsBare w) where
  count := 2 + fsInvPrice w
  rows := concatAt 2 firstPair (fsInvRows (fsBare w+2) w (fsBare w) (wordAt 0 w))
  out := fsOutPort w (fsInvBank (fsBare w+2) w (wordAt 0 w))
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (fsInv_safe le_rfl (fsBare_inputs w))
  ready := by
    rw [← Nat.add_assoc]
    exact fsOutPort_before (Nat.le_add_right ..) (fsInv_before (fsBare_inputs w))

theorem fsDirect_correct (y : Vec w) :
    ComputesBits (fsDirect w) (join (cosetVector y) (zeros 1))
      (join (cosetVector (fsMap y)) (zeros 1)) := by sorry

theorem fsRetract_correct {y : Vec w} (hy : Valid y) :
    ComputesBits (fsRetract w) (join (cosetVector (fsMap y)) (zeros 1))
      (join (cosetVector y) (zeros 1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Product Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The standalone reversible Fisher–Yates circuit and its exact inverse -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join zeros)

def fisherProductWidth (w : ℕ) :=
  fsBare w + fsBare w + (2+fsFwdPrice w) + (2+fsInvPrice w) + 3
def fisherProduct (w : ℕ) : Circuit (fisherProductWidth w) :=
  codec (fsDirect w) (fsRetract w)

theorem fisherProduct_fit (w : ℕ) : 2^w*w ≤ fisherProductWidth w := by sorry

theorem fisherProduct_run {y : Vec w} (hy : Valid y) :
    run (fisherProduct w) (basisPad (fisherProductWidth w) (cosetVector y)) =
      basisPad (fisherProductWidth w)
        (cosetVector (fun i => Fisher.block y 0 (2^w) i)) := by sorry

theorem fisherProduct_reverse {y : Vec w} (hy : Valid y) :
    run (dagger (fisherProduct w)) (basisPad (fisherProductWidth w)
      (cosetVector (fun i => Fisher.block y 0 (2^w) i))) =
    basisPad (fisherProductWidth w) (cosetVector y) := by sorry

theorem fisherProduct_lower (w : ℕ) : w ≤ (fisherProduct w).length := by sorry

theorem fisherProduct_bound (w : ℕ) :
    (fisherProduct w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherProductWidth w ≤ 1000000*2^w*(w+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform standalone permutation product with padding to arbitrary lengths -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem fsBare_fast (hw : Small g) : Fast (fun q => fsBare (g q)) := by sorry

theorem fsOutPort_fast (hw : Small g) (hs : BinaryBank S) :
    TableBits (fun q => fsOutPort (g q) (S q)) := by sorry

theorem fsDirect_print (hw : Small g) : BinaryPrinted (fun q => fsDirect (g q)) := by sorry

theorem fsRetract_print (hw : Small g) : BinaryPrinted (fun q => fsRetract (g q)) := by sorry

theorem fisherProductWidth_fast (hw : Small g) :
    Fast (fun q => fisherProductWidth (g q)) := by sorry

theorem fisherProduct_small_print (hw : Small g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => fisherProduct (g q)) := by sorry

theorem fisherProduct_print (hw : Fast g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => fisherProduct (g q)) := by sorry

theorem fisherProduct_reverse_print (hw : Fast g) :
    Uniform parameters (fun q => fisherProductWidth (g q)) (fun q => dagger (fisherProduct (g q))) := by sorry

theorem fisherProduct_padded_bound (hn : 0<n) :
    (fisherProduct (bits n)).length ≤ 2000000*n*(bits n+1)^5 ∧
    fisherProductWidth (bits n) ≤ 2000000*n*(bits n+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Fan Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual width, precision and row-indexed supply used by the two-orientation query driver. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)

def fanCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : fanMachine A r u T) (z : ℕ) :=
  output (U:=fanWork A r u T) hA r (fanRow A r u T V) z

def fanSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => fanWork A r u T i z)

theorem fanSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (fanSize A r u T) := by sorry

theorem fanCircuit_uniform (hA : 0 ≤ A) {V : fanMachine A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters (fanSize A r u T) (fanCircuit hA r u T V) ∧
    Generation.Uniform parameters (fanSize A r u T) (fun z => dagger (fanCircuit hA r u T V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary external labels and many-to-one rounding. Two labels may have
identical clock words while carrying different real times. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

variable {I : Type*} {q n : ℕ}
open Restrict (act)

abbrev paddedInputs (q p w K s d : ℕ) :=
  Bits (2*q+4) → Restrict.Raw p w K s d

def retainedTimes (Y : I → Bits (2*q+4) → ℝ) (v : I → paddedInputs q p w K s d) : Prop :=
  ∀ i t, v i t ≠ 0 → |Y i t| ≤ (s:ℝ)/d ∧ paddedClock q s d (Y i t) = t

theorem times_supported (hs : 1 ≤ s) (hd : 1 ≤ d)
    {Y : I → Bits (2*q+4) → ℝ} {v : I → paddedInputs q p w K s d}
    (hy : retainedTimes Y v) (i : I) (t : Bits (2*q+4)) (h : v i t ≠ 0) :
    |Signed.duration q t| ≤ 1 := by sorry

theorem timedDistance (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L A C)
    (B : paddedInputs q p w K s d → Space n)
    (hb : ∀ v u, ‖B v - B u‖^2 = ∑ t, ‖v t-u t‖^2)
    (Y : Bits (2*q+4) → ℝ) (v : paddedInputs q p w K s d)
    (hy : ∀ t, v t ≠ 0 → |Y t| ≤ (s:ℝ)/d ∧ paddedClock q s d (Y t) = t) :
    ‖B (fun t => act dual (Signed.duration q t) (v t)) -
      B (fun t => paddedAction dual (Y t) (v t))‖ ≤
      Real.sqrt (∑ t, ‖v t‖^2) * Real.exp (-A*L) := by sorry

theorem paddedReference (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L (A+1) C)
    (B : paddedInputs q p w K s d → Space n) (G : Circuit n)
    (hb : ∀ v u, ‖B v - B u‖^2 = ∑ t, ‖v t-u t‖^2)
    (Y : I → Bits (2*q+4) → ℝ) (v : I → paddedInputs q p w K s d)
    (hy : retainedTimes Y v)
    (hn : HasSum (fun i => ∑ t, ‖v i t‖^2) 1)
    (he : ∀ i, (∀ t, v i t ≠ 0 → |Signed.duration q t| ≤ 1) →
      ‖run G (B (v i)) - B (fun t => act dual (Signed.duration q t) (v i t))‖ ≤
        Real.sqrt (∑ t, ‖v i t‖^2) * Real.exp (-(A+1)*L)) :
    let u := fun i t => paddedAction dual (Y i t) (v i t)
    let E := fun i => ‖run G (B (v i)) - B (u i)‖^2
    let F := fun i => ‖run (dagger G) (B (u i)) - B (v i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Any real label can be retained alongside the clock. The reference index
keeps distinct labels separate even when their low precision codes coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

variable {I : Type*}

def labeledClock (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d) :
    I → paddedInputs q p w K s d :=
  fun i t => if t = paddedClock q s d (Y i) then v i else 0

theorem labeledClock_retained (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d)
    (hy : ∀ i, v i ≠ 0 → |Y i| ≤ (s:ℝ)/d) :
    retainedTimes (fun i _ => Y i) (labeledClock q Y v) := by sorry

theorem labeledClock_mass (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d)
    (hn : HasSum (fun i => ‖v i‖^2) 1) :
    HasSum (fun i => ∑ t, ‖labeledClock q Y v i t‖^2) 1 := by sorry

theorem labeledClock_value (q : ℕ) (Y : I → ℝ) (v : I → Restrict.Raw p w K s d) (i : I) :
    labeledClock q Y v i (paddedClock q s d (Y i)) = v i := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Accounting
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The marked and expanded gate costs use the same polynomial for the unmarked sublist. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

def Receipt {v r : ℕ} (U : Circuit v) (G : Circuit r)
    (K L n q b D₀ : ℕ) (Y F W : Polynomial ℕ) : Prop :=
  let D := trigger G
  let B := K * F.eval L
  (Trace D U n ∧ Trace (dagger D) (dagger U) n) ∧
  (PulseSlot.Visit.budget D 0 U n B ∧
    PulseSlot.Visit.budget (dagger D) 0 (dagger U) n B ∧
    PulseSlot.Visit.Paid (DigitalPulse.Edge.Echo.twin G) U n B) ∧
  n * b^2 ≤ K * (W * countRule countPower).eval L ∧
  D₀ * b ≤ max D₀ K * (radiusRule countPower).eval L ∧
  v ≤ K * ((2:Polynomial ℕ)*Y).eval L ∧
  n * q ≤ K * W.eval L ∧
  ∃ x ≤ B, U.length = x + n*D.length ∧ (dagger U).length = x+n*(dagger D).length

theorem joint_accounting {K L v m n r q : ℕ} {Y F W : Polynomial ℕ}
    {U : Circuit (v+m)} {G : Circuit r} {s b D₀ : ℕ}
    (hv : v + s + s ≤ K * Y.eval L) (hm : m ≤ v)
    (ht : n*q ≤ K * W.eval L)
    (hT : Trace (trigger G) U n ∧ Trace (dagger (trigger G)) (dagger U) n)
    (he : U.length ≤ K * F.eval L + n*(trigger G).length)
    (hR : n * b^2 ≤ K * (W * countRule countPower).eval L)
    (hS : D₀ * b ≤ max D₀ K * (radiusRule countPower).eval L) :
    Receipt U G K L n q b D₀ Y F W := by sorry

theorem machine_accounting (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c) :
    let U := machine A C a dual ha₀ T Z₀ Q J z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    Receipt U (gates A a z) K L n ((2^localBits z)^2) (ClockLift.Request.capacity z)
      (Fan.Request.dim z) Y F (Series.totalPoly A C a dual) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Certificate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One printer handles every dense input word, all reference systems and both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_certificate (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hT : Fast T) (hZ : Uniform parameters _ Z₀)
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    let W := machineWidth A (precisionFactor a) a dual T
    ∃ (Q : Tape.Loader A (precisionFactor a) a dual),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      ∀ J : ℕ → ℕ, Fast J →
      let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, machineThreshold A a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.input z).1 ≤ Fan.Request.limit z →
      (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
      2^Fan.Request.exponent z ≤ Fan.Request.limit z →
      ∀ hj : J z ≤ Fan.Request.dim z,
      let L := Fan.Request.level z
      (
       let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
       let K := Fan.Request.limit z
       let L := Fan.Request.level z
       let n := invocations A (precisionFactor a) a dual z
       let Y := Vacua.Print.topRule A (precisionFactor a) a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
         Vacua.Print.overhead A a P
       let F := 12*Y + Series.tariff A (precisionFactor a) a dual*(2*parityRule + Y +
         (2:Polynomial ℕ)*Commands.polynomial A (precisionFactor a) a dual + volumeRule * gateFee (registerRule A a))
       Receipt U (gates A a z) K L n ((2^localBits z)^2) (ClockLift.Request.capacity z)
         (Fan.Request.dim z) Y F (Series.totalPoly A (precisionFactor a) a dual)) ∧
      ∀ (I : Type*) (x : I → Family A (precisionFactor a) z (J z)),
      HasSum (fun i => ∑ t, ‖x i t‖^2) 1 →
      (∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
        (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) →
      let B := assembly A a dual T z hj
      let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
      let E := fun i => ‖run (U z) (B (x i)) - B (y i)‖^2
      let R := fun i => ‖run (dagger (U z)) (B (y i)) - B (x i)‖^2
      (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
        (Summable R ∧ Real.sqrt (∑' i, R i) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
