import Reference.CircuitAssembly.DyadicRows
import Reference.CircuitAssembly.ConstantFactor
import Reference.Uniformity.AlphabetSupport
import Reference.Interactions.NextTracePlan
import Reference.Uniformity.RankTM
import Reference.Uniformity.PositiveElementaryValues
import Reference.Gaussian.CutoffCircuit
import Reference.Gaussian.RowCircuit
import Reference.ExteriorPowers.MomentEstimates
import Reference.Uniformity.GridOffset
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Uniformity.PositiveFixedValidity
import Reference.Uniformity.DenseIOLayoutMap

-- Main Dyadic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

def mgDyadWork (d : ℕ) := ndigit d + 1 + Dyad.mem d

theorem mgDyad_width (d : ℕ) :
    total d (Dyad.mem d) = width (C d)+mgDyadWork d := by sorry

def mgDyad (d : ℕ) : Circuit (width (C d)+mgDyadWork d) :=
  FlagFourier.castCircuit (mgDyad_width d) (Dyad.machine d)

theorem mgDyad_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) :
    run (mgDyad d) (ket (join (code z) (zeros (mgDyadWork d))))
      (join (code z) (zeros (mgDyadWork d))) = cv z / 2 := by sorry

variable {f : ℕ → ℕ}

theorem mgDyadWork_fast (hf : Small f) : Fast (fun q => mgDyadWork (f q)) := by sorry

theorem mgDyad_transport {w m : ℕ → ℕ} (h : w = m) {B : ∀ q, Circuit (w q)}
    (hb : Uniform parameters w B) :
    Uniform parameters m (fun q => FlagFourier.castCircuit (congrFun h q) (B q)) := by sorry

theorem mgDyad_print (hf : Small f) :
    Uniform parameters (fun q => width (C (f q))+mgDyadWork (f q)) (fun q => mgDyad (f q)) := by sorry

open ElementarySize (IsPolynomial const index)

theorem mgDyad_bound :
    ∃ P, IsPolynomial P ∧ ∀ d, mgDyadWork d + (mgDyad d).length ≤ P d := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Constant Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One addressed table row, including the zero-wire address case. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (ket join zeros)
open Model.Generation (Uniform)
open scoped Classical

def span (κ : ℕ) := width (Aux (precision κ))
def slots (b : ℕ) := 2 + exactCost b
def mgTableWork (_κ b : ℕ) := slots b + 3

def test (b a : ℕ) :=
  concatAt 2 firstPair (exactRows (b+2) b id (fixedWord b a) (b+1))

def out (κ b a j : ℕ) :=
  if constantBit κ b a j then exactAddr (b+2) b else b

theorem span_eq (κ : ℕ) : span κ = (2*precision κ+4)+((2*precision κ+4)+(2*precision κ+4)) := by sorry

theorem table_safe (b a : ℕ) : Live b (slots b) (test b a) := by sorry

theorem table_ready (κ b a : ℕ) : Accepts (b+slots b) (span κ) (out κ b a) := by sorry

def rowMap (κ b a : ℕ) : BinaryMap b (span κ) where
  count := slots b
  rows := test b a
  out := out κ b a
  pos := by rw [span_eq]; omega
  safe := table_safe _ _
  ready := table_ready _ _ _

theorem test_read {a : ℕ} (i : Bits b) (ha : a < 2^b)
    {v : ℕ → Bool} (hi : AtBits v 0 i) (h : Runs b (slots b) (test b a) v) :
    v (exactAddr (b+2) b) = decide (BinaryQFT.number i = a) := by sorry

def rowData (κ : ℕ) (i : Bits b) (a : ℕ) : Bits (span κ) :=
  fun j => if BinaryQFT.number i = a then code (constants κ b i) j else false

theorem row_value (κ : ℕ) {a : ℕ} (i : Bits b) (ha : a < 2^b) :
    ComputesBits (rowMap κ b a) i (rowData κ i a) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible table of all coefficients in one reusable workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (ket join zeros)
open Model.Generation (Uniform)
open scoped Classical

theorem mgTableWork_le (κ b : ℕ) (h : b ≤ κ+1) :
    mgTableWork κ b ≤ mgTableWork κ (κ+1) := by sorry

theorem rowFits (κ b a : ℕ) :
    b+span κ+(rowMap κ b a).count+3 ≤ b+span κ+mgTableWork κ b := by sorry

def rowTable (κ b a : ℕ) : Circuit (b+span κ+mgTableWork κ b) :=
  mapEmit (rowMap κ b a) (rowFits κ b a)

def tablePrefix (κ b l : ℕ) := (List.range l).flatMap (rowTable κ b)

def mgTable (κ b : ℕ) : Circuit (b+width (Aux (precision κ))+mgTableWork κ b) :=
  tablePrefix κ b (2^b)

theorem rowTransfer (κ : ℕ) {a : ℕ} (i : Bits b) (ha : a < 2^b) :
    Transfer (rowTable κ b a) 0 b (b+span κ) (slots b) i (rowData κ i a) := by sorry

def held (κ : ℕ) (i : Bits b) (l : ℕ) : Bits (span κ) :=
  fun j => if BinaryQFT.number i < l then code (constants κ b i) j else false

theorem prefix_succ (κ b l : ℕ) :
    tablePrefix κ b (l+1) = tablePrefix κ b l ++ rowTable κ b l := by sorry

theorem prefix_transfer (κ : ℕ) {l : ℕ} (i : Bits b) (hl : l ≤ 2^b) :
    Transfer (tablePrefix κ b l) 0 b (b+span κ) (slots b) i (held κ i l) := by sorry

theorem mgTable_transfer (κ b : ℕ) (i : Bits b) :
    Transfer (mgTable κ b) 0 b (b+span κ) (slots b) i (code (constants κ b i)) := by sorry

theorem mgTable_run (κ b : ℕ) (i : Bits b) :
    run (mgTable κ b) (ket (join (join i (zeros _)) (zeros (mgTableWork κ b)))) =
      ket (join (join i (code (constants κ b i))) (zeros (mgTableWork κ b))) := by sorry

theorem mgTable_clear (κ b : ℕ) (i : Bits b) :
    run (dagger (mgTable κ b)) (ket (join (join i (code (constants κ b i)))
      (zeros (mgTableWork κ b)))) =
      ket (join (join i (zeros _)) (zeros (mgTableWork κ b))) := by sorry

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Positive Elementary Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Signed fixed-point product and the reciprocal used by the grouped expansion

The product is taken at double width before an arithmetic right shift.  The
reciprocal circuit uses the magnitude component of the division algorithm also
on invalid inputs, so both results agree with their specifications on every word. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model EffectiveLibraryBits A2TM
open BitCircuit (code)
open NandCompiler (join)
open CBuildFixed (Word w p invWord)
open ElementarySize (IsPolynomial const)
open ElementaryFixed (quant mul)

namespace PositiveElementary

theorem gridWord_pos (L : ℕ) : 0 < w L := by sorry

theorem one_stores {v : ℕ → Bool} {z : ℕ} (hz : FixedPair v z) (b : ℕ) :
    Stores v (powerWord z b) (quant b 1) := by sorry

theorem signedSlice_stores {n b d : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ} {x : BitVec n}
    (h : b+d ≤ n) (hx : Stores v X x) :
    Stores v (beyond b X) (BitVec.ofInt d (x.toInt >>> b)) := by sorry

theorem mulFee_poly {f : ℕ → ℕ} (hf : IsPolynomial f) :
    IsPolynomial (fun a => mulFee (f a)) := by sorry

theorem quotientFee_poly {f g : ℕ → ℕ} (hw : IsPolynomial f) (hp : IsPolynomial g) :
    IsPolynomial (fun a => quotientFee (f a) (g a)) := by sorry

theorem grid_poly : IsPolynomial w := by sorry

theorem grid_fast {L : ℕ → ℕ} (hL : Fast L) :
    Fast (fun a => w (L a)) ∧ Fast (fun a => p (L a)) := by sorry

end PositiveElementary
open PositiveElementary (package package_run initial_safe initial_fast gridWord_pos grid_poly
  grid_fast signedSlice_stores one_stores mulFee_poly quotientFee_poly)

def positiveInv (L : ℕ) : BinaryMap (w L) (w L) :=
  package (p L) (quotient_safe (gridWord_pos L) le_rfl (power_safe le_rfl (p L) _)
    (initial_safe (w L)) (p L))
    (zeroHigh_safe (z:=w L) (by omega) (quotient_before (by omega : w L < w L+2) (w L) (p L)) _)

theorem positiveInv_run (L : ℕ) (x : Word L) :
    ComputesBits (positiveInv L) (code x) (code (invWord L x)) := by sorry

theorem positiveInv_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveInv (L a)) := by sorry

theorem positiveInv_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveInv (L a)) := by sorry

theorem positiveInv_cost : IsPolynomial (fun L => (positiveInv L).count) := by sorry

def positiveMul (L : ℕ) : BinaryMap (w L + w L) (w L) :=
  let n := w L+w L
  let d := 2*w L+2
  let hl : Accepts (n+2) (w L) id := fun _ hi => hi.trans_le (by unfold n; omega)
  let hr : Accepts (n+2) (w L) (fun i => w L+i) :=
    fun i hi => (Nat.add_lt_add_left hi (w L)).trans_le (Nat.le_add_right ..)
  package (p L) (mul_safe (by omega : n < n+2)
    (signHigh_safe (gridWord_pos L) hl d) (signHigh_safe (gridWord_pos L) hr d))
    (beyond_safe (a:=p L) (mul_before (n+2) d) (by unfold d w; omega))

theorem positiveMul_run (L : ℕ) (x y : Word L) :
    ComputesBits (positiveMul L) (join (code x) (code y)) (code (mul x y)) := by sorry

theorem positiveMul_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveMul (L a)) := by sorry

theorem positiveMul_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveMul (L a)) := by sorry

theorem positiveMul_cost : IsPolynomial (fun L => (positiveMul L).count) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Constant Table Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit workspace and gate bounds for the constant table. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (ket join zeros)
open Model.Generation (Uniform)
open scoped Classical

theorem row_cost (κ b a : ℕ) :
    span κ ≤ (rowTable κ b a).length ∧
      (rowTable κ b a).length ≤ 12*slots b + span κ := by sorry

theorem prefix_cost (κ b l : ℕ) :
    l ≤ (tablePrefix κ b l).length ∧
      (tablePrefix κ b l).length ≤ l*(12*slots b + span κ) := by sorry

theorem mgTable_lower (κ b : ℕ) : 2^b ≤ (mgTable κ b).length := by sorry

theorem mgTable_bound :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ κ b, b ≤ κ+1 →
      mgTableWork κ b ≤ P κ ∧ (mgTable κ b).length ≤ 2^b * P κ := by sorry

theorem mgTable_small {α : Type} [Data α] {K B : α → ℕ} (hb : Small B) :
    Small (fun a => mgTableWork (K a) (B a)) := by sorry

theorem mgTableWork_fast {α : Type} [Data α] {K B : α → ℕ} (_hκ : Small K) (hb : Small B) :
    Fast (fun a => mgTableWork (K a) (B a)) := by sorry

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Positive Elementary Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Loading an unsigned word onto the grid and masking a word by a live bit -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model EffectiveLibraryBits A2TM
open BitCircuit (code)
open NandCompiler (join)
open CBuildFixed (Word w p)
open ElementarySize (IsPolynomial const)
open PositiveElementary (package initial_safe initial_fast gridWord_pos grid_poly grid_fast)

def positiveLift (n L : ℕ) : BinaryMap n (w L) where
  count := 2
  rows := firstPair
  out := shifted n (p L) (zeroHigh n n id)
  pos := gridWord_pos L
  safe := firstPair_safe n
  ready := shifted_safe (by omega : n < n+2)
    (zeroHigh_safe (by omega) (initial_safe n) (w L)) (p L)

theorem positiveLift_run (L : ℕ) {n : ℕ} (x : BitVec n) :
    ComputesBits (positiveLift n L) (code x) (code (ElementaryFixed.ofNatWord (p L) x)) := by sorry

theorem positiveLift_print_fast {n L : ℕ → ℕ} (hn : Fast n) (hL : Fast L) :
    BinaryPrinted (fun a => positiveLift (n a) (L a)) := by sorry

theorem positiveLift_print {n L : ℕ → ℕ} (hn : Fast n) (hL : Small L) :
    BinaryPrinted (fun a => positiveLift (n a) (L a)) := by sorry

theorem positiveLift_cost (n L : ℕ) : (positiveLift n L).count = 2 := by sorry

def positiveGridGuard (L : ℕ) : BinaryMap (1+w L) (w L) :=
  let n := 1+w L
  let ha : Accepts (n+2) (w L) (fun i => 1+i) :=
    fun i hi => (Nat.add_lt_add_left hi 1).trans_le (Nat.le_add_right ..)
  let hb : Accepts (n+2) (w L) (fun _ => n) := fun _ _ => (by omega : n < n+2)
  package (p L) (move_safe ha hb (by omega : 0 < n+2)) (moved_before (n+2) (w L))

theorem positiveGridGuard_run (L : ℕ) (b : Bool) (x : Word L) :
    ComputesBits (positiveGridGuard L) (join (fun _ : Fin 1 => b) (code x))
      (code (if b then x else 0)) := by sorry

theorem positiveGridGuard_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveGridGuard (L a)) := by sorry

theorem positiveGridGuard_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveGridGuard (L a)) := by sorry

theorem positiveGridGuard_cost : IsPolynomial (fun L => (positiveGridGuard L).count) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Constant Table Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Definition 2.1 printer using the actual gate count to pay for the row index. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (ket join zeros)
open Model.Generation (Uniform)
open scoped Classical

variable {K B A : ℕ → ℕ}

theorem span_fast (hk : Small K) :
    Fast (fun q => span (K q)) := by sorry

theorem test_fast (hb : Fast B) (ha : Fast A) :
    TableRows (fun q => test (B q) (A q)) := by sorry

theorem out_fast (hk : Small K) (hb : Small B) (ha : Small A) :
    TableBits (fun q => out (K q) (B q) (A q)) := by sorry

theorem row_printed (hk : Small K) (hb : Small B) (ha : Small A) :
    BinaryPrinted (fun q => rowMap (K q) (B q) (A q)) := by sorry

theorem mgTable_size_fast (hk : Small K) (hb : Small B) :
    Fast (fun q => B q + width (Aux (precision (K q))) + mgTableWork (K q) (B q)) := by sorry

theorem rowTable_print (hk : Small K) (hb : Small B) (ha : Small A) :
    Uniform parameters (fun q => B q+span (K q)+mgTableWork (K q) (B q))
      (fun q => rowTable (K q) (B q) (A q)) := by sorry

theorem mgTable_print (hκ : Small K) (hb : Small B) :
    Uniform parameters (fun q => B q+width (Aux (precision (K q)))+mgTableWork (K q) (B q))
      (fun q => mgTable (K q) (B q)) := by sorry

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Coset Back Empty
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact initialization of the post-decoding registers -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

/-- The extra T register is the trailing zero block after swapping the two compact fields. -/
abbrev decodeBackWidth (n d : ℕ) := swapWidth (compactCellsSize n d) (pathSpan n)
def decodeBackBody (hn : 2≤n) (hd : 2≤d) : Circuit (decodeBackWidth n d) :=
  widen le_rfl (fieldExchange (compactCellsPos hn hd) (standardPath hn))
def decodeBack (n d : ℕ) : Circuit (decodeBackWidth n d) :=
  if h : 2≤n ∧ 2≤d then decodeBackBody h.1 h.2 else []

theorem decodeBack_eq (hn : 2≤n) (hd : 2≤d) : decodeBack n d = decodeBackBody hn hd := by sorry

theorem decodeBackIn (n d : ℕ) : wires n d ≤ decodeBackWidth n d := by sorry

theorem decodeBackOut (n d : ℕ) : decodeSpan n d ≤ decodeBackWidth n d := by sorry

theorem decodeBack_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (decodeBack n d) (basisPad (decodeBackWidth n d) (output m)) =
      basisPad (decodeBackWidth n d) (decodeEmpty m) := by sorry

theorem decodeBackWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeBackWidth (f q) (g q)) := by sorry

theorem decodeBack_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeBackWidth (f q) (g q))
      (fun q => decodeBack (f q) (g q)) := by sorry

theorem decodeBack_fee (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤ 48 + 3*wires n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two sort orders needed to recover row-major records and sorted letters -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

open RoutingRecord (Word)

theorem decodeCoord_fits (r : Fin n) : r.val < 2^bits n := by sorry

def decodeKey (p : Fin n × Fin n) : Word (rawStride n) :=
  ⟨field (bits n) p.1.val p.2.val,field_bound (decodeCoord_fits p.1) (decodeCoord_fits p.2)⟩

theorem decodeKey_strict {p q : Fin n × Fin n} (h : toLex p < toLex q) :
    decodeKey p < decodeKey q := by sorry

theorem decodeKey_inj : Function.Injective (@decodeKey n) := by sorry

def decodeJobs (m : SchurLabel n d) (T : SYT m.1) :
    RoutingRecord.Data (rawStride n) (bits d) n :=
  fun i => (decodeKey (RefineCode.tab T i), LabelRank.letter (letters m.2.1 i))

theorem decode_sorted (m : SchurLabel n d) (T : SYT m.1)
    (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i≤j → (decodeJobs m T (σ i)).1 ≤ (decodeJobs m T (σ j)).1)
    (i : Fin n) : σ i = T.val (SchurCode.rowMajor m.1 i) := by sorry

theorem decode_letters (J : Tableau n d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i≤j → (LabelRank.data (symbols J) (σ i)).1 ≤ (LabelRank.data (symbols J) (σ j)).1)
    (i : Fin n) : symbols J (σ i) = letters J.2 i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint Fourier expansion in the explicitly ordered multiset register -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput Spectra)
open GateBounds
open Tableaux (FourierLabel Perm)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {δ g : ℝ}

def packedMiddleLabel (μ : Sorted n d) : Bits (digitLength n d) := code (Packed.mk μ.val)

theorem packedMiddleLabel_inj : Function.Injective (@packedMiddleLabel n d) := by sorry

def packedMiddlePhysical (μ : Sorted n d) (L : FourierLabel n) :
    Space (decodeSrcSpan n d) :=
  ket (join (packedMiddleLabel μ) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

def packedMiddleAssemble (n d : ℕ) :
    Spectra n d →ₗ[ℂ] Space (decodeSrcSpan n d) where
  toFun x := ∑ μ : Sorted n d, ∑ L : FourierLabel n,
    x μ L.1 L.2.1 L.2.2 • packedMiddlePhysical μ L
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => add_smul _ _ _
  map_smul' z x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply,smul_assoc]

def packedMiddleOutput (v : UnitInput n d) : Space (decodeSrcSpan n d) :=
  ∑ μ : Sorted n d, ∑ L : FourierLabel n, CosetJoint.image v.val μ L.1 L.2.1 L.2.2 •
    ket (join (code (Packed.mk μ.val)) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

theorem packedMiddleColumn (l : SchurLabel n d) :
    packedMiddleAssemble n d (CosetJoint.joint l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T) := by sorry

theorem packedMiddleOutput_expansion (v : UnitInput n d) :
    packedMiddleOutput v = ∑ l, Canonical.transform v.val l •
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing the tableau coordinates into the integer sort key -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

variable {P : ℕ → ℕ} {x : Fin n × Fin n}

def decodeFlip (n : ℕ) (P : ℕ → ℕ) :=
  joinAt (bits n) (beyond (bits n) P) P

theorem decodeFlip_safe (h : Accepts N (rawStride n) P) :
    Accepts N (rawStride n) (decodeFlip n P) := by sorry

theorem decodeFlip_key (hx : Reads v P (code x)) :
    Encodes v (rawStride n) (decodeFlip n P) (decodeKey x).val := by sorry

theorem decodeFlip_pos (hx : Encodes v (rawStride n) P (decodeKey x).val) :
    Reads v (decodeFlip n P) (code x) := by sorry

abbrev decodePairSpan (n d : ℕ) := digitLength n d + (pathSpan n + pathSpan n)

def decodePair (m : SchurLabel n d) (T : SYT m.1) : Bits (decodePairSpan n d) :=
  join (code (digitInput (letters m.2.1))) (join (decodeTab T) (decodeTab m.2.2))

def decodeAddress (n d i : ℕ) :=
  decodeFlip n (wordAt (digitLength n d) (rawStride n) i)

theorem decodeAddress_safe (n d : ℕ) :
    ReadyRows (decodePairSpan n d) (rawStride n) (bits d) n
      (decodeAddress n d) (wordAt 0 (bits d)) := by sorry

theorem decodeAddress_read (hx : AtBits v 0 (decodePair m T)) :
    RecordInputs v (decodeJobs m T) (decodeAddress n d) (wordAt 0 (bits d)) := by sorry

theorem decodeFlip_fast {R : ℕ → ℕ → ℕ} (hf : Fast f) (hr : TableBits R) :
    TableBits (fun q => decodeFlip (f q) (R q)) := by sorry

theorem decodePairSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodePairSpan (f q) (g q)) := by sorry

theorem decodeAddress_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeAddress (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonality of explicit spectator words and both endpoint norms -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput Spectra)
open GateBounds
open Tableaux (FourierLabel Perm)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {δ g : ℝ}

def packedMiddleHeld (v : UnitInput n d)
    (F : (Word n d → ℂ) → Sorted n d → Space (W n)) :=
  ∑ μ : Sorted n d, slot (turn (flat (digitLength n d) (W n))) (packedMiddleLabel μ) (F v.val μ)

theorem packedMiddleHeld_src (v : UnitInput n d) : packedMiddleHeld v src = packedMiddleInput v := by sorry

theorem packedMiddleHeld_dst (v : UnitInput n d) : packedMiddleHeld v dst = packedMiddleOutput v := by sorry

theorem packedMiddleBlocks (e : Model.Layout (digitLength n d+a) a (digitLength n d))
    (v : Sorted n d → Space a) :
    ‖∑ μ, slot e (packedMiddleLabel μ) (v μ)‖^2 = ∑ μ, ‖v μ‖^2 := by sorry

theorem packedMiddleInput_norm (v : UnitInput n d) : ‖packedMiddleInput v‖ = 1 := by sorry

theorem packedMiddleOutput_norm (v : UnitInput n d) : ‖packedMiddleOutput v‖ = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Banks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static wire banks for the two predecessor searches. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

def prepend (z : ℕ) (X : DataBank) := mixBanks 1 (fun _ => fixedWord z 0) X

theorem prepend_before (hz : z+2 ≤ n) (hx : Available n m w X) :
    Available n (m+1) w (prepend z X) := by sorry

theorem constants_before (hz : z+2 ≤ n) : Available n m w (fixedWord z) := by sorry

theorem prepend_zero (z : ℕ) (X : DataBank) : prepend z X 0 = fixedWord z 0 := by sorry

theorem prepend_next (z : ℕ) (X : DataBank) (i : ℕ) : prepend z X (i+1) = X i := by sorry

theorem constants_read (hz : FixedPair v z) (hm : m ≤ 2^w) :
    WordBank v (fixedWord z) (ask w m) := by sorry

theorem update_read {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (entries w x)) :
    RecordInputs v (updates w x) (prepend z X) (fixedWord z) := by sorry

theorem prepend_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => prepend (f q) (S q)) := by sorry

theorem constants_fast (hf : Fast f) : BinaryBank (fun q => fixedWord (f q)) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The forward decoder sorts addressed letters and retains both tableau paths -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

abbrev decodeSortCost (n d : ℕ) := stableCost n (rawStride n) (bits d)
def decodeBank (n d : ℕ) :=
  stableBank (decodePairSpan n d) n (rawStride n) (bits d)
    (decodeAddress n d) (wordAt 0 (bits d))

def decodeCellPorts (n d : ℕ) (A : DataBank) (i : ℕ) :=
  joinAt (rawStride n) (decodeFlip n (keyBank (bits d) n A i)) (A i)

def decodeSortedPorts (n d : ℕ) :=
  joinAt (pathSpan n) (fun i => digitLength n d+pathSpan n+i)
    (joinAt (compactCellsSize n d)
      (interleave (gridRecordWidth n d) (decodeCellPorts n d (decodeBank n d)))
      (fun i => digitLength n d+i))

theorem decodeCellPorts_ready (ha : Available N n (packedSize (rawStride n) (bits d) n+1) A) :
    Accepts N (compactCellsSize n d) (interleave (gridRecordWidth n d) (decodeCellPorts n d A)) := by sorry

theorem decodeSortedPorts_ready (n d : ℕ) :
    Accepts (decodePairSpan n d+decodeSortCost n d) (decodeSpan n d) (decodeSortedPorts n d) := by sorry

theorem decodeCellPorts_read (hT : Refines m.2.1 T) {σ : Equiv.Perm (Fin n)}
    (hs : StableValues v (decodeJobs m T) σ A)
    (ho : ∀ i j, i≤j → (decodeJobs m T (σ i)).1 ≤ (decodeJobs m T (σ j)).1) :
    Reads v (interleave (gridRecordWidth n d) (decodeCellPorts n d A)) (decodeData (tableau m)) := by sorry

def decodeArrange (hn : 2≤n) (d : ℕ) : BinaryMap (decodePairSpan n d) (decodeSpan n d) where
  count := decodeSortCost n d
  rows := stableRows (decodePairSpan n d) n (rawStride n) (bits d)
    (decodeAddress n d) (wordAt 0 (bits d))
  out := decodeSortedPorts n d
  pos := Nat.add_pos_left (standardPath hn) _
  safe := stable_safe (decodeAddress_safe _ _)
  ready := decodeSortedPorts_ready _ _

theorem decodeArrange_run (hn : 2≤n) (hT : Refines m.2.1 T) :
    ComputesBits (decodeArrange hn d) (decodePair m T) (decodeStage m T) := by sorry

end FourierSchur.SmallUniform

end
end
