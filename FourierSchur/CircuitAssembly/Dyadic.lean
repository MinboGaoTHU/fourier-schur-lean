import FourierSchur.CircuitAssembly.DyadicRows
import FourierSchur.CircuitAssembly.ConstantFactor
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.Uniformity.RankTM
import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Gaussian.RowCircuit
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Uniformity.GridOffset
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Uniformity.PositiveFixedValidity
import FourierSchur.Uniformity.DenseIOLayoutMap

-- Main Dyadic
section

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
    total d (Dyad.mem d) = width (C d)+mgDyadWork d := by
  change ndata d + ndigit d + 1 + Dyad.mem d = ndata d + (ndigit d + 1 + Dyad.mem d)
  simp only [Nat.add_assoc]

def mgDyad (d : ℕ) : Circuit (width (C d)+mgDyadWork d) :=
  FlagFourier.castCircuit (mgDyad_width d) (Dyad.machine d)

theorem mgDyad_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) :
    run (mgDyad d) (ket (join (code z) (zeros (mgDyadWork d))))
      (join (code z) (zeros (mgDyadWork d))) = cv z / 2 := by
  have h := FlagFourier.project (encode z) (DyadicFlag.scalePhase z) (Dyad.oracle d)
    (Dyad.oracle_run d z hz) (encode z) (zeros (mgDyadWork d))
  exact (h.2 rfl rfl).trans (DyadicFlag.digit_sum z hz)

variable {f : ℕ → ℕ}

theorem mgDyadWork_fast (hf : Small f) : Fast (fun q => mgDyadWork (f q)) :=
  nplus (nplus (Dyad.digit_fast hf) (fast_const 1)) (Dyad.mem_fast hf)

theorem mgDyad_transport {w m : ℕ → ℕ} (h : w = m) {B : ∀ q, Circuit (w q)}
    (hb : Uniform parameters w B) :
    Uniform parameters m (fun q => FlagFourier.castCircuit (congrFun h q) (B q)) := by
  subst m
  exact hb

theorem mgDyad_print (hf : Small f) :
    Uniform parameters (fun q => width (C (f q))+mgDyadWork (f q)) (fun q => mgDyad (f q)) :=
  mgDyad_transport (m:=fun q => width (C (f q))+mgDyadWork (f q))
    (funext fun q => mgDyad_width (f q)) (Dyad.machine_print hf)

open ElementarySize (IsPolynomial const index)

theorem mgDyad_bound :
    ∃ P, IsPolynomial P ∧ ∀ d, mgDyadWork d + (mgDyad d).length ≤ P d := by
  have hw : IsPolynomial Dyad.bits := ((const 2).mul index).add (const 4)
  have hk : IsPolynomial ndigit := (index.add (const 1)).add (const 1)
  have hc : IsPolynomial Dyad.count :=
    (const 2).add (((const 4).mul hw).add (((const 1).add ((const 9).mul hw)).add
      (((const 1).add ((const 7).mul hw)).add (const 9))))
  have hm : IsPolynomial mgDyadWork := (hk.add (const 1)).add (hc.add (const 1))
  refine ⟨_,hm.add (((const 2).mul ((hk.pow 2).add hk)).add
    (((const 24).mul hc).add (const 4))),fun d => ?_⟩
  rw [mgDyad,FlagFourier.cast_length]
  exact Nat.add_le_add_left
    ((FlagFourier.cost (n:=ndata d) (k:=ndigit d) (u:=Dyad.mem d) (Dyad.oracle d)).trans
      (Nat.add_le_add_left (Dyad.oracle_bound d) _)) _

end FourierSchur.SmallUniform

end
end

-- Main Constant Map
section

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

theorem span_eq (κ : ℕ) : span κ = (2*precision κ+4)+((2*precision κ+4)+(2*precision κ+4)) := rfl

theorem table_safe (b a : ℕ) : Live b (slots b) (test b a) :=
  concat_safe (firstPair_safe _) (exact_safe (fun i hi => by change i < b+2; omega)
    (fixedWord_safe _ _ _) (by omega))

theorem table_ready (κ b a : ℕ) : Accepts (b+slots b) (span κ) (out κ b a) := by
  intro j _
  have := exact_before (b+2) b
  unfold out slots
  split <;> omega

def rowMap (κ b a : ℕ) : BinaryMap b (span κ) where
  count := slots b
  rows := test b a
  out := out κ b a
  pos := by rw [span_eq]; omega
  safe := table_safe _ _
  ready := table_ready _ _ _

theorem test_read {a : ℕ} (i : Bits b) (ha : a < 2^b)
    {v : ℕ → Bool} (hi : AtBits v 0 i) (h : Runs b (slots b) (test b a) v) :
    v (exactAddr (b+2) b) = decide (BinaryQFT.number i = a) := by
  obtain ⟨h₀,h₁⟩ := concat_run (t:=2) (u:=exactCost b) (f:=firstPair) (g:=exactRows (b+2) b id (fixedWord b a) (b+1)) h
  have hp := firstPair_run h₀
  have he : Encodes v b id (BinaryQFT.number i) := by
    intro j hj
    simpa only [id,Nat.zero_add] using
      (hi ⟨j,hj⟩).trans (GridFlagAux.number_bit i ⟨j,hj⟩).symm
  exact (exact_result h₁ he (fixedWord_run hp a b) (BinaryQFT.number_lt i) ha).trans
    (by rw [hp.2,Bool.true_and])

def rowData (κ : ℕ) (i : Bits b) (a : ℕ) : Bits (span κ) :=
  fun j => if BinaryQFT.number i = a then code (constants κ b i) j else false

theorem row_value (κ : ℕ) {a : ℕ} (i : Bits b) (ha : a < 2^b) :
    ComputesBits (rowMap κ b a) i (rowData κ i a) := by
  intro v hi h j
  have he := test_read i ha hi h
  have hp : FixedPair v b := firstPair_run
    (concat_run (t:=2) (u:=exactCost b) (f:=firstPair)
      (g:=exactRows (b+2) b id (fixedWord b a) (b+1)) h).1
  change v (out κ b a j.val) = _
  by_cases e : BinaryQFT.number i = a
  · subst a
    rw [out,constantBit_read (κ:=κ) i j, rowData]
    cases hj : code (constants κ b i) j <;> simp [he,hp.1]
  · simp only [out,rowData,if_neg e]
    split <;> simp [he,e,hp.1]

end FourierSchur.MainConstant

end
end

-- Main Constant Table
section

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
    mgTableWork κ b ≤ mgTableWork κ (κ+1) := by
  unfold mgTableWork slots exactCost
  omega

theorem rowFits (κ b a : ℕ) :
    b+span κ+(rowMap κ b a).count+3 ≤ b+span κ+mgTableWork κ b := by
  change b+span κ+slots b+3 ≤ b+span κ+(slots b+3)
  omega

def rowTable (κ b a : ℕ) : Circuit (b+span κ+mgTableWork κ b) :=
  mapEmit (rowMap κ b a) (rowFits κ b a)

def tablePrefix (κ b l : ℕ) := (List.range l).flatMap (rowTable κ b)

def mgTable (κ b : ℕ) : Circuit (b+width (Aux (precision κ))+mgTableWork κ b) :=
  tablePrefix κ b (2^b)

theorem rowTransfer (κ : ℕ) {a : ℕ} (i : Bits b) (ha : a < 2^b) :
    Transfer (rowTable κ b a) 0 b (b+span κ) (slots b) i (rowData κ i a) :=
  window_transfer (bridgeSlot (rowMap κ b a) (rowFits κ b a))
    (table_safe b a) (table_ready κ b a) (row_value κ i ha)

def held (κ : ℕ) (i : Bits b) (l : ℕ) : Bits (span κ) :=
  fun j => if BinaryQFT.number i < l then code (constants κ b i) j else false

theorem prefix_succ (κ b l : ℕ) :
    tablePrefix κ b (l+1) = tablePrefix κ b l ++ rowTable κ b l := by
  simp [tablePrefix,List.range_succ]

theorem prefix_transfer (κ : ℕ) {l : ℕ} (i : Bits b) (hl : l ≤ 2^b) :
    Transfer (tablePrefix κ b l) 0 b (b+span κ) (slots b) i (held κ i l) := by
  induction l with
  | zero =>
    intro s _ _
    refine ⟨s,rfl,fun j => ?_,fun _ _ => rfl⟩
    simp [held]
  | succ l ih =>
    intro s hs hz
    obtain ⟨z,hr,hx⟩ := ih (by omega) s hs hz
    have hsz := at_preserved hs hx.2 (Or.inl (Nat.zero_add _).le)
    have hzz := keeps_blank hx.2 le_rfl hz
    obtain ⟨v,hv,hy⟩ := rowTransfer κ i (a:=l) hl z hsz hzz
    refine ⟨v,?_,?_,fun i hi => (hy.2 i hi).trans (hx.2 i hi)⟩
    · rw [prefix_succ,run_append,hr,hv]
    · intro j
      rw [hy.1 j,hx.1 j]
      rcases lt_trichotomy (BinaryQFT.number i) l with h|h|h
      · simp [held,rowData,h,h.ne,show BinaryQFT.number i < l+1 by omega]
      · simp [held,rowData,h]
      · simp [held,rowData,h.ne',show ¬BinaryQFT.number i < l+1 by omega,
          show ¬BinaryQFT.number i < l by omega]

theorem mgTable_transfer (κ b : ℕ) (i : Bits b) :
    Transfer (mgTable κ b) 0 b (b+span κ) (slots b) i (code (constants κ b i)) := by
  have hv : held κ i (2^b) = code (constants κ b i) := by
    funext j
    simp [held,BinaryQFT.number_lt i]
  rw [← hv]
  exact prefix_transfer κ i le_rfl

theorem mgTable_run (κ b : ℕ) (i : Bits b) :
    run (mgTable κ b) (ket (join (join i (zeros _)) (zeros (mgTableWork κ b)))) =
      ket (join (join i (code (constants κ b i))) (zeros (mgTableWork κ b))) := by
  let s := join (join i (zeros (span κ))) (zeros (mgTableWork κ b))
  have h := read_all s
  simp only [s,at_join,Nat.zero_add,at_zero] at h
  obtain ⟨⟨hi,hz⟩,hw⟩ := h
  obtain ⟨v,hr,hx⟩ := mgTable_transfer κ b i s hi
    (blank_weaken hw (Nat.le_add_right _ 3))
  refine hr.trans ?_
  apply congrArg ket
  apply read_ext
  simp only [at_join,Nat.zero_add,at_zero]
  exact ⟨⟨at_preserved hi hx.2 (Or.inl (Nat.zero_add _).le),xor_load hx hz⟩,
    keeps_blank hx.2 le_rfl hw⟩

theorem mgTable_clear (κ b : ℕ) (i : Bits b) :
    run (dagger (mgTable κ b)) (ket (join (join i (code (constants κ b i)))
      (zeros (mgTableWork κ b)))) =
      ket (join (join i (zeros _)) (zeros (mgTableWork κ b))) :=
  undo_action (mgTable_run κ b i)

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Positive Elementary Arithmetic
section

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

theorem gridWord_pos (L : ℕ) : 0 < w L := by unfold w; omega

theorem one_stores {v : ℕ → Bool} {z : ℕ} (hz : FixedPair v z) (b : ℕ) :
    Stores v (powerWord z b) (quant b 1) := by
  have ht : ⌊(1:ℝ)*2^b⌋ = (2:ℤ)^b := by
    rw [one_mul]
    exact_mod_cast Int.floor_intCast ((2:ℤ)^b) (R:=ℝ)
  rw [quant,ht]
  exact power_int hz _ _

theorem signedSlice_stores {n b d : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ} {x : BitVec n}
    (h : b+d ≤ n) (hx : Stores v X x) :
    Stores v (beyond b X) (BitVec.ofInt d (x.toInt >>> b)) := by
  intro i hi
  rw [← BitVec.toInt_sshiftRight]
  change v (beyond b X i) = ((x.sshiftRight b).signExtend d).getLsbD i
  have ht : i < n := by omega
  have hu : b+i < n := by omega
  rw [BitVec.getLsbD_signExtend,decide_eq_true hi,Bool.true_and,if_pos ht,
    BitVec.getLsbD_sshiftRight,decide_eq_false (Nat.not_le.mpr ht),Bool.not_false,
    Bool.true_and,if_pos hu]
  exact hx _ hu

theorem mulFee_poly {f : ℕ → ℕ} (hf : IsPolynomial f) :
    IsPolynomial (fun a => mulFee (f a)) :=
  (((const 4).mul hf).add ((const 1).add ((const 9).mul hf))).mul (hf.add (const 1))

theorem quotientFee_poly {f g : ℕ → ℕ} (hw : IsPolynomial f) (hp : IsPolynomial g) :
    IsPolynomial (fun a => quotientFee (f a) (g a)) := by
  have hu := (((const 2).mul hw).add ((const 2).mul hp)).add (const 4)
  have hm := mulFee_poly hu
  have hd := (hw.add hp).add (const 1)
  have hb := (hu.add ((const 2).mul hd)).add (const 3)
  have hs := ((const 1).add ((const 7).mul hb)).add (const 9)
  have hk := mulFee_poly hb
  have hr := hk.add (hk.add hs)
  have ht := ((const 1).add ((const 9).mul hd)).add (hr.add ((const 4).mul hd))
  exact hm.add (hm.add (hm.add (ht.mul hd)))

theorem grid_poly : IsPolynomial w :=
  ((const 2).mul ((const 5000).mul (ElementarySize.index.pow 2))).add (const 4)

theorem grid_fast {L : ℕ → ℕ} (hL : Fast L) :
    Fast (fun a => w (L a)) ∧ Fast (fun a => p (L a)) := by
  have hp := nprod (fast_const 5000) (nprod hL hL)
  have he : Fast (fun a => p (L a)) := by simpa only [p,sq] using hp
  exact ⟨nplus (nprod (fast_const 2) he) (fast_const 4),he⟩

end PositiveElementary
open PositiveElementary (package package_run initial_safe initial_fast gridWord_pos grid_poly
  grid_fast signedSlice_stores one_stores mulFee_poly quotientFee_poly)

def positiveInv (L : ℕ) : BinaryMap (w L) (w L) :=
  package (p L) (quotient_safe (gridWord_pos L) le_rfl (power_safe le_rfl (p L) _)
    (initial_safe (w L)) (p L))
    (zeroHigh_safe (z:=w L) (by omega) (quotient_before (by omega : w L < w L+2) (w L) (p L)) _)

theorem positiveInv_run (L : ℕ) (x : Word L) :
    ComputesBits (positiveInv L) (code x) (code (invWord L x)) := by
  apply package_run
  intro v hz hx h
  exact zeroHigh_stores hz (quotient_run (gridWord_pos L) hz (one_stores hz (p L)) hx h) _

theorem positiveInv_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveInv (L a)) := by
  obtain ⟨hw,hp⟩ := grid_fast hL
  have he := hw.comp TMPair.unpair.fst
  have hg := hp.comp TMPair.unpair.fst
  have hl := nplus he (fast_const 2)
  refine ⟨nplus (fast_const 2) (quotientFee_fast hw hp),?_,?_⟩
  · intro j hj
    exact concat_fast (fast_const 2) firstPair_fast
      (quotientRows_fast hl he he hg (powerWord_fast he hg) initial_fast) hj
  · intro j hj
    exact zeroHigh_fast he (nplus (nplus he hg) (fast_const 1))
      (quotientWord_fast hl he he hg) hj

theorem positiveInv_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveInv (L a)) :=
  positiveInv_print_fast hL.binary

theorem positiveInv_cost : IsPolynomial (fun L => (positiveInv L).count) :=
  (const 2).add (quotientFee_poly grid_poly ((const 5000).mul (ElementarySize.index.pow 2)))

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
    ComputesBits (positiveMul L) (join (code x) (code y)) (code (mul x y)) := by
  intro v hxy h
  obtain ⟨hf,hm⟩ := concat_run h
  obtain ⟨hx,hy⟩ := at_join.mp hxy
  rw [Nat.zero_add] at hy
  have hz := firstPair_run hf
  have ha := signHigh_stores (gridWord_pos L) (stores_code.mpr (reads_seq hx)) (2*w L+2)
  have hb := signHigh_stores (gridWord_pos L) (stores_code.mpr (reads_at hy)) (2*w L+2)
  have hh := signedSlice_stores (b:=p L) (d:=w L) (by unfold w; omega) (mul_run hz ha hb hm)
  rw [ElementaryBits.signed_mul (w:=w L) x y] at hh
  exact stores_code.mp hh

theorem positiveMul_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveMul (L a)) := by
  obtain ⟨hw,hp⟩ := grid_fast hL
  have hd := nplus (nprod (fast_const 2) hw) (fast_const 2)
  have he := hw.comp TMPair.unpair.fst
  have hg := hp.comp TMPair.unpair.fst
  have hz := nplus he he
  have hl := nplus hz (fast_const 2)
  have ht := hd.comp TMPair.unpair.fst
  refine ⟨nplus (fast_const 2) (mulFee_fast hd),?_,?_⟩
  · intro j hj
    exact concat_fast (fast_const 2) firstPair_fast
      (mulRows_fast hl hz ht (signHigh_fast he initial_fast)
        (signHigh_fast he (S:=fun a i => w (L a.unpair.1) + i) (fun {_} hi => nplus he hi))) hj
  · intro j hj
    exact beyond_fast hg (mulWord_fast hl ht) hj

theorem positiveMul_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveMul (L a)) :=
  positiveMul_print_fast hL.binary

theorem positiveMul_cost : IsPolynomial (fun L => (positiveMul L).count) :=
  (const 2).add (mulFee_poly (((const 2).mul grid_poly).add (const 2)))

end FourierSchur.SmallUniform

end
end

-- Main Constant Table Bound
section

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
      (rowTable κ b a).length ≤ 12*slots b + span κ :=
  window_cost (bridgeSlot (rowMap κ b a) (rowFits κ b a))
    (table_safe b a) (table_ready κ b a)

theorem prefix_cost (κ b l : ℕ) :
    l ≤ (tablePrefix κ b l).length ∧
      (tablePrefix κ b l).length ≤ l*(12*slots b + span κ) := by
  induction l with
  | zero => simp [tablePrefix]
  | succ l ih =>
    have h := row_cost κ b l
    have hp : 0 < span κ := (rowMap κ b l).pos
    rw [prefix_succ,List.length_append,Nat.succ_mul]
    omega

theorem mgTable_lower (κ b : ℕ) : 2^b ≤ (mgTable κ b).length :=
  (prefix_cost κ b (2^b)).1

theorem mgTable_bound :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ κ b, b ≤ κ+1 →
      mgTableWork κ b ≤ P κ ∧ (mgTable κ b).length ≤ 2^b * P κ := by
  refine ⟨fun n => 6500*(n+1), (ElementarySize.const _).mul
    (ElementarySize.index.add (ElementarySize.const _)), ?_⟩
  intro κ b h
  dsimp only
  constructor
  · unfold mgTableWork slots exactCost
    omega
  · refine (prefix_cost κ b (2^b)).2.trans (Nat.mul_le_mul_left _ ?_)
    rw [span_eq]
    unfold slots exactCost precision
    omega

theorem mgTable_small {α : Type} [Data α] {K B : α → ℕ} (hb : Small B) :
    Small (fun a => mgTableWork (K a) (B a)) := by
  have hs := (Small.const 1).add ((Small.const 7).mul hb)
  exact ((Small.const 2).add (hs.add (hs.add (Small.const 6)))).add (Small.const 3)

theorem mgTableWork_fast {α : Type} [Data α] {K B : α → ℕ} (_hκ : Small K) (hb : Small B) :
    Fast (fun a => mgTableWork (K a) (B a)) :=
  (mgTable_small (K:=K) hb).binary

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Positive Elementary Lift
section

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
    ComputesBits (positiveLift n L) (code x) (code (ElementaryFixed.ofNatWord (p L) x)) := by
  intro v hx h
  have hz := firstPair_run h
  have he := shifted_stores hz (zeroHigh_stores hz (stores_code.mpr (reads_seq hx)) (w L)) (p L)
  rw [BitVec.shiftLeft_eq_mul_twoPow,CTwoPackFixed.pow_int] at he
  exact stores_code.mp he

theorem positiveLift_print_fast {n L : ℕ → ℕ} (hn : Fast n) (hL : Fast L) :
    BinaryPrinted (fun a => positiveLift (n a) (L a)) := by
  have he := hn.comp TMPair.unpair.fst
  have hp := (grid_fast hL).2.comp TMPair.unpair.fst
  refine ⟨fast_const 2,firstPair_fast,?_⟩
  intro j hj
  exact shifted_fast he hp (zeroHigh_fast he he initial_fast) hj

theorem positiveLift_print {n L : ℕ → ℕ} (hn : Fast n) (hL : Small L) :
    BinaryPrinted (fun a => positiveLift (n a) (L a)) :=
  positiveLift_print_fast hn hL.binary

theorem positiveLift_cost (n L : ℕ) : (positiveLift n L).count = 2 := rfl

def positiveGridGuard (L : ℕ) : BinaryMap (1+w L) (w L) :=
  let n := 1+w L
  let ha : Accepts (n+2) (w L) (fun i => 1+i) :=
    fun i hi => (Nat.add_lt_add_left hi 1).trans_le (Nat.le_add_right ..)
  let hb : Accepts (n+2) (w L) (fun _ => n) := fun _ _ => (by omega : n < n+2)
  package (p L) (move_safe ha hb (by omega : 0 < n+2)) (moved_before (n+2) (w L))

theorem positiveGridGuard_run (L : ℕ) (b : Bool) (x : Word L) :
    ComputesBits (positiveGridGuard L) (join (fun _ : Fin 1 => b) (code x))
      (code (if b then x else 0)) := by
  intro v h hrun
  obtain ⟨hf,hm⟩ := concat_run hrun
  obtain ⟨hb,hx⟩ := at_join.mp h
  have he : v 0 = b := hb 0
  have ht := move_stores hm (stores_code.mpr (reads_at hx)) (zero_stores (firstPair_run hf) _)
  rw [he] at ht
  exact stores_code.mp ht

theorem positiveGridGuard_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => positiveGridGuard (L a)) := by
  have hw := (grid_fast hL).1
  have hn := nplus (fast_const 1) (hw.comp TMPair.unpair.fst)
  have hs := nplus hn (fast_const 2)
  refine ⟨nplus (fast_const 2) (nprod (fast_const 4) hw),?_,?_⟩
  · intro j hj
    have ha : TableBits (fun _ : ℕ => fun i => 1+i) :=
      fun {_} hi => nplus (fast_const 1) hi
    have hb : TableBits (fun a : ℕ => fun _ => 1+w (L a.unpair.1)) := fun {_} _ => hn
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hi => move_fast hs (fast_const 0) ha hb hi) hj
  · intro j hj
    exact moved_fast hs hj

theorem positiveGridGuard_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveGridGuard (L a)) := positiveGridGuard_print_fast hL.binary

theorem positiveGridGuard_cost : IsPolynomial (fun L => (positiveGridGuard L).count) :=
  (const 2).add ((const 4).mul grid_poly)

end FourierSchur.SmallUniform

end
end

-- Main Constant Table Print
section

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
    Fast (fun q => span (K q)) := by
  have hu := nplus (nprod (fast_const 2) (precision_small hk).binary) (fast_const 4)
  exact nplus hu (nplus hu hu)

theorem test_fast (hb : Fast B) (ha : Fast A) :
    TableRows (fun q => test (B q) (A q)) := by
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (exactRows_fast (nplus hb (fast_const 2)) hb
      (B:=fun _ => id) (fun {_} h => h)
      (fixedWord_fast hb ha) (nplus hb (fast_const 1))) hi

theorem out_fast (hk : Small K) (hb : Small B) (ha : Small A) :
    TableBits (fun q => out (K q) (B q) (A q)) := by
  intro i hi
  exact (constantBit_fast hk hb ha hi).branch
    (exactAddr_fast (nplus hb.binary (fast_const 2)) hb.binary) hb.binary

theorem row_printed (hk : Small K) (hb : Small B) (ha : Small A) :
    BinaryPrinted (fun q => rowMap (K q) (B q) (A q)) :=
  ⟨nplus (fast_const 2) (exactCost_fast hb.binary),
    test_fast (hb.binary.comp TMPair.unpair.fst) (ha.binary.comp TMPair.unpair.fst),
    out_fast (hk.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
      (ha.comp TMPair.unpair.fst)⟩

theorem mgTable_size_fast (hk : Small K) (hb : Small B) :
    Fast (fun q => B q + width (Aux (precision (K q))) + mgTableWork (K q) (B q)) :=
  nplus (nplus hb.binary (span_fast hk)) (mgTableWork_fast hk hb)

theorem rowTable_print (hk : Small K) (hb : Small B) (ha : Small A) :
    Uniform parameters (fun q => B q+span (K q)+mgTableWork (K q) (B q))
      (fun q => rowTable (K q) (B q) (A q)) :=
  mapEmit_print hb.binary (span_fast hk) (mgTable_size_fast hk hb)
    (row_printed hk hb ha) (fun q => rowFits _ _ _)

theorem mgTable_print (hκ : Small K) (hb : Small B) :
    Uniform parameters (fun q => B q+width (Aux (precision (K q)))+mgTableWork (K q) (B q))
      (fun q => mgTable (K q) (B q)) :=
  MainGrover.uniform_range_small (fun q => rowTable (K q) (B q))
    (mgTable_size_fast hκ hb) (A2TMSqrt.power hb)
    (fun q => mgTable_lower (K q) (B q))
    (fun {_ _} hq ha => rowTable_print (hκ.comp hq) (hb.comp hq) ha)

end FourierSchur.MainConstant

end
end

-- Small Uniform Chronology Coset Back Empty
section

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

theorem decodeBack_eq (hn : 2≤n) (hd : 2≤d) : decodeBack n d = decodeBackBody hn hd := by
  rw [decodeBack,dif_pos ⟨hn,hd⟩]

theorem decodeBackIn (n d : ℕ) : wires n d ≤ decodeBackWidth n d := by
  change compactCellsSize n d + pathSpan n ≤ _
  unfold decodeBackWidth swapWidth
  omega

theorem decodeBackOut (n d : ℕ) : decodeSpan n d ≤ decodeBackWidth n d := by
  unfold decodeSpan decodeBackWidth swapWidth
  omega

theorem decodeBack_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (decodeBack n d) (basisPad (decodeBackWidth n d) (output m)) =
      basisPad (decodeBackWidth n d) (decodeEmpty m) := by
  rw [decodeBack_eq hn hd,decodeOutput_eq,decodeEmpty,← basisPad_assoc,basisPad_trailing]
  exact fieldExchange_run (compactCellsPos hn hd) (standardPath hn) le_rfl
    (decodeData (tableau m)) (decodeTab m.2.2)

theorem decodeBackWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodeBackWidth (f q) (g q)) :=
  swapWidth_fast (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf)

theorem decodeBack_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeBackWidth (f q) (g q))
      (fun q => decodeBack (f q) (g q)) := by
  have he : (fun q => decodeBack (f q) (g q)) = (fun q => decodeBackBody (hn q) (hd q)) :=
    funext fun q => decodeBack_eq (hn q) (hd q)
  rw [he]
  exact widen_uniform (fieldExchange_print (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf)
    (fun q => compactCellsPos (hn q) (hd q)) (fun q => standardPath (hn q)))
    (decodeBackWidth_fast hf hg) (fun _ => le_rfl)

theorem decodeBack_fee (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤ 48 + 3*wires n d := by
  rw [decodeBack_eq hn hd,decodeBackBody,widen_length]
  exact (fieldExchange_fee (compactCellsPos hn hd) (standardPath hn)).trans (by
    change _ ≤ 48+3*(compactCellsSize n d+pathSpan n)
    omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Keys
section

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

theorem decodeCoord_fits (r : Fin n) : r.val < 2^bits n :=
  r.isLt.trans_le (Nat.le_pow_clog (by decide) n)

def decodeKey (p : Fin n × Fin n) : Word (rawStride n) :=
  ⟨field (bits n) p.1.val p.2.val,field_bound (decodeCoord_fits p.1) (decodeCoord_fits p.2)⟩

theorem decodeKey_strict {p q : Fin n × Fin n} (h : toLex p < toLex q) :
    decodeKey p < decodeKey q := by
  apply field_lt (decodeCoord_fits p.2)
  rcases Prod.Lex.lt_iff.mp h with h|⟨he,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨congrArg Fin.val he,h⟩

theorem decodeKey_inj : Function.Injective (@decodeKey n) := by
  intro p q he
  rcases lt_trichotomy (toLex p) (toLex q) with h|h|h
  · exact ((decodeKey_strict h).ne he).elim
  · exact toLex.injective h
  · exact ((decodeKey_strict h).ne he.symm).elim

def decodeJobs (m : SchurLabel n d) (T : SYT m.1) :
    RoutingRecord.Data (rawStride n) (bits d) n :=
  fun i => (decodeKey (RefineCode.tab T i), LabelRank.letter (letters m.2.1 i))

theorem decode_sorted (m : SchurLabel n d) (T : SYT m.1)
    (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i≤j → (decodeJobs m T (σ i)).1 ≤ (decodeJobs m T (σ j)).1)
    (i : Fin n) : σ i = T.val (SchurCode.rowMajor m.1 i) := by
  let k := fun r => decodeKey (RefineCode.tab T r)
  let τ := (SchurCode.rowMajor m.1).trans T.val
  have hs : StrictMono (k ∘ τ) := by
    intro i j hij
    simp only [Function.comp_apply,k,τ,RefineCode.tab,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact decodeKey_strict (SchurCode.rowMajor_order m.1 hij)
  have he := Tuple.unique_monotone (f:=k) (σ:=σ) (τ:=τ) (fun _ _ hij => ho _ _ hij) hs.monotone
  exact T.val.symm.injective (Subtype.ext (decodeKey_inj (congrFun he i)))

theorem decode_letters (J : Tableau n d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i≤j → (LabelRank.data (symbols J) (σ i)).1 ≤ (LabelRank.data (symbols J) (σ j)).1)
    (i : Fin n) : symbols J (σ i) = letters J.2 i := by
  have ht : Monotone (symbols J ∘ σ) := fun _ _ hij => ho _ _ hij
  have hu := Tuple.unique_monotone ht (Tuple.monotone_sort (symbols J))
  exact (congrFun hu i).trans (congrFun (DecodeRoute.sorted_payload J) i)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle Types
section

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

theorem packedMiddleLabel_inj : Function.Injective (@packedMiddleLabel n d) :=
  fun _ _ h => Subtype.ext (congrArg Packed.data (BitCircuit.Encoding.inj h))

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
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T) := by
  change (∑ μ : Sorted n d, ∑ L : FourierLabel n,
    CosetJoint.joint l μ L.1 L.2.1 L.2.2 • packedMiddlePhysical μ L) = _
  rw [Finset.sum_eq_single (SchurBasis.μ l.2.1)]
  · simp only [CosetJoint.joint,if_true,Fintype.sum_sigma]
    rw [Finset.sum_eq_single l.1]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single l.2.2]
      · simp [Coset.column,SchurBasis.coeff]
        rfl
      · intro Y _ hy
        simp [Coset.column,hy]
      · simp
    · intro t _ ht
      simp [Coset.column,ht]
    · simp
  · intro μ _ hμ
    simp [CosetJoint.joint,hμ]
  · simp

theorem packedMiddleOutput_expansion (v : UnitInput n d) :
    packedMiddleOutput v = ∑ l, Canonical.transform v.val l •
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T) := by
  change packedMiddleAssemble n d (CosetJoint.image v.val) = _
  rw [CosetJoint.equation_2_6,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,packedMiddleColumn]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Back Swap
section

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
    Accepts N (rawStride n) (decodeFlip n P) :=
  join_safe (split_safe (w:=bits n) (d:=bits n) h).2 (split_safe (w:=bits n) (d:=bits n) h).1

theorem decodeFlip_key (hx : Reads v P (code x)) :
    Encodes v (rawStride n) (decodeFlip n P) (decodeKey x).val := by
  obtain ⟨a,b⟩ := x
  obtain ⟨ha,hb⟩ := read_parts hx
  exact join_value (decodeCoord_fits b) ((reads_word (fin_numbered b)).mp hb)
    ((reads_word (fin_numbered a)).mp ha)

theorem decodeFlip_pos (hx : Encodes v (rawStride n) P (decodeKey x).val) :
    Reads v (decodeFlip n P) (code x) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨hb,ha⟩ := split_value (x:=a.val) (d:=bits n) (decodeCoord_fits b) hx
  exact ((reads_word (fin_numbered a)).mpr ha).paired ((reads_word (fin_numbered b)).mpr hb)

abbrev decodePairSpan (n d : ℕ) := digitLength n d + (pathSpan n + pathSpan n)

def decodePair (m : SchurLabel n d) (T : SYT m.1) : Bits (decodePairSpan n d) :=
  join (code (digitInput (letters m.2.1))) (join (decodeTab T) (decodeTab m.2.2))

def decodeAddress (n d i : ℕ) :=
  decodeFlip n (wordAt (digitLength n d) (rawStride n) i)

theorem decodeAddress_safe (n d : ℕ) :
    ReadyRows (decodePairSpan n d) (rawStride n) (bits d) n
      (decodeAddress n d) (wordAt 0 (bits d)) := by
  refine ⟨?_,lift_bank (bareWords_ready n d) (Nat.le_add_right _ _)⟩
  intro i hi
  exact decodeFlip_safe ((wordAt_before (digitLength n d) n (rawStride n) i hi).weaken
    (show digitLength n d+pathSpan n≤decodePairSpan n d by unfold decodePairSpan; omega))

theorem decodeAddress_read (hx : AtBits v 0 (decodePair m T)) :
    RecordInputs v (decodeJobs m T) (decodeAddress n d) (wordAt 0 (bits d)) := by
  obtain ⟨hl,hh⟩ := at_join.mp hx
  rw [Nat.zero_add] at hh
  intro i
  exact ⟨decodeFlip_key (x:=RefineCode.tab T i) (packed_at
    (P:=Packed.mk (RefineCode.tab T)) (at_join.mp hh).1 i),digitLetters_read hl i⟩

theorem decodeFlip_fast {R : ℕ → ℕ → ℕ} (hf : Fast f) (hr : TableBits R) :
    TableBits (fun q => decodeFlip (f q) (R q)) :=
  fun {_} hi => joinAt_fast (index_fast.comp hf) (beyond_fast (index_fast.comp hf) hr) hr hi

theorem decodePairSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => decodePairSpan (f q) (g q)) :=
  nplus (digitLength_fast hf hg) (nplus (pathSpan_fast.comp hf) (pathSpan_fast.comp hf))

theorem decodeAddress_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => decodeAddress (f q) (g q)) :=
  fun {_} hi {_} hj => decodeFlip_fast hf
    (wordAt_fast (digitLength_fast hf hg) (rawStride_fast.comp hf) hi) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Middle Norm
section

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

theorem packedMiddleHeld_src (v : UnitInput n d) : packedMiddleHeld v src = packedMiddleInput v := by
  simp only [packedMiddleHeld,src,map_sum,map_smul,slot_ket,pack_turn]
  rfl

theorem packedMiddleHeld_dst (v : UnitInput n d) : packedMiddleHeld v dst = packedMiddleOutput v := by
  simp only [packedMiddleHeld,dst,map_sum,map_smul,slot_ket,pack_turn]
  rfl

theorem packedMiddleBlocks (e : Model.Layout (digitLength n d+a) a (digitLength n d))
    (v : Sorted n d → Space a) :
    ‖∑ μ, slot e (packedMiddleLabel μ) (v μ)‖^2 = ∑ μ, ‖v μ‖^2 := by
  rw [UniformDigit.pythagoras]
  · simp only [LinearIsometry.norm_map]
  intro i j hij
  rw [← (Model.split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [slot_block,slot_block]
  by_cases hl : l = packedMiddleLabel i
  · simp [hl,packedMiddleLabel_inj.ne hij]
  · simp [hl]

theorem packedMiddleInput_norm (v : UnitInput n d) : ‖packedMiddleInput v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← packedMiddleHeld_src,packedMiddleHeld,packedMiddleBlocks,SchurSlice.norm_sq,v.property]

theorem packedMiddleOutput_norm (v : UnitInput n d) : ‖packedMiddleOutput v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have he (μ : Sorted n d) := SchurMiddle.norm_eq _ _ (SchurSlice.valid v.val μ)
  rw [← packedMiddleHeld_dst,packedMiddleHeld,packedMiddleBlocks]
  simp only [← he,SchurSlice.norm_sq,v.property]

end FourierSchur.SmallUniform

end
end

-- Main Payload Banks
section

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
    Available n (m+1) w (prepend z X) := by
  rw [Nat.add_comm]
  exact mixBanks_ready (fun _ _ => (fixedWord_safe _ _ _).weaken hz) hx

theorem constants_before (hz : z+2 ≤ n) : Available n m w (fixedWord z) :=
  fun _ _ => (fixedWord_safe _ _ _).weaken hz

theorem prepend_zero (z : ℕ) (X : DataBank) : prepend z X 0 = fixedWord z 0 := by
  simp [prepend,mixBanks]

theorem prepend_next (z : ℕ) (X : DataBank) (i : ℕ) : prepend z X (i+1) = X i := by
  simp [prepend,mixBanks]

theorem constants_read (hz : FixedPair v z) (hm : m ≤ 2^w) :
    WordBank v (fixedWord z) (ask w m) := by
  intro i
  rw [ask,TensorRows.num_val (i.isLt.trans_le hm)]
  exact fixedWord_run hz _ _

theorem update_read {x : Stream l m} (hz : FixedPair v z) (hl : l < 2^w)
    (he : WordBank v X (entries w x)) :
    RecordInputs v (updates w x) (prepend z X) (fixedWord z) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [updates, Fin.cons_zero,Fin.val_zero,prepend_zero,TensorRows.num_val (by positivity : 0<2^w)]
    exact ⟨fixedWord_run hz _ _,fixedWord_run hz _ _⟩
  | succ i =>
    simp only [updates, Fin.cons_succ,Fin.val_succ,prepend_next,
      TensorRows.num_val (lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) hl)]
    exact ⟨he i,fixedWord_run hz _ _⟩

theorem prepend_fast (hf : Fast f) (hS : BinaryBank S) :
    BinaryBank (fun q => prepend (f q) (S q)) :=
  fun {_} hi => mixBanks_fast (fast_const 1)
    (B:=fun q _ => fixedWord (f q) 0) (fun {_} _ => fixedWord_fast hf (fast_const 0)) hS hi

theorem constants_fast (hf : Fast f) : BinaryBank (fun q => fixedWord (f q)) :=
  fun {_} hi => fixedWord_fast hf hi

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Coset Back Arrange
section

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
    Accepts N (compactCellsSize n d) (interleave (gridRecordWidth n d) (decodeCellPorts n d A)) := by
  obtain ⟨hp,_,hk⟩ := stable_ranges ha
  exact interleave_safe (fun i hi => join_safe (decodeFlip_safe (hk i hi)) (hp i hi))

theorem decodeSortedPorts_ready (n d : ℕ) :
    Accepts (decodePairSpan n d+decodeSortCost n d) (decodeSpan n d) (decodeSortedPorts n d) :=
  join_safe ((seq_at _ _).weaken (by unfold decodePairSpan; omega))
    (join_safe (decodeCellPorts_ready (stable_before (decodeAddress_safe n d)))
      ((seq_at _ _).weaken (by unfold decodePairSpan; omega)))

theorem decodeCellPorts_read (hT : Refines m.2.1 T) {σ : Equiv.Perm (Fin n)}
    (hs : StableValues v (decodeJobs m T) σ A)
    (ho : ∀ i j, i≤j → (decodeJobs m T (σ i)).1 ≤ (decodeJobs m T (σ j)).1) :
    Reads v (interleave (gridRecordWidth n d) (decodeCellPorts n d A)) (decodeData (tableau m)) := by
  refine reads_packed (x:=Packed.mk (RefineCode.data (tableau m))) (Z:=decodeCellPorts n d A) ?_
  intro i
  have hp : Encodes v (bits d) (A i.val) (letters m.2.1 (σ i)).val := (hs i).1
  have hk : Encodes v (rawStride n) (keyBank (bits d) n A i.val)
      (decodeKey (RefineCode.tab T (σ i))).val := (hs i).2.2
  rw [decode_sorted m T σ ho i,hT] at hp
  rw [decode_sorted m T σ ho i,RefineCode.tab,Equiv.symm_apply_apply] at hk
  exact (decodeFlip_pos (x:=(SchurCode.rowMajor m.1 i).val) hk).paired
    ((reads_word (fin_numbered (m.2.1.val (SchurCode.rowMajor m.1 i)))).mpr hp)

def decodeArrange (hn : 2≤n) (d : ℕ) : BinaryMap (decodePairSpan n d) (decodeSpan n d) where
  count := decodeSortCost n d
  rows := stableRows (decodePairSpan n d) n (rawStride n) (bits d)
    (decodeAddress n d) (wordAt 0 (bits d))
  out := decodeSortedPorts n d
  pos := Nat.add_pos_left (standardPath hn) _
  safe := stable_safe (decodeAddress_safe _ _)
  ready := decodeSortedPorts_ready _ _

theorem decodeArrange_run (hn : 2≤n) (hT : Refines m.2.1 T) :
    ComputesBits (decodeArrange hn d) (decodePair m T) (decodeStage m T) := by
  intro v hx hs
  obtain ⟨σ,_,ht,ho,_⟩ := stable_output (decodeAddress_read hx) hs
  have hu := (at_join.mp hx).2
  rw [Nat.zero_add] at hu
  obtain ⟨ha,hb⟩ := at_join.mp hu
  exact (reads_at hb).joined ((decodeCellPorts_read hT ht ho).joined (reads_at ha))

end FourierSchur.SmallUniform

end
end
