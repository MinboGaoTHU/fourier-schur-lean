import FourierSchur.CircuitAssembly.CountSortTM
import FourierSchur.Hecke.InitialState
import FourierSchur.RowOperations.LastRow
import FourierSchur.Uniformity.PositiveMatchNorm
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.Uniformity.RefinementAmplify

-- Small Uniform Chronology Positive Match Sort Cost
section

/-! # Joint space and gate bound for the sorter -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

open ElementarySize (IsPolynomial const index)
variable {L : ℕ}

def psSortFee (L : ℕ) := 2656*(5*L+1)*L^2

theorem psSortFee_poly : IsPolynomial psSortFee :=
  ((const 2656).mul (((const 5).mul index).add (const 1))).mul (index.pow 2)

theorem psSortMass_basic (hn : 2≤n) (d L : ℕ) :
    n ≤ psSortMass n d L ∧ psSortedWidth n d (4*L) ≤ 3*psSortMass n d L := by
  have hn' : 0<n := by omega
  have hp : 0 < bits n := prefix_positive hn'
  have hm : n*(bits n + bits d + 4*L + 1) ≤ psSortMass n d L :=
    Nat.le_mul_of_pos_right _ (by positivity)
  constructor
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hm
  have ha : SmallValid.bits n ≤ bits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hb : SmallValid.bits d ≤ bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  refine le_trans ?_ (Nat.mul_le_mul_left 3 hm)
  unfold psSortedWidth psSpan compactCellsSize gridRecordWidth
  rw [← Nat.mul_add,← Nat.mul_add,Nat.mul_left_comm 3 n]
  exact Nat.mul_le_mul_left n (by omega)

theorem psSortMass_limit (hn : 2≤n) (d : ℕ) (hl : 32*n ≤ 2^L) :
    2656*psSortMass n d L ≤ n*(bits d+1)*psSortFee L := by
  have ha : bits n ≤ L := Nat.clog_le_of_le_pow (show n+1≤2^L by omega)
  have hw : bits n + bits d + 4*L + 1 ≤ (bits d+1)*(5*L+1) := by
    rw [Nat.mul_add,Nat.add_mul _ _ (5*L),Nat.one_mul,Nat.mul_one]
    omega
  exact (Nat.mul_le_mul_left 2656 (Nat.mul_le_mul (Nat.mul_le_mul_left n hw)
    (Nat.pow_le_pow_left ha 2))).trans_eq (by unfold psSortFee; ring)

theorem psSortCodec_cost (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N)
    (hl : 32*n ≤ 2^L) :
    psSortRoom n d L + (psSortCodec hn hd L hN).length ≤ n*(bits d+1)*psSortFee L := by
  rw [psSortCodec,widen_length]
  obtain ⟨hm,hw⟩ := psSortMass_basic hn d L
  have hs : psSpan n d (4*L) ≤ psSortedWidth n d (4*L) := Nat.le_add_right ..
  have hc := psSort_counts hn hd L
  have hf := codec_fee (psSort (4*L) hn hd) (psUnsort (4*L) hn hd)
  refine le_trans ?_ (psSortMass_limit hn d hl)
  unfold psSortRoom
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Whole
section

/-! # The actual one-call circuit and its uniform generator -/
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

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
variable {F : Circuit (W n+a)}
abbrev rfFullWidth (n d q a : ℕ) := joinerWidth n d q a (rfDecodeWidth n d q)
def rfFull (d q : ℕ) (F : Circuit (W n+a)) : Circuit (rfFullWidth n d q a) :=
  joiner n d q F (rfDecode n d q)

theorem rfFull_length (d q : ℕ) (F : Circuit (W n+a)) :
    (rfFull d q F).length = (cosetFront n d q).length + F.length + (rfDecode n d q).length :=
  joiner_length _ _ _ _ _

theorem rfFull_print (hn : Fast n') (hd : Fast d') (hq : Fast t') (ha : Fast a')
    (hn' : ∀ i,2≤n' i) (hd' : ∀ i,2≤d' i)
    {U : ∀ i, Circuit (W (n' i)+a' i)}
    (hu : Uniform parameters (fun i => W (n' i)+a' i) U) :
    Uniform parameters (fun i => rfFullWidth (n' i) (d' i) (t' i) (a' i))
      (fun i => rfFull (d' i) (t' i) (U i)) :=
  joiner_print hn hd hq ha (rfDecodeWidth_fast hn hd hq) hn' hd' hu (rfDecode_print hn hd hq hn' hd')

theorem rfFull_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (hf : Krovi.Fourier n a F δ) :
    CleanImplements (rfFull d q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by
  obtain ⟨R,hr,hs⟩ := rfDecode_action hn hd hq
  obtain ⟨ha,hb⟩ := rfDecoder_fit n d (rfRoom n d (rfBudget n q))
  exact joiner_run hn hd hq ha hb hr hs hf

end FourierSchur.SmallUniform

end
end

-- Main Count Sectors
section

/-! # Transport of all plane amplitudes under the stable sort -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

open LinearOccupationTransport (sector)
open LinearOccupationParallel (States)
open LinearOccupationArray (blank code_zero reindex)

def payload (m n : ℕ) : (Fin m → BitVec n) ≃ Bits (m*n) where
  toFun := data
  invFun z i := bitvec _ (read (array m n) z i)
  left_inv y := by
    funext i
    dsimp only [data]
    rw [array_read,bitvec_code]
  right_inv z := by
    apply (read (array m n)).injective
    rw [data,array_read]
    funext i
    rw [code_bitvec]

local instance finiteWord (q : ℕ) : Fintype (BitVec q) :=
  Fintype.ofEquiv (Bits q) (bitvec q)

theorem expansion (v : Space (m*n)) (σ : Equiv.Perm (Fin m → BitVec n)) :
    v = ∑ y, v (data (σ y)) • ket (data (σ y)) := by
  apply PiLp.ext
  intro w
  obtain ⟨y,hy⟩ := (σ.trans (payload m n)).surjective w
  change data (σ y) = w at hy
  subst w
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single y]
  · simp [ket]
  · intro z _ hz
    have hn : data (σ y) ≠ data (σ z) := fun h => hz (σ.injective ((payload m n).injective h.symm))
    simp [ket,hn]
  · simp

theorem probability (x : Labels m) (y : States m κ) :
    output κ (sorted x) (data (reindex x κ y)) = output κ x (data y) := by
  rw [data,data,output_at,output_at]
  exact Equiv.prod_comp (Tuple.sort x) (fun i => target κ x i (code (y i)))

theorem empty (m κ : ℕ) : data (blank m κ) = zeros (m*planeWidth κ) := by
  apply (read (array m (planeWidth κ))).injective
  rw [data,array_read]
  funext i
  exact code_zero _

theorem start (hm : 2≤m) (κ t : ℕ) (x : Labels m) :
    Model.run (circuit hm (planeWidth κ) t)
      (LinearOccupationTransport.src (dst m (planeWidth κ) t) (extra m (planeWidth κ))
        (label x) (ket (zeros (m*planeWidth κ)))) =
        sector (layout m (planeWidth κ) t) (key (planeWidth κ) t x)
          (branch (label (sorted x)) (ket (zeros (m*planeWidth κ+t)))) := by
  have h := action hm t x (blank m κ)
  rw [show blank m κ ∘ Tuple.sort x = blank m κ from rfl,empty,
    LinearOccupationRetained.clean_zero] at h
  exact h

theorem finish (hm : 2≤m) (κ t : ℕ) (x : Labels m) :
    Model.run (circuit hm (planeWidth κ) t)
      (LinearOccupationTransport.src (dst m (planeWidth κ) t) (extra m (planeWidth κ))
        (label x) (output κ x)) =
        sector (layout m (planeWidth κ) t) (key (planeWidth κ) t x)
          (branch (label (sorted x)) (clean (m*planeWidth κ) t (output κ (sorted x)))) := by
  rw [expansion (output κ x) (Equiv.refl _),
    expansion (output κ (sorted x)) (reindex x κ)]
  simp only [LinearOccupationTransport.src,map_sum,map_smul,Equiv.refl_apply,probability]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun w => output κ x (data y) • w) (action hm t x y)

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Machine
section

/-! # Uniform output at the retained-label interface -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

theorem precision_small (hk : Small f) : Small (fun i => precision (f i)) :=
  (Small.const 1024).mul (hk.add (Small.const 1))

theorem plane_fast (hk : Small f) : Fast (fun i => planeSize (f i)) :=
  let h := nprod (fast_const 2) hk.binary
  nplus h h

theorem result_fast (hk : Small f) : Fast (fun i => resultSize (f i)) :=
  let h := nplus (nprod (fast_const 2) (precision_small hk).binary) (fast_const 4)
  nplus h h

theorem table_fast (hk : Small f) : Fast (fun i => tableBits (f i)) :=
  nplus (nplus (nprod (fast_const 2) (precision_small hk).binary) (fast_const 4))
    (result_fast hk)

theorem work_fast (hk : Small f) (hb : Small g) : Fast (fun i => work (f i) (g i)) :=
  nplus (nplus hb.binary (table_fast hk)) (nplus (result_fast hk) (nplus
    (nplus (mgEval_print hk hb).count (fast_const 3)) (mgDyadWork_fast (precision_small hk))))

theorem cap_fast (hk : Small f) : Fast (fun i => cap (f i)) :=
  nplus (nplus (nplus hk.binary (fast_const 1)) (table_fast hk)) (nplus (result_fast hk)
    (nplus (nplus (mgEvalFee_fast hk) (fast_const 3)) (mgDyadWork_fast (precision_small hk))))

theorem reserve_fast (hk : Small f) : Fast (fun i => reserve (f i)) :=
  nplus (nplus (cap_fast hk) (nplus (nplus (plane_fast hk) (cap_fast hk)) (fast_const 6)))
    (MainConstant.mgTableWork_fast hk (hk.add (Small.const 1)))

theorem core_print (hk : Small f) (hb : Small g) (hκ : ∀ i, 2≤f i) :
    Uniform parameters (fun i => planeSize (f i)+work (f i) (g i)+(g i+tableBits (f i)))
      (fun i => core (f i) (g i)) := by
  have he := mgEval_print hk hb
  have hd := precision_small hk
  have hN := plane_fast hk
  have ht := work_fast hk hb
  have ha := nplus hb.binary (table_fast hk)
  have hm := result_fast hk
  exact TMAdjoint.uniform_append
    (flat_print (flat_print (MainCount.mgInit_print hk hb hκ) hN ht) (nplus hN ht) ha)
    (signal_print hN ha hm (nplus he.count (fast_const 3))
      (mgDyadWork_fast hd) (fun i => addr_pos _ _)
      (binary_print (nplus hN ha) hm he) (mgDyad_print hd))

theorem prep_print (hk : Small f) (hb : Small g) (hκ : ∀ i, 2≤f i) (hu : ∀ i, g i≤f i+1) :
    Uniform parameters (fun i => planeSize (f i)+(reserve (f i)+tableBits (f i))+g i)
      (fun i => prep (f i) (g i) (hu i)) := by
  have hp : Fast (fun i => 2^g i) := by
    simpa only [List.length_replicate] using TMMultiplyShift.power_nat.comp hb.digits
  exact stitch_print (plane_fast hk) (work_fast hk hb) hb.binary (table_fast hk)
    (nat_sub.comp ((reserve_fast hk).pair (work_fast hk hb)))
    (nplus (reserve_fast hk) (table_fast hk))
    (nprod (nprod (fast_const 64) hk.binary) hp)
    (core_print hk hb hκ) (MainConstant.mgTable_print hk hb)
    (mgFlip_print (nprod (fast_const 2) hk.binary) (fun i => by have := hκ i; omega))
    (fun _ => work_pos _ _) (fun i => share_signal (hu i))
    (fun i => share_table (hu i)) (fun i => share_eq (hu i))

end FourierSchur.SmallUniform.MainGrover

namespace FourierSchur.SmallUniform
open Model Model.Generation A2TM EffectiveLibraryBits SmallEraseTM
open LinearOccupationRetained (tableBits)
open OccupationPreparation (Fits scale_bound)
open OccupationSigned (signedFamily)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open MainGrover (reserve prep)
variable {κ b : ℕ} {K B : ℕ → ℕ}

abbrev mcPrepScratch (κ : ℕ) := reserve κ+tableBits κ

def mcPrep (κ b : ℕ) : Circuit (2*κ+2*κ+mcPrepScratch κ+b) :=
  if h : b≤κ+1 then prep κ b h else []

theorem mcPrep_eq (κ b : ℕ) (h : b≤κ+1) :
    mcPrep κ b = prep κ b h := by rw [mcPrep,dif_pos h]

theorem mcPrepScratch_fast (hκ : Small K) : Fast (fun i => mcPrepScratch (K i)) :=
  nplus (MainGrover.reserve_fast hκ) (MainGrover.table_fast hκ)

theorem mcPrep_print (hκ : Small K) (hb : Small B) (h : ∀ i, 2≤K i)
    (hu : ∀ i, B i≤K i+1) :
    Uniform parameters (fun i => 2*K i+2*K i+mcPrepScratch (K i)+B i)
      (fun i => mcPrep (K i) (B i)) := by
  have he : (fun i => mcPrep (K i) (B i)) = (fun i => prep (K i) (B i) (hu i)) := by
    funext i
    exact mcPrep_eq _ _ (hu i)
  rw [he]
  exact MainGrover.prep_print hκ hb h hu

end FourierSchur.SmallUniform

namespace FourierSchur.SmallUniform.MainGrover

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Oracle Accuracy
section

/-! # Sharp probability error on every prefix with an explicitly printed site table -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open CBuildLists (contexts encoded)
open COneFlow (Prob val)

def positiveTable (L : ℕ) (s : Lists m n) := positiveBandData (contexts m L (encoded s L))

def positiveProbability (L : ℕ) (s : Lists m n) (z : Bits m) (i : Fin m) : Prob L :=
  psCurrent (positiveTable L s) i L (positiveA L) (positiveB L) (psLeft (positiveTable L s) z i.val)

theorem positiveProbability_bound (s : Lists m n) (hN : 32*n ≤ 2^L) (z : Bits m) (i : Fin m) :
    |val (positiveProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by
  have hn : 0<n := (Nat.zero_lt_of_lt i.isLt).trans_le s.le
  have hs := CTwoSize.size hn s.le hN
  have h := PositiveFixed.correct s hN
  obtain ⟨hq,hq'⟩ := COneLaw.conditional_bounds s hN z i
  unfold positiveProbability positiveTable
  rw [← positiveGuess_eq]
  exact CTwoAccuracy.accuracy (positiveBandKernel L) _ h.1 hs z i (u false) v hq.le hq'.le (h.2 z i)

theorem positiveProbability_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneLaw.Q s (2^L)) (positiveProbability L s) :=
  fun z i _ => positiveProbability_bound s hN z i

def positiveMasked (L : ℕ) (s : Lists m n) (keep : Fin s.count → Bool)
    (z : Bits m) (i : Fin m) : Prob L :=
  if keep (s.block i) then positiveProbability L s z i else COneMasked.sure L

theorem positiveMasked_accurate (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneMaskLaw.Q s keep (2^L)) (positiveMasked L s keep) := by
  intro z i hpos
  rw [COneMaskLaw.conditional s keep hN z i hpos,positiveMasked]
  split
  · exact positiveProbability_bound s hN z i
  · rw [COneMasked.sure_val,sub_self,abs_zero]
    positivity

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Roll
section

/-! # Linear extension and accumulated norm error through the complete sweep -/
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
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

theorem psWave_one (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ T : psBand m r w,
    R.step (psWave T L a₀ b₀ e i.val) (psWave T L a₀ b₀ e (i.val+1)) := by
  obtain ⟨R,hR,h⟩ := psWave_bit hf hg i
  refine ⟨R,hR,?_⟩
  intro T
  have hs := BlockFlow.weighted (COneTree.branch (psAmplitude T L a₀ b₀) i.val) (h T)
  unfold psWave
  rw [← Equiv.sum_comp (snoc i.val),Fintype.sum_prod_type]
  simp only [branch_snoc _ _ _ i.isLt,mul_smul]
  simpa only [Finset.smul_sum] using hs

def psRoll (hm : 0<m) (C : Fin m → Circuit N) (k : ℕ) :=
  rowRange (fun j => C (letterSite hm j)) k

theorem psRoll_next (hm : 0<m) (C : Fin m → Circuit N) (hk : k<m) :
    psRoll hm C (k+1) = psRoll hm C k ++ C ⟨k,hk⟩ := by
  have he : letterSite hm k=⟨k,hk⟩ := Fin.ext (min_eq_left (by omega))
  simp [psRoll,rowRange,List.range_succ,he]

theorem psRoll_ok (hm : 0<m)
    (hc : ∀ i : Fin m, ∃ R : BlockFlow N, R.Implements (C i) δ ∧
      ∀ x, R.step (X₀ x i.val) (X₀ x (i.val+1))) (hk : k≤m) :
    ∃ R : BlockFlow N, R.Implements (psRoll hm C k) (k*δ) ∧ ∀ x, R.step (X₀ x 0) (X₀ x k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine ⟨_,BlockFlow.strict_ok _,?_⟩
    intro x
    change run ([] : Circuit N) (X₀ x 0) = _
    rfl
  | succ k ih =>
    obtain ⟨R,hr,hs⟩ := ih (by omega)
    obtain ⟨A,ha,ht⟩ := hc ⟨k,hk⟩
    rw [psRoll_next hm C hk,Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,hr.append ha,fun x => ⟨_,hs x,ht x⟩⟩

theorem psRoll_exact (hm : 0<m)
    (hc : ∀ i : Fin m, ∀ x, run (C i) (X₀ x i.val) = X₀ x (i.val+1)) (hk : k≤m) (x : α) :
    run (psRoll hm C k) (X₀ x 0) = X₀ x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psRoll_next hm C hk,run_append,ih (by omega),hc]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Neighbor
section

/-! # Directional boundary flags from uniformly addressed neighbours -/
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
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def fromEdge (n : ℕ) (b : Bool) (i : ℕ) := if b then i else n-1-i
def enabled (n : ℕ) (b : Bool) (i : ℕ) := decide (0<fromEdge n b i)
def neighbor (n : ℕ) (b : Bool) (i : ℕ) :=
  if enabled n b i then (if b then i-1 else i+1) else i

theorem neighbor_val (b : Bool) (i : Fin n) :
    neighbor n b i.val = (CBuildLists.previous b i).val := by
  by_cases hi : CFourKernel.rank b i = 0
  · have h₁ : fromEdge n b i.val = 0 := hi
    simp [neighbor,enabled,h₁,CBuildLists.previous,hi]
  · have h₁ := RefineInput.previous_rank b i hi
    have h₂ : 0<fromEdge n b i.val := Nat.pos_of_ne_zero hi
    rw [neighbor,enabled,if_pos (decide_eq_true h₂)]
    cases b <;> simp only [CFourKernel.rank,Bool.false_eq_true,if_true,if_false] at h₁ ⊢ <;> omega

def fetch (hn : 0<n) (d h i : ℕ) := positiveAt (psOrderWidth_pos n d h) hn i

def flag (hn : 0<n) (d h : ℕ) (b : Bool) (i : ℕ) :=
  (equal n d h (enabled n b i)).comp
    ((fetch hn d h i).pair (fetch hn d h (neighbor n b i)))

theorem fetch_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) (i : Fin n) :
    ComputesBits (fetch hn d h i.val) (psOrderBits c J K Z) (psOrderEntry c J K Z i) :=
  positiveAt_run _ _ i _

theorem flag_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i : Fin n) (b : Bool) :
    ComputesBits (flag hn d h b i.val) (psOrderBits c J K Z)
      (positiveBool ((CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i).2 b)) := by
  have hh := (equal_run c J K Z L i (CBuildLists.previous b i) (enabled n b i.val)).comp
    ((fetch_run hn c J K Z i).pair (fetch_run hn c J K Z (CBuildLists.previous b i)))
  rw [flag,neighbor_val,RefineInput.mark]
  by_cases he : CFourKernel.rank b i = 0
  · have hb : enabled n b i.val = false := decide_eq_false (Nat.not_lt_of_ge he.le)
    rw [if_pos he]
    simpa only [hb,Bool.false_and] using hh
  · have hb : enabled n b i.val = true := decide_eq_true (Nat.pos_of_ne_zero he)
    rw [if_neg he]
    simpa only [hb,Bool.true_and] using hh

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Count
section

/-! # Cubic overhead of all insertions including the content tape and cleanup -/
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

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

def rfVolume (n d p : ℕ) := bits d+bits n+rfWork n p+1
def rfUnitBound := 2*rfPortsCost+2*rfChannelConstant

theorem rfChannel_step (hn : 0<n) (d p : ℕ) :
    (rfChannel n (bits n) p).length ≤
      2*rfChannelConstant*(n^2*(rfVolume n d p)^4) := by
  have h : rfWork n p+1 ≤ rfVolume n d p := by unfold rfVolume;omega
  apply (rfChannel_cost hn (bits n) p).trans
  unfold rfScale
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left rfChannelConstant (rfSlots hn))
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 4))
  exact hs.trans_eq (by ring)

theorem rfPorts_step (d p : ℕ) (l : Fin n) :
    (rfRoute d p l).length ≤ rfPortsCost*(n^2*(rfVolume n d p)^4) := by
  rw [rfRoute,widen_length]
  apply (Nat.le_add_left _ _).trans
    ((rfPorts_bound d l.isLt (rfPrecision_pos (bits n) p)).trans _)
  rw [Nat.mul_assoc]
  have hp : 1 ≤ rfVolume n d p := Nat.succ_pos _
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))

theorem rfStep_bound (d p : ℕ) (l : Fin n) :
    (rfStep d p l).length ≤ rfUnitBound*(n^2*(rfVolume n d p)^4) := by
  have hh : (widen (rfRoomL n d p) (rfApply n d p)).length =
      (rfChannel n (bits n) p).length := by
    rw [widen_length]
    exact SchurControl.length _ _
  rw [rfStep,List.length_append,List.length_append,dagger_cost,hh,rfUnitBound,Nat.add_mul,Nat.mul_assoc 2 rfPortsCost]
  have hp := rfPorts_step d p l
  have hc := rfChannel_step (Nat.zero_lt_of_lt l.isLt) d p
  omega

theorem rfPrepare_bound (n d p : ℕ) :
    (rfPrepare n d p).length ≤ rfUnitBound*(n^3*(rfVolume n d p)^4) := by
  have hs (j : Fin n) : (rfStage n d p j.val).length ≤
      rfUnitBound*(n^2*(rfVolume n d p)^4) := by
    rw [rfStage,dif_pos j.isLt]
    exact rfStep_bound d p j
  exact (rowRange_fee hs n le_rfl).trans_eq (by ring)
end FourierSchur.SmallUniform

end
end

-- Main Count Encode
section

/-! # The reversible preparation and erasure circuit on explicit packed registers -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Driver
open Route (body part dst src extra circuit)
variable (D : Driver)

abbrev sent (m κ : ℕ) := m * D.aux κ
abbrev trays (m κ : ℕ) := dst m (planeWidth κ) (D.sent m κ)
abbrev work (m κ : ℕ) := D.trays m κ + extra m (planeWidth κ)
abbrev scratch (m κ : ℕ) := D.work m κ + m * D.spare κ

def shuffled (hm : 2≤m) (hκ : 2≤κ) :=
  let t := D.sent m κ
  let F := circuit hm (planeWidth κ) t
  F ++ place (Route.layout m (planeWidth κ) t) (D.draw (by omega : 0<m) hκ) ++ dagger F

def prepared (hm : 2≤m) (hκ : 2≤κ) :=
  place (LinearOccupationTransport.layout (m*planeWidth κ) (m*bits m)
    (D.trays m κ) (extra m (planeWidth κ))) (D.shuffled hm hκ)

theorem prepared_run (hm : 2≤m) (hκ : 2≤κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) (α : Labels m → ℂ) :
    ‖run (D.prepared hm hκ)
        (∑ x ∈ S, α x • branch (label x) (ket (zeroBits (m*planeWidth κ + D.work m κ)))) -
      ∑ x ∈ S, α x • branch (label x) (clean (m*planeWidth κ) (D.work m κ) (output κ x))‖ ≤
        LinearOccupationParallel.error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by

  let n := planeWidth κ
  let t := D.sent m κ
  unfold prepared work
  refine LinearOccupationTransport.transfer (t:=D.trays m κ) (u:=extra m (planeWidth κ))
    (n:=m*planeWidth κ) (b:=m*bits m) (D.shuffled hm hκ) S label (output κ) α ?_
  unfold shuffled
  have hd : 0 ≤ LinearOccupationParallel.error m κ :=
    Finset.sum_nonneg fun _ _ => LinearOccupationOracle.accuracy_nonneg _ _
  exact LinearOccupationTransport.conjugate (t:=D.trays m κ) (u:=extra m n)
    (n:=m*n) (b:=m*bits m) (Route.layout m n t) (Route.key n t)
    (Route.key_inj n t) S label (output κ) α (circuit hm n t)
    (D.draw (by omega : 0<m) hκ) _ _ (Route.start hm κ t) (Route.finish hm κ t) hd
    (fun x hx => D.draw_run (by omega) hκ fit x (hv x hx))

def encode (hm : 2≤m) (hκ : 2≤κ) : Circuit (m*planeWidth κ + D.scratch m κ + m*bits m) :=
  place (CountAssembly.layout (m*planeWidth κ) (m*bits m) (flat (D.work m κ) (m*D.spare κ)))
    (D.prepared hm hκ) ++
  place (CountAssembly.layout (m*planeWidth κ) (m*bits m) (turn (flat (D.work m κ) (m*D.spare κ))))
    (D.dump (by omega : 0<m) hκ)

end Driver

end FourierSchur.MainCount

end
end

-- Small Uniform Chronology Positive Oracle Total
section

/-! # C.1 branch amplitudes and total error for all lists and disabled blocks -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open COneFlow (Prob)
open COneTree (branch snoc extend branch_snoc)
open COneRotation (ideal)
open COneError (scale)
open Finset

theorem positiveAmp_eq (y : Prob L) (f : Bool) :
    (pcAmp y (!f) : ℂ) = ideal y f := by
  cases f <;> rfl

theorem positiveIdeal_norm (y : Prob L) : ∑ f, ‖ideal y f‖^2 = 1 := by
  simp only [Fintype.sum_bool,← positiveAmp_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    pcAmp_sq,pcProb,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  ring

theorem positiveIdeal_rotation (y : Prob L) :
    ∑ f, ‖ideal y f - ideal y f‖^2 ≤ ((2:ℝ)^L)⁻¹^12 := by
  simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero]
  positivity

theorem positiveIdeal_norm_branch (p : Bits m → Fin m → Prob L) (hk : k ≤ m) :
    ∑ z, ‖branch (fun y i => ideal (p y i)) k z‖^2 = 1 := by
  induction k with
  | zero => simp [branch]
  | succ k ih =>
    rw [← Equiv.sum_comp (snoc k),Fintype.sum_prod_type]
    refine Eq.trans ?_ (ih (by omega))
    refine sum_congr rfl fun x _ => ?_
    have ht : k<m := hk
    simp only [branch_snoc _ _ _ ht,norm_mul,mul_pow,← Finset.mul_sum,positiveIdeal_norm,mul_one]

theorem positiveProbability_total (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  apply COneError.total s.le (COneLaw.Q_nonneg s hp) (COneLaw.Q_sum s _)
    (positiveProbability_accurate s hN) positiveIdeal_norm positiveIdeal_rotation
  rw [COne.scale_cast]
  exact COneLaw.distance s hN hp

theorem positiveMasked_total (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveMasked L s keep y i)) m z -
      (Real.sqrt (COneMaskLaw.P s keep z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  apply COneError.total s.le (COneMaskLaw.Q_nonneg s keep hp) (COneMaskLaw.Q_sum s keep _)
    (positiveMasked_accurate s keep hN) positiveIdeal_norm positiveIdeal_rotation
  rw [COne.scale_cast]
  exact COneMaskLaw.distance s keep hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clean
section

/-! # Uncompute every updated matrix while retaining the coherent bit string -/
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
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

def psClean (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :=
  psRoll hm (psDriveAt hf hg) m ++ dagger (psRoll hm (psLoadAt hg) m)

def psRackOutput (T : psBand m r w) (L : ℕ) (a b : Fin r) (e : ℕ) :=
  ∑ z : Bits m, COneTree.branch (psAmplitude T L a b) m z •
    ket (psRackBits (pmWidth r w) e (psSite T) z)

theorem psRecordWave (hm : 0<m) (hg : (psAdvanceMap hr w).count+3≤e)
    (T : psBand m r w) (L : ℕ) (a b : Fin r) :
    run (psRoll hm (psLoadAt hg) m) (psRackOutput T L a b e) = psWave T L a b e m := by
  have he (z : Bits m) : run (psRoll hm (psLoadAt hg) m)
      (ket (psRackBits (pmWidth r w) e (psSite T) z)) = ket (psTape T m e z) := by
    rw [← psTape_zero]
    exact psRoll_exact (X₀:=fun z j => ket (psTape T j e z)) hm
      (fun i z => psLift_one hg i T z) le_rfl z
  simp only [psRackOutput,psWave,map_sum,map_smul,he,extend_full]

theorem psClean_ok (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psClean hm hf hg) (m*((2:ℝ)^p)⁻¹) ∧
    ∀ T : psBand m r w,
    R.step (ket (psRackBits (pmWidth r w) e (psSite T) (zeros m)))
      (psRackOutput T L a₀ b₀ e) := by
  obtain ⟨R,hu,hv⟩ := psRoll_ok (X₀:=fun T j => psWave T L a₀ b₀ e j)
    hm (psWave_one hf hg) le_rfl
  refine ⟨_,hu.convert [] (psRoll hm (psLoadAt hg) m),?_⟩
  intro T
  change R.step (ket _) (run _ _)
  rw [psRecordWave,← psWave_zero T L a₀ b₀ e]
  exact hv T

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Neighbor TM
section

/-! # Uniform gate rows for neighbour tests and explicit boundary addresses -/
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
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

theorem equal_print {p : ℕ → Bool} (hf : Fast f) (hg : Fast g) (he : Fast e) (hp : Fast p) :
    BinaryPrinted (fun q => equal (f q) (g q) (e q) (p q)) := by
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  have h₃ := he.comp TMPair.unpair.fst
  have hw := psOrderWidth_fast h₁ h₂ h₃
  have hr := nplus hw hw
  have hu := nplus hr (fast_const 2)
  have hv := psBlockWidth_fast h₂ h₃
  refine ⟨nplus (fast_const 2) (exactCost_fast (psBlockWidth_fast hg he)),?_,
    fun {_} _ => exactAddr_fast hu hv⟩
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (exactRows_fast hu hv (blockAt_fast h₁ literalTable)
      (blockAt_fast (B:=fun q r => psOrderWidth (f q.unpair.1) (g q.unpair.1) (e q.unpair.1)+r)
        h₁ (fun {_} hj => nplus hw hj))
      (bitAddr_fast hr (hp.comp TMPair.unpair.fst))) hi

theorem enabled_fast (hf : Fast f) (ha : Fast a) (b : Bool) :
    Fast (fun q => enabled (f q) b (a q)) := by
  cases b
  · exact nat_lt.comp ((fast_const 0).pair
      (nat_sub.comp ((nat_sub.comp (hf.pair (fast_const 1))).pair ha)))
  · exact nat_lt.comp ((fast_const 0).pair ha)

theorem neighbor_fast (hf : Fast f) (ha : Fast a) (b : Bool) :
    Fast (fun q => neighbor (f q) b (a q)) := by
  have hs : Fast (fun q => if b then a q-1 else a q+1) := by
    cases b
    · exact nplus ha (fast_const 1)
    · exact nat_sub.comp (ha.pair (fast_const 1))
  exact (enabled_fast hf ha b).branch hs ha

theorem fetch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => fetch (hn q) (g q) (e q) (a q)) :=
  positiveAt_print hf (psOrderWidth_fast hf hg he) ha (fun _ => psOrderWidth_pos _ _ _) hn

theorem flag_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (hn : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => flag (hn q) (g q) (e q) b (a q)) := by
  have hw := psOrderWidth_fast hf hg he
  have ht := nprod hf hw
  exact (equal_print hf hg he (enabled_fast hf ha b)).comp
    ((fetch_print hf hg he ha hn).pair
      (fetch_print hf hg he (neighbor_fast hf ha b) hn) ht hw)
    ht (nplus hw hw)

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Overhead
section

/-! # A fixed cubic overhead independent of the Fourier subroutine -/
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

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

def rfLog (n d q : ℕ) := bits d+bits n+bits q+1
def rfGateConstant := 163000000*4^4 + (rfUnitBound*40^4+34000)
def rfOverhead (n d q : ℕ) :=
   (cosetFront n d (6*q)).length + (rfDecode n d (6*q)).length

theorem rfSix_bits (q : ℕ) : bits (6*q) ≤ bits q+3 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := prefix_digits q
  omega

theorem rfVolume_bound (n d q : ℕ) : rfVolume n d (rfBudget n (6*q)) ≤ 40*rfLog n d q := by
  have := rfSix_bits q
  simp only [rfVolume,rfBudget,rfWork,rfPrecision,rfWidth,judgeWidth,rfSpan,rfGuard,rfLog,Nat.mul_one]
  omega

theorem rfMiddle_bound (n d q : ℕ) :
    (rfPrepare n d (rfBudget n (6*q))).length ≤ rfUnitBound*40^4*(n^3*(rfLog n d q)^5) := by
  have h := Nat.pow_le_pow_left (rfVolume_bound n d q) 4
  rw [mul_pow] at h
  have h₁ := Nat.pow_le_pow_right (show 0<rfLog n d q from Nat.succ_pos _) (by decide : 4≤5)
  apply (rfPrepare_bound _ _ _).trans
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (h.trans (Nat.mul_le_mul_left _ h₁)))).trans_eq (by ring)

theorem rfOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    (cosetFront n d (6*q)).length ≤ 163000000*4^4*(n^3*(rfLog n d q)^5) := by
  have hm : bits d+bits n+1 ≤ rfLog n d q := by unfold rfLog;omega
  have hl : bits n+bits (6*q)+1 ≤ 4*rfLog n d q := by
    have := rfSix_bits q
    unfold rfLog
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by decide : 3≠0) n) hm)
    (Nat.pow_le_pow_left hl 4)
  exact (cosetFront_bound hn hd (6*q)).1.trans ((Nat.mul_le_mul_left 163000000 h).trans_eq
    (by ring))

theorem rfAddPrice {x y c e g : ℕ} (ha : x≤c*g) (hb : y≤e*g+34000*g) :
    x+y ≤ (c+(e+34000))*g := by
  rw [Nat.add_mul,Nat.add_mul e]
  exact Nat.add_le_add ha hb

theorem rfOverhead_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    rfOverhead n d q ≤ rfGateConstant*(n^3*(rfLog n d q)^5) := by
  have h₀ : bits d+bits n+1 ≤ rfLog n d q := by unfold rfLog;omega
  have h₁ := (Nat.pow_le_pow_left h₀ 3).trans
    (Nat.pow_le_pow_right (show 0<rfLog n d q from Nat.succ_pos _) (by decide : 3≤5))
  have he := Nat.mul_le_mul (Nat.le_self_pow (by decide : 3≠0) n) h₁
  have hc := (rfDecoder_bound (rfRoom_fit n d (rfBudget n (6*q))) hn hd
    (rfPrepare n d (rfBudget n (6*q)))).1
  rw [Nat.mul_assoc 34000] at hc
  have hy := hc.trans (Nat.add_le_add (rfMiddle_bound n d q) (Nat.mul_le_mul_left 34000 he))
  unfold rfOverhead rfGateConstant
  exact rfAddPrice (rfOutside_bound hn hd q) hy
end FourierSchur.SmallUniform

end
end

-- Main Count Compose
section

/-! # Explicit composition on two disjoint scratch banks -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

open CountLayout
open CountAssembly (ket_clean embed_control)
variable {a : ℕ} {X : Type}

theorem compose (S : Finset X) (f : X → Bits b) (v : X → Space n)
    (G : Circuit (n+t+b)) (D : Circuit (n+r+b)) (δ ε : ℝ)
    (hg : ∀ α : X → ℂ, ‖run G (∑ x ∈ S, α x • branch (f x) (ExactThree.ket (zeroBits (n+t)))) -
      ∑ x ∈ S, α x • branch (f x) (clean n t (v x))‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (hd : ∀ α : X → ℂ, ‖run D (∑ x ∈ S, α x • branch (f x) (clean n r (v x))) -
      ∑ x ∈ S, α x • branch (zeroBits b) (clean n r (v x))‖ ≤ ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (α : X → ℂ) :
    let e := CountAssembly.layout n b (flat t r)
    let j := CountAssembly.layout n b (turn (flat t r))
    ‖run (place e G ++ place j D) (∑ x ∈ S, α x • branch (f x) (ExactThree.ket (zeroBits (n+(t+r))))) -
        branch (zeroBits b) (clean n (t+r) (∑ x ∈ S, α x • v x))‖ ≤
          (δ+ε) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  intro e j
  have h₁ := hg α
  rw [← (embed e).norm_map,map_sub,← active] at h₁
  have h₀ (i : Bits b) : embed e (branch i (ExactThree.ket (zeroBits (n+t)))) =
      branch i (ExactThree.ket (zeroBits (n+(t+r)))) := by
    rw [← ket_clean n t,← ket_clean n (t+r)]
    exact embed_control _ _ _
  simp only [map_sum (embed e),map_smul (embed e),h₀] at h₁
  have h₂ := hd α
  rw [← (embed j).norm_map,map_sub,← active] at h₂
  simp only [map_sum (embed j),map_smul (embed j)] at h₂
  unfold e at h₁
  unfold j at h₂
  simp only [embed_control] at h₁ h₂
  rw [run_append,add_mul,map_sum (clean n (t+r)),map_sum (branch (zeroBits b))]
  simp only [map_smul (clean n (t+r)),map_smul (branch (zeroBits b))]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run (place j D) (∑ x ∈ S, α x • branch (f x) (clean n (t+r) (v x)))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add h₁ h₂

end FourierSchur.MainCount

end
end

-- Main Shear End Program
section

/-! # Physical count encoding and decoding around a retained matrix control -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model
open MainCount (Driver)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift)
open ShearEndAction
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold threshold_bound)
open LinearOccupationParallel (valid)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ : ℕ} {τ A c L : ℝ}

theorem size_pos (hn : 0<n) : 2 ≤ modes n := by
  unfold modes
  nlinarith

theorem bits_fit (hn : 0<n) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hκ : threshold A c * L ≤ (κ:ℝ)) :
    LinearOccupationSort.bits (modes n) ≤ κ+1 := by
  obtain ⟨hk,hb,_⟩ := threshold_bound hL hκ
  have hm : 0 < modes n := lt_of_lt_of_le (by decide : 0 < 2) (size_pos hn)
  have he := CountRates.exponential hm hL (ShearEndEncoder.room hL ha) hb
  have hs : Real.exp (-(A+2)*L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hf := (CountBudget.small_binary hk (he.trans hs)).1
  exact (OccupationPreparation.scale_bound _ _ hk hf).2

def scratch (D : Driver) (n κ : ℕ) := D.scratch (modes n) κ

def circuit (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (widthAll n p κ (scratch D n κ) + extra F hn hp hk d) :=
  sweep F hn hp hk d (D.encode (size_pos hn) hk)

end FourierSchur.MainShearEnd

end
end

-- Small Uniform Chronology Positive Oracle Loaded Total
section

/-! # Sharp uniform conditional and total errors for the actual linear scan -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open CBuildLists (contexts encoded)
open COneFlow (Prob val)

def positiveLoadedTable (L : ℕ) (s : Lists m n) := positiveBandData (positiveContexts (encoded s L))

def positiveLoadedProbability (L : ℕ) (s : Lists m n) (z : Bits m) (i : Fin m) : Prob L :=
  psCurrent (positiveLoadedTable L s) i L (positiveA L) (positiveB L) (psLeft (positiveLoadedTable L s) z i.val)

theorem positiveLoadedProbability_bound (s : Lists m n) (hN : 32*n ≤ 2^L) (z : Bits m) (i : Fin m) :
    |val (positiveLoadedProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by
  have hn : 0<n := (Nat.zero_lt_of_lt i.isLt).trans_le s.le
  have hs := CTwoSize.size hn s.le hN
  have h := PositiveLoaded.correct s hN
  obtain ⟨hq,hq'⟩ := COneLaw.conditional_bounds s hN z i
  unfold positiveLoadedProbability positiveLoadedTable
  rw [← positiveGuess_eq]
  exact CTwoAccuracy.accuracy (positiveBandKernel L) _ h.1 hs z i (u false) v hq.le hq'.le (h.2 z i)

theorem positiveLoadedProbability_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneLaw.Q s (2^L)) (positiveLoadedProbability L s) :=
  fun z i _ => positiveLoadedProbability_bound s hN z i

def positiveLoadedMasked (L : ℕ) (s : Lists m n) (keep : Fin s.count → Bool)
    (z : Bits m) (i : Fin m) : Prob L :=
  if keep (s.block i) then positiveLoadedProbability L s z i else COneMasked.sure L

theorem positiveLoadedMasked_accurate (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneMaskLaw.Q s keep (2^L)) (positiveLoadedMasked L s keep) := by
  intro z i hpos
  rw [COneMaskLaw.conditional s keep hN z i hpos,positiveLoadedMasked]
  split
  · exact positiveLoadedProbability_bound s hN z i
  · rw [COneMasked.sure_val,sub_self,abs_zero]
    positivity

open COneTree (branch)
open COneRotation (ideal)
open COneError (scale)

theorem positiveLoadedProbability_total (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  apply COneError.total s.le (COneLaw.Q_nonneg s hp) (COneLaw.Q_sum s _)
    (positiveLoadedProbability_accurate s hN) positiveIdeal_norm positiveIdeal_rotation
  rw [COne.scale_cast]
  exact COneLaw.distance s hN hp

theorem positiveLoadedMasked_total (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedMasked L s keep y i)) m z -
      (Real.sqrt (COneMaskLaw.P s keep z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  apply COneError.total s.le (COneMaskLaw.Q_nonneg s keep hp) (COneMaskLaw.Q_sum s keep _)
    (positiveLoadedMasked_accurate s keep hN) positiveIdeal_norm positiveIdeal_rotation
  rw [COne.scale_cast]
  exact COneMaskLaw.distance s keep hp

end FourierSchur.SmallUniform

end
end
