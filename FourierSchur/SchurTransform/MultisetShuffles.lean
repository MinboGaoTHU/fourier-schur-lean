import FourierSchur.RowOperations.LastRow
import FourierSchur.Encodings.RectCorner
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Hecke.InitialState
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.Data.Nat.Pairing

-- Count Rates
section

/-! E.2. A common precision budget for all count labels, all slots
and every intermediate erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.CountRates
open CountBudget CountReadout CountQuant GridGaussian OccupationPreparation
open LinearOccupationSort
open scoped Real

variable {b m κ : ℕ}

theorem labels_le (m : ℕ) : (m:ℝ) ≤ 2^(bits m) := by
  exact_mod_cast (show m ≤ 2^bits m by have := bits_bound m; omega)

theorem phase (hκ : 2 ≤ κ) (b : ℕ) :
    phaseErr κ (2^b) ≤ 10000*((2:ℝ)^b)^2*tolerance κ := by
  have hs : step κ ≤ 1 := (GaussianDeficit.spacing_parameters κ hκ).2
  have hp := positive_step κ
  have ht := tolerance_pos κ
  have hq := step_le κ
  have hv : vacuumErr κ ≤ 126*tolerance κ := by
    unfold vacuumErr
    nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
  have hh : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hl : CountQuant.bound κ (2^b) ≤ 8000*((2:ℝ)^b)^2*tolerance κ := by
    unfold CountQuant.bound
    push_cast
    rw [div_eq_mul_inv,tolerance]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg ((2:ℝ)^b-1)]
  unfold phaseErr
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n:=2)) ht.le]

theorem erase (hκ : 2 ≤ κ) (m : ℕ) :
    CountArray.error m κ (bits m) ≤ CountBudget.budget κ (2^(bits m)) / 2 := by
  let r := (2:ℝ)^(bits m)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hb : (bits m:ℝ) ≤ r := by
    unfold r
    exact_mod_cast (Nat.lt_two_pow_self (n:=bits m)).le
  have ht := tolerance_pos κ
  have hm : (m:ℝ) ≤ r := labels_le m
  have hv : 0 ≤ phaseErr κ (2^(bits m)) := by
    have := positive_step κ
    unfold phaseErr vacuumErr CountQuant.bound
    positivity
  unfold CountArray.error CountParallel.factor accuracy
  calc
    _ ≤ 2*r*(r*2*(r*(10000*r^2*tolerance κ))) := by
      gcongr
      exact phase hκ _
    _ = 40000*r^5*tolerance κ := by ring
    _ ≤ 500000*((κ:ℝ)+1)*r^6*tolerance κ := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) κ])
        (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    _ = CountBudget.budget κ r / 2 := by unfold CountBudget.budget; ring

theorem prepare (m κ : ℕ) :
    (∑ i : Fin m, LinearOccupationOracle.accuracy κ (localBits i)) ≤
      CountBudget.budget κ (2^(bits m)) / 2 := by
  let r := (2:ℝ)^(bits m)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hm : (m:ℝ) ≤ r := labels_le m
  have ht := tolerance_pos κ
  calc
    _ ≤ ∑ _i : Fin m, 20000*((κ:ℝ)+1)*r^2*tolerance κ := by
      refine Finset.sum_le_sum fun i _ => (preparation _ _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (local_le i)) 2) (by positivity)) ht.le
    _ = (m:ℝ)*(20000*((κ:ℝ)+1)*r^2*tolerance κ) := by simp [nsmul_eq_mul]
    _ ≤ r*(20000*((κ:ℝ)+1)*r^2*tolerance κ) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 20000*((κ:ℝ)+1)*r^3*tolerance κ := by ring
    _ ≤ 500000*((κ:ℝ)+1)*r^6*tolerance κ := by gcongr <;> norm_num
    _ = CountBudget.budget κ r / 2 := by unfold CountBudget.budget; ring

theorem exponential (hm : 0 < m) {A c L : ℝ} (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ)) :
    CountBudget.budget κ (2^(bits m)) ≤ Real.exp (-A*L) := by
  apply CountBudget.exponential hL (by positivity) _ hk
  have hu : 2^(bits m) ≤ 4*m := by
    by_cases h : 1 < m
    · exact bits_upper h
    · have : m = 1 := by omega
      subst m
      decide
  exact (show (2:ℝ)^bits m ≤ 4*m by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

end FourierSchur.CountRates

end
end

-- Count Encoding
section

/-! E.2. Exact correspondence of finite registers with occupation arrays
and with the coordinates of the normalized cell integral. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CountEncoding
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits)
open LinearOccupationParallel LinearOccupationSort
open LinearOccupationArray (N B payload)
open OccupationSigned ShearGatesDigits ShearCells MeasureTheory
open scoped ShearGatesPhysical

variable {a κ q : ℕ}

abbrev Coord (a : ℕ) := Fin a × Fin a

def Occ (a : ℕ) := {u : Coord a → ℕ // ∑ i, u i ≤ a^2}

def order (a : ℕ) : Fin (a^2) ≃ Coord a :=
  (Fintype.equivFinOfCardEq (by simp [Coord,sq])).symm

def register (u : Occ a) : Labels (a^2) :=
  fun i => BitVec.ofNat (bits (a^2)) (u.val (order a i))

theorem register_nat (u : Occ a) (i : Fin (a^2)) :
    (register u i).toNat = u.val (order a i) := by
  have h := (Finset.single_le_sum (f:=u.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (order a i))).trans u.property
  have hb := bits_bound (a^2)
  have hi := i.isLt
  rw [register, BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  omega

theorem register_inj : Function.Injective (register (a:=a)) := by
  intro x y h
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := (order a).surjective i
  rw [← register_nat x j, ← register_nat y j, h]

theorem register_valid (u : Occ a) : valid (register u) := by
  unfold valid
  simp_rw [register_nat]
  rw [Equiv.sum_comp]
  exact u.property

instance finiteOcc (a : ℕ) : Fintype (Occ a) :=
  Fintype.ofInjective (fun u => code (register u))
    (fun _ _ h => register_inj (Encoding.inj h))

def allLabels (a : ℕ) : Finset (Labels (a^2)) :=
  Finset.univ.map ⟨register, register_inj⟩

theorem all_valid : ∀ x ∈ allLabels a, valid x := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  exact register_valid u

def word (q : ℕ) : CountGate.Word q ≃ Bits (q+q) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩
    have h : Fintype.card (BitVec q) = 2^q := by
      simpa using Fintype.card_congr (BitVec.equivFin (m:=q)).toEquiv
    simp only [CountGate.Word,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_add,h])

def cellWord (q : ℕ) : ZMod (2^q) × ZMod (2^q) ≃ BitVec (q+q) :=
  (Equiv.prodCongr (toMod q).symm.toEquiv (toMod q).symm.toEquiv).trans
    ((word q).trans (bitvec (q+q)))

theorem evaluate (u : ℕ) (k : ZMod (2^q) × ZMod (2^q)) :
    signedState q u (code (cellWord q k)) = CountCells.one u k := by
  change signedState q u (code (bitvec (q+q)
    (code ((toMod q).symm k.1, (toMod q).symm k.2)))) = _
  rw [code_bitvec,CountCoordinates.scalar_at]
  change CountCells.one u (toMod q ((toMod q).symm k.1), toMod q ((toMod q).symm k.2)) = _
  simp

def address (a κ : ℕ) : Code (2^(2*κ)) (Coord a) ≃ Bits (N (a^2) κ) :=
  (Equiv.arrowCongr (order a).symm (cellWord (2*κ))).trans (payload (a^2) κ)

theorem output_at (u : Occ a) (k : Code (2^(2*κ)) (Coord a)) :
    CountArray.output κ (register u) (address a κ k) = CountCells.many u.val k := by
  change GridTensor.tensor (target κ (register u))
    (code (fun i => cellWord (2*κ) (k (order a i)))) = _
  rw [GridTensor.tensor_code,CountCells.many]
  refine Fintype.prod_equiv (order a) _ _ fun i => ?_
  rw [target,signedFamily,LinearOccupationOracle.number_code,register_nat,evaluate]

def image (κ : ℕ) (α : Occ a → ℂ) : Space (N (a^2) κ) :=
  ∑ u, α u • CountArray.output κ (register u)

theorem image_at (α : Occ a → ℂ) (k : Code (2^(2*κ)) (Coord a)) :
    image κ α (address a κ k) =
      ∑ u, α u * ((Grid.spacing (2^(2*κ)):ℂ)⁻¹ ^ (a^2) *
        ∫ z in boxC k, Shears.array u.val z) := by
  rw [image, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,output_at,CountCells.many_eq]
  simp [Coord,sq]

abbrev size (a κ t : ℕ) := N (a^2) κ+t+B (a^2)

def input (κ t : ℕ) (α : Occ a → ℂ) : Space (size a κ t) :=
  ∑ u, α u • branch (code (register u)) (ket (zeroBits (N (a^2) κ+t)))

def desired (κ t : ℕ) (α : Occ a → ℂ) : Space (size a κ t) :=
  branch (zeroBits (B (a^2))) (clean (N (a^2) κ) t (image κ α))

theorem transfer {t : ℕ} (H : Circuit (size a κ t)) {ε : ℝ}
    (h : ∀ β : Labels (a^2) → ℂ,
      ‖run H (∑ x ∈ allLabels a, β x • branch (code x) (ket (zeroBits (N (a^2) κ+t)))) -
        branch (zeroBits (B (a^2))) (clean (N (a^2) κ) t
          (∑ x ∈ allLabels a, β x • CountArray.output κ x))‖ ≤
        ε * Real.sqrt (∑ x ∈ allLabels a, ‖β x‖^2)) (α : Occ a → ℂ) :
    ‖run H (input κ t α) - desired κ t α‖ ≤ ε * Real.sqrt (∑ u, ‖α u‖^2) := by
  have he := h (Function.extend register α 0)
  simp only [allLabels,Finset.sum_map,Function.Embedding.coeFn_mk,register_inj.extend_apply] at he
  exact he

end FourierSchur.CountEncoding

end
end

-- Shear End Wires
section

/-! # E.3, static layout for the two arrays

A single array of twice the number of data coordinates includes the
vacuum slots. Its occupation encoder leaves each pair of real and
imaginary indices together. Matrix multiplication uses four separate
matrix blocks. The following wire equivalence reconciles the two.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearEndWires

open Model Control GridFlagAux BitCircuit ModularProduct
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesFactors ShearGatesPhysical
open GridTensorCore GridTensor FiniteShears LinearOccupationParallel
open LinearOccupationSort OccupationSigned

variable {n p q κ : ℕ}

def modes (n : ℕ) := 2*n^2
abbrev controlWidth (n p : ℕ) := width (Block n p)
abbrev dataWidth (n q : ℕ) := width (Fin (modes n) → BitVec (q+q))

def order (n : ℕ) : Fin (modes n) ≃ Signals (Fin n) :=
  (Fintype.equivFinOfCardEq (by simp [Signals, modes, sq, two_mul])).symm

def words (n q : ℕ) : Wires (fun _ : Coordinate n => q) (width (Words n q)) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) (loc (Fin n) q)).trans (loc (Fin n) _)

theorem words_read (x : Words n q) (i : Coordinate n) :
    read (words n q) (code x) i = code (x i.2 i.1) := by
  funext j
  exact (code_loc x i.2 (loc (Fin n) q (i.1,j))).trans (code_loc (x i.2) i.1 j)

def blocks (n q : ℕ) : Wires (fun _ : Coordinate n => q+q) (controlWidth n q) :=
  merge (words n q) (words n q)

theorem block_read (x : Block n q) (i : Coordinate n) :
    read (blocks n q) (code x) i =
      pack (flat q q) (code (x.2 i.2 i.1)) (code (x.1 i.2 i.1)) := by
  obtain ⟨x,y⟩ := x
  rw [blocks,code_pack,read_pack,words_read,words_read]

def planes (n q : ℕ) : Wires (fun _ : Signals (Fin n) => q+q) (width (Plane n q)) :=
  (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr (blocks n q) (blocks n q)).trans (flat _ _))

theorem left_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (code z) (Sum.inl i) = read (blocks n q) (code z.1) i := by
  obtain ⟨x,y⟩ := z
  rw [code_pack]
  funext k
  exact pack_left (flat _ _) (code y) (code x) (blocks n q ⟨i,k⟩)

theorem right_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (code z) (Sum.inr i) = read (blocks n q) (code z.2) i := by
  obtain ⟨x,y⟩ := z
  rw [code_pack]
  funext k
  exact pack_right (flat _ _) (code y) (code x) (blocks n q ⟨i,k⟩)

def route (n q : ℕ) : Fin (dataWidth n q) ≃ Fin (width (Plane n q)) :=
  (GridTensor.array (Fin (modes n)) (q+q)).symm.trans <|
    (Equiv.sigmaCongr (order n) (fun _ => Equiv.refl _)).trans (planes n q)

def present (z : Plane n q) : Bits (dataWidth n q) := code z ∘ route n q

theorem read_present (z : Plane n q) (i : Fin (modes n)) :
    read (GridTensor.array _ (q+q)) (present z) i = read (planes n q) (code z) (order n i) := by
  funext j
  rw [read_at, present, Function.comp_apply, route, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def arrange (n p q : ℕ) : Fin (ShearGatesReference.size n p q) ≃ Fin (dataWidth n q + controlWidth n p) :=
  (flat (controlWidth n p) (width (Plane n q))).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (route n q).symm).trans (turn (flat _ _))

theorem aligned (h : Block n p) (z : Plane n q) :
    (pack (flat _ _) (code h) (present z)) ∘ arrange n p q = code (h,z) := by
  rw [code_pack h z]
  funext i
  obtain ⟨i,rfl⟩ := (flat (controlWidth n p) (width (Plane n q))).surjective i
  rw [Function.comp_apply, arrange, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    exact (pack_right (flat _ _) (code h) (present z) i).trans
      (pack_left (flat _ _) (code z) (code h) i).symm
  | inr i =>
    refine (pack_left (flat _ _) (code h) (present z) ((route n q).symm i)).trans ?_
    rw [present, Function.comp_apply, Equiv.apply_symm_apply, pack_right]

def label (u : Levels n) : Labels (modes n) :=
  fun i => BitVec.ofNat (bits (modes n)) (u (order n i))

theorem label_nat (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) (i : Fin (modes n)) :
    (label u i).toNat = u (order n i) := by
  have hi := (Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (order n i))).trans hu
  have hb := bits_bound (modes n)
  rw [label, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold modes at *
  nlinarith

theorem label_valid (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) :
    valid (label u) := by
  unfold valid
  simp_rw [label_nat hn u hu]
  rw [Equiv.sum_comp]
  exact hu.trans (by unfold modes; omega)

theorem label_inj (hn : 1 ≤ n) (u v : Levels n) (hu : ∑ i, u i ≤ n^2)
    (hv : ∑ i, v i ≤ n^2) (h : label u = label v) : u = v := by
  funext j
  obtain ⟨i,rfl⟩ := (order n).surjective j
  rw [← label_nat hn u hu i, ← label_nat hn v hv i,h]

def out (κ : ℕ) (u : Levels n) : Space (dataWidth n (2*κ)) :=
  GridTensor.tensor (LinearOccupationParallel.target κ (label u))

theorem scalar (u : ℕ) (x : Block n q) (i : Coordinate n) :
    signedState q u (read (blocks n q) (code x) i) = CountCells.one u (grid n q x i) := by
  rw [block_read,signed_at,CountCoordinates.binary,CountCoordinates.binary]
  rfl

theorem output_at (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2)
    (z : Plane n (2*κ)) :
    out κ u (present z) = ShearCells.amplitude (identify n (2*κ) z)
      (fun p => Shears.array u (ShearTranslation.join p)) := by
  have hr (i : Fin (modes n)) : LinearOccupationParallel.target κ (label u) i =
      signedState (2*κ) (u (order n i)) := by
    rw [LinearOccupationParallel.target, signedFamily, ← bitvec_toNat, bitvec_code,
      label_nat hn u hu]
  rw [out, GridTensor.tensor, state_at]
  simp_rw [hr,read_present]
  rw [Equiv.prod_comp (order n) (fun j => signedState (2*κ) (u j)
    (read (planes n (2*κ)) (code z) j)), Fintype.prod_sum_type]
  simp_rw [left_read,right_read,scalar]
  have he : (fun p => Shears.array u (ShearTranslation.join p)) =
      (fun p => Shears.array (u ∘ Sum.inl) p.1 * Shears.array (u ∘ Sum.inr) p.2) := by
    funext p
    rw [Shears.array,Fintype.prod_sum_type]
    rfl
  rw [he,CountCells.tensor_amplitude]
  rfl

end FourierSchur.ShearEndWires

end
end

-- Tensor Rows Flat
section

/-! Section 8. Letter-major flattening for the simultaneous array
encoder of Lemma E.2. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit
open LinearOccupationParallel (Labels valid)
variable {l a : ℕ}

def flat (z : Counts a) : Labels (a*a) := fun i => z (coord i).1 (coord i).2

theorem flat_slot (z : Counts a) (j r : Fin a) : flat z (slot j r) = z j r := by
  rw [flat,coord_slot]

theorem flat_from (a : ℕ) : From (fun z : Counts a => z) flat 0 := by
  apply From.wires
  intro i
  exact ((From.self _).get (coord i).1).get (coord i).2

theorem from_flat (a : ℕ) : From (flat (a:=a)) (fun z => z) 0 := by
  apply From.wires
  intro j
  apply From.wires
  intro r
  have h := (From.self (flat (a:=a))).get (slot j r)
  simp only [flat_slot] at h
  exact h

theorem flat_sum (z : Counts a) :
    ∑ i, (flat z i).toNat = ∑ j, ∑ r, (z j r).toNat := by
  rw [← Fintype.sum_prod_type (fun p : Fin a × Fin a => (z p.1 p.2).toNat)]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

theorem flat_total (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) :
    ∑ i, (flat (counts y) i).toNat = y.1.val := by
  rw [flat_sum]
  simp only [counts_nat ha hl,count_total]

theorem flat_valid (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) :
    valid (flat (counts y)) := by
  rw [valid,flat_total ha hl]
  rw [sq] at hl
  omega

end FourierSchur.TensorRows

end
end

-- Tensor Call
section

/-! # Lemma 3.3 and Figure 4. Two coherent Schur calls to encode, two to decode -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control BitCircuit GateBounds
open Tableaux (Word SchurLabel)
open SchurFront (VariableInput variableSource)
open GridFlagAux (turn)
open scoped Classical

variable {l a N : ℕ} [NeZero l] [NeZero a] {B δ C ε : ℝ}

def exchange (l a : ℕ) := 100*l*(bits (l+1) + bits a)

theorem rewrite_label (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (@tableauState l a _ _) staged (exchange l a) := by
  obtain ⟨N,hx,hy,hn,hm,c,hc,he⟩ := SchurRewrite.substitute l a
  have hp (k : Fin (l+1)) (z : SchurLabel k.val a) :
      run c (ReachPad hx (ket (code (SchurTrim.out (n:=l) ⟨k,z⟩)))) =
        ReachPad hy (targetKet (l:=l) ⟨k,z⟩) := he ⟨k,z⟩
  refine ⟨N,hx,hy,hn,hm,c,hc,fun x => ?_⟩
  simp only [tableauState,fixedDst,staged_sum,map_sum,map_smul,hp]

theorem inverse_parallel (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : Routed (@tableauState l a _ _) (variableSource ha) B δ) :
    Routed staged (encoded (l:=l) ha) B δ := by
  obtain ⟨N,ho,hi,c,hc,he⟩ := h
  let t := width (Header l)
  let e := turn (flat t N)
  refine ⟨t+N,Nat.add_le_add_left ho t,Nat.add_le_add_left hi t,place e c,
    by rw [place_length]; exact hc,fun x => ?_⟩
  let v (r : Key l) := run c (ReachPad ho (fixedDst r.1 (block x r))) -
    ReachPad hi (fixedSrc ha r.1 (block x r))
  have hp (r : Key l) :
      run (place e c) (ReachPad (Nat.add_le_add_left ho t) (store r (fixedDst r.1 (block x r)))) -
      ReachPad (Nat.add_le_add_left hi t) (store r (fixedSrc ha r.1 (block x r))) =
        store r (v r) := by
    unfold store v
    rw [Reach.pad_front ho,Reach.pad_front hi,ShuffleLift.slot_run,map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  simp only [staged,encoded_sum,map_sum,← Finset.sum_sub_distrib,hp]
  rw [norm_store]
  calc
    _ ≤ ∑ r : Key l, δ^2 * (∑ y, ‖block x r y‖^2) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hh := inverse_fixed ha c hi ho he r.1 (block x r)
      have hb := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [mul_pow,EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (block x r) : EuclideanSpace ℂ _)] at hb
      exact hb
    _ = δ^2 := by rw [← Finset.mul_sum,block_norm,mul_one]

theorem encode (l a : ℕ) [NeZero l] [NeZero a] (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : RoutedBoth (variableSource ha) (@tableauState l a _ _) B δ) :
    RoutedBoth (variableSource ha) (encoded (l:=l) ha)
      (2*B+(exchange l a : ℝ)) (2*δ) := by
  have f : Routed (variableSource ha) (@tableauState l a _ _) B δ := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := h
    exact ⟨N,hx,hy,c,hc,fun x => (he x).1⟩
  have g := (f.trans (rewrite_label l a).close.routed).trans (inverse_parallel ha hδ f.symm)
  exact (g.mono (by linarith) (by linarith)).both

end FourierSchur.TensorCall

end
end

-- Grid Word Expansion
section

/-!
# Lemma G.3. Polynomials in the actual truncated word algebra

The amplitude jet is an ambient algebra. Both Q and its polynomial
inverse have every coefficient in the embedded subalgebra A_L.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse GridPrimitive Set

variable {ι : Type} {A : ℕ → Field ι} {Y : ℝ → Series ι} {S : Seed ι}
  {L k c D H p : ℕ} {ν P : ℝ}

def WordResult (L k c D H : ℕ) (ν : ℝ) (Y : ℝ → Series ι) (S : Seed ι) : Prop :=
  ∃ hρ : 0 < ((L:ℝ)^D)⁻¹,
    (∃ U, Dyson L hρ Y U) ∧
    ∀ U, Dyson L hρ Y U →
      WordConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ 2
        (2*(growth L c)^(2*L)) S (U 1)

theorem word_expansion (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) (hc : 4*c+41 ≤ H)
    (ha : SeedBounds L ((L:ℝ)^c) A) (hg : Graded L A)
    (hs : ExactSeed L k ν S A) (ho : Origin L ν A Y) :
    WordResult L k c D H ν Y S := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hρ : 0 < ((L:ℝ)^D)⁻¹ := by positivity
  have hz : 0 < ((L:ℝ)^H)⁻¹ := by positivity
  have hp := growth_params hL (show 0 < k by omega) hν c
  have hm := growth_dominates hL c
  have hm' := hp.base.trans hm
  have hm₀ : 0 < growth L c := zero_lt_one.trans_le hm'
  have hsmall := growth_small hL hD
  obtain ⟨E,he'⟩ := construct hp ha hm (growth_bound hL c) (le_refl L)
  have he := he'.pure_part hg
  refine ⟨hρ, he.exists_dyson hρ ho, ?_⟩
  intro U hu
  have hd := he.dynamics ha hp hm hsmall ho hu

  have hlocal := localized hL hp.pos hν hz (growth_order hL hD hH) hp.le_one hρ hm'
    hsmall he.initial ha.constant he.estimate (ha.control hp hm) hs he.shift
  obtain ⟨N,a,b,hr,hpoly⟩ := prepare_words hp.radius (by rw [inv_mul_cancel₀ hm₀.ne'])
    he.initial he.estimate (graded_wordPart L E) hd hlocal
  have result := hr.words_threshold hpoly hL hH (show 4*c+28+13 ≤ H by omega) hk hν
    (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 2*((growth L c)⁻¹)⁻¹^(2*L)) (growth_grid hL c)
    hm₀.le hsmall
  simpa only [inv_inv] using result

theorem WordResult.congr {T : Seed ι} {Z : ℝ → Series ι}
    (h : WordResult L k c D H ν Y S) (hν : 0 ≤ ν)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) (hs : SameSeed S T) : WordResult L k c D H ν Z T := by
  obtain ⟨hρ,⟨U,hU⟩,h⟩ := h
  refine ⟨hρ, ⟨U,hU.replace hz⟩,?_⟩
  intro V hV
  have hg := h V (hV.replace hz.symm)
  have hz' : 0 ≤ ((L:ℝ)^H)⁻¹ := by positivity
  have h₀ := hs.grid hν hz' L k (e := 0) zero_le_one
  have h₁ := hs.grid hν hz' L k (e := 1) le_rfl
  unfold WordConclusion at hg ⊢
  rwa [← h₀,← h₁]

theorem amplitude_graded (L : ℕ) (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (v : Word (GridSeed.Tag ι)) :
    Graded L (fun n => PowerSeries.coeff n (GridSeed.amplitude k a g c v)) := by
  intro n _ t θ w
  have h := GridSeed.amplitude_degree k a g c v t θ w n
  rw [GridSeed.specialize,PowerSeries.coeff_mk] at h
  exact h

theorem quartic_words (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    WordResult L 4 (4*p+31) D H 0 (quarticGenerator l) (bracketSeed (GridCutoff.g L) l) := by
  obtain ⟨ha,ho,he⟩ := GridSeed.quartic_spec hL l hl hP hp le_rfl ht hb
  exact word_expansion hL (Or.inr ⟨rfl,rfl⟩) le_rfl hD hH hH' ha
    (amplitude_graded L 4 (a 0) (GridCutoff.g L) (fun _ _ _ => 1) (GridSeed.quartic l)) he ho

theorem linear_words (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    WordResult L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by
  obtain ⟨c',f',he,hs',hc',hb'⟩ := GridSeed.extend_modes c f hs hc hb
  obtain ⟨ha,ho,hseed⟩ := GridSeed.linear_spec hL hν l hl hP hp le_rfl c' f' hs' hc' hb'
  have hgraded := amplitude_graded L 1 (a ν) (GridCutoff.g L) c' (GridSeed.linear l)
  apply (word_expansion hL (Or.inl rfl) hν hD hH hH' ha hgraded hseed ho).congr hν
  · intro t ht
    have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨le_trans (by norm_num) ht.1,ht.2.le⟩
    simp only [linearGenerator,he _ _ ht']
  intro t ht
  funext θ x w
  simp only [linearSeed,he _ _ ht]

theorem sample_error (hL : 4 ≤ L) (c : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    16*localError L 2 (2*(growth L c)^(2*L)) z ≤
      (L:ℝ)^((4*c+30)*L) * z^L := by
  have hl : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : 1 ≤ (L:ℝ) := by linarith
  have h₁ : 16 ≤ (L:ℝ)^(2*L) :=
    (show 16 ≤ (L:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ hl' (by omega))
  have h₂ := growth_grid hL c
  rw [inv_inv] at h₂
  rw [localError,← mul_assoc (16:ℝ),show (4*c+30)*L = 2*L+(4*c+28)*L by ring,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by unfold growth; positivity) (by positivity))
    (by positivity)

/-- Displayed estimate of Lemma G.3 for the literal ratio word at each
node. Both polynomial coefficients and inverse coefficients lie in
the actual truncated word algebra. -/
theorem WordResult.nodes (h : WordResult L k c D H ν Y S) (hL : 4 ≤ L)
    {hρ : 0 < ((L:ℝ)^D)⁻¹} {U : ℝ → Series ι} (hu : Dyson L hρ Y U) :
    let z := ((L:ℝ)^H)⁻¹
    let ρ := ((L:ℝ)^D)⁻¹
    ∃ (N : ℕ) (Q I : PowerSeries (Jet ι L)),
      Bounded N Q ∧ Bounded N I ∧ I*Q = 1 ∧ Q*I = 1 ∧
      (∀ j, PowerSeries.coeff j Q ∈ words ι L ∧ PowerSeries.coeff j I ∈ words ι L) ∧
      FreeWords.eval N 0 Q = cut L (U 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ ρ → jetMass ρ (FreeWords.eval N w Q) ≤ 3 ∧
        jetMass ρ (FreeWords.eval N w I) ≤ 3) ∧
      ∀ i < 2*L-1,
        let w := scale L (i+1) z
        jetMass ρ ((↑(run (pulseUnit L) (ratioWord S (steps L k z) k ν w)) : Jet ι L) -
          FreeWords.eval N w Q) ≤ (L:ℝ)^((4*c+30)*L)*z^L := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨N,Q,I,hq,hi,hl,hr,h0,hb,he,hc⟩ := h U hu
  refine ⟨N,Q,I,hq,hi,hl,hr,hc,h0,fun w hw => (hb w hw).2.2,?_⟩
  intro i hidx
  dsimp only
  have h' := he i hidx
  rw [sampled_scale] at h'
  rw [run_ratioWord]
  exact h'.trans (sample_error hL c (by positivity))

end FourierSchur.GridSymbol

end
end

-- Refine Input Flag
section

/-! Algorithm 4.2. The two boundary flags at each site are comparisons
with its fixed physical neighbours after the stable sort. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit RoutingCircuit RefineCode CBuildBase
open CBuildLists (previous previous_of encoded)
open CFourKernel (rank)

variable {n d L h : ℕ} {X I : Type} [Encoding I]

theorem previous_rank (b : Bool) (i : Fin n) (hi : rank b i ≠ 0) :
    rank b i = rank b (previous b i)+1 := by
  obtain ⟨j,hj⟩ := CBuildLists.rank_prev b i hi
  rw [previous_of hj,hj]

theorem previous_block (s : COneLaw.Lists n n) (b : Bool) (i : Fin n) :
    0 < rank b (s.ix.symm i).2 ↔
      rank b i ≠ 0 ∧ s.block i = s.block (previous b i) := by
  obtain ⟨⟨k,j⟩,rfl⟩ := s.ix.surjective i
  rw [Equiv.symm_apply_apply]
  constructor
  · intro hj
    obtain ⟨r,hr⟩ := CBuildLists.rank_prev b j (Nat.ne_zero_of_lt hj)
    have he := CBuildLists.link s k b hr
    rw [previous_of he,s.block_ix,s.block_ix,he]
    exact ⟨Nat.succ_ne_zero _,rfl⟩
  · rintro ⟨hi,hb⟩
    have he := previous_rank b _ hi
    obtain ⟨⟨u,r⟩,hu⟩ := s.ix.surjective (previous b (s.ix ⟨k,j⟩))
    rw [← hu,s.block_ix,s.block_ix] at hb
    subst u
    rw [← hu] at he
    have hj := (s.ix ⟨k,j⟩).isLt
    have hr := (s.ix ⟨k,r⟩).isLt
    rw [s.ix_order] at hj hr
    cases b <;> simp only [rank,Bool.false_eq_true,if_false,if_true,s.ix_order] at he ⊢ <;> omega

abbrev Record (d h L : ℕ) := (Fin d × Fin (2^h)) × (Bool → Tick L)

def row (A : Sites n d) (K : Keys n h) (L : ℕ) (i : Fin n) : Record d h L :=
  ((A.letter i,K i),tick n L (A.pos i))

def sorted (A : Sites n d) (K : Keys n h) (L : ℕ) := row A K L ∘ order A K

theorem mark (A : Sites n d) (K : Keys n h) (L : ℕ) (i : Fin n) (b : Bool) :
    (encoded (RefineLists.lists A K) L i).2 b =
      if rank b i = 0 then false
      else decide ((sorted A K L i).1 = (sorted A K L (previous b i)).1) := by
  change decide (0 < rank b ((RefineLists.lists A K).ix.symm i).2) = _
  simp only [previous_block,RefineLists.block,sorted,Function.comp_apply,row,Prod.mk.injEq]
  by_cases hr : rank b i = 0 <;> simp [hr]

theorem equal_fin {f : X → I} {i j : X → Fin n} (hi : From f i 0) (hj : From f j 0) :
    From f (fun x => decide (i x = j x)) (8*Nat.clog 2 n+11) := by
  have h := ((hi.compare hj (fin_compare _)).pair (hj.compare hi (fin_compare _))).map
    (HasCost.binary (fun a b => !a && !b))
  have he (x : X) : (!decide (j x < i x) && !decide (i x < j x)) = decide (i x = j x) := by
    rcases lt_trichotomy (i x) (j x) with h|h|h
    · simp [h,h.not_gt,h.ne]
    · simp [h]
    · simp [h,h.not_gt,h.ne']
  simp only [he] at h
  exact h.weaken (by omega)

def flagCost (d h : ℕ) := (8*Nat.clog 2 d+11)+(8*Nat.clog 2 (2^h)+11)+1

variable (A : X → Sites n d) (K : X → Keys n h) (L : ℕ)

theorem flags (i : Fin n) (b : Bool) :
    From (fun x => sorted (A x) (K x) L)
      (fun x => (encoded (RefineLists.lists (A x) (K x)) L i).2 b) (flagCost d h) := by
  simp only [mark]
  by_cases hr : rank b i = 0
  · simp only [if_pos hr]
    exact ((From.self _).map (HasCost.const _ false)).weaken (by unfold flagCost; omega)
  simp only [if_neg hr]
  let j := previous b i
  have hh := From.self (fun x => sorted (A x) (K x) L)
  have hu := (hh.get i).fst
  have hv := (hh.get j).fst
  have ha := ((equal_fin hu.fst hv.fst).pair (equal_fin hu.snd hv.snd)).map
    (HasCost.binary (· && ·))
  have he (u v : Prop) [Decidable u] [Decidable v] : decide (u ∧ v) = (decide u && decide v) := by
    by_cases hp : u <;> simp [hp]
  simp only [Prod.ext_iff,he]
  exact ha

theorem decode :
    From (fun x => sorted (A x) (K x) L)
      (fun x => encoded (RefineLists.lists (A x) (K x)) L) (n*(2*flagCost d h)) := by
  apply From.tab
  intro i
  let r := fun x => encoded (RefineLists.lists (A x) (K x)) L i
  have ht : From (fun x => sorted (A x) (K x) L) (fun x => (r x).1) 0 := by
    have he : (fun x => (r x).1) = fun x => (sorted (A x) (K x) L i).2 := by
      funext x b
      simp only [r,encoded,RefineLists.coord,sorted,Function.comp_apply,row,tick]
    rw [he]
    exact ((From.self _).get i).snd
  have hf : From (fun x => sorted (A x) (K x) L) (fun x => (r x).2) (2*flagCost d h) :=
    both (fun b => flags A K L i b)
  exact (ht.pair hf).weaken (by omega)

end FourierSchur.RefineInput

end
end

-- C Build Blocks
section

/-! C.4. Assemble the three signed blocks at a single site. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildBlocks
open CBuildBase CBuildBand CBuildFixed CBuildValues
open CBuildLists (Context)
open CFourSlots CFourKernel
open CFourCoeff (Deg)
open ElementaryFixed (val val_int ofNatWord)
variable {m L : ℕ}

def one (L : ℕ) : Scalar L := BitVec.ofInt _ (2^(p L))
def half (L : ℕ) : Scalar L := BitVec.ofInt _ (2^(p L-1))

def home (L : ℕ) (h : Option Bool) (x : Context L) : Lane L → Lane L → Scalar L
  | .inl _, .inr (.inl c) => if h = none then half L else if h = some c then one L else 0
  | .inr (.inl c), .inl _ => 0 - base L c x
  | .inr (.inl c), .inr (.inl d) => if c = d then one L else 0
  | .inr (.inl c), .inr (.inr (b,s,a)) => 0 - coeff L c b s a x
  | .inr (.inr (b,s,a)), .inl _ =>
    if s = none then 0 - ofNatWord (p L) ((x b).1.1.2 a) else 0
  | .inr (.inr t), .inr (.inr t') => if t = t' then one L else 0
  | _, _ => 0

def nextTo (L : ℕ) (d : Bool) (x : Context L) : Lane L → Lane L → Scalar L
  | .inr (.inr (b,s,a)), .inr (.inr (c,t,a')) =>
    if b = c ∧ a = a' ∧ c = d then
      if (x c).2 t s then 0 - one L else 0
    else 0
  | _, _ => 0

def blocks (L : ℕ) (h : Option Bool) (x : Context L) (k : Fin 3) : Lane L → Lane L → Scalar L :=
  if k = 0 then nextTo L true x else if k = 1 then home L h x else nextTo L false x

theorem one_eq (L : ℕ) : val (one L) = 1 := by
  have h : ((2 ^ p L : ℤ) : ℝ) / 2^p L = 1 := by push_cast; exact div_self (by positivity)
  rw [one,val_int,h]
  rw [h,abs_one]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p L)]

theorem half_eq (hL : 1 ≤ L) : val (half L) = 1/2 := by
  have h : ((2 ^ (p L - 1) : ℤ) : ℝ) / 2^p L = 1/2 := by
    push_cast
    rw [div_eq_div_iff (by positivity) (by norm_num),← pow_succ,
      Nat.sub_add_cancel (by unfold p; nlinarith : 1 ≤ p L),one_mul]
  rw [half,val_int,h]
  rw [h,abs_of_pos (by norm_num)]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p L)]

theorem zero_eq (L : ℕ) : val (0 : Scalar L) = 0 := by simp [val]

theorem neg_eq (x : Scalar L) (h : |val x| ≤ 2^p L) :
    val ((0 : Scalar L) - x) = -val x := by
  rw [ElementaryFixed.val_sub,zero_eq,zero_sub]
  rw [zero_eq,zero_sub,abs_neg]
  exact h.trans (by linarith [abs_nonneg (val x)])

theorem minus_eq (L : ℕ) : val (0 - one L) = -1 := by
  rw [neg_eq,one_eq]
  rw [one_eq,abs_one]
  exact one_le_pow₀ (by norm_num)

end FourierSchur.CBuildBlocks

end
end

-- C Build Correct
section

/-! C.4. Evaluation of the dynamic coefficients meets the interval
system perturbation bounds, including all vacant cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CBuildCorrect
open ElementaryFixed (val)
open CFourKernel CFourNumeric CFourSlots CBuildFixed CBuildBase CBuildPower CBuildValues
open CBuildLists (Context Valid)
open CFourCoeff (Deg)
open Finset hiding val
variable {m L : ℕ} {A : Sites m L} {i : Fin m} {x : Context L}

theorem live (hx : Valid A i x) {b : Bool} {j : Fin m} (h : rank b j < rank b i) :
    ((x b).1.2 (slot A b i j)).1 = true := by
  exact ((hx b).2.2.1.active _).mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h.le,rfl⟩⟩

theorem vacant (hx : Valid A i x) (b : Bool) (s : Code L)
    (he : ¬(s ≠ none ∧ ((x b).1.2 s).1 = true)) :
    CFourLog.members A i (b,s) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hj',hk⟩ := mem_filter.mp hj
  have hb := congrArg Prod.fst hk
  have hs := congrArg Prod.snd hk
  change dir i j = b at hb
  change slot A (dir i j) i j = s at hs
  subst b s
  have hr := rank_lt.mpr ⟨(mem_erase.mp hj').1,rfl⟩
  exact he ⟨(CFourSlots.before A hr.le).mpr hr,live hx hr⟩

theorem both (hx : Valid A i x) (c : Bool) (t : Bool × Code L) :
    |val (shifted L c t x) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ ∧
    |val (center L t x) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by
  rcases t with ⟨b,s⟩
  have hz := (hx b).1
  have h := (hx b).2.2.1
  by_cases hl : s ≠ none ∧ ((x b).1.2 s).1 = true
  · have hu := args_unit c h hz hl.1 hl.2
    have hr := args_lower c h hz hl.1 hl.2
    exact ⟨evaluate_error A i (b,s) (scale_bound A.geom.big c) _ hr
      (args_gap c h hz hl.1 hl.2) hu,
      evaluate_error A i (b,s) (by norm_num : |(0:ℝ)| ≤ 1/2) (evalZero L b s (x b).1)
        hr (zero_gap h hz hl.1 hl.2) hu⟩
  have he := vacant hx b s hl
  have hz' := args_empty c b s (x b).1.1 (x b).1.2 (by
    by_cases he : s = none
    · exact .inl he
    · exact .inr (Bool.eq_false_iff.mpr fun h' => hl ⟨he,h'⟩))
  have eq₁ : val (shifted L c (b,s) x) = 0 := evaluate_zero _ hz'
  have eq₂ : val (center L (b,s) x) = 0 := evaluate_zero (evalZero L b s (x b).1) hz'
  simp only [eq₁,eq₂,CFourLog.bucket_sum,he,sum_empty,sub_zero,abs_zero]
  exact ⟨by positivity,by positivity⟩

theorem base_error (hx : Valid A i x) (c : Bool) :
    |val (base L c x) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by
  exact diagonal_error A i c _ (CBuildSum.aggregated A i c
    (fun t => shifted L c t x) (fun t => center L t x)
    (fun t => (both hx c t).1) (fun t => (both hx c t).2))

theorem coeff_error (hx : Valid A i x) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) :
    |val (coeff L c b (slot A b i j) a x) - CFourCoeff.raw A i c b j a| ≤
      ((2:ℝ)^(500*L^2))⁻¹ := by
  have hz := (hx b).1
  have h := (hx b).2.2.1
  have hl := live hx hj
  have hs := (CFourSlots.before A hj.le).mpr hj
  rw [coeff,if_neg hs,if_pos hl]
  refine raw_error A i c b hj a (argsRaw L c b (slot A b i j) x) (base_error hx c)
    (offset_eq (L_pos A.large) c b) ?_ ?_
  · exact (args_lower c h hz hs hl).trans (rep_lower A hj)
  · have he : gap A b i (rep A b i (slot A b i j)) (scale L c) =
        gap A b i j (scale L c) := by unfold gap; rw [rep_lower A hj]
    exact (args_gap c h hz hs hl).trans he

theorem empty (hx : Valid A i x) (c b : Bool) (s : Code L)
    (h : ∀ j, rank b j < rank b i → slot A b i j ≠ s) (a : Deg L) :
    coeff L c b s a x = 0 := by
  unfold coeff
  split
  · rfl
  rename_i hs
  split
  · rename_i hl
    obtain ⟨j,hj,he,_⟩ := (hx b).2.2.1.live hs hl
    exact False.elim (h j hj he)
  · rfl

theorem grid (L : ℕ) : CFourNumeric.budget L = (2:ℝ)^(500*L^2) := by
  unfold CFourNumeric.budget size
  rw [← pow_mul,show L*(500*L) = 500*L^2 by ring]

theorem valid (A : Sites m L) (y : Fin m → Context L)
    (h : ∀ i, Valid A i (y i)) : CBuildModel.Valid A (weights y) := by
  constructor
  · intro i c
    rw [grid,one_div]
    exact (base_error (h i) c).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 500*L^2 ≤ 900*L^2)))
  · intro i c b j hj a
    rw [grid,one_div]
    exact coeff_error (h i) c b hj a
  · intro i c b s he a
    simp [weights,empty (h i) c b s he,val]

end FourierSchur.CBuildCorrect

end
end

-- C Build Values Cost
section

/-! # C.4. Boolean cost of the diagonal and off-diagonal site entries -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildValues

open BitCircuit CBuildBase CBuildFixed ElementaryFixed
open CFourCoeff (Deg)
open CFourSlots (Code)
open CBuildLists (Context)

variable {L : ℕ}

theorem context_cost (L : ℕ) (b : Bool) :
    HasCost (fun x : Context L => (x b).1) 0 :=
  (HasCost.fst (CBuildPower.Input L) (Code L → Code L → Bool)).comp
    ((HasCost.id (Context L)).get b)

theorem arg_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (fun x : Context L => CBuildPower.evalArgs L c b s (x b).1)
      (CBuildPower.budget.eval L) := by
  simpa only [zero_add] using (CBuildPower.evalArgs_cost L c b s).comp (context_cost L b)

def termCost (L : ℕ) := CBuildPower.budget.eval L + CBuildFixed.budget.eval L

theorem shifted_cost (L : ℕ) (c : Bool) (t : Bool × Code L) :
    HasCost (shifted L c t) (termCost L) :=
  (evaluate_cost L).comp (arg_cost L c t.1 t.2)

theorem center_cost (L : ℕ) (t : Bool × Code L) : HasCost (center L t) (termCost L) := by
  have h := (CBuildPower.evalZero_cost L t.1 t.2).comp (context_cost L t.1)
  rw [zero_add] at h
  exact (evaluate_cost L).comp h

theorem sum_cost {ι α : Type} [Encoding α] {n s : ℕ} (f : ι → α → W n)
    (hf : ∀ i, HasCost (f i) s) (S : Finset ι) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(s+cost n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasCost.const α (0 : W n)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((add_cost n).comp ((hf i).pair ih)).mono (by apply le_of_eq; ring)

def logCost (L : ℕ) :=
  2+2*((L+1)*3+1)*(termCost L+termCost L+cost (p L)+cost (p L))

theorem logs_cost (L : ℕ) (c : Bool) : HasCost (logs L c) (logCost L) := by
  have h (t : Bool × Code L) :=
    (sub_cost (p L)).comp ((shifted_cost L c t).pair (center_cost L t))
  have ht := sum_cost (fun t x => shifted L c t x - center L t x) h Finset.univ
  rw [Finset.card_univ,show Fintype.card (Bool × Code L) = 2*((L+1)*3+1) by simp [Code]] at ht
  exact ht

def baseBill (L : ℕ) := logCost L+CBuildFixed.budget.eval L

theorem base_raw (L : ℕ) (c : Bool) : HasCost (base L c) (baseBill L) :=
  (diagonal_cost L).comp (logs_cost L c)

def argsBill (L : ℕ) :=
  baseBill L+(2+(CBuildPower.budget.eval L+CBuildPower.budget.eval L))

theorem raw_args_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (argsRaw L c b s) (argsBill L) := by
  have h := arg_cost L c b s
  have h₁ := (HasCost.fst (Word L) (Word L × (Deg L → Word L))).comp h
  have h₂ := (HasCost.fst (Word L) (Deg L → Word L)).comp
    ((HasCost.snd (Word L) (Word L × (Deg L → Word L))).comp h)
  exact (base_raw L c).pair
    ((HasCost.const _ (CBuildPower.offset L c b)).pair (h₁.pair h₂))

def coeffBill (L : ℕ) :=
  (argsBill L + CBuildFixed.budget.eval L + 2) + (2*p L+4)*3

theorem coeff_raw (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    HasCost (coeff L c b s a) (coeffBill L) := by
  have h := (raw_cost L a).comp (raw_args_cost L c b s)
  have hm := (CBuildPower.entry_cost L s).comp (context_cost L b)
  have hb := (HasCost.fst Bool (SiteInfo L)).comp hm
  have hz := HasCost.const (Context L) (0 : Scalar L)
  by_cases hs : s = none
  · unfold coeff
    simp only [if_pos hs]
    exact hz.mono (by unfold coeffBill; omega)
  · unfold coeff
    simp only [if_neg hs]
    have hk := (RoutingCircuit.select (Scalar L)).comp (hb.pair (h.pair hz))
    simp only [zero_add] at hk
    exact hk

open Polynomial

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 5000*X^2
  let c := 100000*(r+1)^4
  let u := CBuildPower.budget
  let v := CBuildFixed.budget
  let t := u+v
  let b := 2+2*((X+1)*3+1)*(t+t+c+c)+v
  b+(2+(u+u))+v+2+(2*r+4)*3

theorem budget_eval (L : ℕ) : budget.eval L = coeffBill L := by
  simp [budget,coeffBill,argsBill,baseBill,logCost,termCost,cost,p]

theorem base_cost (L : ℕ) (c : Bool) : HasCost (base L c) (budget.eval L) :=
  (base_raw L c).mono (by rw [budget_eval,coeffBill,argsBill]; omega)

theorem coeff_cost (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    HasCost (coeff L c b s a) (budget.eval L) := by
  rw [budget_eval]
  exact coeff_raw L c b s a

end FourierSchur.CBuildValues

end
end

-- C Build Scan All
section

/-! # C.4. Shared directional scans, with an input flag at each link -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff BitCircuit RoutingCircuit RoutingNetwork
open scoped Classical

abbrev Chain (m L : ℕ) := Fin m → SiteInfo L × Bool

variable {m L : ℕ}

def advance (L : ℕ) (x : (SiteInfo L × Bool) × SlotState L) : SlotState L :=
  if x.1.2 then step L (x.2,x.1.1) else first L x.1.1

def position (b : Bool) (i : Fin m) : Fin m :=
  if b then i else ⟨m-1-i.val,by omega⟩

theorem rank_range (b : Bool) (i : Fin m) : rank b i < m := by
  cases b <;> simp [rank]
  omega

theorem position_rank (b : Bool) (i : Fin m) :
    position b ⟨rank b i,rank_range b i⟩ = i := by
  apply Fin.ext
  cases b <;> simp [position,rank]
  omega

def feed (b : Bool) (x : Chain m L) (k : ℕ) : SiteInfo L × Bool :=
  if hk : k < m then x (position b ⟨k,hk⟩) else ((0,fun _ => 0),false)

theorem feed_rank (b : Bool) (x : Chain m L) (i : Fin m) : feed b x (rank b i) = x i := by
  rw [feed,dif_pos (rank_range b i),position_rank]

def blank (L : ℕ) : SlotState L := fun _ => (false,0,fun _ => 0)

def history (b : Bool) (x : Chain m L) : ℕ → SlotState L :=
  PrefixCircuit.accumulated (advance L) (blank L) (feed b x)

def all (m L : ℕ) (b : Bool) (x : Chain m L) (i : Fin m) : SlotState L :=
  history b x (rank b i+1)

theorem all_eq (b : Bool) (x : Chain m L) (i : Fin m) :
    all m L b x i = advance L (x i,history b x (rank b i)) := by
  rw [all,history,PrefixCircuit.accumulated,feed_rank]

theorem all_first (b : Bool) (x : Chain m L) (i : Fin m) (h : (x i).2 = false) :
    all m L b x i = first L (x i).1 := by
  rw [all_eq]
  simp [advance,h]

theorem all_step (b : Bool) (x : Chain m L) (i j : Fin m) (h : (x i).2 = true)
    (hij : rank b i = rank b j + 1) :
    all m L b x i = step L (all m L b x j,(x i).1) := by
  rw [all_eq,hij]
  simp [advance,h,all]

open Polynomial

def running : Polynomial ℕ := budget + budget +
  (((X+1)*3+1)*(1+((X+2)+(100*X+1)*(500*X^2+2))))*3

def allBudget : Polynomial ℕ := 2 + running

theorem running_eval (L : ℕ) :
    running.eval L = budget.eval L + budget.eval L + width (SlotState L) * 3 := by
  have hw : width (SlotState L) = ((L+1)*3+1)*(1+((L+2)+(100*L+1)*(500*L^2+2))) := by
    change Fintype.card (Code L) * (1+((L+2)+Fintype.card (Deg L)*(500*L^2+2))) = _
    rw [code_card,show Fintype.card (Deg L) = 100*L+1 from Fintype.card_fin _]
  simp [running,hw]

theorem advance_cost (L : ℕ) : HasCost (advance L) (running.eval L) := by
  have hx := HasCost.fst (SiteInfo L × Bool) (SlotState L)
  have hq := HasCost.snd (SiteInfo L × Bool) (SlotState L)
  have hz := (HasCost.fst (SiteInfo L) Bool).comp hx
  have hb := (HasCost.snd (SiteInfo L) Bool).comp hx
  have hc := (step_cost L).comp (hq.pair hz)
  have hr := (first_cost L).comp hz
  have hu := (RoutingCircuit.select (SlotState L)).comp (hb.pair (hc.pair hr))
  simp only [zero_add] at hu
  rw [running_eval]
  exact hu

theorem feed_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (fun x => take m (feed b x)) 0 := by
  apply From.wires
  intro i
  simp only [take,feed,dif_pos i.isLt]
  exact (From.self _).get (position b i)

theorem history_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (fun x => take (m+1) (history b x))
      (2+m*running.eval L) := by
  have hs := (PrefixCircuit.accumulate m (advance L) (blank L) (advance_cost L)).restrict
    (fun x : Chain m L => feed b x)
  exact ((feed_from m L b).trans hs).weaken (by omega)

theorem all_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (all m L b) (m*allBudget.eval L) := by
  by_cases h : m = 0
  · subst m
    rw [zero_mul]
    apply From.wires
    intro i
    exact Fin.elim0 i
  refine ((history_from m L b).trans (t := 0) ?_).weaken ?_
  · apply From.wires
    intro i
    exact (From.self _).get (⟨rank b i+1,Nat.succ_lt_succ (rank_range b i)⟩ : Fin (m+1))
  · simp only [allBudget,eval_add,eval_ofNat,Nat.mul_add]
    omega

theorem all_cost (m L : ℕ) (b : Bool) : HasCost (all m L b) (m*allBudget.eval L) := by
  obtain ⟨f,hf,h⟩ := all_from m L b
  exact (show f = all m L b from funext h) ▸ hf

end FourierSchur.CBuildScan

end
end

-- Refine Repeat
section

/-! # Algorithm 4.2. Iteration of physically routed key extension -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineRepeat
open RefineCode RefineKeys Model BitCircuit RoutingCircuit NandCompiler Control
open RefineBitStep
variable {n d h b : ℕ} {δ : ℝ}

def Built (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ) : Prop :=
  ∃ f : Label n d → Keys n h → ℂ,
    Reach (fun l => ket (code (data l)))
      (fun l => ∑ K, f l K • ket (code (data l,K))) b ∧
    ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (A l) K):ℂ)‖^2 ≤ δ^2

def start (n d : ℕ) :=
  192*(2+0)+3*(width (Data n d)+width (Data n d × Keys n 0))

theorem empty :
    Reach (fun l : Label n d => ket (code (data l)))
      (fun l => ∑ K : Keys n 0, (1:ℂ) • ket (code (data l,K))) (start n d) := by
  let _ : Unique (Keys n 0) := inferInstanceAs (Unique (Fin n → Fin 1))
  let out (l : Label n d) : Data n d × Keys n 0 := (data l, default)
  have hin : From data out 2 :=
    (From.self data).pair ((From.self data).map (HasCost.const _ _))
  have hout : From out data 0 := (From.self out).fst
  simp only [Fintype.sum_unique,one_smul]
  exact Reach.of_from hin hout

theorem grow (f : Label n d → Keys n h → ℂ) (g : Slice n d h → Bits n → ℂ)
    (hg : Reach (fun x => ket (code (saved x)))
      (fun x => ∑ z, g x z • ket (code (next (x,z)))) b) :
    Reach (fun l => ∑ K, f l K • ket (code (data l,K)))
      (fun l => ∑ Q, RefineAccum.lift (f l) (fun K => g (l,K)) Q •
        ket (code (data l,Q))) b := by
  have he (l : Label n d) :
      (∑ Q, RefineAccum.lift (f l) (fun K => g (l,K)) Q • ket (code (data l,Q))) =
      ∑ K, f l K • (∑ z, g (l,K) z • ket (code (next ((l,K),z)))) := by
    rw [← Equiv.sum_comp (extend n h),Fintype.sum_prod_type]
    simp only [RefineAccum.lift_apply,Finset.smul_sum,smul_smul]
    rfl
  simp_rw [he]
  exact sum_reach hg f

theorem iterate (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hstep : ∀ j < h, Step A j b δ) :
    ∃ f : Label n d → Keys n h → ℂ,
      Reach (fun l => ket (code (data l)))
        (fun l => ∑ K, f l K • ket (code (data l,K))) (h*b + start n d) ∧
      (∀ l, ∑ K, ‖f l K‖^2 = 1) ∧
      ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (A l) K):ℂ)‖^2 ≤ ((h:ℝ)*δ)^2 := by
  induction h with
  | zero =>
    refine ⟨fun _ _ => 1,by simpa only [zero_mul,zero_add] using empty (n:=n) (d:=d),?_,?_⟩
    · simp [Keys]
    · simp [weight_zero]
  | succ h ih =>
    obtain ⟨f,hf,uf,ef⟩ := ih (fun j hj => hstep j (by omega))
    obtain ⟨g,hg,ug,eg⟩ := hstep h (Nat.lt_succ_self h)
    refine ⟨fun l => RefineAccum.lift (f l) (fun K => g (l,K)),?_,?_,?_⟩
    · rw [Nat.succ_mul,add_right_comm]
      exact hf.trans (grow f g hg)
    · exact fun l => RefineAccum.lift_unit _ _ (uf l) (fun K => ug (l,K))
    · intro l
      rw [Nat.cast_succ,add_mul,one_mul]
      exact RefineAccum.lift_error (A l) (f l) (fun K => g (l,K)) _ δ
        (by positivity) hδ (uf l) (ef l) (fun K => eg (l,K))

theorem repeat_keys (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hstep : ∀ j < h, Step A j b δ) :
    Built A h (h*b + (192*(2+0)+3*(width (Data n d)+width (Data n d × Keys n 0))))
      ((h:ℝ)*δ) := by
  obtain ⟨f,hf,_,ef⟩ := iterate A h b δ hδ hstep
  exact ⟨f,hf,ef⟩

end FourierSchur.RefineRepeat

end
end

-- Small Prepare Cost
section

/-! A.7. The conditional numerator and denominator on a dyadic score
table are computed by fan-in two Boolean circuits, without a memory oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit CTwoRoundScalar
open scoped Classical
variable {N L : ℕ}

abbrev State (N L : ℕ) := Scores N L × Addr N

theorem test_cost (y : Addr N) (i : Fin (digits N)) (b : Bool) :
    HasCost (fun z : Addr N => decide (test z i b y)) (2*digits N+2) := by
  by_cases hb : b = true → y i = false
  · have h (t : Fin (digits N)) := BitArithmetic.gate (fun u _ => decide (y t = u))
      ((HasCost.id (Addr N)).get t) ((HasCost.id (Addr N)).get t)
    have hc := SmallValid.reduce_cost h true (Iio i)
    have hu := (Iio i).card_le_univ
    rw [Fintype.card_fin] at hu
    have h' := hc.mono (t:=2*digits N+2) (by omega)
    convert h' using 1
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [SmallValid.reduce,test]
    exact fun _ => hb
  · have h : (fun z : Addr N => decide (test z i b y)) = fun _ => false := by
      funext z
      rw [decide_eq_false_iff_not]
      exact fun hn => hb hn.2
    rw [h]
    exact (HasCost.const _ _).mono (by omega)

def selected (i : Fin (digits N)) (b : Bool) (j : Fin N) (z : State N L) : ℤ :=
  if test z.2 i b (code j) then ((z.1 j).toNat : ℤ) else 0

def piece (N L : ℕ) := 2*digits N+2 + (wide L*2 + 2) + wide L * 3

theorem selected_cost (i : Fin (digits N)) (b : Bool) (j : Fin N) :
    HasCost (fun z : State N L => BitVec.ofInt (wide L) (selected i b j z))
      (piece N L) := by
  have h := (test_cost (code j) i b).comp (HasCost.snd (Scores N L) (Addr N))
  have w := (ElementaryBits.zero_extend (precision L+1) (wide L)).comp
    ((HasCost.fst (Scores N L) (Addr N)).get j)
  have e := (select (BitVec (wide L))).comp
    (h.pair (w.pair (HasCost.const (State N L) (0 : BitVec (wide L)))))
  simp only [Nat.zero_add] at e
  convert e using 1 <;> try rfl
  funext z
  unfold selected
  simp only [decide_eq_true_eq]
  split
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  · simp

def wordPrice (N L : ℕ) := 2+N*(piece N L+16*(wide L+1)^3)
def ratioPrice (N L : ℕ) := wordPrice N L + wordPrice N L +
  ElementaryRatio.divCharge (wide L) (12*L+1) + CTwoRound.clipCost (wide L) (12*L+1)

theorem word_cost (i : Fin (digits N)) (b : Bool) :
    HasCost (fun z : State N L => word z.1 z.2 i b) (wordPrice N L) := by
  have h := CTwoRoundWords.sum_cost (X:=State N L) (selected i b)
    (selected_cost i b) univ
  rw [card_univ,Fintype.card_fin] at h
  convert h using 1 <;> try rfl
  funext z
  simp [word,amount,selected]

theorem ratio_cost (i : Fin (digits N)) :
    HasCost (fun z : State N L => reading z.1 z.2 i) (ratioPrice N L) := by
  have hc := (word_cost (L:=L) i true).pair (word_cost i false)
  exact (clip_cost _ _).comp ((ElementaryRatio.div_cost _ _ (by unfold wide;omega)).comp hc)

end FourierSchur.SmallPrepare

end
end

-- Small Young
section

/-! A.7. Approximate an adjacent Young generator on the entire valid
Fourier register. A common scratch bank suffices for all generators. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallYoung
open Tableaux SmallValid Model NandCompiler BitCircuit ShuffleLift
open scoped Classical
variable {k p R : ℕ} {i j : Fin k} {c s : BitVec (w k) → ℝ}

theorem placed (h : i.val+1 = j.val) (hr : Reflection (k:=k) c s R) :
    Reach (fun L : FourierLabel k => ket (code (label L))) (column i j c s)
      (preprocessing k + R + preprocessing k) := by
  obtain ⟨t,e,he⟩ := layout (show i ≠ j by omega)
  let a : FourierLabel k → Distinct k :=
    fun L => ⟨coord i j (label L), axial_ne_zero L.2.1 h⟩
  have he' := place_local ((on_pair hr).reindex a) e (fun L => rest e (label L))
  simp only [a,map_add,map_smul,slot_ket,pack_coord he,pack_swapped he] at he'
  exact he'

theorem superposition (h : i.val+1 = j.val) (hr : Reflection (k:=k) c s R) :
    Reach input (image i j c s) (preprocessing k + R + preprocessing k) := by
  obtain ⟨a,ha,C,hC,hU⟩ := (placed h hr).extract
  exact Reach.of_circuit C ha hC (by
    intro z
    simp only [input,image,map_sum,map_smul,hU])

def fee (k p : ℕ) := preprocessing k + YoungRotation.B.eval (w k+(p+1)) + preprocessing k

theorem circuit (h : i.val+1 = j.val) (p : ℕ) :
    ∃ a, a ≤ fee k p ∧ ∃ C : Circuit (width (Label k)+a), C.length ≤ fee k p ∧
      ∀ z : FourierLabel k → ℂ,
        ‖run C (clean _ a (input z)) -
          clean _ a (input (SmallFourier.action (Equiv.swap i j) z))‖ ≤
            ((2:ℝ)^p)⁻¹ * ‖input z‖ := by
  obtain ⟨c,s,hc,hs,hr⟩ := YoungRotation.rotate (w k) (p+1)
  obtain ⟨a,ha,C,hC,hU⟩ := (superposition (c:=c) (s:=s) h hr).extract
  refine ⟨a,ha,C,hC,fun z => ?_⟩
  rw [hU,← map_sub,LinearIsometry.norm_map,input_norm]
  apply (error h z c s (by positivity) hc hs).trans_eq
  rw [pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]

theorem adjacent (h : i.val+1 = j.val) (p : ℕ) :
    Close (fun z : {z : FourierLabel k → ℂ // ‖input z‖ ≤ 1} => input z.val)
      (fun z => input (SmallFourier.action (Equiv.swap i j) z.val))
      (fee k p) ((2:ℝ)^p)⁻¹ := by
  obtain ⟨a,ha,C,hC,hU⟩ := circuit h p
  exact Close.of_circuit C ha hC
    (fun z => (hU z.val).trans (mul_le_of_le_one_right (by positivity) z.property))

end FourierSchur.SmallYoung

end
end

-- Schur Pad Frame
section

/-! Lemma 3.1. Reversible computation of the length-n Fourier frame.
A retained copy of the original length controls the inverse mask. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

def middle (p : Pairs n) := (start p,trace p)

def finish (p : Pairs n) := (p.1,frame (full p))

def fee (n : ℕ) := 7*digits n + 9

theorem fill_at (s : Slot n) :
    From (@middle n) (fun p => raw (full p) s) (fee n) := by
  have h := From.self (@middle n)
  cases s using Fin.cases with
  | zero =>
    exact ⟨_,(HasCost.const _ (toBits (Fin.last n))).mono (by unfold fee; omega),fun _ => rfl⟩
  | succ j =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n*4)).surjective j
    have hf := active_cost (b:=fun p : Pairs n => p.1) h.fst.fst i
    have hv := field_cost (p:=fun p : Pairs n => p) h.fst.snd (slot i z)
    have ha : From (@middle n)
        (fun p => if z = 1 ∨ z = 3 then state p i.val else 0) 2 := by
      by_cases hz : z = 1 ∨ z = 3
      · simp only [if_pos hz]
        exact (h.snd.get i.castSucc).weaken (by decide)
      · simp only [if_neg hz]
        exact ⟨_,HasCost.const _ _,fun _ => rfl⟩
    have hh := (hf.pair (hv.pair ha)).map (RoutingCircuit.select _)
    apply SparseLookup.from_eq (hh.weaken (by rw [show width (Digit n) = digits n from rfl]; unfold fee; omega))
    intro p
    simpa only [slot,decide_eq_true_eq] using (fill_eq p i z).symm

theorem clear_at (s : Slot n) :
    From (@finish n) (fun p => raw p s) (fee n) := by
  have h := From.self (@finish n)
  cases s using Fin.cases with
  | zero =>
    have hw : HasCost (fun k : Fin (n+1) => toBits k) 0 :=
      HasCost.rewire (fun i => i) (fun _ => rfl)
    exact (h.fst.map hw).weaken (Nat.zero_le _)
  | succ j =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n*4)).surjective j
    have hf := active_cost (b:=fun p : Pairs n => p.1) h.fst i
    have hv := field_cost (p:=@full n) h.snd (slot i z)
    have ha : From (@finish n) (fun _ => (0 : Digit n)) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
    have hh := (hf.pair (hv.pair ha)).map (RoutingCircuit.select _)
    apply SparseLookup.from_eq (hh.weaken (by rw [show width (Digit n) = digits n from rfl]; unfold fee; omega))
    intro p
    simpa only [slot,decide_eq_true_eq] using (clear_eq p i z).symm

def frameBill (n : ℕ) := (n*4+1)*fee n

theorem forward (n : ℕ) :
    From (@start n) finish (scanPrice n + frameBill n) := by
  have hx : From (@middle n) (fun p => raw (full p)) (frameBill n) := From.tab fill_at
  have hf := hx.map (pack_cost_zero _ _)
  have hu := (From.self (@start n)).pair (trace_cost n)
  exact (hu.trans ((From.self (@middle n)).fst.fst.pair hf)).weaken (by omega)

theorem backward (n : ℕ) :
    From (@finish n) start (frameBill n) := by
  have hx : From (@finish n) raw (frameBill n) := From.tab clear_at
  have hf := hx.map (pack_cost_zero _ _)
  exact ((From.self (@finish n)).fst.pair hf).weaken (by omega)

end FourierSchur.SchurPad

end
end

-- Hodge Route Cost
section

/-! # D.3. Size of the coherent column shuffles with all control registers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HodgeRoute
open BitCircuit CosetCode
variable {N d v : ℕ}

def routeBudget (N : ℕ) := 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3

theorem R_width (N d : ℕ) : width (R N d) = N*w (d+N) := by
  change Fintype.card (Fin N)*w (d+N) = _
  rw [Fintype.card_fin]

theorem P_width (N : ℕ) : width (P N) = 2^w N*w N := by
  change Fintype.card (Fin (2^w N))*w (2^w N) = _
  rw [Fintype.card_fin,show w (2^w N) = w N from Nat.clog_pow 2 _ (by decide)]

theorem word_bound (hd : d ≤ N) : w (d+N) ≤ w (N+1)+1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have := cap (N+1)
  omega

theorem charges (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstFee (HodgeCode.Control N d v) N d v ≤ routeBudget N ∧
    lastFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by
  let t := w (N+1)+1
  let C := (N+1)*t^3
  let c := width (HodgeCode.Control N d v)
  let D := width (R N d)
  let V := width (R N v)
  let Q := width (P N)
  have ht : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have ht₀ : t ≤ C := ht.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  have hw : w N ≤ w (N+1) := Nat.clog_mono_right 2 (Nat.le_succ N)
  have hD : D ≤ C := by
    unfold D
    rw [R_width]
    exact Nat.mul_le_mul (Nat.le_succ N) ((word_bound hd).trans ht)
  have hV : V ≤ C := by
    unfold V
    rw [R_width]
    exact Nat.mul_le_mul (Nat.le_succ N) ((word_bound hv).trans ht)
  have hQ : Q ≤ 2*C := by
    have h := Primitives.width_clog_lt N hN
    rw [Primitives.width_pow] at h
    unfold Q C
    rw [P_width,← mul_assoc]
    exact Nat.mul_le_mul (h.le.trans (Nat.mul_le_mul_left _ (Nat.le_succ N)))
      ((hw.trans (Nat.le_succ _)).trans ht)
  have hc : c ≤ 5*C := by
    change w (N+1)+(V+(V+(D+D))) ≤ _
    have : w (N+1) ≤ t := Nat.le_succ _
    omega
  have hcost : HodgePermute.budget N d v ≤ 1250000000000*C := by
    have hle : w (d+N)+w (v+N)+w N+1 ≤ 5*t := by
      unfold t
      have := word_bound hd
      have := word_bound hv
      omega
    calc
      _ ≤ 10000000000*(N+1)*(5*t)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ N)) (Nat.pow_le_pow_left hle _)
      _ = _ := by unfold C; ring
  have he : routeBudget N = 10000000000000*C := by
    exact mul_assoc _ _ _
  rw [he]
  change 3*((c+D)+((c+D)+V)) ≤ 10000000000000*C ∧
    3*(((c+D)+(V+Q))+(c+(V+(D+Q)))) + HodgePermute.budget N d v +
      3*((c+(V+D))+(c+D)) ≤ 10000000000000*C
  constructor <;> omega

theorem first_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by
  exact (charges hN hd hv).1

theorem last_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    lastFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by
  exact (charges hN hd hv).2

end FourierSchur.HodgeRoute

end
end

-- Query Scan Payload
section

/-! # Section 6.1. Carry a payload along a stable sorting permutation -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

theorem push_payload {m p : ℕ} {X A : Type} [Encoding A] {u : X → A} [NeZero d]
    (hn : 2 ≤ n) (hd : CosetCode.w d ≤ CosetCode.w m + CosetCode.w n)
    (g : X → Coset.Perm n) (data : X → Fin n → Fin d)
    (hg : From u (fun z => small (g z)) p) (hh : From u data 0) :
    From u (fun z => data z ∘ g z) (p+(2+sortCost n m)+sortCost n m) := by
  have hi := hg.trans (CosetRoute.inverse m hn g (From.self (fun z => small (g z))))
  let bundle := fun z => (small (g z)⁻¹,data z)
  have r := From.self bundle
  have h := (hi.pair hh).trans
    (route_on hn hd (fun z => (g z)⁻¹) data r.fst r.snd)
  refine SparseLookup.from_eq h ?_
  intro z
  rw [Coset.move,inv_inv]

theorem push_side (hn : 2 ≤ n) (w : ℕ) :
    From (@src n w) (fun z => (digit ∘ side z) ∘ perm z)
      (3*budget n w+(2+sortCost n (2*n+1))+sortCost n (2*n+1)) := by
  have hs : From (@src n w) side 0 := From.wires (fun i => ((From.self _).get i).snd)
  have hd : From (@src n w) (fun z => digit ∘ side z) 0 :=
    From.wires fun i => (hs.get i).map digit_cost
  have h₂ : CosetCode.w 2 ≤ CosetCode.w (2*n+1) + CosetCode.w n :=
    (Nat.clog_mono_right _ (by omega : 2 ≤ 2*n+1)).trans (Nat.le_add_right _ _)
  exact push_payload hn h₂ perm _ (sorted_from (by omega : 0 < n) w).snd hd

theorem small_price {s b : ℕ} (hs : s ≤ b) (hb : 1 ≤ b) :
    3*b+(2+s)+s ≤ 7*b := by omega

theorem read_side {X A : Type} [Encoding A] {u : X → A} {p : ℕ}
    (data : X → Fin n → Bool) (h : From u (fun z => digit ∘ data z) p) :
    From u data p := by
  apply h.trans (t:=0)
  apply From.wires
  intro i
  have hi := ((From.self (fun z => digit ∘ data z)).get i).bit ⟨0,by decide⟩
  exact SparseLookup.from_eq hi (fun z => digit_bit (data z i))

theorem sorted_side (hn : 0 < n) (w : ℕ) :
    From (@src n w) (fun z => side z ∘ perm z) (7*budget n w) := by
  by_cases h : n ≤ 1
  · simp only [perm_id _ (Or.inl h),Equiv.coe_refl,Function.comp_id]
    have hs : From (@src n w) side 0 := From.wires (fun i => ((From.self _).get i).snd)
    exact hs.weaken (Nat.zero_le _)
  have hb := bill n w (2*n+1) (show bits n ≤ _ from Nat.le_add_left _ _)
  have hs := (push_side (by omega : 2 ≤ n) w).weaken
    (small_price hb (hn.trans_le (budget_ge n w)))
  exact read_side (fun z => side z ∘ perm z) hs

end FourierSchur.QueryScan

end
end

-- Tensor Factor Sum
section

/-! # Section 8. Occupation superposition for an arbitrary linear output register -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorFactor
open Coset TensorFiber TensorBundle TensorPad
open scoped Classical
variable {l a b : ℕ} {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem average (g : State (Sorted l (Fin b))) (H : Sorted l (Fin b) → E) :
    ∑ μ, g μ • H μ =
      ∑ z, (amp (Orbit (sort z)) * symmetric l (Fin b) g z) • H (sort z) := by
  rw [← Fintype.sum_fiberwise (sort (k:=l) (D:=Fin b))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  let _ : Nonempty (Orbit μ) := ⟨μ.val,sort_id _⟩
  have he (z : Orbit μ) : sort z.val = μ := z.property
  have ha (z : Orbit μ) : amp (Orbit (sort z.val)) = amp (Orbit μ) :=
    congrArg (fun v : Sorted l (Fin b) => amp (Orbit v)) (he z)
  simp only [symmetric_apply,ha,he,Finset.sum_const,Finset.card_univ]
  rw [← smul_assoc,nsmul_eq_mul]
  have e : (Fintype.card (Orbit μ) : ℂ) * (amp (Orbit μ) * (amp (Orbit μ) * g μ)) = g μ := by
    rw [← mul_assoc (amp _),← mul_assoc, mul_comm (Fintype.card (Orbit μ) : ℂ),amp_sq,one_mul]
  rw [e]

theorem sort_scatter (x : Data l a) (w : RowWord l a) :
    sort (scatter x w) = sort (put (sort w).val x) := by
  have he : move (sorter w) (scatter x w) = put (sort w).val x := by
    change put (move (sorter w) w) (move (sorter w) (move (sorter w)⁻¹ x)) = _
    rw [← move_mul,mul_inv_cancel,move_one,sorter_spec]
  rw [← he,sort_move]

theorem merge {m : Tags l a} {f : Data l a → ℂ} (hf : Fixed m f)
    (H : Sorted l (Fin ((a+1)*a)) → E) (x : Data l a) :
    ∑ w : RowWord l a,
      (amp (Orbit (sort (scatter x w))) *
        symmetric l (Fin ((a+1)*a)) (compress row val m f) (scatter x w)) • H (sort (scatter x w)) =
    (f x / ∏ r, (Real.sqrt (Nat.multinomial Finset.univ (cnt m x r)) : ℂ)) •
      H (sort (put m.val x)) := by
  let G (u : Tags l a) :=
    (amp (Orbit (sort (put u.val x))) / amp (Orbit u)) • H (sort (put u.val x))
  trans ∑ u, basis m (f x) u • G u
  · rw [average]
    refine Finset.sum_congr rfl fun w _ => ?_
    have ha : amp (Orbit (sort (scatter x w))) = amp (Orbit (sort (put (sort w).val x))) :=
      congrArg (fun v : Sorted l (Fin ((a+1)*a)) => amp (Orbit v)) (sort_scatter x w)
    simp only [ha,sort_scatter,amplitude hf,G,smul_smul]
    congr 1
    rw [mul_comm (amp (Orbit (sort w))),mul_assoc, mul_div_cancel₀ _ (nonzero _),mul_comm]
  · rw [Finset.sum_eq_single m]
    · simp only [basis,WithLp.ofLp_toLp,ite_true,eq_self,G,smul_smul,← quotient,
        div_div_eq_mul_div,← mul_div_assoc]
    · intro u _ hu
      simp [basis,hu]
    · simp

theorem folded {m : Tags l a} {f : Data l a → ℂ} (hf : Fixed m f)
    (H : Sorted l (Fin ((a+1)*a)) → E) :
    ∑ μ, compress row val m f μ • H μ =
    ∑ y, (f y / ∏ r, (Real.sqrt (Nat.multinomial Finset.univ (cnt m y r)) : ℂ)) •
      H (sort (put m.val y)) := by
  rw [average,← Equiv.sum_comp (layout l a),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y _ => merge hf H y

theorem sum_compress [NeZero a] (ha : 2 ≤ a) (x : SchurFront.VariableInput l a)
    (t : T l a) (H : Sorted l (Fin ((a+1)*a)) → E) :
    ∑ μ, compress row val (tag ha t) (f x t) μ • H μ =
    ∑ z, (TensorCall.block x t.val z / ∏ r : Fin a, (Real.sqrt
      (Nat.multinomial Finset.univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ)) •
      H (sort (put (tag ha t).val (pad t z))) := by
  rw [folded (fixed ha x t)]
  symm
  apply Fintype.sum_of_injective (pad t) (pad_injective t)
  · intro y hy
    rw [f_off _ _ _ hy,zero_div,zero_smul]
  · intro z
    rw [f_pad,drop]

/-- On every occupied register the amplitude agrees with the actual decoded
letter-by-row count words computed by the reversible counting circuit. -/
theorem readout [NeZero a] (ha : 2 ≤ a) (hl : l ≤ a^2)
    (x : SchurFront.VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    compress row val (tag ha t) (f x t) μ =
      (∏ r : Fin a, (Real.sqrt (Nat.multinomial Finset.univ (fun j : Fin a =>
        (TensorRows.counts (t.val.1,TensorCall.rows ha t.val,val ∘ μ.val) j r).toNat)) : ℂ)) *
        f x t (val ∘ μ.val) := by
  obtain ⟨z,hz⟩ := support_word ha x t μ hμ
  have hp : put (tag ha t).val (pad t z) = μ.val := by
    rw [← hz,← support_row ha x t μ hμ,put_split]
  have he := padded ha x t z
  rw [hp,sort_id] at he
  rw [he,hz,f_pad]
  simp only [TensorRows.counts_nat ha hl,← counted]

end FourierSchur.TensorFactor

end
end

-- Tensor Pad Route
section

/-! # Section 8. Reversible passage from the paired shuffle to the occupation counter -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.TensorPad
open TensorCall (Header header rows)
open TensorBundle (row val)
open TensorPairWire (charge span Letters Joined joinSymbols)
open BitCircuit RoutingCircuit NandCompiler GateBounds
open scoped Classical

variable {l a : ℕ} {X : Type}

theorem join_pairs (ha : 2 ≤ a) (hl : l ≤ a^2) (t : X → T l a) (μ : X → Pairs l a)
    (hr : ∀ x, row ∘ (μ x).val = (tag ha (t x)).val) :
    From (fun x => ((t x).val.1,rows ha (t x).val,val ∘ (μ x).val)) (fun x => (μ x).val)
      (tagCost l a + charge ((a+1)*a) l (span a)) := by
  have h := From.self (fun x => ((t x).val.1,rows ha (t x).val,val ∘ (μ x).val))
  have ht := (h.fst.pair h.snd.fst).trans ((from_tags ha).restrict t)
  have hf := (ht.pair h.snd.snd).trans ((TensorPairWire.forward hl).restrict
    (fun x => ((tag ha (t x)).val,val ∘ (μ x).val)))
  simp only [Nat.zero_add,Nat.add_zero] at hf
  obtain ⟨p,hp,e⟩ := hf
  refine ⟨p,hp,fun x => (e x).trans ?_⟩
  change joinSymbols ((tag ha (t x)).val,val ∘ (μ x).val) = (μ x).val
  rw [← hr x]
  exact TensorBundle.put_split _

theorem split_pairs (hl : l ≤ a^2) (μ : X → Pairs l a) :
    From (fun x => (μ x).val) (fun x => val ∘ (μ x).val)
      (charge ((a+1)*a) l (span a)) := by
  have h := (TensorPairWire.backward hl).restrict
    (fun x => (row ∘ (μ x).val,val ∘ (μ x).val))
  obtain ⟨p,hp,e⟩ := h.snd
  refine ⟨p,hp,fun x => ?_⟩
  exact (congrArg p (TensorBundle.put_split (μ x).val).symm).trans (e x)

variable [NeZero l]

theorem finish_charge (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*((rowCost l a+charge ((a+1)*a) l (span a))+
      (tagCost l a+charge ((a+1)*a) l (span a)))+
      3*(width (Header l × Joined l a) + width (Header l × TensorRows.Source l a)) ≤
      2000000000000*a^2*(bits a+1)^3 := by
  have he := row_charge ha hl
  have hb := TensorPairWire.bill ha hl
  have hm : l*(bits a+1) ≤ a^2*(bits a+1)^3 :=
    Nat.mul_le_mul hl (Nat.le_self_pow (by decide) _)
  have hw : width (TensorRows.Source l a) = width (Fin (l+1)) + (l*bits a+l*bits a) := by
    simp only [TensorRows.Source,width_product,width_function,Fintype.card_fin]
    rfl
  rw [width_product (Header l) (Joined l a),width_product (Header l) (TensorRows.Source l a),hw]
  unfold charge
  linarith only [he,hb,hm,Nat.zero_le (width (Letters l a)),Nat.zero_le (l*bits (a+1)),
    Nat.zero_le (a^2*(bits a+1)^3)]

theorem finish (ha : 2 ≤ a) (hl : l ≤ a^2) (t : X → T l a) (μ : X → Pairs l a)
    (hr : ∀ x, row ∘ (μ x).val = (tag ha (t x)).val) :
    Reach (fun x => ket (code (header (t x).val,(μ x).val)))
      (fun x => ket (code (header (t x).val,((t x).val.1,rows ha (t x).val,val ∘ (μ x).val))))
      (2000000000000*a^2*(bits a+1)^3) := by
  have h := From.self (fun x => (header (t x).val,(μ x).val))
  have r := h.fst.trans ((TensorCall.rows_from ha).restrict (fun x => (t x).val))
  have v := h.snd.trans (split_pairs hl μ)
  have hf := h.fst.pair (h.fst.fst.pair (r.pair v))
  have g := From.self (fun x =>
    (header (t x).val,((t x).val.1,rows ha (t x).val,val ∘ (μ x).val)))
  have hg := g.fst.pair (g.snd.trans (join_pairs ha hl t μ hr))
  simp only [Nat.zero_add] at hf hg
  exact (Reach.of_from hf hg).mono (finish_charge ha hl)

end FourierSchur.TensorPad

end
end

-- Small Rows Profile
section

/-! A.7. Compile the row-length vector from a path in entry order. The
profile uses fixed-width binary words capable of storing k itself. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset SmallBatch
open LabelConversion (idx digits idx_val idx_le expand Index plus plus_idx)
open SmallValid (Path chunks blocks spanSize)
open scoped Classical
variable {k : ℕ}

def recordPrice (k : ℕ) := k*(digits k*2 + (digits k*2 + 2 + (6*digits k+2)))

theorem records_cost (k : ℕ) : HasCost (@records k) (recordPrice k) := by
  have ht (i : Fin k) := (LabelConversion.unpack_cost_zero k (Fin k × Fin k)).get i
  have h₁ (i : Fin k) := (LabelConversion.expand_cost k).comp ((HasCost.fst _ _).comp (ht i))
  have h₂ (i : Fin k) := (LabelConversion.expand_cost k).comp ((HasCost.snd _ _).comp (ht i))
  have h := HasCost.tabulate (fun i => (h₁ i).pair
    ((LabelConversion.plus_cost (digits k)).comp ((h₂ i).pair (HasCost.const _ (idx k 1)))))
  simp only [Fintype.card_fin,Nat.zero_add] at h
  unfold recordPrice
  convert h using 1
  funext x i
  simp only [records,expand,plus_idx (show (x.data i).2.val+1 ≤ k from (x.data i).2.isLt)]

abbrev Chunks (k : ℕ) := Fin (blocks k) → Arr (digits k) (spanSize k)

theorem location (hk : 0 < k) (i : Fin k) :
    ∃ z : Fin (blocks k) × Fin (spanSize k), chunks hk z.1 z.2 = i := by
  obtain ⟨a,b,e⟩ := SmallValid.covering hk i
  exact ⟨(a,b),e⟩

def locate (hk : 0 < k) (i : Fin k) := (location hk i).choose

theorem locate_eq (hk : 0 < k) (i : Fin k) :
    chunks hk (locate hk i).1 (locate hk i).2 = i := (location hk i).choose_spec

def gather (hk : 0 < k) (z : Chunks k) (i : Fin k) : Index k :=
  z (locate hk i).1 (locate hk i).2

theorem gather_cost (hk : 0 < k) : HasCost (gather hk) 0 := by
  have h := HasCost.tabulate (fun i =>
    ((HasCost.id (Chunks k)).get (locate hk i).1).get (locate hk i).2)
  rw [Nat.mul_zero] at h
  exact h

def lengthsOf (hk : 0 < k) (x : Path k) :=
  gather hk (fun a => query hk (group hk a) (records x))

theorem lengthsOf_path (hk : 0 < k) {s : Shape k} (T : SYT s) :
    lengthsOf hk (SmallValid.path T) = profile s := by
  funext i
  simp only [lengthsOf,gather,chunk_profile,Function.comp_apply,locate_eq]

def rowRoom (k : ℕ) := width (Table (digits k) k) + (16*recordPrice k +
  (width (Chunks k) + (scratch k (digits k) (spanSize k) + 16*0)))

def rowPrice (k : ℕ) := 2*(192*recordPrice k+width (Table (digits k) k)) +
  (2*(blocks k*price k (digits k) (spanSize k))+(192*0+width (Fin k → Index k)))

theorem rows_circuit (hk : 0 < k) :
    Realizes (lengthsOf hk) (rowRoom k) (rowPrice k) := by
  have hs : spanSize k+spanSize k ≤ 8*2^digits k := by
    have := LabelConversion.fits k
    have := SmallValid.span_le hk
    omega
  have h := queries hk (group hk) (SmallValid.span_pos k) hs
  have z := (of_cost (records_cost k)).comp (h.comp (of_cost (gather_cost hk)))
  unfold rowRoom rowPrice Chunks lengthsOf
  exact z

end FourierSchur.SmallRows

end
end

-- Multiset Shuffle
section

/-!
# Lemma 4.4. Coherent uniform multiset shuffles

The first circuit retains the sorted input on its own wires at all times.
The second maps between the sorted word and the symmetric row alone. In
both cases the sums range over arbitrary coherent combinations of contents.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.ShuffleCopy FourierSchur.ShuffleRow FourierSchur.ShuffleOrdersCircuit
open FourierSchur.ShuffleControl FourierSchur.ShuffleCost
namespace FourierSchur.MultisetShuffle

def polynomial (b : ℕ) := CosetFirst.polynomial b + extra b

def budget (k d : ℕ) (δ : ℝ) := k*w d*polynomial (logBudget k δ)

theorem polynomial_mono : Monotone polynomial := by
  intro a b hab
  refine Nat.add_le_add ?_ (extra_mono hab)
  unfold CosetFirst.polynomial Fisher.polynomial Fisher.rate UniformDigit.cost
  gcongr

theorem allowance (k d b : ℕ) (δ : ℝ) (hd : 2 ≤ d) (hb : w k ≤ b)
    (hb' : b ≤ logBudget k δ) :
    CosetFirst.budget k d b + (3*(k*Fisher.polynomial b) + m k + 2*n k d) ≤ budget k d δ := by
  refine le_trans (Nat.add_le_add (CosetFirst.budget_bound k d b hd hb)
    (overhead k d b hd hb)) ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (polynomial_mono hb')

theorem tiny (k d : ℕ) (hk : k ≤ 1) :
    ∃ C : Circuit (wires k d 0 0), C.length ≤ k * w d ∧
      ∀ ψ : Row k d,
        let v := ∑ μ, ψ μ • blank 0 0 μ
        let z := ∑ μ, ψ μ • saved 0 0 μ
        run C v = z ∧ run (dagger C) z = v := by
  have h : Plain (k := k) (d := d) (u := 0) (r := 0) [] 0 := by
    intro ψ
    unfold Error
    rw [small 0 hk ψ,zero_mul]
    change ‖clean _ 0 (result 0 ψ) - clean _ 0 (result 0 ψ)‖ ≤ 0
    rw [sub_self,norm_zero]
  obtain ⟨C,hC,h'⟩ := ShuffleControl.retain le_rfl _ h
  rw [List.length_nil,zero_add,word_width] at hC
  refine ⟨C,hC,?_⟩
  intro ψ v z
  have he : ‖run C v - z‖ ≤ (0:ℝ) * ‖ψ‖ := h' ψ
  rw [zero_mul] at he
  have hx : run C v = z := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact ⟨hx,by rw [run_dagger,← hx,LinearIsometryEquiv.symm_apply_apply]⟩

theorem prepare (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ budget k d δ ∧
      ∃ c : Circuit (body k d u r), c.length + n k d ≤ budget k d δ ∧ Plain c δ := by
  obtain ⟨b,hb,hb',hB,hε⟩ := precision k δ hδ hδ'
  have h := allowance k d b δ hd hb hb'
  by_cases hk : 2 ≤ k
  · obtain ⟨u,hu,j,hj,he⟩ := CosetFirst.prepare k d b hk hd hB
    obtain ⟨v,c,hw,hc,ho⟩ := Fisher.single_order k b hk hB
    let ε := 2*(k:ℝ)/((2:ℝ)^b)^2
    have hj' : Emits (k := k) (d := d) (u := u) j ε := he
    let t := UniformDigit.steps b
    obtain ⟨D,hD,h'⟩ := compose_orders (k := k) (d := d) (u := u) (t := t) (a := v)
      (ε := ε) (by omega) c (ho (label k)) j hj'
    refine ⟨u,Fisher.wires (w k) t v,?_,D,?_,fun ψ => ?_⟩
    · unfold wires body base
      change Fisher.wires (w k) t v ≤ k*Fisher.polynomial b at hw
      omega
    · change Fisher.wires (w k) t v ≤ k*Fisher.polynomial b at hw
      omega
    exact (h' ψ).weaken (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  · refine ⟨0,0,?_,[],?_,fun ψ => ?_⟩
    · unfold wires body base
      omega
    · rw [List.length_nil]
      omega
    unfold Error
    rw [small 0 (show k ≤ 1 by omega) ψ]
    change ‖clean _ 0 (result 0 ψ) - clean _ 0 (result 0 ψ)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity

theorem shuffle (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ budget k d δ ∧
      ∃ C : Circuit (wires k d u r),
        C.length ≤ budget k d δ ∧ (dagger C).length ≤ budget k d δ ∧
        (∀ ψ : Row k d,
          let v := ∑ μ, ψ μ • blank u r μ
          let z := ∑ μ, ψ μ • saved u r μ
          ‖run C v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger C) z - v‖ ≤ δ * ‖ψ‖) ∧
      ∃ D : Circuit (body k d u r),
        D.length ≤ budget k d δ ∧ (dagger D).length ≤ budget k d δ ∧
        ∀ ψ : Row k d,
          let v := clean _ r (initial u ψ)
          let z := ∑ μ, ψ μ • uniformRow u r μ
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨u,r,hw,c,hc,h⟩ := prepare k d hd δ hδ hδ'
  obtain ⟨C,hC,h'⟩ := ShuffleControl.retain hδ.le c h
  have hc' : c.length ≤ budget k d δ := le_trans (Nat.le_add_right _ _) hc
  refine ⟨u,r,hw,C,hC.trans hc,by rw [dagger_cost]; exact hC.trans hc,
    fun ψ => ⟨h' ψ,(h' ψ).reverse⟩,c,hc',by rw [dagger_cost]; exact hc',?_⟩
  intro ψ v z
  have e := h ψ
  rw [result_expansion] at e
  exact ⟨e,e.reverse⟩

/-- The construction in the last sentence of the proof. Sorting is exact
and is paid for separately, before the controlled inverse is applied. -/
theorem via_sort (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r t, wires k d u r + t ≤ 2 * budget k d δ ∧
      ∃ D : Circuit (wires k d u r+t),
        D.length ≤ 2 * budget k d δ ∧ (dagger D).length ≤ 2 * budget k d δ ∧
        ∀ ψ : Row k d,
          let v := clean _ t (∑ μ, ψ μ • ShuffleRecovery.missing u r μ)
          let z := clean _ t (∑ μ, ψ μ • blank u r μ)
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨u,r,hw,c,hc,h⟩ := prepare k d hd δ hδ hδ'
  obtain ⟨C,hC,h'⟩ := ShuffleControl.retain hδ.le c h
  obtain ⟨t,ht,D,hD,hout⟩ := ShuffleRecovery.recovery hd C h'
  obtain ⟨b,hb,hb',_⟩ := precision k δ hδ hδ'
  have ha := allowance k d b δ hd hb hb'
  unfold CosetFirst.budget at ha
  have hs := ShuffleRecovery.overhead k d
  have hD' : D.length ≤ 2 * budget k d δ := by omega
  exact ⟨u,r,t,by omega,D,hD',by rw [dagger_cost]; exact hD',hout⟩

end FourierSchur.MultisetShuffle

end
end

-- Schur Budget
section

/-! # Section 3.1. A common exponent for the non-recursive gate costs -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurBudget

/-- On a bit length bounded by eight times the logarithm, a cost is
dominated by one fixed power of that logarithm. -/
def Controlled (f : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ (b : ℕ) (L : ℝ), 2 ≤ L → (b:ℝ) ≤ 8*L → (f b:ℝ) ≤ L^c

theorem argument : Controlled (fun b => b) := by
  refine ⟨4, fun b L hL hb => hb.trans ?_⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hL 3)) (by linarith)

theorem constant (a : ℕ) : Controlled (fun _ => a) := by
  refine ⟨Nat.clog 2 a, fun b L hL _ => ?_⟩
  have h : (a:ℝ) ≤ 2^Nat.clog 2 a := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
  exact h.trans (pow_le_pow_left₀ (by norm_num) hL _)

variable {f g : ℕ → ℕ}

theorem plus (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun b => f b + g b) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨max p q + 1, fun b L hL hb => ?_⟩
  have hl : 1 ≤ L := by linarith
  rw [Nat.cast_add,pow_succ]
  calc
    _ ≤ L^(max p q) + L^(max p q) := add_le_add
      ((hp b L hL hb).trans (pow_le_pow_right₀ hl (le_max_left _ _)))
      ((hq b L hL hb).trans (pow_le_pow_right₀ hl (le_max_right _ _)))
    _ ≤ _ := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left hL (by positivity)

theorem times (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun b => f b * g b) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q, fun b L hL hb => ?_⟩
  rw [Nat.cast_mul,pow_add]
  exact mul_le_mul (hp b L hL hb) (hq b L hL hb) (by positivity) (by positivity)

theorem power (e : ℕ) (hf : Controlled f) : Controlled (fun b => f b ^ e) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p*e, fun b L hL hb => ?_⟩
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (hp b L hL hb) _

def price (b : ℕ) :=
  CosetFirst.polynomial b + 6 + 2715*b + 5000000000*b^3

theorem price_controlled : Controlled price := by
  have x := argument
  have m := plus (times (constant 16) x) (constant 1)
  have r₁ := times (constant 2) (plus (times (constant 20) x) (constant 17))
  have r₂ := times (constant 100000000) (power 5 (plus x (constant 1)))
  have r₃ := plus (times x (plus (times (constant 4) x) (constant 8))) (constant 2)
  have r := plus (plus (times (constant 384) (plus (plus r₁ r₂) r₃))
    (times (constant 2) x)) (plus (plus (plus x x) x) m)
  have u := times (times (constant 200000)
    (power 6 (plus (plus x (times (constant 16) x)) (constant 2))))
    (power 8 (times (constant 2) m))
  have f₀ := times (constant 2) (plus (times (constant 4) r) u)
  have c := plus (times (constant 200000000000) (power 3 (plus x (constant 1))))
    (times (constant 10) f₀)
  have hp := plus (plus (plus c (constant 6)) (times (constant 2715) x))
    (times (constant 5000000000) (power 3 x))
  exact hp

theorem precision (n : ℕ) (δ : ℝ) (hn : 2 ≤ n) (he : 0 < δ) (he' : δ ≤ 1/10) :
    Nat.clog 2 (n+1) ≤ Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ ∧
    ((Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5 : ℕ):ℝ) ≤ 8 * Real.log (2*n/δ) := by
  let m := ⌈((n:ℝ)+2)/δ⌉₊
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm : n+1 ≤ m := by
    have h : ((n+1:ℕ):ℝ) ≤ ((n:ℝ)+2)/δ := by
      rw [le_div_iff₀ he,Nat.cast_add,Nat.cast_one]
      exact (mul_le_of_le_one_right (by positivity) (by linarith : δ ≤ 1)).trans (by linarith)
    exact (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil _))
  refine ⟨Nat.clog_mono_right 2 hm,?_⟩
  have hu : (m:ℝ) ≤ Real.exp (2 * Real.log (2*n/δ)) := by
    have h₁ : (40:ℝ) ≤ 2*n/δ := (le_div_iff₀ he).mpr (by linarith)
    have h₂ : ((n:ℝ)+2)/δ ≤ 2*n/δ := div_le_div_of_nonneg_right (by linarith) he.le
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((n:ℝ)+2)/δ)).le.trans (by nlinarith)
  have hc := DyadicCounts.levels_budget ((Nat.succ_pos n).trans_le hm) hu
  have hl := (HeightBudget.scale hn he he').1
  have hb : 2 * Real.log (2*n/δ) / Real.log 2 ≤ 4 * Real.log (2*n/δ) :=
    (div_le_iff₀ (by linarith [HeightBudget.binary] : 0 < Real.log 2)).mpr
      (by nlinarith [HeightBudget.binary])
  change ((Nat.clog 2 m + 5 : ℕ):ℝ) ≤ _
  push_cast
  linarith

theorem arithmetic (n d b : ℕ) (hd : 2 ≤ d) (hb : Nat.clog 2 (n+1) ≤ b) :
    n*Nat.clog 2 d*CosetFirst.polynomial (b+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 ≤ n*Nat.clog 2 d*price (b+5) := by
  have h₁ : Nat.clog 2 (n+1) ≤ Nat.clog 2 d*(b+5) :=
    (hb.trans (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.clog_pos (by decide : 1 < 2) hd))
  have h₂ : Nat.clog 2 n+1 ≤ b+5 := by
    have h := (Nat.clog_mono_right 2 (Nat.le_succ n)).trans hb
    omega
  unfold price
  nlinarith only [Nat.mul_le_mul_left (2715*n) h₁, Nat.mul_le_mul_left
    (5000000000*n*Nat.clog 2 d) (Nat.pow_le_pow_left h₂ 3)]

/-- A single natural exponent applies over all sizes and precisions. The
first three summands are the input circuit and the last one is the
non-recursive part of the output circuit. -/
theorem bound : ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 : ℕ) : ℝ)
      ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by
  obtain ⟨c,hc⟩ := price_controlled
  refine ⟨c, fun n d δ hn hd he he' => ?_⟩
  obtain ⟨hb,hb'⟩ := precision n δ hn he he'
  have hp := hc _ _ (HeightBudget.scale hn he he').1 hb'
  apply (Nat.cast_le (α:=ℝ)).mpr (arithmetic n d _ hd hb) |>.trans
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem log_third {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (he : 0 < δ) (he' : δ ≤ 1/10) :
    0 ≤ Real.log (2*n/(δ/3)) ∧ Real.log (2*n/(δ/3)) ≤ Real.log (2*n/δ)^2 := by
  have h := (HeightBudget.scale hn he he').1
  have ht : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [show 2*(n:ℝ)/(δ/3) = 2*n/δ*3 by rw [div_div_eq_mul_div]; ring,
    Real.log_mul (by positivity) (by norm_num)]
  exact ⟨by linarith, by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]⟩

/-- Apply the bound at the error allocated to one of three stages. -/
theorem third : ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/(δ/3)⌉₊+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 : ℕ) : ℝ)
      ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by
  obtain ⟨c,hc⟩ := bound
  refine ⟨2*c, fun n d δ hn hd he he' => ?_⟩
  obtain ⟨hp,hl⟩ := log_third hn he he'
  rw [pow_mul]
  exact (hc n d (δ/3) hn hd (by positivity) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hl c) (by positivity))

theorem polynomial (P : Polynomial ℕ) : Controlled (fun b => P.eval b) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact plus hf hg
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact times (constant a) (power n argument)

theorem cutoff (n : ℕ) (δ : ℝ) (he : 0 < δ) (he' : δ ≤ 1/10) :
    let L := Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5
    32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 := by
  let m := ⌈((n:ℝ)+2)/δ⌉₊
  let b := Nat.clog 2 m
  have hm : (n:ℝ)+2 ≤ (2:ℝ)^b*δ := by
    apply (div_le_iff₀ he).mp
    have h : (m:ℝ) ≤ (2:ℝ)^b := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
    exact (Nat.le_ceil _).trans h
  have hu : 1 ≤ (2:ℝ)^(b+5) := one_le_pow₀ (by norm_num)
  constructor
  · have h : (n:ℝ) ≤ (2:ℝ)^b :=
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
        (hm.trans (mul_le_of_le_one_right (by positivity) (by linarith)))
    change 32*n ≤ 2^(b+5)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right _ (by exact_mod_cast h)
  · change 2*(n:ℝ) / ((2:ℝ)^(b+5))^2 ≤ δ/3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_self_pow₀ hu (by decide : 2 ≠ 0)) he.le)
    rw [pow_add]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Add all four uses of a refinement circuit of arbitrary fixed
polynomial tariff. Choose its precision to meet a third of the error. -/
theorem full (tariff : Polynomial ℕ) :
    ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ∃ L : ℕ, 32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 ∧
      ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/(δ/3)⌉₊+5)
        + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
        + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3
        + 4*(n*Nat.clog 2 d*tariff.eval L) : ℕ) : ℝ)
        ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by
  obtain ⟨p,hp⟩ := third
  obtain ⟨q,hq⟩ := times (constant 4) (polynomial tariff)
  refine ⟨max p q + 1, fun n d δ hn hd he he' => ?_⟩
  let L := Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊+5
  let R := Real.log (2*n/δ)
  have hR : 2 ≤ R := (HeightBudget.scale hn he he').1
  have hr : 1 ≤ R := by linarith
  have hL := cutoff n δ he he'
  refine ⟨L,hL.1,hL.2,?_⟩
  have ht : ((4*tariff.eval L:ℕ):ℝ) ≤ R^q :=
    hq L R hR (precision n δ hn he he').2
  have hs : R^p + R^q ≤ R^(max p q + 1) := by
    rw [pow_succ]
    refine (add_le_add (pow_le_pow_right₀ hr (le_max_left p q))
      (pow_le_pow_right₀ hr (le_max_right p q))).trans ?_
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  rw [Nat.cast_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (n:ℝ)*(Nat.clog 2 d:ℝ) by positivity))
  rw [mul_add]
  refine add_le_add (hp n d δ hn hd he he') ?_
  rw [show 4*(n*Nat.clog 2 d*tariff.eval L) = n*Nat.clog 2 d*(4*tariff.eval L) by ring,
    Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end FourierSchur.SchurBudget

end
end

-- Schur Front Coset
section

/-! # Section 3.1. Coset preparation with dynamic sorted labels and padded images -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit
open Tableaux (Word)
open Coset (Sorted Perm fullJ)
open CosetCode (images inCode outCode)
open scoped Classical

variable {n d u : ℕ}

def prec (n : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5

def cosetBill (n d : ℕ) (δ : ℝ) :=
  n*Nat.clog 2 d*CosetFirst.polynomial (prec n δ)

def imageState (a : Word n d → ℂ) : Space (CosetCode.n n d + CosetCode.m n) :=
  ∑ μ : Sorted n (Fin d), ∑ g : Perm n,
    fullJ a μ g • ket (join (code μ.val) (code (images g)))

theorem input_padded (a : Word n d → ℂ)
    (h : CosetCode.n n d ≤ CosetCode.n n d + CosetCode.m n + u) :
    ReachPad h (letters a) = ∑ x, a x • ket (inCode u x) := by
  rw [letters,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,ReachPad_ket,inCode,Reach.leading_join (code x),
    Reach.leading_more (code x) (Nat.le_add_right _ _)]
  rfl

theorem output_padded (a : Word n d → ℂ)
    (h : CosetCode.n n d + CosetCode.m n ≤ CosetCode.n n d + CosetCode.m n + u) :
    ReachPad h (imageState a) =
      ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a μ g • ket (outCode u μ g) := by
  rw [ReachPad_add]
  simp only [imageState,map_sum,map_smul,clean_ket,outCode]

theorem price_mono : Monotone CosetFirst.polynomial := by
  intro i j hij
  unfold CosetFirst.polynomial Fisher.polynomial Fisher.rate UniformDigit.cost
  gcongr

theorem coset (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun a : UnitInput n d => letters a.val)
      (fun a => imageState a.val) (CosetCode.m n + cosetBill n d δ) δ := by
  obtain ⟨b,hb,u,hu,c,hc,_,he⟩ := CosetFirst.coset n d hn hd δ hδ hδ'
  have hw : n*CosetCode.w d*CosetFirst.polynomial b ≤ cosetBill n d δ :=
    Nat.mul_le_mul_left _ (price_mono hb)
  have hu' := hu.trans hw
  have hc' := hc.trans hw
  have hs : CosetCode.n n d ≤ CosetCode.n n d + CosetCode.m n + u := by omega
  refine ⟨_,hs,Nat.le_add_right _ _,by omega,by omega,c,by omega,?_⟩
  intro a
  have hh := (he a.val).1
  rw [← input_padded a.val hs,LinearIsometry.norm_map,letters_norm a,mul_one] at hh
  rw [output_padded]
  exact hh

end FourierSchur.SchurFront

end
end

-- Schur Middle
section

/-! # One height-d call with coherent spectators and no ancilla charge -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.SchurMiddle
open scoped Classical InnerProductSpace
open Model Control GateBounds Tableaux NandCompiler SchurSlice
open ShuffleLift (slot slot_run slot_block slot_ket)
open GridFlagAux (turn pack_turn)
variable {n d a : ℕ} {g δ : ℝ}

theorem scale (s t : Space (W n)) (h : (short Main.data n d).valid s t) (z : ℂ) :
    (short Main.data n d).valid (z • s) (z • t) := by
  obtain ⟨x,hx,h₁,h₂⟩ := h
  have hq : qft Main.data.R (z • x) = z • qft Main.data.R x := by
    change qft YoungForm.young (z • x) = z • qft YoungForm.young x
    rw [← Coherent.transform_apply,← Coherent.transform_apply,Matrix.mulVec_smul]
  refine ⟨z • x,?_,by rw [h₁,Physical.load_smul]; rfl,by rw [h₂,hq,Physical.load_smul]; rfl⟩
  intro L hL
  rw [hq,Pi.smul_apply,hx L hL,smul_zero]

theorem norm_eq (s t : Space (W n)) (h : (short Main.data n d).valid s t) :
    ‖s‖ = ‖t‖ := by
  obtain ⟨x,_,h₁,h₂⟩ := h
  rw [h₁,h₂]
  exact (Coherent.load_norm (FourierCode.code n).input x).trans
    ((Coherent.qft_norm x).symm.trans
      (Coherent.load_norm (FourierCode.code n).output (qft YoungForm.young x)).symm)

theorem scaled (c : Circuit (W n+a))
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (s t : Space (W n)) (h : (short Main.data n d).valid s t) :
    ‖run c (clean _ a s) - clean _ a t‖ ≤ δ * ‖s‖ := by
  by_cases hz : ‖s‖ = 0
  · have ht := (norm_eq s t h).symm.trans hz
    simp [norm_eq_zero.mp hz,norm_eq_zero.mp ht]
  let z : ℂ := (‖s‖ : ℂ)⁻¹
  have h₁ : ‖z‖ = ‖s‖⁻¹ := by simp [z]
  have h₂ : ‖z • s‖ = 1 := by rw [norm_smul,h₁,inv_mul_cancel₀ hz]
  have hh := hc _ _ (scale s t h z) h₂
  rw [map_smul,map_smul,map_smul,← smul_sub,norm_smul,h₁] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hh

abbrev S (n d : ℕ) := BitCircuit.width (Word n d)
abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

def label (μ : Sorted n d) : Bits (S n d) := BitCircuit.code μ.val
theorem inj : Function.Injective (@label n d) :=
  fun _ _ h => Subtype.ext (BitCircuit.Encoding.inj h)

theorem blocks (e : Layout (S n d+a) a (S n d)) (v : Sorted n d → Space a) :
    ‖∑ μ, slot e (label μ) (v μ)‖^2 = ∑ μ, ‖v μ‖^2 := by
  rw [UniformDigit.pythagoras]
  · simp only [LinearIsometry.norm_map]
  intro i j hij
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [slot_block,slot_block]
  by_cases hl : l = label i
  · simp [hl,inj.ne hij]
  · simp [hl]

def held (v : Word n d → ℂ) (F : (Word n d → ℂ) → Sorted n d → Space (W n)) :=
  ∑ μ : Sorted n d, slot (turn (flat (S n d) (W n))) (label μ) (F v μ)

theorem stage (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (fun v : UnitInput n d => held v.val src)
      (fun v => held v.val dst) g δ := by
  obtain ⟨a,c,hc,he⟩ := h
  change Circuit (W n+a) at c
  let e := turn (flat (S n d) (W n+a))
  have hp := Nat.add_le_add_left (Nat.le_add_right (W n) a) (S n d)
  refine ⟨S n d + (W n+a),hp,hp,place e c,by rw [place_length]; exact hc,fun v => ?_⟩
  let r (μ : Sorted n d) := run c (clean _ a (src v.val μ)) - clean _ a (dst v.val μ)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have hpad (μ : Sorted n d) (u : Space (W n)) :
      ReachPad hp (slot (turn (flat (S n d) (W n))) (label μ) u) =
        slot e (label μ) (clean _ a u) := by
    exact (Reach.pad_front (Nat.le_add_right (W n) a) (label μ) u).trans
      (by rw [ReachPad_add])
  simp only [held,map_sum,hpad,← Finset.sum_sub_distrib]
  have hr (μ : Sorted n d) := slot_run e (label μ) c (clean _ a (src v.val μ))
  change ‖∑ μ : Sorted n d, (run (place e c) (slot e (label μ) (clean _ a (src v.val μ))) -
      slot e (label μ) (clean _ a (dst v.val μ)))‖^2 ≤ _
  simp only [hr,← map_sub]
  rw [blocks e r]
  calc
    _ ≤ ∑ μ, δ^2 * ‖src v.val μ‖^2 := by
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (scaled c he _ _ (valid v.val μ)) 2
    _ = δ^2 := by rw [← Finset.mul_sum,norm_sq,v.property,one_pow,mul_one]

def input (v : UnitInput n d) :=
  ∑ μ : Sorted n d, ∑ g : Perm n, Coset.fullJ v.val μ g •
    ket (join (label μ) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

def output (v : UnitInput n d) :=
  ∑ μ : Sorted n d, ∑ L : FourierLabel n, CosetJoint.image v.val μ L.1 L.2.1 L.2.2 •
    ket (join (label μ) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

theorem execute (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (@input n d) output g δ := by
  have hs := stage h hδ
  simp only [held,src,dst,map_sum,map_smul,slot_ket,pack_turn] at hs
  exact hs

end FourierSchur.SchurMiddle

end
end

-- Decode Control
section

/-! # Theorem 4.2. Extending a coherent preparation to an arbitrary reference

A reference need not determine the input label. The pair of the reference
and input label suffices. This includes a spectator tableau whose valid
values depend on the shape. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.DecodeControl
open Model NandCompiler Control
open ShuffleLift (slot slot_ket slot_block slot_run)

variable {m n a : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem norm_sq_sum (e : Layout m n a) (v : Bits a → Space n) :
    ‖∑ r, slot e r (v r)‖ ^ 2 = ∑ r, ‖v r‖ ^ 2 := by
  rw [← (split e).norm_map (∑ r, slot e r (v r)),PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro r _
  have he : split e (∑ s, slot e s (v s)) r = v r := by
    change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Bits a => Space n) r)
      (split e (∑ s, slot e s (v s))) = _
    simp only [map_sum,PiLp.projₗ_apply,slot_block]
    simp
  rw [he]

theorem lifted (e : Layout m n a) (c : Circuit n) (v w : I → Space n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ψ : I → ℂ, ‖run c (∑ i, ψ i • v i) - ∑ i, ψ i • w i‖ ≤
      δ * ‖WithLp.toLp 2 ψ‖)
    (r : J → Bits a) (p : J → I) (hi : Function.Injective (fun j => (r j,p j)))
    (α : J → ℂ) :
    ‖run (place e c) (∑ j, α j • slot e (r j) (v (p j))) -
      ∑ j, α j • slot e (r j) (w (p j))‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by
  let f (j : J) := (r j,p j)
  let β := Function.extend f α (fun _ => 0)
  have hb (j : J) : β (f j) = α j := hi.extend_apply _ _ _
  have hz (q : Bits a × I) (hq : q ∉ Set.range f) : β q = 0 := Function.extend_apply' _ _ _ hq
  have hs (u : I → Space n) :
      (∑ j, α j • slot e (r j) (u (p j))) =
      ∑ b : Bits a, slot e b (∑ i, β (b,i) • u i) := by
    simp only [map_sum,map_smul]
    rw [← Fintype.sum_prod_type' (fun b i => β (b,i) • slot e b (u i))]
    apply Fintype.sum_of_injective f hi
    · intro q hq
      rw [hz q hq,zero_smul]
    · intro j
      rw [hb]
  have hn : ‖WithLp.toLp 2 α‖ ^ 2 =
      ∑ b : Bits a, ‖WithLp.toLp 2 (fun i => β (b,i))‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Fintype.sum_prod_type' (fun b i => ‖β (b,i)‖ ^ 2)]
    apply Fintype.sum_of_injective f hi
    · intro q hq
      simp [hz q hq]
    · intro j
      rw [hb]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  rw [hs,hs,map_sum,← Finset.sum_sub_distrib,mul_pow,hn,Finset.mul_sum]
  simp only [slot_run,← map_sub]
  rw [norm_sq_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (fun i => β (b,i))) _

theorem unprepare (e : Layout m n a) (c : Circuit n) (v w : I → Space n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ψ : I → ℂ, ‖run c (∑ i, ψ i • v i) - ∑ i, ψ i • w i‖ ≤
      δ * ‖WithLp.toLp 2 ψ‖)
    (r : J → Bits a) (p : J → I) (hi : Function.Injective (fun j => (r j,p j)))
    (α : J → ℂ) :
    ‖run (dagger (place e c)) (∑ j, α j • slot e (r j) (w (p j))) -
      ∑ j, α j • slot e (r j) (v (p j))‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by
  rw [run_dagger,← (run (place e c)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact lifted e c v w hδ h r p hi α

end FourierSchur.DecodeControl

end
end

-- Original Alphabet Connected
section

/-! # A neighborhood suffices for a finite-dimensional unitary group

A spectral path from the identity to each unitary avoids any choice of
additional coset representatives for the gate alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix
open scoped Matrix.Norms.L2Operator Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rename (e : ι ≃ κ) : GroupU ι ≃* GroupU κ :=
  let a := reindexAlgEquiv ℂ ℂ e
  let b : Mat ι ≃⋆* Mat κ :=
    { toFun := a
      invFun := a.symm
      left_inv := a.left_inv
      right_inv := a.right_inv
      map_mul' := map_mul a
      map_star' := fun M => (conjTranspose_reindex e e M).symm }
  (Unitary.mapEquiv b).toMulEquiv

theorem rename_continuous (e : ι ≃ κ) : Continuous (rename e) := by
  let a := reindexAlgEquiv ℂ ℂ e
  exact ((a.toLinearEquiv.toContinuousLinearEquiv.continuous).comp
    continuous_subtype_val).subtype_mk _

def diagonalPath (z : ι → ℂ) (t : ℝ) : GroupU ι :=
  let d := fun i => phase (t * (z i).arg)
  have h : star (diagonal d) = diagonal (fun i => star (d i)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  ⟨diagonal d,by
    constructor
    · rw [h,diagonal_mul_diagonal]
      simp only [d,← phase_neg,← phase_add,neg_add_cancel,phase_0,diagonal_one]
    · rw [h,diagonal_mul_diagonal]
      simp only [d,← phase_neg,← phase_add,add_neg_cancel,phase_0,diagonal_one]⟩

theorem diagonalPath_continuous (z : ι → ℂ) : Continuous (diagonalPath z) := by
  have hd : Continuous (fun t : ℝ => diagonal (fun i => phase (t * (z i).arg))) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [h,phase] <;> fun_prop
  exact hd.subtype_mk _

theorem diagonalPath_zero (z : ι → ℂ) : diagonalPath z 0 = 1 := by
  apply Subtype.ext
  change diagonal (fun i => phase (0 * (z i).arg)) = 1
  simp [phase_0]

theorem diagonalPath_one (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (diagonalPath z 1).val = diagonal z := by
  change diagonal (fun i => phase (1 * (z i).arg)) = diagonal z
  congr 1
  funext i
  simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I (z i)

theorem spectral_path (U : GroupU ι) :
    ∃ f : ℝ → GroupU ι, Continuous f ∧ f 0 = 1 ∧ f 1 = U := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨W,rfl⟩ := (rename e).surjective U
  obtain ⟨V,z,hz,he⟩ := UnitarySpectral.diagonalize_norm W
  let g := fun t => V * diagonalPath z t * V⁻¹
  have hc : Continuous g :=
    (continuous_const.mul (diagonalPath_continuous z)).mul continuous_const
  have h0 : g 0 = 1 := by simp [g,diagonalPath_zero]
  have h1 : g 1 = W := by
    apply Subtype.ext
    change V.val * (diagonalPath z 1).val * V.valᴴ = W.val
    rw [diagonalPath_one z hz,he]
  exact ⟨rename e ∘ g, (rename_continuous e).comp hc,
    by simp [h0], by simp [h1]⟩

theorem generate_all (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (hs : ∀ t : Tag ι, rotate (axis t) (4*angle) ∈ H) (U : GroupU ι) : U ∈ H := by
  have ho : IsOpen (H : Set (GroupU ι)) :=
    H.isOpen_of_mem_nhds (neighborhood_of_attained H (all_directions H hc hs))
  obtain ⟨f,hf,h0,h1⟩ := spectral_path U
  have hp : IsClopen (f ⁻¹' (H : Set (GroupU ι))) := ⟨hc.preimage hf,ho.preimage hf⟩
  have ha := hp.eq_univ ⟨0,by simp [h0]⟩
  have h : 1 ∈ f ⁻¹' (H : Set (GroupU ι)) := by rw [ha]; exact Set.mem_univ _
  simpa [h1] using h

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Algorithm
section

/-! # Finite-precision synthesis, for an entire circuit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKAlgorithm
open Model Generation Library SpecialLibrary SKCompiler EffectiveLibrary
variable {G : Alphabet} {n : ℕ}

def extra (B : Data G) (n T : ℕ) : Circuit (n+1) :=
  List.replicate T (Control.placeGate (LibrarySynthesis.lastFlag n) B.letter)

def compile (B : Data G) (Y : Access) (C : Circuit n) (A : Feed n) (r : ℕ) : Circuit (n+1) :=
  let w := extra B n C.length
  (C.flatMap (step B Y A (C.length*(r+3))) ++ w) ++ dagger w

theorem precision (T r : ℕ) :
    (T:ℝ) * (1 / (↑(T*(r+3) : ℕ)+1:ℝ)) ≤ 1 / ((r:ℝ)+3) := by
  push_cast
  field_simp
  linarith

theorem correct (hc : Closed G) (B : Data G) (Y : Access) (hy : Reliable G Y)
    (C : Circuit n) (A : Feed n) (ha : ∀ g ∈ C, ∀ p, Accurate g.U (A g p) p) (r : ℕ) :
    Witness G (B.b+2) 26 r C (compile B Y C A r) := by
  let N := C.length * (r+3)
  let w := extra B n C.length
  let s := step B Y A N
  have hw : Allowed G w := by
    intro v hv
    rw [(List.mem_replicate.mp hv).2]
    exact B.mem
  have h := fun g hg => step_correct hc B hy g A (ha g hg) N
  have hd : Allowed G (C.flatMap s) := by
    intro v hv
    obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hv
    exact (h g hg).1 v hm
  obtain ⟨hl,he⟩ := synthesize C s (bound B N) (1 / ((N:ℝ)+1))
    (fun g hg => (h g hg).2)
  have hlen : w.length = C.length := List.length_replicate
  have hlen' : (compile B Y C A r).length = (C.flatMap s).length + C.length * 2 := by
    change ((C.flatMap s ++ w) ++ dagger w).length = _
    rw [List.length_append,List.length_append,dagger_cost,hlen,Nat.mul_two,Nat.add_assoc]
  refine ⟨DensePhysical.allowed_append (DensePhysical.allowed_append hd hw)
    (allowed_dagger hc hw), by omega,?_,?_⟩
  · rw [hlen',Nat.add_mul B.b, Nat.mul_add]
    exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))
  · intro x hx
    change ‖run ((C.flatMap s ++ w) ++ dagger w) (clean n 1 x) -
      clean n 1 (run C x)‖ ≤ _
    rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply]
    exact (he x hx).trans (precision _ _)

/-- The tables and every selection rule are fixed independently of T, r and
the target. All matrix tests in the algorithm are tests of integers. -/
theorem algorithm (hG : Good G) :
    ∃ B : Data G, ∀ Y : Access, Reliable G Y →
    ∀ (n : ℕ) (C : Circuit n) (A : Feed n), (∀ g ∈ C, ∀ p, Accurate g.U (A g p) p) →
    ∀ r : ℕ, Witness G (B.b+2) 26 r C (compile B Y C A r) ∧
      EffectiveLibraryOutput.Fixed (compile B Y C A r) := by
  obtain ⟨B⟩ := fixed_data hG.2.2.1 hG.2.1
  refine ⟨B,fun Y hy n C A ha r => ?_⟩
  have h := correct hG.2.1 B Y hy C A ha r
  exact ⟨h,EffectiveLibraryOutput.every_word hG.2.2.2 _ h.1⟩

end FourierSchur.SKAlgorithm

end
end

-- SK Input
section

/-! # Per-occurrence access to target gates
Different occurrences of the same mathematical gate need not have identical
rounding rules. Retain the precise stream emitted at each position.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKInput
open Model Generation Library SKCompiler EffectiveLibrary EffectiveLibraryTime Computability
variable {G : Alphabet} {n : ℕ}

structure Slot (n : ℕ) where
  g : Gate n
  read : ℕ → Numerators g.active
  acc : ∀ p, Accurate g.U (read p) p

def Slot.tape (s : Slot n) (p : ℕ) := record s.g (s.read p)

theorem streams (C : Circuit n) (t : ℕ → List Tape) (h : ∀ p, List.Forall₂ (Describes p) C (t p)) :
    ∃ D : List (Slot n), D.map Slot.g = C ∧ ∀ p, D.map (fun s => s.tape p) = t p := by
  induction C generalizing t with
  | nil =>
    refine ⟨[],rfl,fun p => ?_⟩
    have hh := h p
    generalize t p = x at hh ⊢
    cases hh
    rfl
  | cons g C ih =>
    have hf (p : ℕ) : ∃ a : Numerators g.active, Accurate g.U a p ∧
        record g a :: (t p).tail = t p ∧ List.Forall₂ (Describes p) C (t p).tail := by
      have hh := h p
      generalize t p = x at hh ⊢
      cases hh with
      | cons hg ht =>
        obtain ⟨a,ha,rfl⟩ := hg
        exact ⟨a,ha,rfl,ht⟩
    choose A ha hA ht using hf
    obtain ⟨L,hl,he⟩ := ih _ ht
    refine ⟨⟨g,A,ha⟩ :: L,by rw [List.map_cons,hl],fun p => ?_⟩
    rw [List.map_cons,he]
    exact hA p

def description (L : List (Slot n)) (p : ℕ) :=
  unsigned n ++ L.flatMap (fun s => s.tape p)

theorem input {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    (C : ∀ i, Circuit (width i)) (hu : Generation.Uniform params width C) :
    ∃ L : ∀ i, List (Slot (width i)), (∀ i, (L i).map Slot.g = C i) ∧
      Writes (charge params C) (query params) (fun t => description (L t.1) t.2) := by
  obtain ⟨out,hout,hs⟩ := (uniform_iff params C).mp hu
  have hf (i : ι) : ∃ l : List (Slot (width i)), l.map Slot.g = C i ∧
      ∀ p, out (i,p) = description l p := by
    have hh (p : ℕ) := hs (i,p)
    unfold describes at hh
    choose ts ht he using hh
    obtain ⟨l,hl,hp⟩ := streams (C i) ts ht
    refine ⟨l,hl,fun p => ?_⟩
    rw [he,← hp,description,List.flatMap_def]
  choose L hL h using hf
  have eq : out = fun t => description (L t.1) t.2 := funext fun t => h _ _
  exact ⟨L,hL,eq ▸ hout⟩

def Supplied (G : Alphabet) (Y : Access) : Prop :=
  ∀ k, ∀ U ∈ G k, ∀ hk, SKAccess.Printed hk U (Y k U)

theorem supply (hG : Good G) : ∃ Y : Access, Reliable G Y ∧ Supplied G Y := by
  obtain ⟨Y,hY⟩ := SKAccess.library hG
  exact ⟨Y,fun k U h => (hY k U h).1,fun k U h => (hY k U h).2⟩

end FourierSchur.SKInput

end
end

-- TM Net
section

/-! # Running local synthesis with a finite alphabet -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMNet
open Model Generation Library SKCompiler TMList TMLetter SKDictionary
variable {G : Alphabet} {n : ℕ}

abbrev W (G : Alphabet) (n : ℕ) := Rows (Letter G n)
abbrev Book (G : Alphabet) (n : ℕ) := Rows (W G n)

def out (w : W G n) : Circuit n := w.vals.map Letter.g
def view (t : Book G n) : Table n := t.vals.map out

theorem represent (c : Circuit n) (h : Allowed G c) : ∃ w : W G n, out w = c := by
  induction c with
  | nil => exact ⟨⟨[]⟩,rfl⟩
  | cons g c ih =>
    obtain ⟨w,hw⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨⟨g,h _ List.mem_cons_self⟩ :: w.vals⟩,congrArg (g :: ·) hw⟩

theorem book (D : Table n) (h : ∀ c ∈ D, Allowed G c) : ∃ T : Book G n, view T = D := by
  induction D with
  | nil => exact ⟨⟨[]⟩,rfl⟩
  | cons c D ih =>
    obtain ⟨w,hw⟩ := represent c (h _ List.mem_cons_self)
    obtain ⟨T,hT⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨w :: T.vals⟩,congrArg₂ List.cons hw hT⟩

def cat (c d : W G n) : W G n := ⟨c.vals ++ d.vals⟩

def inv (h : Closed G) (c : W G n) : W G n :=
  ⟨c.vals.reverse.map (TMLetter.dagger h)⟩

def comm (h : Closed G) (c d : W G n) : W G n :=
  cat (cat (cat (inv h d) (inv h c)) d) c

def join (D E : Book G n) : Book G n :=
  ⟨D.vals.flatMap fun c => E.vals.map fun d => cat c d⟩

def pairs (h : Closed G) (D : Book G n) : Book G n :=
  ⟨D.vals.flatMap fun c => D.vals.map fun d => comm h c d⟩

def words (h : Closed G) (D : Book G n) : ℕ → Book G n
  | 0 => ⟨[⟨[]⟩]⟩
  | j+1 => join (pairs h D) (words h D j)

theorem out_cat (c d : W G n) : out (cat c d) = out c ++ out d := List.map_append

theorem out_inv (h : Closed G) (c : W G n) : out (inv h c) = Model.dagger (out c) := by
  simp only [out,inv,Model.dagger,List.map_map,← List.map_reverse]
  rfl

theorem out_comm (h : Closed G) (c d : W G n) :
    out (comm h c d) = SpecialLibrary.circuitComm (out c) (out d) := by
  simp only [comm, out_cat,out_inv,SpecialLibrary.circuitComm]

theorem view_join (D E : Book G n) : view (join D E) = combine (view D) (view E) := by
  simp [view,join,combine,List.map_flatMap,List.flatMap_map,Function.comp_def,out_cat]

theorem view_pairs (h : Closed G) (D : Book G n) :
    view (pairs h D) = SKCandidates.pairs (view D) := by
  simp [view,pairs,SKCandidates.pairs,List.map_flatMap,List.flatMap_map,Function.comp_def,out_comm]

theorem view_words (h : Closed G) (D : Book G n) (j : ℕ) :
    view (words h D j) = SKCandidates.words (view D) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [words,view_join,view_pairs,ih,SKCandidates.words]

def check (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (c : W G n) :=
  decide (SKReadout.Close (M (out c) p) A t)

def find (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (D : Book G n) : W G n :=
  ((D.vals.filter (check M p t A))[0]?).getD ⟨[]⟩

theorem out_find (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (D : Book G n) :
    out (find M p t A D) = SKSelect.search M p t A (view D) := by
  rcases D with ⟨l⟩
  unfold find view SKSelect.search
  induction l with
  | nil => rfl
  | cons a l ih =>
    change out (((a :: l).filter (check M p t A))[0]?.getD ⟨[]⟩) = _
    rw [List.map_cons,SKSelect.pick]
    by_cases hh : check M p t A a
    · rw [List.filter_cons_of_pos hh]; unfold check at hh; rw [if_pos hh]; rfl
    · rw [List.filter_cons_of_neg hh]; unfold check at hh; rw [if_neg hh]; exact ih

def squeeze (M : SKSelect.Read n) (k : ℕ) (D : Book G n) : Book G n :=
  ⟨(Finset.univ : Finset (SKSelect.Address n)).toList.map
    fun a => find M (k+32) 3 (SKSelect.encode (M [] (k+32)) a) D⟩

theorem view_squeeze (M : SKSelect.Read n) (k : ℕ) (D : Book G n) :
    view (squeeze M k D) = SKSelect.compress M k (view D) := by
  simp only [view,squeeze,SKSelect.compress,List.map_map,Function.comp_def,out_find]

def improve (h : Closed G) (M : SKSelect.Read n) (k : ℕ) (D E F : Book G n) :=
  squeeze M k (words h (join D (join E F)) (2^n-1))

theorem view_improve (h : Closed G) (M : SKSelect.Read n) (k : ℕ) (D E F : Book G n) :
    view (improve h M k D E F) = SKRefine.make M k (view D) (view E) (view F) := by
  rw [improve,view_squeeze,view_words,view_join,view_join]
  rfl

end FourierSchur.TMNet

end
end

-- TM Pair
section

/-! # Binary square roots and the parameter coding of Theorem 1.1 -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.TMPair
open Computability EffectiveLibraryBits EffectiveLibraryBinary TMRequest
open Polynomial

abbrev State := ℕ × ℕ × ℕ

def step (s : State) : State :=
  let w := s.2.1 / 2
  let y := s.2.2 + w
  (s.1,w,if y*y ≤ s.1 then y else s.2.2)

theorem fast_step : Fast step := by
  have h : Fast (fun s : State => s) := fast_id
  have w := TMDiv.nat_div.comp (h.snd.fst.pair (fast_const 2))
  have y := nat_add.comp (h.snd.snd.pair w)
  have a := nat_le.comp ((nat_mul.comp (y.pair y)).pair h.fst)
  have f := h.fst.pair (w.pair (a.branch y h.snd.snd))
  simp only [decide_eq_true_eq] at f
  exact f

theorem bisection (n k a : ℕ) (hl : a ≤ Nat.sqrt n) (hh : Nat.sqrt n < a+2^k) :
    step^[k] (n,2^k,a) = (n,1,Nat.sqrt n) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hh
    rw [Function.iterate_zero_apply,pow_zero,show a = Nat.sqrt n by omega]
  | succ k ih =>
    rw [Function.iterate_succ_apply,step]
    simp only [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),← Nat.le_sqrt]
    rw [pow_succ] at hh
    split_ifs <;> apply ih <;> omega

theorem prefix_size (n j : ℕ) : size (step^[j] (n,2^size n,0)) ≤ 5*size n + 4 := by
  have hinv : (step^[j] (n,2^size n,0)).1 = n ∧
      (step^[j] (n,2^size n,0)).2.1 ≤ 2^size n ∧
      (step^[j] (n,2^size n,0)).2.2 ≤ Nat.sqrt n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hx,hw,ha⟩ := ih
      simp only [step,hx,← Nat.le_sqrt]
      exact ⟨trivial,(Nat.div_le_self _ _).trans hw,by split_ifs <;> assumption⟩
  generalize step^[j] (n,2^size n,0) = s at hinv ⊢
  rcases s with ⟨m,w,a⟩
  obtain ⟨hm,hw,ha⟩ := hinv
  change m = n at hm
  subst m
  have h₁ : size w ≤ size n + 1 :=
    size_bound _ _ (lt_of_le_of_lt hw (by
      rw [pow_succ]
      have : 0 < 2^size n := by positivity
      omega))
  have h₂ : size a ≤ size n := size_mono (le_trans ha (Nat.sqrt_le_self n))
  rw [size_pair,size_pair]
  omega

theorem nat_sqrt : Fast Nat.sqrt := by
  have h : Fast (fun n : ℕ => n) := fast_id
  have hi := h.pair ((TMMultiplyShift.power_nat.comp bits).pair (fast_const (0:ℕ)))
  have f := EffectiveLibraryBits.iterate bits hi fast_step (5*X+4) (by
    intro n j _
    simpa only [eval_add,eval_mul,eval_X,eval_ofNat,size_nat] using prefix_size n j)
  have hs (n : ℕ) : step^[(encodeNat n).length] (n,2^(encodeNat n).length,0)
      = (n,1,Nat.sqrt n) := by
    rw [← size_nat]
    apply bisection _ _ _ (Nat.zero_le _)
    rw [zero_add]
    exact (Nat.sqrt_le_self n).trans_lt (value_lt n)
  simp only [hs] at f
  exact f.snd.snd

theorem pair : Fast (fun s : ℕ × ℕ => Nat.pair s.1 s.2) := by
  have h : Fast (fun s : ℕ × ℕ => s) := fast_id
  have a := h.fst
  have b := h.snd
  have v := nat_add.comp ((nat_mul.comp (b.pair b)).pair a)
  have w := nat_add.comp ((nat_add.comp ((nat_mul.comp (a.pair a)).pair a)).pair b)
  have r := nat_lt.branch v w
  simp only [decide_eq_true_eq] at r
  exact r

theorem unpair : Fast Nat.unpair := by
  have h : Fast (fun n : ℕ => n) := fast_id
  have a := nat_sub.comp (h.pair (nat_mul.comp (nat_sqrt.pair nat_sqrt)))
  have r := (nat_lt.comp (a.pair nat_sqrt)).branch (a.pair nat_sqrt)
    (nat_sqrt.pair (nat_sub.comp (a.pair nat_sqrt)))
  simp only [decide_eq_true_eq] at r
  exact r

end FourierSchur.TMPair

end
end

-- TM List Range
section

/-! # Polynomial-time enumeration and evaluation on a unary range -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι : Type} {w k : ι → ℕ} {x aux : ι → Tape} {f : ι → ℕ → Tape}

theorem range_bound {m n : ℕ} (h : m ≤ n) :
    (store unary (List.range m)).length ≤ n * (2*n+1) := by
  apply le_trans (prefix_bound _ _ (2*n+1) ?_)
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ h
  · intro a ha
    have := List.mem_range.mp ha
    rw [pack_length,unary_length,List.length_nil]
    omega

theorem writes_range_unary (hk : Writes w x (fun i => unary (k i))) :
    Writes w x (fun i => store unary (List.range (k i))) := by
  obtain ⟨P,hP⟩ := hk.output_bound
  let r := fun (_ : ι) (j : ℕ) => store unary (List.range j)
  refine TMLoop.iterate hk r (hk.then_apply (Poly.const [])) ?_
  let J := {p : ι × ℕ // p.2 < k p.1}
  let y := fun j : J => r j.val.1 j.val.2
  have hy : Writes (fun j : J => w j.val.1) y y := by
    apply poly_id.apply (Q := P * (2*P+1))
    intro j
    simp only [eval_mul,eval_ofNat,eval_add,eval_one]
    have hx := hP j.val.1
    rw [unary_length] at hx
    exact range_bound ((Nat.le_of_lt j.property).trans hx)
  have hu := writes_length (e := unary) (xs := fun j : J => List.range j.val.2) hy
  simp only [List.length_range] at hu
  refine writes_congr (hy.append (writes_pack hu (hu.then_apply (Poly.const [])))) ?_
  intro j
  simp only [r,y,List.range_succ,store_append,store_cons]
  rfl

theorem writes_range (hk : Writes w x (fun i => unary (k i))) :
    Writes w x (fun i => seq ((List.range (k i)).map unary)) := by
  refine writes_congr (writes_range_unary hk) ?_
  intro i
  rw [seq,store_map]
  rfl

theorem fast_range :
    Fast (fun l : List Bool => Rows.mk ((List.range l.length).map (fun j => List.replicate j false))) := by
  refine writes_congr (writes_range_unary (count (fast_id (α := List Bool)))) ?_
  intro l
  change store unary (List.range l.length) =
    store code ((List.range l.length).map (fun j => List.replicate j false))
  rw [store_map]
  simp only [unary_code]
  rfl

theorem writes_flat_tabulate (ha : Writes w x aux) (hk : Writes w x (fun i => unary (k i)))
    (hf : Writes (fun t : {p : ι × ℕ // p.2 < k p.1} => w t.val.1)
      (fun t => pack (aux t.val.1) (unary t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (List.range (k i)).flatMap (f i)) := by
  let rows := fun i => List.range (k i)
  refine traverse (e := unary) (xs := rows) (f := f) ha (writes_range_unary hk) ?_
  exact hf.reindex (fun t : Items rows => ⟨t.val,List.mem_range.mp t.property⟩) X
    (by intro t; rw [eval_X])

theorem writes_tabulate (ha : Writes w x aux) (hk : Writes w x (fun i => unary (k i)))
    (hf : Writes (fun t : {p : ι × ℕ // p.2 < k p.1} => w t.val.1)
      (fun t => pack (aux t.val.1) (unary t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => seq ((List.range (k i)).map (f i))) := by
  refine writes_congr (writes_flat_tabulate (f := fun i j => pack (f i j) []) ha hk
    (writes_pack hf (hf.then_apply (Poly.const [])))) ?_
  exact fun i => (store_map id (f i) (List.range (k i))).symm

end FourierSchur.TMList

end
end

-- TM Transpose Range
section

/-! # Enumerating positions in polynomial time on a tagged list
Represent an index i by i false bits. The escaped representation of
0,1,…,m−1 then occupies exactly m² tape cells. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList Polynomial

def tick (i : ℕ) := List.replicate i false

theorem tick_length (i : ℕ) : (tick i).length = i := List.length_replicate

def positions (m : ℕ) : Rows (List Bool) := ⟨(List.range m).map tick⟩

def nextPos (r : Rows (List Bool)) : Rows (List Bool) := ⟨r.vals ++ [tick r.vals.length]⟩

theorem nextPos_fast : Fast nextPos := by
  have h := fast_id (α:=Rows (List Bool))
  exact fast_append.comp (h.pair (fast_singleton.comp fast_length))

theorem positions_succ (m : ℕ) : positions (m+1) = nextPos (positions m) := by
  simp [positions,nextPos,List.range_succ]

theorem positions_iterate (m : ℕ) : nextPos^[m] (positions 0) = positions m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,positions_succ]

theorem positions_size (m : ℕ) : size (positions m) = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [positions_succ,nextPos]
    change (store code _).length = _
    rw [store_append,List.length_append,store_cons,pack_length]
    change size (positions m) + (2*size (tick (positions m).vals.length)+1+0) = _
    rw [ih,size_list,tick_length]
    simp only [positions,List.length_map,List.length_range]
    ring

theorem positions_fast : Fast (fun v : List Bool => positions v.length) := by
  have h := EffectiveLibraryBits.iterate (fast_id (α:=List Bool))
    (fast_const (positions 0)) nextPos_fast (X*X) (by
      intro v j hj
      rw [positions_iterate,positions_size,eval_mul,eval_X,size_list]
      exact Nat.mul_le_mul hj hj)
  simpa only [positions_iterate] using h

end FourierSchur.TMTranspose

end
end

-- Twist Tree Comb
section

/-! # Lemma 6.3. Exposing adjacent siblings inside a prefix

A single rotation exposes the pair at the end of the relevant prefix.
The reversed dual word uses the inverse rotation. The suffix and the
opposite word only provide contexts, so they do not enlarge the support.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection TwistSites Finset

theorem last_pair {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
    [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool)
    (xs : List S) (x y : S) (hv : (half b (xs ++ [x,y])).Valid) :
    ∃ s X, Move d I h (half b (xs ++ [x,y])) s X ∧
      Sibling (if b then y else x) (if b then x else y) s := by
  cases b
  · rw [half_append] at hv ⊢
    change (((half false xs).node (.leaf x)).node (.leaf y)).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at hv
    obtain ⟨F,hf⟩ := exists_reassociate d hv.1.2.2 hv.2.2.2 I h
    exact ⟨_,F,.rotate hf,.right .here⟩
  · rw [half_append] at hv ⊢
    change (Site.node (.leaf y) (.node (.leaf x) (half true xs))).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_right] at hv
    obtain ⟨F,hf⟩ := exists_reassociate d hv.2.2.1 hv.2.1.2.2 I h
    exact ⟨_,star F,(Move.rotate hf).rev,.left .here⟩

theorem Motion.prefix {k d n : ℕ} {X : O k d} {h : ℝ} {b : Bool}
    (hm : Motion Prod.fst univ h (PrefixWords.positions k b n) X) :
    X ∈ PrefixWords.algebra b n := by
  induction hm with
  | one => exact one_mem _
  | atom hab _ hbd hs hf =>
    rw [union_subset_iff,union_subset_iff] at hs
    exact PrefixWords.phi hs.1.1 hs.1.2 hs.2 hab hbd hf
  | rev _ ih => exact PrefixWords.star_mem ih
  | mul _ _ ih jh => exact mul_mem ih jh

variable {k d : ℕ} {i j : Fin k}

theorem first_sites (k : ℕ) (b : Bool) (n : ℕ) :
    (half b ((word k b).take n)).support ⊆ PrefixWords.positions k b n := by
  intro x hx
  have hm : x ∈ (word k b).take n := by
    cases b <;> simpa [Site.support,half_leaves] using hx
  obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hm
  have hn := lt_of_lt_of_le hu (List.length_take_le _ _)
  simp [PrefixWords.positions,word,hn]

theorem word_take (b : Bool) (hij : i.val+1 = j.val) :
    (word k b).take (j.val+1) = (word k b).take i.val ++ [(b,i),(b,j)] := by
  have hv (r : Fin k) : r.val < (word k b).length := by simp [word]
  have he (r : Fin k) : (word k b)[r.val]'(hv r) = (b,r) := by simp [word]
  rw [List.take_succ_eq_append_getElem (hv j),he,← hij,
    List.take_succ_eq_append_getElem (hv i),he,List.append_assoc,List.singleton_append]

variable [Nonempty (Fin d)]

theorem half_sibling (h : ℝ) (b : Bool) (hij : i.val+1 = j.val) :
    ∃ (s : Site (Sites k)) (X : O k d),
      Move Prod.fst univ h (half b (word k b)) s X ∧
      Motion Prod.fst univ h (PrefixWords.positions k b (j.val+1)) X ∧
      Sibling (b,if b then j else i) (b,if b then i else j) s := by
  have hv := half_valid b ((word_nodup k b).sublist (List.take_sublist (j.val+1) _))
  have ht := hv
  rw [word_take b hij] at ht
  obtain ⟨s,X,hm,hs⟩ := last_pair Prod.fst (univ : Finset (Fin d)) h b _ _ _ ht
  rw [← word_take b hij] at hm
  have hp := (hm.motion hv).mono (first_sites k b (j.val+1))
  let ys := (word k b).drop (j.val+1)
  have hw := hm.arm b ys
  rw [← half_append,show (word k b).take (j.val+1) ++ ys = word k b from List.take_append_drop _ _] at hw
  refine ⟨_,X,hw,hp,?_⟩
  cases b <;> exact hs.arm _ _

theorem comb_sibling (h : ℝ) (b : Bool) (hij : i.val+1 = j.val) :
    ∃ (s : Site (Sites k)) (X : O k d),
      Move Prod.fst univ h (comb k) s X ∧
      Motion Prod.fst univ h (PrefixWords.positions k b (j.val+1)) X ∧
      Sibling (b,if b then j else i) (b,if b then i else j) s := by
  obtain ⟨s,X,hm,hp,hs⟩ := half_sibling (d:=d) h b hij
  cases b
  · exact ⟨_,X,hm.left _,hp,.left hs⟩
  · exact ⟨_,X,hm.right _,hp,.right hs⟩

end FourierSchur.TwistTree

end
end

-- Two Groups Ancestor
section

/-!
# Moving a sibling projector through the site tree

At a strict ancestor the two sites lie in one child and the ordinary
exchange commutes with each total matrix unit. On a disjoint subtree
the deformed exchange itself commutes with each local matrix unit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsAncestor
open Finset TwistTree TwistSites SiteConnection MixedConnection
open PrefixCoordinates TwoGroupsProjector

variable {k d : ℕ} {i j : Fin k} {b : Bool} {h : ℝ}
  {A B : Finset (Sites k)} {K : Finset (Fin d)} {W : O k d}

theorem ordinary (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    G 1 k d b i.val =
      omega (block Prod.fst {(b,i)}) (block Prod.fst {(b,j)}) univ := by
  have hn : i ≠ j := by intro e; subst j; omega
  have hh (r : Sites k) : block Prod.fst {r} = oriented (α:=Fin d) Prod.fst r := by
    funext u v; simp [block]
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  rw [hh,hh,PrefixWords.same_side d b hn,G_apply _ _ hij]
  simp [Hecke.diagonal]

theorem inner (hij : i.val+1 = j.val) (hi : (b,i) ∈ A) (hj : (b,j) ∈ A) (u v : Fin d) :
    Commute (G 1 k d b i.val) (block Prod.fst A u v) := by
  have hd : Disjoint ({(b,i)} : Finset (Sites k)) {(b,j)} := by
    have hn : i ≠ j := by intro e; subst j; omega
    simp [hn]
  have hs : {(b,i)} ∪ ({(b,j)} : Finset (Sites k)) ⊆ A :=
    union_subset (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
  have ht := (pole_total Prod.fst hd hs 1 (mem_univ u) (mem_univ v)).smul_left Complex.I
  rw [pole,Connection.residue,one_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at ht
  rw [ordinary d b hij]
  exact ht

theorem letter_far (t : ℝ) (hij : i.val+1 = j.val) {r : Sites k}
    (hi : (b,i) ≠ r) (hj : (b,j) ≠ r) (u v : Fin d) :
    Commute (G t k d b i.val) (letter r u v) := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  have he : Function.update (Hecke.exchange (b,i) (b,j) x) r v =
      Hecke.exchange (b,i) (b,j) (Function.update x r v) := by
    funext s
    by_cases hs : s = r
    · subst s
      simp [Hecke.exchange,Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
    have hm : Equiv.swap (b,i) (b,j) s ≠ r := by
      rw [← Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
      exact (Equiv.swap _ _).injective.ne hs
    simp [hs,Hecke.exchange,hm]
  have hx : Hecke.exchange (b,i) (b,j) x r = x r := by
    simp [Hecke.exchange,Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,G_apply _ _ hij,letter_apply,letter_apply,
    letter_apply,hx,he]
  by_cases h : x r = u <;> simp [h,G_apply t b hij,hi,hj]

theorem outer (t : ℝ) (hij : i.val+1 = j.val)
    (hi : (b,i) ∉ A) (hj : (b,j) ∉ A) (u v : Fin d) :
    Commute (G t k d b i.val) (block Prod.fst A u v) := by
  unfold block
  refine Commute.sum_right _ _ _ fun r hr => ?_
  have hh := letter_far (d:=d) t hij (show (b,i) ≠ r from fun e => hi (e.symm ▸ hr))
    (show (b,j) ≠ r from fun e => hj (e.symm ▸ hr))
  rw [oriented]
  split
  · exact (hh v u).neg_right
  · exact hh u v

theorem shift_commute {R : O k d} {t : ℝ} {u : ℕ}
    (hg : Commute (G t k d b u) R) : Commute (shift t k d b u) R :=
  hg.add_left ((Commute.one_left _).smul_left _)

theorem ancestor {t : TwistTree.Tree K} (hab : Disjoint A B)
    (hw : Product Prod.fst A B h t W) (hij : i.val+1 = j.val)
    (ha : ((b,i) ∈ A ↔ (b,j) ∈ A)) (hb : ((b,i) ∈ B ↔ (b,j) ∈ B)) :
    Commute (shift 1 k d b i.val) W := by
  have hc (E : Finset (Sites k)) (hh : (b,i) ∈ E ↔ (b,j) ∈ E) (u v : Fin d) :
      Commute (G 1 k d b i.val) (block Prod.fst E u v) := by
    by_cases h : (b,i) ∈ E
    · exact inner hij h (hh.mp h) u v
    · exact outer 1 hij h (mt hh.mpr h) u v
  refine shift_commute (Commute.symm (lift_left hw fun _ hW => C_invariant hab hW ?_))
  intro u _ v _
  exact ((hc A ha u v).mul_right (hc B hb v u)).symm

theorem outside {t : TwistTree.Tree K} (hab : Disjoint A B)
    (hw : Product Prod.fst A B h t W) (q : ℝ) (hij : i.val+1 = j.val)
    (hi : (b,i) ∉ A ∪ B) (hj : (b,j) ∉ A ∪ B) :
    Commute (shift q k d b i.val) W := by
  refine shift_commute (Commute.symm (lift_left hw fun _ hW => C_invariant hab hW ?_))
  intro u _ v _
  rw [mem_union,not_or] at hi hj
  exact ((outer q hij hi.1 hj.1 u v).mul_right (outer q hij hi.2 hj.2 v u)).symm

variable [Nonempty (Fin d)]

theorem aside (t : TwistTree.Tree K) (h : ℝ) (q : ℝ) (hij : i.val+1 = j.val)
    {s : Site (Sites k)} (hs : s.Valid) (hi : (b,i) ∉ s.support) (hj : (b,j) ∉ s.support) :
    Commute (shift q k d b i.val) (eval Prod.fst h t s) := by
  induction s with
  | empty | leaf =>
    rw [eval]
    exact Commute.one_right _
  | node l r hl hr =>
    rw [Site.support_node] at hi hj
    rw [Site.valid_node] at hs
    rw [eval]
    refine Commute.mul_right (Commute.mul_right ?_ ?_)
      (outside hs.2.2 (cut_product _ _ _ hs.2.2) q hij hi hj)
    · exact hr hs.2.1 (mt (mem_union_right _) hi) (mt (mem_union_right _) hj)
    · exact hl hs.1 (mt (mem_union_left _) hi) (mt (mem_union_left _) hj)

end FourierSchur.TwoGroupsAncestor

end
end
