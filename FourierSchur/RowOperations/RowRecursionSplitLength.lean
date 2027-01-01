import FourierSchur.RowOperations.RowCutBound
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Encodings.RectCorner
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.SchurTransform.Padding
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.RowOperations.LastRow
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Hecke.InitialState

-- Row Recursion Split Length
section

/-! The residual length is recovered from the positive compact digits.
No promise on the relation between the two tableau clocks is used. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute AlphabetMask BitCircuit RoutingCircuit LabelRankBits
variable {M r d k m : ℕ}

def readPrice (M : ℕ) := 2 + M*(4*size M+7+2+Nat.clog 2 (M+1)*3)

theorem read_length {X : Type} {x : X → Reg M} {l : X → Fin (M+1)}
    (h : ∀ z i, (0 < x z i) ↔ i.val < (l z).val) :
    From x l (readPrice M) := by
  let f (q : ℕ) (z : X) : Fin (M+1) := ⟨min q (l z).val, by omega⟩
  have aux (q : ℕ) (hq : q ≤ M) :
      From x (f q) (2+q*(4*size M+7+2+Nat.clog 2 (M+1)*3)) := by
    induction q with
    | zero =>
      have he : f 0 = fun _ => (0 : Fin (M+1)) := by funext z; exact Fin.ext (Nat.zero_min _)
      rw [he,Nat.zero_mul]
      exact const x 0
    | succ q ih =>
      let i : Fin M := ⟨q,by omega⟩
      let j : Fin (M+1) := ⟨q+1,by omega⟩
      have test := (((From.self x).get i).pair (const x (0 : Digit M))).map
        (show HasCost _ _ from fin_compare (2*M+1))
      have g := (test.pair ((const x j).pair (ih (by omega)))).map (RoutingCircuit.select _)
      have he : f (q+1) = fun z => if decide (0 < x z i) then j else f q z := by
        funext z
        simp only [decide_eq_true_eq,h,i]
        split <;> apply Fin.ext <;> simp only [f,j] <;> omega
      rw [he,Nat.succ_mul q (4*size M+7+2+Nat.clog 2 (M+1)*3)]
      refine g.weaken ?_
      rw [show width (Fin (M+1)) = Nat.clog 2 (M+1) from rfl]
      unfold size
      omega
  have eq : f M = l := by
    funext z
    exact Fin.ext (min_eq_right (Nat.le_of_lt_succ (l z).isLt))
  exact eq ▸ aux M le_rfl

abbrev Input (M r d : ℕ) := Σ k : Fin (M+1), Packed k.val r d
variable (z : Input M r d)

def first (z : Input M r d) := merge (low r d) z.2

def original (z : Input M r d) := whole M z.2.2.1 z.2.2.2

def retained (z : Input M r d) := marks M d z.2.2.1

def small (z : Input M r d) := compact M z.2.2.2

def residualLength (z : Input M r d) : Fin (M+1) :=
  ⟨z.2.1.val,by have := z.2.1.isLt; omega⟩

theorem small_pos (hd : d ≤ 2*M) (j : Fin M) :
    0 < small z j ↔ j.val < (residualLength z).val := by
  change 0 < compact M z.2.2.2 j ↔ j.val < z.2.1.val
  unfold compact encoded
  split
  · next hj =>
    rw [Fin.lt_def,Fin.val_zero,digit_val]
    · exact iff_of_true (by omega) hj
    · exact (z.2.2.2 ⟨j.val,hj⟩).isLt.trans_le hd
  · next hj => simp [hj]

theorem assemble (hM : 0 < M) (hd : r+d ≤ 2*M) :
    From (fun z : Input M r d => (small z,retained z)) original (charge M) :=
  AppendRoute.forward hM (fun z => aligned z.2.2.1 z.2.2.2
    (Nat.le_of_lt_succ z.1.isLt) hd)

theorem separate (hM : 0 < M) (hd : r+d ≤ 2*M) :
    From (original (M:=M) (r:=r) (d:=d))
      (fun z => (retained z,(residualLength z,small z)))
        (charge M + ((charge M + readPrice M) + charge M)) := by
  have h (z : Input M r d) : Aligned (digit M d) (small z) (retained z) (original z) :=
    aligned _ _ (Nat.le_of_lt_succ z.1.isLt) hd
  have l : From (small (M:=M) (r:=r) (d:=d)) residualLength (readPrice M) :=
    read_length (fun z => small_pos z (by omega))
  have u := backward_hi hM h
  exact (backward_lo hM h).pair ((u.trans l).pair u)

end FourierSchur.RowRecursionSplit

end
end

-- Init Bill
section

/-! # Algorithm 5.3. Linear capacity times a polynomial in the register width -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InitBill
open BitCircuit InitLayout InitPacking InitUniform InitArray
open InitSuffix (Rows)
open GateBounds (bits)
open Tableaux (Word)
open FisherParallel (Raw)

variable {M d b : ℕ}

def base (M b : ℕ) := M*(b+1)

theorem bits_le (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    bits (d+M) ≤ b ∧ w d ≤ b ∧ bits (M+1) ≤ b ∧ bits M ≤ b ∧ m b ≤ 16*b+1 := by
  refine ⟨Nat.clog_le_of_le_pow hb,Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=16*b+1)).le⟩

theorem list_width (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Data M) ≤ 3 * base M b := by
  have h := (bits_le hd hb).2.2.1
  have h1 : bits (M+1) ≤ base M b :=
    h.trans ((show b ≤ b+1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have h2 := (CosetFrame.source_width M).trans (Nat.mul_le_mul_left _ (h.trans (show b ≤ b+1 by omega)))
  change bits (M+1) + CosetCode.m M ≤ _
  rw [Nat.mul_assoc] at h2
  unfold base at *
  omega

theorem times {c x : ℕ} (M : ℕ) (h : x ≤ c*(b+1)) :
    M*x ≤ c*base M b := by
  rw [base,Nat.mul_left_comm c M]
  exact Nat.mul_le_mul_left M h

theorem carrier (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Carrier M d b) ≤ 24 * base M b := by
  obtain ⟨_,hw,_,_,hu⟩ := bits_le hd hb
  have h := times (c:=21) M (show w d+w d+w d+m b ≤ 21*(b+1) by omega)
  have hh := list_width hm hd hb
  rw [width_product,width_function,Fintype.card_fin]
  change width (Data M) + M*(w d+w d+w d+m b) ≤ _
  omega

theorem values (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Values M d) ≤ 4 * base M b := by
  have h := (bits_le hd hb).2.1
  have hh := list_width hm hd hb
  rw [width_product,width_function,Fintype.card_fin,SortedJoin.width_word]
  have := Nat.mul_le_mul_left M (h.trans (show b ≤ b+1 by omega))
  unfold base at *
  omega

theorem array (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitArray.cost M d b ≤ 5000 * base M b := by
  have hc := carrier hm hd hb
  have hv := values hm hd hb
  obtain ⟨_,hw,hs,_,_⟩ := bits_le hd hb
  have := times (c:=20) M (show lineCost M d ≤ 20*(b+1) by unfold lineCost; omega)
  unfold InitArray.cost
  omega

theorem row_width {e : ℕ} (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b)
    (he : bits e ≤ b) :
    width (Rows M e) ≤ 4 * base M b := by
  have h := list_width hm hd hb
  have := Nat.mul_le_mul_left M (he.trans (show b ≤ b+1 by omega))
  rw [width_product,width_function,Fintype.card_fin]
  change width (Data M) + M*bits e ≤ _
  unfold base at *
  omega

theorem suffix (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitSuffix.cost M d ≤ 5000 * base M b := by
  obtain ⟨hs,hw,hu,_,_⟩ := bits_le hd hb
  have hpow : bits (2^w d) ≤ b := (Nat.clog_pow 2 _ (by decide)).le.trans hw
  have h1 := row_width hm hd hb hs
  have h2 := row_width hm hd hb hpow
  have hh {e : ℕ} (he : bits e ≤ b) :=
    times (c:=10) M (show SchurFront.recordCost M (bits e) ≤ 10*(b+1) by
      unfold SchurFront.recordCost; omega)
  have h3 := hh hs
  have h4 := hh hpow
  unfold InitSuffix.cost
  omega

theorem words (M d : ℕ) :
    width (Output M d) = width (Data M) + 2*(M*bits (d+M)) + 1 := by
  simp only [Output,Tail,Data,width_product]
  have hw : width (Word M (d+M)) = M*bits (d+M) := by
    rw [width_function,Fintype.card_fin]
    rfl
  rw [hw]
  have h : width Bool = 1 := rfl
  omega

theorem cost_sort (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    CosetCode.sortCost M (d+M) ≤ 2000000 * M * (b+1)^3 := by
  obtain ⟨hs,_,_,hm,_⟩ := bits_le hd hb
  change 1000000*M*(bits (d+M)+bits M+1)*(bits M+1)^2 ≤ _
  calc
    _ ≤ 1000000*M*(2*(b+1))*(b+1)^2 := by
      gcongr
      omega
    _ = _ := by ring

theorem raise (M b : ℕ) : base M b ≤ M * (b+1)^3 :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem scatter (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitScatter.cost M d ≤ 10^11 * M * (b+1)^3 := by
  have h1 := InitRoute.bounded hm (show 2 ≤ d+M by omega)
  have h2 := cost_sort hd hb
  have h3 := list_width hm hd hb
  have h4 : width (Wide M d) ≤ 4 * base M b := row_width hm hd hb (bits_le hd hb).1
  have h5 : M*bits (d+M) ≤ base M b :=
    Nat.mul_le_mul_left _ ((bits_le hd hb).1.trans (show b ≤ b+1 by omega))
  have h6 : 1 ≤ base M b := by unfold base; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h7 := raise M b
  unfold InitScatter.cost
  rw [words,Nat.mul_assoc (10^11)]
  rw [Nat.mul_assoc 2000000] at h2
  omega

end FourierSchur.InitBill

end
end

-- Tensor Call Hamiltonian
section

/-! # Algorithm 8.1. Retained dyadic Hamiltonians and the physical tensor target -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TensorCall
open Model BitCircuit
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open SchurFront (variableSource)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {l a p d : ℕ} {B δ : ℝ}

/-- Arbitrary joint amplitudes for the matrix, length and word.
Only supported matrices are required to satisfy the Hamiltonian promise. -/
abbrev Input (l a p d : ℕ) :=
  {x : Block a p → Raw l a //
    (∑ h, ∑ k, ∑ y, ‖x h k y‖^2 = 1) ∧
    ∀ h, x h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1}

def exactInput (ha : 2 ≤ a) (x : Input l a p d) := physical ha code x.val

def exactOutput (ha : 2 ≤ a) (x : Input l a p d) :=
  physical ha code (transform (target d) x.val)

def states [NeZero a] (x : Input l a p d) :
    Joint l a (Block a p) (ShearGates.Hamiltonian d) where
  U := target d
  x := x.val
  norm := x.property.1
  promise h hh := ⟨(x.property.2 h hh).1,(x.property.2 h hh).2,rfl⟩
  unitary h hh := promised_unitary (d:=d) (h:=h)
    ⟨(x.property.2 h hh).1,(x.property.2 h hh).2,rfl⟩

theorem exact_norm (ha : 2 ≤ a) (x : Input l a p d) :
    ‖exactInput ha x‖ = 1 ∧ ‖exactOutput ha x‖ = 1 := by
  let : NeZero a := ⟨by omega⟩
  exact normal ha code Encoding.inj (states x)

theorem hamiltonian (ha : 2 ≤ a)
    (h : RoutedBoth
      (fun w : Sample l a p d => controlled code (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled code (variableSource ha ∘ w.dst) w.weight) B δ) :
    RoutedBoth (fun x : Input l a p d => exactInput ha x)
      (fun x => exactOutput ha x) B δ := by
  let : NeZero a := ⟨by omega⟩
  obtain ⟨N,hx,hy,c,hc,he⟩ := arbitrary ha code h
  exact ⟨N,hx,hy,c,hc,fun x => he (states x)⟩

end FourierSchur.TensorCall

end
end

-- Tensor Call State Bridge
section

/-! # Figure 4. The occupation register with and without an external control -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler BitCircuit Control
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorAction (compress active)
open SchurFront (VariableInput)
open scoped Classical ShearGatesPhysical

variable {l a p d : ℕ} [NeZero l] {B C δ ε : ℝ}

def counts (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ u : ↥(cutoff a l),
    compress (fits t.val) (active ha t) (block x t.val) u •
      ket (join (code (header t.val)) (code (TensorShear.label u)))

theorem encode_state (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a) :
    TensorShear.encode (state ha μ x) = controlled code (counts ha ∘ x) μ := by
  simp only [TensorShear.encode,state_apply,PiLp.smul_apply,smul_eq_mul,
    controlled,Function.comp_apply,counts,map_sum,map_smul,Finset.smul_sum,smul_smul,
    ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem middle (d p : ℕ) (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : Routed (encoded (l:=l) ha) (counts ha) B δ)
    (mid : RoutedBoth
      (fun w : Sample l a p d => TensorShear.encode (state ha w.weight w.src))
      (fun w => TensorShear.encode (state ha w.weight w.dst)) C ε) :
    Routed
      (fun w : Sample l a p d => controlled code (encoded ha ∘ w.src) w.weight)
      (fun w => controlled code (encoded ha ∘ w.dst) w.weight)
      (2*B+C) (2*δ+ε) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := controlled_circuit (fun i : Block a p => code i)
    Encoding.inj _ _ hδ h.both
  have hf (x : Block a p → VariableInput l a) (μ : Block a p → ℂ)
      (hμ : ∑ i, ‖μ i‖^2 = 1) :
      ‖run c (ReachPad hx (controlled code (encoded ha ∘ x) μ)) -
        ReachPad hy (TensorShear.encode (state ha μ x))‖ ≤ δ := by
    rw [encode_state]
    exact he x μ hμ
  have hs : Routed
      (fun w : Sample l a p d => TensorShear.encode (state ha w.weight w.src))
      (fun w => TensorShear.encode (state ha w.weight w.dst)) C ε := by
    obtain ⟨M,hu,hv,q,hq,h⟩ := mid
    exact ⟨M,hu,hv,q,hq,fun w => (h w).1⟩
  obtain ⟨M,hu,hv,q,hq,hq'⟩ := sandwich c hx hy
    (fun w : Sample l a p d => controlled code (encoded ha ∘ w.src) w.weight)
    (fun w => controlled code (encoded ha ∘ w.dst) w.weight)
    _ _ hc (fun w => hf w.src w.weight w.norm) (fun w => hf w.dst w.weight w.norm) hs
  exact ⟨M,hu,hv,q,hq,fun w => (hq' w).1⟩

end FourierSchur.TensorCall

end
end

-- Tensor Match
section

/-! # Lemma 3.3. Equality of the physically compressed amplitudes
This calculation uses both row shuffles including the padding row.
Only the active rows contribute to the shear occupation vector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorMatch
open TensorBundle (row val put)
open TensorPad (T Pairs tag pad f)
open TensorAction (tagcount)
open TensorCall (rows fits block)
open ShearEndAction (cutoff)
open SchurFront (VariableInput)
open scoped Classical ComplexConjugate
variable {l a : ℕ} [NeZero a] {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem support (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0) :
    ∃ z, pairs ha t z = μ := by
  obtain ⟨z,hz⟩ := TensorPad.support_word ha x t μ hμ
  have hr := TensorPad.support_row ha x t μ hμ
  have h := TensorBundle.put_split μ.val
  rw [hr,hz] at h
  exact ⟨z,by rw [pairs,h,Coset.sort_id]⟩

theorem injective (ha : 2 ≤ a) (x y : VariableInput l a) (t : T l a) (μ ν : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0)
    (hν : TensorFiber.compress row val (tag ha t) (f y t) ν ≠ 0)
    (h : occupation ha t μ = occupation ha t ν) : μ = ν := by
  obtain ⟨z,rfl⟩ := support ha x t μ hμ
  obtain ⟨w,rfl⟩ := support ha y t ν hν
  rw [occupation_pairs,occupation_pairs] at h
  exact (pairs_iff ha t z w).mpr h

theorem weight (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    TensorAction.weight (fits t.val) (TensorAction.active ha t) z =
      ∏ i : Fin a, (Real.sqrt (Nat.multinomial Finset.univ
        (TensorFactor.cnt (tag ha t) (pad t z) i.castSucc)) : ℂ) := by
  unfold TensorAction.weight
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : (fun j => (tagcount (fits t.val) (TensorAction.active ha t) z).val (Sum.inl (i,j))) =
      TensorFactor.cnt (tag ha t) (pad t z) i.castSucc :=
    funext (TensorAction.count_pad ha t z i)
  rw [he]

theorem sum_eq (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (H : ↥(cutoff a l) → E) :
    (∑ μ : Pairs l a, TensorFiber.compress row val (tag ha t) (f x t) μ •
      H (occupation ha t μ)) =
      ∑ u, TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u • H u := by
  rw [TensorFactor.sum_compress ha x t (fun μ => H (occupation ha t μ)),
    TensorAction.sum_compress]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight]
  exact congrArg (fun u => (block x t.val z / ∏ i : Fin a, (Real.sqrt (Nat.multinomial Finset.univ
    (TensorFactor.cnt (tag ha t) (pad t z) i.castSucc)) : ℂ)) • H u) (occupation_pairs ha t z)

theorem sum_labels (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (H : LinearOccupationParallel.Labels (a*a) → E) :
    (∑ μ : Pairs l a, TensorFiber.compress row val (tag ha t) (f x t) μ •
      H (TensorRows.flat (TensorRows.counts (t.val.1,rows ha t.val,val ∘ μ.val)))) =
      ∑ u, TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u •
        H (TensorShear.label u) := by
  simp only [labels]
  exact sum_eq ha x t (fun u => H (TensorShear.label u))

theorem coeff (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (u : ↥(cutoff a l)) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u =
      ∑ μ : Pairs l a, if occupation ha t μ = u then
        TensorFiber.compress row val (tag ha t) (f x t) μ else 0 := by
  simpa only [smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using
      (sum_eq ha x t (fun v => if v = u then (1:ℂ) else 0)).symm

theorem exact_pair (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (tagcount (fits t.val) (TensorAction.active ha t) z) =
      TensorFiber.compress row val (tag ha t) (f x t) (pairs ha t z) := by
  rw [coeff,Finset.sum_eq_single_of_mem (pairs ha t z) (Finset.mem_univ _)]
  · exact if_pos (occupation_pairs ha t z)
  intro μ _ hne
  split
  · rename_i he
    by_contra hμ
    obtain ⟨w,rfl⟩ := support ha x t μ hμ
    rw [occupation_pairs] at he
    exact hne ((pairs_iff ha t w z).mpr he)
  · rfl

theorem exact_value (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (tagcount (fits t.val) (TensorAction.active ha t) z) =
      TensorAction.weight (fits t.val) (TensorAction.active ha t) z * block x t.val z := by
  rw [exact_pair,pairs,TensorFactor.padded,weight]

theorem matched (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (occupation ha t μ) = TensorFiber.compress row val (tag ha t) (f x t) μ := by
  obtain ⟨z,rfl⟩ := support ha x t μ hμ
  rw [occupation_pairs]
  exact exact_pair ha x t z

theorem norm_pad (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    ‖TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)‖^2 =
      ∑ y, ‖f x t y‖^2 := by
  let v := TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
  have he := sum_eq ha x t (fun u => conj (v u))
  rw [← TensorBundle.mass (TensorPad.fixed ha x t),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
  refine he.symm.trans ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : TensorFiber.compress row val (tag ha t) (f x t) μ = 0
  · rw [h,zero_smul,zero_mul]
  · rw [smul_eq_mul,show v (occupation ha t μ) = _ from matched ha x t μ h]

theorem norm (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    ‖TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)‖^2 =
      ∑ z, ‖block x t.val z‖^2 := by
  rw [norm_pad]
  symm
  apply Fintype.sum_of_injective (pad t) (TensorPad.pad_injective t)
  · intro y hy
    rw [TensorPad.f_off _ _ _ hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · intro z
    rw [TensorPad.f_pad]

end FourierSchur.TensorMatch

end
end

-- Tensor Shear
section

/-! # Lemma 3.3. One coherent Hamiltonian circuit between the two count registers

The tableau wire is an orthogonal reference. The shear acts on all
tableaux at once and does not need to query the shape. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control BitCircuit
open TensorCall (Header)
open TensorPad (T)
open GridFlagAux (turn)
open ShearEndJoint (State operator Realizes)
open ShearGatesTensor (Joint)
open ShearGatesDecode (lift)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearEndEncoder (threshold)
open ShearEndBudget (bound)

variable {a l p κ m : ℕ} [NeZero l] {τ K B ε : ℝ}

theorem norm_encode (ha : 2 ≤ a) (hl : l ≤ a^2) (v : State (T l a) a p l) :
    ‖encode v‖ = ‖v‖ := by
  obtain ⟨M,hx,hy,_,_,c,_,he⟩ := route (p:=p) 0 0 0 (forward ha hl) (backward ha hl)
  have h : run c (ReachPad hx (encode v)) = ReachPad hy (embed (ShearEndJoint.encode 0 0 0 v)) := he v
  rw [← (ReachPad hx).norm_map,← (run c).norm_map,h,LinearIsometry.norm_map,
    embed_norm,ShearEndJoint.encode_norm (by omega) hl]

theorem controlled {X : Type} (c : Circuit m) (hc : (c.length:ℝ) ≤ B)
    (x y : X → Joint (T l a) m) (h : ∀ i, ‖lift c (x i) - y i‖ ≤ ε) :
    Routed (fun i => embed (x i)) (fun i => embed (y i)) B ε := by
  refine ⟨_,le_rfl,le_rfl,place (turn (flat (width (Header l)) m)) c,
    by rw [place_length]; exact hc,fun i => ?_⟩
  simp only [ReachPad_self,embed_run,← embed_sub,embed_norm]
  exact h i

theorem convert (hτ : Rank.omega < τ) (ha : 2 ≤ a) (hl : l ≤ a^2)
    {P : Block a p → Mat a → Prop} (h : Realizes κ l P (bound K τ a p κ) ε)
    (X : Type) (U : X → Block a p → Mat a) (x : X → State (T l a) a p l)
    (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i r z, x i r z ≠ 0 → P z (U i z)) :
    RoutedBoth (fun i => encode (x i)) (fun i => encode (operator (U i) (x i)))
      (bound (12000 + 13*K) τ a p κ) ε := by
  obtain ⟨t,b,hw,c,hc,_,hs⟩ := h
  let y := fun i => operator (U i) (x i)
  let E := fun v : State (T l a) a p l => ShearEndJoint.encode κ t b v
  have hi := controlled c hc (fun i => E (x i)) (fun i => E (y i))
    (fun i => (hs (U i) (T l a) (x i) (hx i) (hp i)).2.2.1)
  have hr := route (p:=p) κ t b (forward ha hl) (backward ha hl)
  have ht := ((hr.reindex x).close.routed.trans hi).trans (hr.symm.reindex y).close.routed
  exact (ht.mono (gate_bound ha hl hτ hw) (by simp)).both

theorem implementation (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l a p κ d : ℕ) [NeZero l] (A c L : ℝ),
      2 ≤ a → 1 ≤ p → l ≤ a^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
      (a:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
      ∀ (X : Type) (U : X → Block a p → Mat a) (x : X → State (T l a) a p l),
        (∀ i, ‖x i‖ = 1) →
        (∀ i r h, x i r h ≠ 0 → ShearGates.Hamiltonian d h (U i h)) →
        RoutedBoth (fun i => encode (x i)) (fun i => encode (operator (U i) (x i)))
          (bound K τ a p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := ShearEndJoint.lemma_E_3 hτ
  refine ⟨12000 + 13*K,by positivity,?_⟩
  intro l a p κ d _ A c L ha hp hl hd hA hL hn hk
  exact convert hτ ha hl (h a p l κ d A c L (by omega) hp hl hd hA hL hn hk)

end FourierSchur.TensorShear

end
end

-- Interaction Layer Share
section

/-! One physical list of query slots, with an external length register.
Tagging is linear, and does not require a product state. A zero-length
component executes the same list, with both masks empty at every slot. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
open SchurControl (store)
open SmallCycleControl (off off_injective)
open InteractionLayerLayout (zero_pair idle_ideal)

variable {n t p D K j M : ℕ} {J X : Type} [Fintype J] {τ : J → Bits t}
  {l : List (ℕ × ℕ)} {x y : X → J → Space n}

theorem channel (τ : J → Bits t) (x : J → Space n) (z : Bits t) :
    split (turn (flat t n)) (store τ x) z = ∑ k, if z = τ k then x k else 0 := by
  rw [store,map_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,slot_block]

theorem step (hτ : Function.Injective τ)
    (h : Step p K j D (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Step p K j D (fun i => store τ (x i)) (fun i => store τ (y i)) := by
  obtain ⟨a,e,he⟩ := h
  refine ⟨a+t,nest (turn (flat t n)) e,?_⟩
  intro i s
  obtain ⟨z,u,rfl⟩ := GridFlagAux.pack_surj (flat a t) s
  rw [split_nest,split_nest,channel,channel]
  by_cases hz : z ∈ Set.range τ
  · obtain ⟨k,rfl⟩ := hz
    simp only [hτ.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact he (i,k) u
  · have hne (k : J) : z ≠ τ k := fun h => hz ⟨k,h.symm⟩
    simp only [hne,if_false,Finset.sum_const_zero,map_zero,PiLp.zero_apply]
    exact zero_pair _ _ _ _

theorem schedule (hτ : Function.Injective τ)
    (h : Schedule p D l (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Schedule p D l (fun i => store τ (x i)) (fun i => store τ (y i)) := by
  induction l generalizing x with
  | nil =>
    have e : x = y := by
      funext i k
      exact congrFun (show (fun z : X × J => x z.1 z.2) = fun z => y z.1 z.2 from h) (i,k)
    subst x
    rfl
  | cons q l ih =>
    obtain ⟨z,hz,ht⟩ := h
    let m : X → J → Space n := fun i k => z (i,k)
    exact ⟨_,step (x:=x) (y:=m) hτ hz,ih (x:=m) ht⟩

theorem blank (e : Model.Layout n (wiresCount p K j) t) (D : ℕ) (hj : 0 < j)
    (a : ℂ) (z : Bits t) :
    idealStep p K j D (split e (a • ket (zeros n)) z) (split e (a • ket (zeros n)) z) := by
  rw [← GridFlagAux.pack_zero e,map_smul,PiLp.smul_apply,GridFlagAux.split_ket]
  split
  · exact idle_ideal _ _ _ hj a
  · rw [smul_zero]
    exact zero_pair _ _ _ _

abbrev Positive (M : ℕ) := {k : Fin (M+1) // 0 < k.val}

def insert (a : X → ℂ) (u : X × Positive M → Space n) (z : X × Fin (M+1)) :=
  if h : 0 < z.2.val then u (z.1,⟨z.2,h⟩) else a z.1 • ket (zeros n)

theorem fill_step {u v : X × Positive M → Space n} (a : X → ℂ)
    (hj : 0 < j) (h : Step p K j D u v) :
    Step p K j D (insert a u) (insert a v) := by
  obtain ⟨t,e,he⟩ := h
  refine ⟨t,e,?_⟩
  intro z s
  by_cases h : 0 < z.2.val
  · rw [insert,insert,dif_pos h,dif_pos h]
    exact he _ s
  · rw [insert,insert,dif_neg h,dif_neg h]
    exact blank _ _ hj _ _

theorem fill {u v : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ q ∈ l, 0 < q.2) (h : Schedule p D l u v) :
    Schedule p D l (insert a u) (insert a v) := by
  induction l generalizing u with
  | nil =>
    change u = v at h
    subst u
    rfl
  | cons q l ih =>
    obtain ⟨z,hz,ht⟩ := h
    exact ⟨_,fill_step a (hj q List.mem_cons_self) hz,
      ih (fun r hr => hj r (List.mem_cons_of_mem _ hr)) ht⟩

def restrict (x : X → Fin (M+1) → Space n) (z : X × Positive M) := x z.1 z.2.val

theorem recover {x : X → Fin (M+1) → Space n} {a : X → ℂ}
    (h : ∀ i, x i 0 = a i • ket (zeros n)) :
    insert a (restrict x) = fun z => x z.1 z.2 := by
  funext z
  by_cases ht : 0 < z.2.val
  · rw [insert,dif_pos ht,restrict]
  · rw [insert,dif_neg ht,show z.2 = 0 from Fin.ext (Nat.eq_zero_of_not_pos ht),h]

theorem automatic_zero {x y : X → Fin (M+1) → Space n} (a : X → ℂ)
    (hx : ∀ i, x i 0 = a i • ket (zeros n)) (hy : ∀ i, y i 0 = a i • ket (zeros n))
    (hj : ∀ q ∈ l, 0 < q.2)
    (h : Schedule p D l (restrict x) (restrict y)) :
    Schedule p D l (fun i => store off (x i)) (fun i => store off (y i)) := by
  have hs := fill a hj h
  rw [recover hx,recover hy] at hs
  exact schedule (x:=x) (y:=y) (off_injective M) hs

end FourierSchur.InteractionLayerShare

end
end

-- Query Segments Physical
section

/-!
# The Proposition 7.1 query reduction for an entire regularized layer

Every retained branch runs the same generator list. Only the time registers
vary. The remaining layout obligations concern one physical pulse at a time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open QueryPulse QuerySegments QueryPhysical Model Duhamel ElementaryFixed

variable {J X E U : Type} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {q n L p m r g : ℕ} {A Z : ℝ} {Y : Fin q → End E} (F : Flow Y)
  (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

omit [Nonempty J] in
theorem table (T : J → U →L[ℂ] U)
    (hc : ∀ j, Compiled e F L p m r g A Z (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L p m r A Z),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p m r A Z) ∧
        (z j).length ≤ L^lengthExponent p m r A Z ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ v : J → E, ‖input e P (apply F z v) - pack P (fun j => T j (e (v j)))‖ ≤
         2 * Real.exp (-A*L) * ‖input e P v‖ := by
  unfold Compiled at hc
  choose w hw using hc
  let k := segmentBits L p m r A Z
  let z (j : J) := encode false k (w j)
  have hz (j : J) : decode (z j) = quantize k (w j) :=
    decode_encode false k (w j) (hw j).2.2.2.1
  refine ⟨z,fun j => ⟨?_,?_,?_⟩,fun v => ?_⟩
  · rw [← signed_pattern,hz,quantize_schedule]; exact (hw j).1
  · rw [← signed_length,hz]
    simpa [quantize] using (hw j).2.1
  · intro a ha
    have he : (a.1,val a.2) ∈ decode (z j) := List.mem_map_of_mem ha
    rw [hz] at he
    exact (hw j).2.2.2.1 _ he
  rw [input_norm,input,pack_error]
  refine (amplify (v := v) (hasSum_fintype _).summable (b := 2 * Real.exp (-A*L)) (by positivity) ?_).2
  intro i
  rw [apply,hz]
  exact ((hw i).2.2.2.2.2 (v i)).1

theorem compile_layer (T : J → U →L[ℂ] U) (hL : 4 ≤ L)
    (hc : ∀ j, Compiled e F L p m r g (A+1) Z (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p m r (A+1) Z) ∧
        (z j).length ≤ L^lengthExponent p m r (A+1) Z ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ {lib : Library} {a M d D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) →
        Fits F e P X a M d D b f z →
        ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
          TwoWay (fun x => input e P (v x)) (fun x => pack P (fun j => T j (e (v x j))))
            (L^lengthExponent p m r (A+1) Z * price M b G R f) (Real.exp (-A*L)) := by
  obtain ⟨z,hz,he⟩ := table F e P T hc
  refine ⟨z,hz,?_⟩
  intro lib a M d D G R b f δ hB hδ ht v hv
  have htr := fits_trace F e P _ z (fun i => (hz i).1) (fun i => (hz i).2.2) ht v hv
  have h := chain F hB (input_eq e P) htr hv
  obtain ⟨j⟩ := ‹Nonempty J›
  have hl : (pattern L p q (g * meshSize L p m r (A+1) Z)).length ≤
      L^lengthExponent p m r (A+1) Z := by
    rw [← (hz j).1,List.length_map]
    exact (hz j).2.1
  have hend : Close (fun x => input e P (apply F z (v x)))
      (fun x => pack P (fun j => T j (e (v x j)))) 0 (2*Real.exp (-(A+1)*L)) :=
    Close.of_norm (fun x => (he (v x)).trans (mul_le_of_le_one_right (by positivity) (hv x)))
  refine QueryPhysical.both ((h.trans hend).mono ?_ ?_)
  · rw [add_zero]; exact Nat.mul_le_mul_right _ hl
  have hh := (mul_le_mul_of_nonneg_left hδ
    (Nat.cast_nonneg (pattern L p q (g * meshSize L p m r (A+1) Z)).length)).trans
      (call_tolerance hl (A+1))
  linarith [three_errors hL A]

end FourierSchur.QuerySegmentsBank

end
end

-- Query Segments Alphabet
section

/-! # Digital short-pulse approximation for an entire alphabet row of the tree -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.QuerySegmentsAlphabet
open QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents QuerySegmentsCuts
open QuerySegmentsFlow QuerySegments TransportBlocks
open Finset MixedConnection WordCasimir

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A h : ℝ}
    {o : S → Bool} {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}
    (e : Fin k ≃ S) {xs : List (Wire S (Fin d))}

theorem alphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hx : QueryCut.Batch o h E I sizes xs) :
    let T := blocks (lhs xs) (rhs xs) e
    let H := fun i => level (lhs xs) (rhs xs) e o D (interval xs) (child xs o h) (sample i)
    Built e (familySpace T d w) H L p r 4 A C (xs.map Prod.snd).prod := by
  have hT := separated e hx
  have ha (i : Fin xs.length) : (lhs xs i).Nonempty := (hx.sides _ (List.get_mem _ i)).1
  have hb (i : Fin xs.length) : (rhs xs i).Nonempty := (hx.sides _ (List.get_mem _ i)).2
  have hi (i : Fin xs.length) : (interval xs i).Nonempty := (hx.live _ (List.get_mem _ i)).2
  have hc : (Fintype.card S:ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr e,Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp,hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  obtain ⟨X,hX,hv⟩ := QuerySegmentsWire.batch hx.base
  have ht : Connection.twistCost X.b X.p X.q ≤ Real.exp ((1+12*C)*L) :=
    (split_bound hp1 (fun t => by
      change ‖X.wave t‖ ≤ _
      rw [hv]
      exact field_estimate hx hd.parameter hp t)).trans hp2
  have hp' := partition _ _ (interval xs) ha hb hx.base.pulse.2
  have hne := live (lhs xs) (rhs xs) e (interval xs) ha hi
  have hf (j : Fin 3) := level_fixed (lhs xs) (rhs xs) e o hT hx.base.pulse.1 ha D
    (interval xs) (child xs o h) (sample j)
  refine QuerySegmentsFlow.alphabet (H := fun i => level (lhs xs) (rhs xs) e o D (interval xs) (child xs o h) (sample i)) (B := X.b) (P := X.p) (Q := X.q) (o := tone (lhs xs) (rhs xs) o) e hd hq hT hp' (small (lhs xs) (rhs xs)) hne hf ht ?_ hX
  intro i
  change X.wave (sample i) = _
  rw [hv,map_current]
  exact level_action (lhs xs) (rhs xs) e o
    (fun j => (hx.solid _ (List.get_mem _ j)).1)
    (fun j => (hx.solid _ (List.get_mem _ j)).2)
    (lt_of_lt_of_le zero_lt_one hd.positive) (interval xs) (child xs o h) h (sample i)

end FourierSchur.QuerySegmentsAlphabet

end
end

-- Query Segments Template
section

/-! # Pole estimates and disjoint supports of aligned alphabet cuts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsTemplate
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

open QuerySegmentsFlow QuerySegments TransportBlocks
open QueryCutTemplate (Matches)

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A : ℝ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable (xs : List (Rect S (Fin d) × Finset (Fin d)))

def lhs (i : Fin xs.length) := (xs.get i).1.A
def rhs (i : Fin xs.length) := (xs.get i).1.B
def interval (i : Fin xs.length) := (xs.get i).1.I
def child (i : Fin xs.length) := (xs.get i).2

theorem map_current (o : S → Bool) (h t : ℝ) :
    (xs.map (drive o h t)).sum =
    ∑ i, Connection.residue h (weighted o (lhs xs i) (rhs xs i) (interval xs i) (child xs i) t) := by
  have hh := congrArg (fun l => (l.map (drive o h t)).sum) (List.ofFn_get xs)
  simpa only [List.map_ofFn,List.sum_ofFn] using! hh.symm

variable {xs}

theorem field_estimate (hx : Regular o xs)
    (hh : |h| ≤ 1) {p : ℝ} (hp : volume S (Fin d) ≤ p) (t : ℝ) :
    ‖(xs.map (drive o h t)).sum‖ ≤ p^3 := by
  have hv := nonnegative S (Fin d)
  have hc : (Fintype.card (Fin xs.length):ℝ) ≤ volume S (Fin d) := by
    unfold volume
    exact_mod_cast pulse_card _ hx.pulse (fun i => hx.live i)
  rw [map_current]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin xs.length, volume S (Fin d)^2 := by
      refine sum_le_sum fun i _ => ?_
      have hd : Disjoint (lhs xs i) (rhs xs i) := (hx.pulse.1 i)
      have hn : IsSelfAdjoint (numberOp o (rhs xs i) (child xs i)) := (HilbertConnection.count_self (block_star o (rhs xs i)) (child xs i))
      rw [← QuerySegmentsWire.field o hd,turn,Infinity.sandwich_norm
        (rotation_unitary _ hn _) (rotation_unitary _ hn _),pole,Connection.residue_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (TwoGroupsBounds.coupling_le _ _ _ _)
    _ = (Fintype.card (Fin xs.length):ℝ)*volume S (Fin d)^2 := by simp [nsmul_eq_mul]
    _ ≤ volume S (Fin d) * volume S (Fin d)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = volume S (Fin d)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ hv hp _

def sector (e : Fin k ≃ S) (xs : List (Rect S (Fin d) × Finset (Fin d))) (w : ℕ) :=
  familySpace (blocks (lhs xs) (rhs xs) e) d w

def bank (e : Fin k ≃ S) (o : S → Bool) (xs : List (Rect S (Fin d) × Finset (Fin d))) (D : ℝ) :=
  fun i => level (lhs xs) (rhs xs) e o D (interval xs) (child xs) (sample i)

variable (e : Fin k ≃ S) {ys : List (Wire S (Fin d))}

theorem alphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hm : List.Forall₂ (Matches o h) xs ys) (hy : QueryCut.Batch o h E I sizes ys) :
    Built e (sector e xs w) (bank e o xs D) L p r 4 A C (ys.map Prod.snd).prod := by
  have hx := regular hm hy
  have hT := QuerySegmentsParents.unique (lhs xs) (rhs xs) e hx.pulse.1 hx.aligned
  have ha (i : Fin xs.length) : (lhs xs i).Nonempty := (hx.sides i).1
  have hb (i : Fin xs.length) : (rhs xs i).Nonempty := (hx.sides i).2
  have hi (i : Fin xs.length) : (interval xs i).Nonempty := (hx.live i).2
  have hc : (Fintype.card S:ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr e,Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp,hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  obtain ⟨X,hX,hv⟩ := signal hm hy.base
  have ht : Connection.twistCost X.b X.p X.q ≤ Real.exp ((1+12*C)*L) :=
    (split_bound hp1 (fun t => by
      change ‖X.wave t‖ ≤ _
      rw [hv]
      exact field_estimate hx hd.parameter hp t)).trans hp2
  have hp' := partition _ _ (interval xs) ha hb hx.pulse.2
  have hne := live (lhs xs) (rhs xs) e (interval xs) ha hi
  have hf (j : Fin 3) := level_fixed (lhs xs) (rhs xs) e o hT hx.pulse.1 ha D
    (interval xs) (child xs) (sample j)
  refine QuerySegmentsFlow.alphabet (H := bank e o xs D) (B := X.b) (P := X.p) (Q := X.q) (o := tone (lhs xs) (rhs xs) o) e hd hq hT hp' (small (lhs xs) (rhs xs)) hne hf ht ?_ hX
  intro i
  change X.wave (sample i) = _
  rw [hv,map_current]
  exact level_action (lhs xs) (rhs xs) e o
    (fun j => (hx.solid j).1)
    (fun j => (hx.solid j).2)
    (lt_of_lt_of_le zero_lt_one hd.positive) (interval xs) (child xs) h (sample i)

end FourierSchur.QuerySegmentsTemplate

end
end

-- Krovi Overhead
section

/-! Appendix J. Translate the native bit-width budget to the
polynomial-alphabet convention of the comparison table. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.Krovi
open GateBounds
variable {n d : ℕ} {ε c : ℝ}

theorem logarithm (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    1 ≤ Real.log (n/ε) ∧
      0 ≤ Real.log (2*n/(ε/2)) ∧ Real.log (2*n/(ε/2)) ≤ 5 * Real.log (n/ε) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ Real.log (n/ε) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact (Real.exp_one_lt_d9.le).trans ((le_div_iff₀ he).mpr (by linarith))
  have hp := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  rw [show 2*n/(ε/2) = 4*(n/ε) by ring,Real.log_mul (by norm_num) (by positivity)]
  exact ⟨hr,by linarith,by linarith⟩

theorem alphabet (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hd' : (d:ℝ) ≤ (n:ℝ)^c) : (bits d:ℝ) ≤ (2*c+1)*Real.log (n/ε) := by
  have h := (logarithm hn he he').1
  have h₀ : (n:ℝ) ≤ n/ε := (le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₁ : (d:ℝ) ≤ Real.exp (c*Real.log (n/ε)) := by
    apply hd'.trans
    rw [Real.rpow_def_of_pos (by positivity),mul_comm c]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) h₀) hc.le)
  have h₂ : (bits d:ℝ) ≤ c*Real.log (n/ε)/Real.log 2+1 :=
    DyadicCounts.levels_budget (by omega) h₁
  have h₃ : c*Real.log (n/ε)/Real.log 2 ≤ 2*(c*Real.log (n/ε)) := by
    have h₄ := HeightBudget.binary
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    linarith [mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ 2*(c*Real.log (n/ε)) by positivity)]
  linarith

def factor (c : ℝ) (s : ℕ) := (2*c+1)*5^s

theorem overhead (s : ℕ) (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hd' : (d:ℝ) ≤ (n:ℝ)^c) :
    n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s ≤ factor c s*n*Real.log (n/ε)^(s+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := logarithm hn he he'
  have h₄ := alphabet hc hn hd he he' hd'
  calc
    _ ≤ n*((2*c+1)*Real.log (n/ε))*(5*Real.log (n/ε))^s := by gcongr
    _ = _ := by unfold factor; rw [mul_pow,pow_succ]; ring

theorem cubic (s : ℕ) (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hd' : (d:ℝ) ≤ (n:ℝ)^c) :
    n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s ≤ factor c s*(n:ℝ)^3*Real.log (n/ε)^(s+1) := by
  refine (overhead s hc hn hd he he' hd').trans ?_
  have hr := (logarithm hn he he').1
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hm : (n:ℝ) ≤ (n:ℝ)^3 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 3)
  unfold factor
  gcongr

end FourierSchur.Krovi

end
end

-- Krovi Reduction
section

/-! A single-call compilation with arbitrary clean workspace inside the
Fourier subroutine. The exterior gates are independent of its implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Control Tableaux GateBounds SchurSlice SchurMiddle

def OneCall (n d : ℕ) (cost ε : ℝ) : Prop :=
  ∀ a : ℕ, ∃ b r, ∃ e : Layout (B n d+b) (S n d+(W n+a)) r,
    ∃ u v : Circuit (B n d+b),
      ((u.length+v.length:ℕ):ℝ) ≤ cost ∧
      ∀ c : Circuit (W n+a), Fourier n a c (ε/6) →
        let result := u ++ place e (place (frame n d a) c) ++ v
        result.length = u.length+c.length+v.length ∧
          CleanImplements result (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
          Accurate n d b result ε

variable {n d k : ℕ} {g ε : ℝ}

theorem compile (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : RefineCode.Prepared n d k (ε/6))
    (hb : ((SchurFront.budget n d (ε/6) + SchurBack.budget n d k : ℕ):ℝ) ≤ g) :
    OneCall n d g ε := by
  intro a
  have h₁ : Close (fun v : UnitInput n d => load (SchurCode.code n d).input v.val)
      input (SchurFront.budget n d (ε/6)) (ε/6) :=
    SchurFront.front n d hn hd _ (by positivity) (by linarith)
  have h₃ : Close (@output n d)
      (fun v => load (SchurCode.code n d).output (Canonical.transform v.val))
      (SchurBack.budget n d k) (ε/6) :=
    SchurBack.back hn hd (by positivity) hp
  obtain ⟨b,r,e,u,v,hcost,h⟩ := wrap (room n d a) h₁ h₃
  refine ⟨b,r,e,u,v,(Nat.cast_le.mpr hcost).trans hb,fun c hc => ?_⟩
  dsimp only
  refine ⟨by rw [List.length_append,List.length_append,place_length,place_length],?_⟩
  let result := u ++ place e (place (frame n d a) c) ++ v
  have hg : CleanImplements result (Physical.Source n d) (Bridge.ideal n d) (ε/2) := by
    intro x hx
    let y : Word n d → ℂ := Physical.read (SchurCode.code n d).input x.val
    have hy : load (SchurCode.code n d).input y = x.val :=
      Physical.load_read _ x.property
    have he' := h _ (middle hc (by positivity)) ⟨y,by rw [hy]; exact hx⟩
    change ‖run result (clean _ b (load (SchurCode.code n d).input y)) -
      clean _ b (load (SchurCode.code n d).output (Canonical.transform y))‖ ≤ ε/6+ε/6+ε/6 at he'
    rw [hy,show ε/6+ε/6+ε/6 = ε/2 by ring] at he'
    exact he'
  exact ⟨hg,accurate _ he.le hg⟩

theorem native :
    ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      OneCall n d (n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s) ε := by
  obtain ⟨s,hs⟩ := SchurBudget.full Refine.tariff
  refine ⟨s,fun n d ε hn hd he he' => ?_⟩
  obtain ⟨L,hL,hr,hb⟩ := hs n d (ε/2) hn hd (by positivity) (by linarith)
  rw [show ε/2/3 = ε/6 by ring] at hr hb
  apply compile hn hd he he' (SchurReduction.precision (Refine.prepare hn hd hL) hr)
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  unfold SchurFront.budget
  have h := SchurBack.budget_le hn hd (n*Nat.clog 2 d*Refine.tariff.eval L)
  omega

theorem OneCall.mono {g' : ℝ} (h : OneCall n d g ε) (hg : g ≤ g') : OneCall n d g' ε := by
  intro a
  obtain ⟨b,r,e,u,v,hc,h⟩ := h a
  exact ⟨b,r,e,u,v,hc.trans hg,h⟩

theorem OneCall.use {a : ℕ} {c : Circuit (W n+a)} (h : OneCall n d g ε)
    (hc : Fourier n a c (ε/6)) :
    ∃ b, ∃ result : Circuit (B n d+b),
      (result.length:ℝ) ≤ (c.length:ℝ)+g ∧ Accurate n d b result ε := by
  obtain ⟨b,r,e,u,v,hcost,hs⟩ := h a
  obtain ⟨hl,_,he⟩ := hs c hc
  refine ⟨b,_,?_,he⟩
  rw [hl]
  push_cast at hcost ⊢
  linarith

end FourierSchur.Krovi

end
end

-- Main Circuits
section

/-! # The two outer conversions in Theorem 1.1 with one common exponent -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainCircuits
open Model GateBounds

theorem overhead :
    ∃ c₀ : ℝ, 43 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (ε : ℝ), 2 ≤ n →
      0 < ε → ε ≤ 1/10 →
      (∀ w g, (narrow Main.data n w).has g (ε/3) →
        (short Main.data n w).both (g+n*Real.log (2*n/ε)^c) (ε/3)) ∧
      (∀ d g, 2 ≤ d → (short Main.data n d).has g (ε/3) →
        (schur Main.data n d).both (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε) := by
  obtain ⟨t,h⟩ := SchurDirect.fixed_length
  refine ⟨max 43 t,le_max_left _ _,fun c hc n ε hn he he' => ⟨?_,?_⟩⟩
  · intro w g hq
    obtain ⟨a,C,hC,hv⟩ := SignComplete.height hq
    have hk : 43 ≤ c := (le_max_left _ _).trans hc
    exact ⟨a,C,hC.trans (add_le_add_right (HeightBudget.budget hn he he' hk) _),hv⟩
  · intro d g hd hq
    obtain ⟨a,C,hC,hv⟩ := h n d ε hn hd he he' g hq
    have ht : (t:ℝ) ≤ c := (le_max_right _ _).trans hc
    have hl := (HeightBudget.scale hn he he').1
    refine ⟨a,C,hC.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _),hv⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ht

end FourierSchur.MainCircuits

end
end

-- Schur Coherent
section

/-! # Lemma 3.1 on the full direct sum over lengths -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FourierSchur.SchurCoherent
open Model GateBounds SchurFront
open scoped Classical
variable {n d K : ℕ} [NeZero n] [NeZero d] {ε g : ℝ}

theorem one_call (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : RefineCode.Prepared n (d+n) K ε) (hf : (short Main.data n d).has g ε) :
    RoutedBoth (variableSource hd) (@SchurPadBack.dst n d _ _)
      (↑(wiringBudget n d ε)+g+↑(SchurPadBack.budget n d K)) (ε+ε+ε) := by
  have h : Routed (variableSource hd) (@SchurPadBack.src n d)
      (↑(wiringBudget n d ε)+g) (ε+ε) := SchurVariable.front hn hd he he' hf
  exact (h.trans (SchurPadBack.back hn hd he.le hp).routed).both

theorem lemma_3_1 :
    ∃ c : ℕ, ∀ (n d : ℕ) [NeZero n] [NeZero d] (ε : ℝ), 2 ≤ n → ∀ hd : 2 ≤ d,
      0 < ε → ε ≤ 1/10 → ∀ g : ℝ, (short Main.data n d).has g (ε/3) →
      RoutedBoth (variableSource hd) (@SchurPadBack.dst n d _ _)
        (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε := by
  obtain ⟨c,hc⟩ := SchurVariableBudget.full Refine.tariff
  refine ⟨c,fun n d _ _ ε hn hd he he' g hf => ?_⟩
  obtain ⟨L,hN,hδ,hb⟩ := hc n d ε hn hd he he'
  have hp := SchurReduction.precision (Refine.prepare hn (show 2 ≤ d+n by omega) hN) hδ
  obtain ⟨N,hx,hy,C,hC,hv⟩ := one_call hn hd (by positivity) (by linarith) hp hf
  rw [show ε/3 + ε/3 + ε/3 = ε by ring] at hv
  refine ⟨N,hx,hy,C,hC.trans ?_,hv⟩
  have hx := (Nat.cast_le (α:=ℝ)).mpr
    (SchurPadBack.budget_le hn hd (n*Nat.clog 2 (d+n)*Refine.tariff.eval L))
  rw [Nat.cast_add] at hb
  unfold bits wiringBudget
  linarith only [hb,hx]

end FourierSchur.SchurCoherent

end
end

-- Small Layer Walk
section

/-! A.7. Physical oblivious amplification of the Young induction map.
Both predicate registers and the induction workspace are included in
the final norm. The inverse uses the adjoint of exactly the same list. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallCycleControl SmallAmplify SmallErase SmallReflection Model
open scoped Classical
variable {k n p : ℕ} {δ : ℝ}

def aux (k n : ℕ) := 1 + max (firstRoom k n) (goalRoom k n)
def calls (k : ℕ) := rounds (bits k)
def walkCost (k n p g : ℕ) :=
  (2*calls k+1)*(g + k*budget k p + (1+(bits k ^ 2 + bits k))) +
    calls k * ((2*goalCost k n+1)+(2*firstCost k n+1))

theorem walk (hk : 0 < k) (hd : 0 ≤ δ)
    (hx : before k ≤ n) (hy : wires k ≤ n) (hc : wires k + budget k p ≤ n)
    (b : Circuit n)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    ∃ C : Circuit (n+aux k n), C.length ≤ walkCost k n p b.length ∧
      (∀ x, ‖run C (clean n (aux k n) (src hx x)) - clean n (aux k n) (dst hy x)‖ ≤
        8 * calls k * (δ + err k p) * ‖x‖) ∧
      (∀ x, ‖run (dagger C) (clean n (aux k n) (dst hy x)) - clean n (aux k n) (src hx x)‖ ≤
        8 * calls k * (δ + err k p) * ‖x‖) := by
  obtain ⟨c,cost,he⟩ := assembled hx hy hc b hb
  have hs := success hx hy c he
  have hX : Range (src hx) (isWord (extend hx ∘ pair)) := first_range hx
  have hY : Range (dst hy) (isWord (extend hy ∘ destination)) := goal_range hy
  have hδ : 0 ≤ δ + err k p := by unfold err; positivity
  exact SmallReflection.direct c hX hY (first_test hk hx) (goal_test hy)
    hδ (SmallErase.scale (bits k)).1 hs cost

end FourierSchur.SmallLayer

end
end

-- Small Column Label
section

/-! Compute both corner lists, then prepare the probability amplitudes
controlled by the old path pair, cleaning the lists and their scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallColumn
open Model BitCircuit SmallBatch
open Tableaux (FourierLabel)
open SmallCornersBits (Data cap)
open SmallValid (Label Path label)
open SmallPrepare (digits Addr spread)
open scoped Classical
variable {k : ℕ}

def labelSpace (k L : ℕ) :=
  width (Data k) + max (width (Path k) + (16*0 + SmallRows.diagramRoom k)) (space k L)
def labelCost (k L : ℕ) :=
  2*(2*(192*0+width (Path k))+SmallRows.diagramPrice k)+cost k L
def ideal (x : FourierLabel k) (z : Addr (cap k)) : ℂ :=
  Real.sqrt (spread (SmallProbability.prob x.1) z)

theorem prepare_label (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) :
    ∃ C : Circuit (width (Label k)+digits (cap k)+labelSpace k L),
      C.length ≤ labelCost k L ∧
        ∃ f : FourierLabel k → Addr (cap k) → ℂ,
          COneCost.Column label f (labelSpace k L) C ∧
          ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (5*(cap k:ℝ)*COneError.scale L)^2 := by
  obtain ⟨c,hc,f,hf,ef⟩ := prepare_book k L h
  have hr := (of_cost (HasCost.fst (Path k) (Path k))).comp (SmallRows.diagram_circuit hk)
  have he : COneCost.Column (fun x : FourierLabel k => SmallRows.diagram hk (label x).1)
      (fun x => f x.1) (space k L) c := by
    intro x
    simp only [label,SmallRows.diagram_path]
    exact hf x.1
  obtain ⟨C,hC,eC⟩ := pull label hr (fun x => f x.1) c he
  unfold labelSpace labelCost
  refine ⟨C, hC.trans (Nat.add_le_add_left hc _), fun x => f x.1,eC,?_⟩
  exact fun x => ef x.1

end FourierSchur.SmallColumn

end
end

-- Small Rows Size
section

/-! The two query counts are the padded length of one chunk and the
number of corner slots. Neither multiplied by the chunk count requires
a second full-size history of sorting operations. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open SmallValid (bits blocks spanSize)
open SmallCornersBits (cap)
open LabelConversion (digits)
variable {k n : ℕ}

def scale (k : ℕ) := 4*k + 4*(blocks k)^2 + 2
def storeSize (k : ℕ) := scale k * (bits k + 1)

theorem k_scale (k : ℕ) : k+1 ≤ scale k := by unfold scale;omega

theorem span_scale (k : ℕ) : blocks k * spanSize k ≤ scale k := by
  have h := SmallValid.total k
  unfold scale
  nlinarith [Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (blocks k)]

theorem cap_sq (k : ℕ) : cap k ^ 2 ≤ 4*k + 2 := by
  unfold cap
  have h := Nat.sqrt_le (2*k)
  have hu : ∀ n : ℕ, 2*n ≤ n*n+1 := by
    intro n
    have hr : 2*(n:ℤ) ≤ (n:ℤ)*n+1 := by nlinarith [sq_nonneg ((n:ℤ)-1)]
    exact_mod_cast hr
  nlinarith [hu (Nat.sqrt (2*k))]

theorem cap_scale (k : ℕ) : blocks k * cap k ≤ scale k := by
  have h := cap_sq k
  unfold scale
  have he : 2*blocks k * cap k ≤ (blocks k)^2 + (cap k)^2 := by
    have hu : 2*(blocks k:ℤ)*cap k ≤ (blocks k:ℤ)^2+(cap k:ℤ)^2 := by
      nlinarith [sq_nonneg ((blocks k : ℤ) - cap k)]
    exact_mod_cast hu
  nlinarith

theorem small_count (hn : blocks k * n ≤ scale k) : n ≤ scale k :=
  (Nat.le_mul_of_pos_left n (SmallValid.blocks_pos k)).trans hn

theorem digits_le (k : ℕ) : digits k ≤ bits k + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : k ≤ 2^bits k := Nat.le_pow_clog (by decide : 1 < 2) k
  have h' : 0 < 2^bits k := by positivity
  omega

theorem digit_cube (k : ℕ) : (digits k+1)^3 ≤ 8*blocks k := by
  have h : digits k+1 ≤ 2*(bits k+1) := by have := digits_le k;omega
  exact (Nat.pow_le_pow_left h 3).trans_eq (mul_pow _ _ _)

theorem room_scale (k : ℕ) : scale k ≤ storeSize k :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem linear_count {m : ℕ} (hm : m ≤ scale k) : m * digits k ≤ storeSize k :=
  Nat.mul_le_mul hm (digits_le _)

theorem unit_store (k : ℕ) : 1 ≤ storeSize k :=
  (show 1 ≤ scale k by unfold scale;omega).trans (room_scale k)

end FourierSchur.SmallRows

end
end

-- Small Erase TM Tilt
section

/-! # A.7. Uniform generation of the success-amplitude gate

The parameter k is binary, the retained digit has k+1 possible values,
and p is the requested printing precision. Integer square root computes
the exact round count. For the two off-diagonal entries the printer
uses the positive square root, so it never needs to invert cosine.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary A2TM SmallErase GridAmplification
open SKTwoRotation (lo hi lo_ne_hi bit_cases)
open TMPlaceCore (cat fast_unsigned)
open scoped Classical

variable {α : Type} [Data α] {m p : α → ℕ}

theorem rounds_eq (m : ℕ) : rounds m = Nat.sqrt (2^m-1)+1 := by
  let a := (2:ℕ)^m
  let b := Nat.sqrt (a-1)
  have hp : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
  have hl : b^2 < a := lt_of_le_of_lt (Nat.sqrt_le' (a-1)) (by omega)
  have hu : a ≤ (b+1)^2 := by
    have h : a-1 < (b+1)^2 := Nat.lt_succ_sqrt' (a-1)
    omega
  change ⌈Real.sqrt (a:ℝ)⌉₊ = b+1
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast hu⟩
  · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (Real.lt_sqrt_of_sq_lt (by exact_mod_cast hl)))

theorem fast_rounds (hm : Small m) : Fast (fun i => rounds (m i)) := by
  simp only [rounds_eq]
  have ha := nat_sub.comp ((A2TMSqrt.power hm).pair (fast_const 1))
  exact nat_add.comp ((TMPair.nat_sqrt.comp ha).pair (fast_const 1))

theorem angle_printable (hm : Small m) : Printable (fun i => angle (rounds (m i))) := by
  have hr : Exact (fun i => (rounds (m i):ℝ)) := by
    simpa using Exact.integer (nat_cast.comp (fast_rounds hm))
  have h₄ : Exact (fun _ : α => (4:ℝ)) := by
    simpa using (Small.const (α:=α) 4).exact
  exact @Printable.divide α _ _ _ (@printable_pi α _) ((h₄.mul hr).add Exact.two)
    (fun i => by linarith [Nat.cast_nonneg (α:=ℝ) (rounds (m i))])

theorem amplitude_printable (hm : Small m) : Printable (fun i => amplitude (m i)) := by
  have hs := @Printable.sine α _ _ (@angle_printable α _ m hm) (fun i => by
    obtain ⟨h₁,h₂,_⟩ := angle_bounds (scale (m i)).1
    rw [abs_of_nonneg h₁]
    linarith [Real.pi_le_four])
  have hq := @Printable.sqrt α _ _ (@printable_exact α _ _ (Exact.two.pow hm))
  have hq' : Printable (fun i => (Real.sqrt 2)^m i) := by
    have he : ∀ n : ℕ, Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
      intro n
      simpa using length_scale n
    simp only [he] at hq
    exact @hq
  refine @Printable.mul α _ _ _ _ hs hq' hm ?_ ?_
  · intro i
    exact (Real.abs_sin_le_one _).trans (one_le_pow₀ (by norm_num))
  · intro i
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr
      ⟨by norm_num,by norm_num⟩) _

theorem off_printable (hm : Small m) :
    Printable (fun i => Real.sin (Real.arccos (amplitude (m i)))) := by
  have ha := @amplitude_printable α _ m hm
  have hb (i : α) : |amplitude (m i)| ≤ (2:ℝ)^0 := by
    obtain ⟨hx,hy⟩ := (scale (m i)).2.2
    rwa [abs_of_nonneg hx,pow_zero]
  have hs := @Printable.mul α _ _ _ _ ha ha (Small.const 0) hb hb
  have hp := @Printable.sqrt α _ _ (@Printable.sub α _ _ _
    (@printable_exact α _ _ Exact.one) hs)
  simp only [Real.sin_arccos,sq]
  exact @hp

def table (a b : ℤ) : Numerators 1 :=
  fun i j => (if i 0 then (if j 0 then a else b) else (if j 0 then -b else a),0)

theorem fast_table {a b : α → ℤ} (ha : Fast a) (hb : Fast b) :
    Fast (fun i => table (a i) (b i)) := by
  apply TMMatrix.assemble
  intro u v
  cases hu : u 0 <;> cases hv : v 0 <;> simp only [table,hu,hv,Bool.false_eq_true,
    if_false,if_true]
  · exact ha.pair (fast_const 0)
  · exact (int_neg.comp hb).pair (fast_const 0)
  · exact hb.pair (fast_const 0)
  · exact ha.pair (fast_const 0)

theorem accurate_neg {x : ℝ} {z : ℤ} {q : ℕ} (h : AccurateReal x z q) :
    AccurateReal (-x) (-z) q := by
  rw [AccurateReal,neg_mul,Int.cast_neg,neg_sub_neg,abs_sub_comm]
  exact h

theorem table_accurate (m q : ℕ) (a b : ℤ)
    (ha : AccurateReal (amplitude m) a q)
    (hb : AccurateReal (Real.sin (Real.arccos (amplitude m))) b q) :
    Accurate (tilt m).U (table a b) q := by
  have h₀ : AccurateReal 0 0 q := by simp [AccurateReal]
  obtain ⟨hl,hu⟩ := (scale m).2.2
  have hc := Real.cos_arccos (show -1 ≤ amplitude m by linarith) hu
  change Accurate (COneRotation.rotate (Real.arccos (amplitude m))) (table a b) q
  intro i j
  have hentry : entry 1 (COneRotation.rotate (Real.arccos (amplitude m))) i j =
      COneRotation.turn (Real.arccos (amplitude m)) (EuclideanSpace.single j 1) i := rfl
  rw [hentry]
  have hlo : lo 0 = false := rfl
  have hhi : hi 0 = true := rfl
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp only [COneRotation.turn_lo,COneRotation.turn_hi,table,hlo,hhi,hc,PiLp.single_apply,
      if_true,if_neg lo_ne_hi,if_neg lo_ne_hi.symm,Bool.false_eq_true,if_false,
      mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,neg_zero]
  · exact ⟨ha,h₀⟩
  · exact ⟨accurate_neg hb,h₀⟩
  · exact ⟨hb,h₀⟩
  · exact ⟨ha,h₀⟩

theorem tilt_entries (hm : Small m) (hp : Small p) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate (tilt (m i)).U (A i) (p i) := by
  obtain ⟨a,ha,ea⟩ := Printable.numerators (@amplitude_printable α _ m hm) hp
  obtain ⟨b,hb,eb⟩ := Printable.numerators (@off_printable α _ m hm) hp
  exact ⟨_,fast_table ha hb,fun i => table_accurate _ _ _ _ (ea i) (eb i)⟩

theorem tilt_header (m : ℕ) :
    EffectiveLibraryOutput.heading (tilt m) = [Γ'.bra] ++ unsigned 1 ++ unsigned m := by
  rw [(TMParse.one_heading (tilt m) rfl).1]
  have h : TMParse.wire (tilt m) 0 = m := by
    change m + 0 = m
    rfl
  rw [h]

theorem tilt_record (hm : Small m) (hp : Small p) :
    ∃ t : α → Tape, Fast t ∧ ∀ i, Describes (p i) (tilt (m i)) (t i) := by
  obtain ⟨A,hA,eA⟩ := tilt_entries hm hp
  let t := fun i => record (tilt (m i)) (A i)
  refine ⟨t,?_,fun i => ⟨A i,eA i,rfl⟩⟩
  have he (i : α) : t i = [Γ'.bra] ++ unsigned 1 ++ unsigned (m i) ++ code (A i) ++ [Γ'.ket] := by
    rw [show t i = _ from TMMatrix.record_eq (tilt (m i)) (A i),tilt_header]
    rfl
  rw [show t = _ from funext he]
  exact cat (cat (cat (fast_const _) (fast_unsigned.comp hm.binary)) hA) (fast_const _)

end FourierSchur.SmallEraseTM

end
end

-- Query Narrow Schedule
section

/-! A cut at time i is a child pair at site depth i / depth t.
This is stronger than merely knowing the sizes of the two child sets. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.QuerySegmentsAncestry
open Finset TwistTree TwistSites HilbertConnection MixedConnection QueryCutLevel
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open TwoGroupsSibling (Ordered)
variable {S : Type} [Fintype S] [DecidableEq S] {a : ℕ}

def Timed (s : Site S) (m i : ℕ) (xs : Row S a) :=
  Level (i % m) xs ∧ ∀ z ∈ xs, Path s (i/m) z

omit [Fintype S] in
theorem join {l r : Site S} {m i : ℕ} {xs ys : Row S a}
    (hx : Timed r m i xs) (hy : Timed l m i ys) :
    Level (i % m) (xs++ys) ∧ ∀ z ∈ xs++ys, Path (.node l r) (i/m+1) z := by
  refine ⟨hx.1.append hy.1,?_⟩
  intro z h
  rcases List.mem_append.mp h with h|h
  · exact ⟨Or.inr (hx.2 z h).1,Or.inr (hx.2 z h).2⟩
  · exact ⟨Or.inl (hy.2 z h).1,Or.inl (hy.2 z h).2⟩

theorem schedule_timed [Nonempty (Fin a)] (d : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin a)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid) (hArms : Arms d s)
    (n : ℕ) (hn : height s ≤ n) :
    Track (Timed s (depth t)) (fun _ => True) d s.support univ 0 (plan t n)
      (fun h => eval d h t s) := by
  induction s generalizing n with
  | empty | leaf => exact idle _ _ _ _ _ _ _ (fun _ _ => ⟨Level.empty _,by simp⟩)
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [Arms] at hArms
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := attach (alphabet hd hArms.1 hArms.2 (QueryCutLevel.At.root a) ho hbal
        (fun h => cut_product d h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda]))
      have hpar : Track (fun i xs => Level (i % depth t) xs ∧ ∀ z ∈ xs,
          Path (.node l r) (i / depth t + 1) z) (fun _ => True) d (l.support ∪ r.support)
          univ 0 (plan t n) (fun h => eval d h t r * eval d h t l) :=
        (ir hr (QueryCut.arms_of_solid hArms.2) n hn.2).par
          (il hl (QueryCut.arms_of_solid hArms.1) n hn.1) (fun _ _ _ x y => join x y)
          (.inl hd.symm) (fun _ _ _ x y _ _ => .inl (hd.symm.mono x.2.1 y.2.1))
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons]
      refine (hcut.shift (W := Timed (.node l r) (depth t)) (m := 0) ?_).seq (hpar.shift ?_)
      · intro i hi xs hw
        have hh : i < depth t := by simpa only [agenda,List.length_map,List.length_range] using hi
        simp only [Timed,Nat.zero_add,Nat.mod_eq_of_lt hh,Nat.div_eq_of_lt hh]
        refine ⟨by simpa only [Nat.zero_add] using hw.1.level,?_⟩
        intro z hz
        exact ⟨Or.inl (hw.2 z hz).1, Or.inr (hw.2 z hz).2⟩
      · intro i hi xs hw
        have ht : 0 < depth t := by
          rw [QueryCapacity.plan_length] at hi
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h,mul_zero] at hi
          omega
        simpa only [Timed,agenda,List.length_map,List.length_range,Nat.zero_add,
          Nat.add_mod_left,Nat.add_div_left _ ht] using hw

end FourierSchur.QuerySegmentsAncestry

end
end

-- Query Capacity Pack Embed
section

/-! # Lemma 6.1. Embedding coherent control sectors and site-labelled words -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Model NandCompiler QueryPhysical
variable {n d k t M : ℕ} {S J X : Type} [Fintype S] [DecidableEq S] [Fintype J]

abbrev Sector (S : Type) (d : ℕ) [Fintype S] [DecidableEq S] :=
  EuclideanSpace ℂ (S → Fin d)

def label (e : Fin n ≃ S) (τ : J → Bits t) (i : J × (S → Fin d)) :=
  join (τ i.1) (code (i.2 ∘ e))

omit [Fintype S] [DecidableEq S] [Fintype J] in
theorem label_inj (d : ℕ) (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ) :
    Function.Injective (label (d:=d) e τ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change join (τ i) (code (x ∘ e)) = join (τ j) (code (y ∘ e)) at h
  apply Prod.ext
  · apply hτ
    funext a
    exact (join_left _ _ a).symm.trans ((congrFun h _).trans (join_left _ _ a))
  · have he : x ∘ e = y ∘ e := by
      apply Encoding.inj
      funext a
      exact (join_right _ _ a).symm.trans ((congrFun h _).trans (join_right _ _ a))
    funext s
    obtain ⟨a,rfl⟩ := e.surjective s
    exact congrFun he a

def embed (d : ℕ) (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ) :
    PiLp 2 (fun _ : J => Sector S d) →ₗᵢ[ℂ] Space (t+width (Seq n d)) where
  toFun v := ∑ i : J × (S → Fin d), v i.1 i.2 • ket (label e τ i)
  map_add' := by
    intro v u
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [PiLp.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  norm_map' := by
    intro v
    change ‖∑ i : J × (S → Fin d), v i.1 i.2 • ket (label e τ i)‖ = ‖v‖
    rw [ShuffleLift.norm_basis _ (label_inj d e hτ)]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (v i)).symm

def control (d : ℕ) (S X : Type) (τ : J → Bits t) (_ : X) (i : J × (S → Fin d)) :=
  τ i.1

def stream (d : ℕ) (X J : Type) (e : Fin n ≃ S) (_ : X) (i : J × (S → Fin d)) :=
  i.2 ∘ e

def weights (v : X → PiLp 2 (fun _ : J => Sector S d)) (x : X) (i : J × (S → Fin d)) :=
  v x i.1 i.2

theorem embed_reach (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d) (hk : k ≤ Nat.clog 2 d)
    (v : X → PiLp 2 (fun _ : J => Sector S d)) :
    Reach (fun x => embed d e hτ (v x))
      (packedState (layer e r k (control d S X τ) (stream d X J e)) (weights v)) (layerFee n d) :=
  layer_reach e r hn hd hk (control d S X τ) (stream d X J e) (weights v)

open QuerySegmentsConjugate
open scoped ComplexConjugate

theorem bar_sum {A : Type} [Fintype A] (f : A → Space n) :
    bar (∑ i, f i) = ∑ i, bar (f i) := by
  let g : Space n →+ Space n :=
    { toFun := bar, map_zero' := bar_zero, map_add' := bar_add }
  exact map_sum g f _

theorem bar_ket (y : Bits n) : bar (ket y) = ket y := by
  apply PiLp.ext
  intro i
  simp [bar_apply,ket,EuclideanSpace.single,PiLp.single_apply]

theorem real_embed (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (v : J → Sector S d) :
    embed d e hτ (WithLp.toLp 2 (fun j => bar (v j))) =
      bar (embed d e hτ (WithLp.toLp 2 v)) := by
  change (∑ i : J × (S → Fin d), bar (v i.1) i.2 • ket (label e τ i)) =
    bar (∑ i : J × (S → Fin d), v i.1 i.2 • ket (label e τ i))
  simp only [bar_sum,bar_smul,bar_ket,bar_apply]

theorem real_encoding (d : ℕ) (e : Fin n ≃ PrefixCoordinates.Sites M) {τ : J → Bits t}
    (hτ : Function.Injective τ) :
    QuerySegmentsFlags.RealEncoding (embed d e hτ) :=
  fun v => real_embed e hτ v

end FourierSchur.QueryCapacityPack

end
end

-- Exterior Power Moment Physical
section

/-! Appendix I.1 moment estimate. Both displayed coefficient formulas
apply to the same physical register. The cycle bound uses CAR directly
and does not count redundant cuts in logarithmic expansions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r v : ℕ}

def labels (a b : Fin v → Bool) (g : Fin v → G) (x y : Fin v → Fin r) :
    List (Minor.Label G (r+r)) :=
  List.ofFn fun i => (g i,endpoint (b i) (y i),endpoint (a i) (x i))

theorem coefficient_identities (a b : Fin v → Bool) (g : Fin v → G) (x y : Fin v → Fin r) :
    let f := (Fin.natAdd r : Fin r → Fin (r+r))
    let L := labels a b g x y
    let F := inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
      (endpoint (b i) (y i))).prod (ψ G r))
    F = Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 ∧
    Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 =
      Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 := by
  have hinj : Function.Injective (Fin.natAdd r : Fin r → Fin (r+r)) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine ⟨?_,(Minor.logarithmic_coefficient _ hinj _ _).symm⟩
  have h := determinant r (labels a b g x y)
  rw [labels,List.map_ofFn] at h
  exact h.symm

theorem determinant_estimate (G : Type) [Fintype G] [DecidableEq G]
    (hr : 0 < r) (a b : Fin v → Bool) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
      ∀ (g : Fin v → G) (x y : Fin v → Fin r),
        let f := (Fin.natAdd r : Fin r → Fin (r+r))
        let L := labels a b g x y
        let value := ∑ z, if ∀ i, g i = g (p z i) ∧ a i = b (p z i) ∧ x i = y (p z i)
          then c z else 0
        inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
          (endpoint (b i) (y i))).prod (ψ G r)) = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 = value := by
  obtain ⟨n,hn,p,c,hc,h⟩ := physical_moment G hr v a b
  refine ⟨n,hn,p,c,hc,?_⟩
  intro g x y
  obtain ⟨hd,hl⟩ := coefficient_identities a b g x y
  exact ⟨h g x y,hd.symm.trans (h g x y),hl.symm.trans (hd.symm.trans (h g x y))⟩

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Exterior Power Wire Init
section

/-! Empty-register preparation and its inverse. The circuit budget covers
the actual basis write of the mask, orientation data and all r² letters. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Model NandCompiler HodgeCircuit

def empty (_ : Unit) := ket (zeros 0)

theorem write {n : ℕ} (x : Bits n) : Reach empty (fun _ => ket x) n := by
  obtain ⟨c,hc,h⟩ := Fisher.xor_partial x Finset.univ
  refine ⟨n,Nat.zero_le _,le_rfl,by omega,by omega,c,by simpa using hc,fun _ => ?_⟩
  unfold empty
  rw [ReachPad_ket,ReachPad_self,h]
  apply congrArg ket
  funext i
  simp [Fisher.xorSelected]

def registers (r : ℕ) := BitCircuit.width (HodgeMiddle.Side (capacity r) (r+r) r)
def budget (r : ℕ) (δ : ℝ) := registers r + cost (capacity r) (r+r) r δ

variable {r : ℕ} {δ : ℝ}

theorem setup (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close empty (fun _ => encode r (amp r)) (budget r δ) δ := by
  have hx : Reach empty (input r) (registers r) :=
    write (BitCircuit.code ((frame r).C,CosetPad.pad (frame r).hn (high r)))
  have hp := prepare_physical hr (show 0 < δ/2 by positivity) (by linarith)
  have hb := overall_bound (capacity_eq r) (by omega) hr δ
  refine (hx.close.trans hp).mono (Nat.add_le_add_left ?_ _) (by linarith)
  omega

theorem reset (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun _ => encode r (amp r)) empty (budget r δ) δ :=
  (setup hr hδ ht).symm

theorem budget_bound (hr : 0 < r) (δ : ℝ) :
    budget r δ ≤
      (capacity r+1)*(Nat.clog 2 (capacity r+1)+1)^3 *
      (100000000000032 + 2*CosetFirst.polynomial (SchurFront.prec (capacity r) (δ/2))) := by
  have h₁ : r+r ≤ capacity r := by rw [capacity_eq]; exact Nat.le_mul_of_pos_right _ hr
  have h₂ : r ≤ capacity r := by omega
  have h := HodgeMiddle.widths h₁ h₂
  have h₃ : registers r ≤ 32 * ((capacity r+1)*(Nat.clog 2 (capacity r+1)+1)^3) := by
    rw [← mul_assoc]
    exact (Nat.le_add_right _ _).trans h
  apply (Nat.add_le_add h₃ (square_cost hr δ)).trans
  exact le_of_eq (by ring)

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert Positions
section

/-! The iterated operator in (5.7) coincides entrywise with one upper
alphabet cut followed by insertion of all recorded lower steps. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

variable {h : ℕ}

theorem append_witness (h : ℕ) {p : Labels k (r+(d+h))} {y : Residual k r (d+h)}
    (hy : CutLaw.append t r d h k y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Recorded p y a z ∧ CutLaw.append t r d h k y p = U (low r d) m t z a := by
  induction h generalizing k with
  | zero => exact ⟨k,p,y,Recorded.refl _ _,rfl⟩
  | succ h ih =>
    rw [append_step] at hy
    obtain ⟨n,q,x,hx,hn⟩ := V_of_A_witness hy
    obtain ⟨m,a,z,hr,he⟩ := ih hn
    exact ⟨m,a,z,hr.lift (by omega) hx,(append_entry hx).trans he⟩

theorem append_restriction (ht : 1 < t) (r d h : ℕ) (p : Labels k (r+(d+h))) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (e : Bool → Fin m → Fin k), Upper p a e ∧
      ∀ z : Residual m r d, U (low r d) m t z a ≠ 0 →
        ∃! y : Residual k r (d+h), Recorded p y a z ∧
          CutLaw.append t r d h k y p = U (low r d) m t z a := by
  induction h generalizing k with
  | zero =>
    refine ⟨k,p,fun _ => id,⟨fun _ => strictMono_id,
      fun b i => iff_of_true ⟨i,rfl⟩ (row_lt p b i),fun _ _ => rfl⟩,?_⟩
    intro z _
    exact ⟨z,⟨Recorded.refl _ _,rfl⟩,fun y hy => hy.1.output_unique (Recorded.refl _ _)⟩
  | succ h ih =>
    obtain ⟨n,q,f,hq⟩ := delete_any ht p
    obtain ⟨m,a,e,ha,hz⟩ := ih q
    refine ⟨m,a,_,ha.lift (by omega) hq,?_⟩
    intro z hn
    obtain ⟨x,⟨hx,he⟩,_⟩ := hz z hn
    obtain ⟨y,⟨hy,hy'⟩,_⟩ := append_unique ht hq (show CutLaw.append t r d h n x q ≠ 0 by
      rwa [he])
    have hr := hx.lift (by omega) hy
    exact ⟨y,⟨hr,hy'.trans he⟩,fun _ hw => hw.1.output_unique hr⟩

theorem append_apply (ht : 1 < t) {p : Labels k (r+(d+h))} {y : Residual k r (d+h)}
    {a : Labels m (r+d)} {z : Residual m r d} (hr : Recorded p y a z) :
    CutLaw.append t r d h k y p = U (low r d) m t z a := by
  have hu := hr.choose_spec.1
  by_cases hn : U (low r d) m t z a = 0
  · rw [hn]
    by_contra hy
    obtain ⟨n,a',z',hr',he⟩ := append_witness h hy
    have hm : m = n := (hu.card false).trans (hr'.choose_spec.1.card false).symm
    subst n
    obtain ⟨rfl,rfl⟩ := hr.input_unique hr'
    exact hy (he.trans hn)
  · obtain ⟨n,a',e',hu',hz⟩ := append_restriction ht r d h p
    have hm : m = n := (hu.card false).trans (hu'.card false).symm
    subst n
    obtain ⟨rfl,_⟩ := hu.unique hu'
    obtain ⟨y',⟨hr',he⟩,_⟩ := hz z hn
    rw [hr.output_unique hr']
    exact he

theorem append_support_iff (ht : 1 < t) (p : Labels k (r+(d+h))) (y : Residual k r (d+h)) :
    CutLaw.append t r d h k y p ≠ 0 ↔
      ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
        Recorded p y a z ∧ U (low r d) m t z a ≠ 0 := by
  constructor
  · intro hy
    obtain ⟨m,a,z,hr,he⟩ := append_witness h hy
    exact ⟨m,a,z,hr,he ▸ hy⟩
  · rintro ⟨m,a,z,hr,hn⟩
    rwa [append_apply ht hr]

end FourierSchur.CutInsert

end
end

-- Cut Law Iso
section

/-! # The isometry of the iterated inserted map -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutLaw
open HeckeFactor (U U_spec)
open AlphabetMask (low)
open CutInsert (Family)
open CutWidthProjection (Input)
variable {r d : ℕ} {t : ℝ}

theorem append_iso (ht : 1 < t) (r d h k : ℕ) :
    (append t r d h k)ᴴ * append t r d h k = 1 := by
  induction h generalizing k with
  | zero => exact (U_spec (low r d) k (zero_lt_one.trans ht)).2
  | succ h ih =>
    exact CutInsert.V_of_A_iso ht k r (d+h) (append t r d h)
      (fun _ _ a z hz => append_support ht h a z hz) (fun m _ => ih m)

theorem boundedInput_iso (M w : ℕ) (A : Family r d) (h : ∀ k, (A k)ᴴ * A k = 1) :
    (boundedInput M w A)ᴴ * boundedInput M w A = 1 := by
  let B (k : Fin (M+1)) :=
    (A k.val).submatrix id (fun p : Input k.val (r+d) w => p.val)
  have hb (k : Fin (M+1)) : (B k)ᴴ * B k = 1 := by
    unfold B
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h]
    ext p q
    simp [Matrix.one_apply,Subtype.val_inj]
  change (Matrix.blockDiagonal' B)ᴴ * Matrix.blockDiagonal' B = 1
  rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
  simp_rw [hb]
  exact Matrix.blockDiagonal'_one

theorem inserted_iso (ht : 1 < t) (M w r d h : ℕ) :
    (boundedInput M w (append t r d h))ᴴ * boundedInput M w (append t r d h) = 1 :=
  boundedInput_iso M w _ (append_iso ht r d h)

end FourierSchur.CutLaw

end
end

-- Row Recursion Split Circuit
section

/-! Algorithm 5.2, lines 3 and 7, on the padded physical register of a single word.
The input length and residual length are both retained after compaction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AlphabetMask AppendRoute BitCircuit RoutingCircuit NandCompiler Model
open SchurFront (zeroWord)
variable {M r d : ℕ}

def source (hd : 2 ≤ d) (z : Input M r d) :=
  (z.1,zeroWord (show 2 ≤ r+d from hd.trans (Nat.le_add_left _ _)) z.1 (first z))

def target (hd : 2 ≤ d) (z : Input M r d) :=
  ((z.1,retained z),(residualLength z,zeroWord hd (residualLength z) z.2.2.2))

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (z : Input M r d)

include hn in
theorem original_code :
    Coded r d z.1 (source hd z).2 (original z) := by
  constructor
  · intro i hi
    simp only [source,zeroWord,dif_pos hi]
    change Rotate r d (first z ⟨i.val,hi⟩).val
      (encoded M (fun l => spin r d (first z l)) i).val
    rw [encoded,dif_pos hi,digit_val ((spin_lt _).trans_le hn)]
    unfold Rotate spin
    split <;> simp [*]
  · intro i hi
    simp only [source,zeroWord,original,whole,encoded,dif_neg (not_lt.mpr hi),
      Fin.val_zero,and_self]

include hn in
theorem small_code :
    Coded 0 d (residualLength z) (target hd z).2.2 (small z) := by
  constructor
  · intro i hi
    change i.val < z.2.1.val at hi
    simp only [target,residualLength,zeroWord,small,compact,encoded,dif_pos hi,Rotate,
      Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact digit_val ((z.2.2.2 ⟨i.val,hi⟩).isLt.trans_le (by omega))
  · intro i hi
    change z.2.1.val ≤ i.val at hi
    simp only [target,residualLength,zeroWord,small,compact,encoded,dif_neg (not_lt.mpr hi),
      Fin.val_zero,and_self]

def forwardPrice (M : ℕ) :=
  M*unitPrice M + (charge M + ((charge M + readPrice M) + charge M)) + M*unitPrice M

def inversePrice (M : ℕ) := M*unitPrice M + charge M + M*unitPrice M

include hn in
theorem forward :
    From (source (M:=M) (r:=r) hd) (target hd) (forwardPrice M) := by
  have hM : 0 < M := by omega
  have fc := pack_digits (original_code hd hn) (by omega) hn
  have b := (From.self (source (M:=M) (r:=r) hd)).fst
  have q := b.pair (fc.trans (separate hM hn))
  let mid := fun y : Input M r d =>
    (y.1,retained y,residualLength y,small y)
  have s := From.self mid
  have bc := unpack_digits (small_code hd hn) (Nat.zero_add d) (by omega) (by omega)
  have nxt := (s.fst.pair s.snd.fst).pair (s.snd.snd.fst.pair (s.snd.snd.trans bc))
  have rel : From (source (M:=M) (r:=r) hd) mid
      (M*unitPrice M + (charge M + ((charge M + readPrice M) + charge M))) := by
    simpa only [Nat.zero_add] using! q
  have rel' : From mid (target hd) (M*unitPrice M) := by
    simpa only [Nat.zero_add] using! nxt
  exact rel.trans rel'

include hn in
theorem backward :
    From (target (M:=M) (r:=r) hd) (source hd) (inversePrice M) := by
  have hM : 0 < M := by omega
  have h := From.self (target (M:=M) (r:=r) hd)
  have hc := pack_digits (small_code hd hn) (by omega) (by omega)
  have q := ((h.snd.trans hc).pair h.fst.snd).trans (assemble hM hn)
  have b := unpack_digits (original_code hd hn) rfl (by omega) hn
  have rel : From (target (M:=M) (r:=r) hd) (fun y => (y.1,original y))
      (M*unitPrice M + charge M) := by
    simpa only [Nat.zero_add,Nat.add_zero] using! (h.fst.fst.pair q)
  have s := From.self (fun y : Input M r d => (y.1,original y))
  exact rel.trans (by simpa only [Nat.zero_add] using! s.fst.pair b)

end FourierSchur.RowRecursionSplit

end
end

-- Init Wires
section

/-! # Algorithm 5.3. Exact wiring on the two sides of parallel word preparation -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InitWires
open Model BitCircuit NandCompiler InitLayout InitPacking InitArray InitUniform
open GateBounds (load)
open Tableaux (Word)

variable {M d b : ℕ}

def front (M d b : ℕ) := InitConvert.budget M + InitArray.cost M d b

def back (M d b : ℕ) := InitArray.cost M d b + InitSuffix.cost M d + InitScatter.cost M d

def src (a : Input M) : Space (FourierCode.code M).wires :=
  load (FourierCode.code M).input a.val

def before (d b : ℕ) (a : Input M) : Space (width (Carrier M d b)) :=
  ∑ z : Index M, a.val z • ket (join (code (data z)) (code (start d b z.1)))

def after (d b : ℕ) (a : Input M) : Space (width (Carrier M d b)) :=
  ∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
    InitFlag.amplitude z.1.val d • ket (join (code (data z)) (code (dest b z.1 x)))

theorem setup (hm : 2 ≤ M) (d b : ℕ) :
    Reach (@src M) (before d b) (front M d b) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ :=
    (InitConvert.convert M hm).trans (InitArray.prepare M d b)
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  simp only [src,SignPost.load_eq,before,map_sum,map_smul,he]

theorem relabel (hm : 2 ≤ M) (hd : 2 ≤ d) (b : ℕ) :
    Reach (fun q : Sample M d =>
      ket (join (code (data q.1)) (code (dest b q.1.1 q.2))))
      (fun q => ket (code (frame (addr q)))) (back M d b) :=
  ((InitArray.unroll M d b).trans (InitSuffix.route M d)).trans
    (InitScatter.scatter hm hd)

theorem finish (hm : 2 ≤ M) (hd : 2 ≤ d) (b : ℕ) :
    Reach (@after M d b) (signal d) (back M d b) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := relabel hm hd b
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  have he' (z : Index M) (y : Word z.1.val d) :=
    he (⟨z,y⟩ : Sample M d)
  simp only [after,expansion,map_sum,map_smul,he']

theorem bounded (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    front M d b + back M d b ≤ 10^12*M*(b+1)^3 := by
  have h1 := InitBill.array hm hd hb
  have h2 := InitBill.suffix hm hd hb
  have h3 := InitBill.scatter hm hd hb
  have h4 := InitBill.raise M b
  have h5 : InitConvert.budget M ≤ 100000*M*(b+1)^3 := by
    apply (InitConvert.bounded M hm).trans
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.clog_le_of_le_pow (show M+1 ≤ 2^b by omega)) 1) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [Nat.mul_assoc (10^11)] at h3
  rw [Nat.mul_assoc 100000] at h5
  rw [Nat.mul_assoc (10^12),front,back]
  omega

end FourierSchur.InitWires

end
end
