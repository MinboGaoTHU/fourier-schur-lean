import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.RowOperations.LastRow
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.QueryCircuits.QueryScanSort
import Mathlib.Analysis.Real.Sqrt
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Fourier.BinaryTransform

-- Small Prepare Circuit
section

/-! A.7. Coherent preparation of square roots of a distribution from a
dyadic table with coordinatewise truncation. A single physical circuit
handles all valid score tables and returns the history to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit COneFlow COneError COneCost
open scoped Classical
variable {N L : ℕ} {X : Type}

def onTable (x : X → Scores N L) :
    Plan x (m:=digits N) (L:=L) (fun j => reading (x j)) 2 (ratioPrice N L)
      (Scores N L) (Addr N) where
  base := x
  state _ := seen
  init := (plan N L).init.restrict (fun j : X × Addr N => (x j.1,j.2))
  current i := ((plan N L).current i).restrict (fun j : X × Addr N => (x j.1,j.2))
  next i := ((plan N L).next i).restrict (fun j : X × Addr N => (x j.1,j.2))

def capacity (N L : ℕ) :=
  2 + ratioPrice N L + width (Scores N L) + width (Addr N)

def price (N L : ℕ) := (digits N+1)*per (capacity N L) L

theorem circuit (hN : N ≤ 2^L) (x : X → Scores N L) (d : X → Fin N → ℝ)
    (hs : ∀ j, ∑ i, d j i = 1)
    (he : ∀ j, Estimate (x j) (d j)) :
    ∃ a, a ≤ price N L ∧ ∃ c : Circuit (width (Scores N L) + digits N + a),
      c.length ≤ price N L ∧ ∃ f : X → Addr N → ℂ, Column x f a c ∧
        ∀ j, ∑ z, ‖f j z - (Real.sqrt (spread (d j) z) : ℂ)‖^2 ≤
          (5*(N:ℝ)*scale L)^2 := by
  have hm (j) := mass_pos hN (x j) (d j) (hs j) (he j)
  have hp : capacity N L ≤ (digits N+1) * capacity N L := Nat.le_mul_of_pos_left _ (by omega)
  have hw : width (Scores N L) ≤ capacity N L := by unfold capacity; omega
  have ht : 2 ≤ capacity N L := by unfold capacity; omega
  have hh : digits N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨a,ha,c,hc,f,hf,ef,_⟩ := perform (G:=capacity N L) (onTable x)
    (ht.trans hp) (by unfold capacity;omega) (hw.trans hp) (by unfold capacity;omega)
    (fun j => law (x j)) (fun j => spread (d j)) hh
    (fun j => law_nonneg _) (fun j => law_sum _ (hm j))
    (fun j => accurate hN _ (hm j))
    (fun j => close _ _ (hs j) (he j) (hm j))
  exact ⟨a,ha,c,hc,f,hf,ef⟩

end FourierSchur.SmallPrepare

end
end

-- Query Scan
section

/-! # Section 6.1. Mark every site by its paired-list and side-specific rank -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit
open CosetCode (address Addr)
variable {n w : ℕ}

def bundle (z : Input n w) := (side z,counters z)

theorem promote {X A : Type} [Encoding A] {f : X → A} (g : X → Fin n)
    (hg : From f (fun z => address (g z)) 0) :
    From f (fun z => idx n (g z).val) (9*bits n+9) := by
  have ht : HasCost (fun i : Addr n => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have hc := (hg.map ht).map (ElementaryBits.zero_extend _ (bits n))
  have h := hc.map (CapacityInput.limit_cost n)
  refine SparseLookup.from_eq (h.weaken (t:=9*bits n+9)
    (by unfold bits CapacityCircuit.bits; omega)) ?_
  intro x
  have he : ((toBits (address (g x))).setWidth (bits n)).toNat = (g x).val := by
    rw [BitVec.toNat_setWidth,toBits_val]
    exact Nat.mod_eq_of_lt ((show (g x).val < 2*n+1 by omega).trans_le (Nat.le_pow_clog
      (by decide) _))
  unfold CapacityInput.limit
  rw [dif_pos (by change ((toBits (address (g x))).setWidth (bits n)).toNat ≤ _; omega)]
  exact Fin.ext (he.trans (idx_val _ (by omega)).symm)

theorem mark_cost (n w : ℕ) : From (@bundle n w) marks (n*(30*bits n+32)) := by
  apply From.tab
  intro i
  have h := From.self (@bundle n w)
  have hp := promote (fun z : Input n w => pair z i) (h.snd.fst.get i)
  have hs : From (@bundle n w) (fun z => (z i).2) 0 := h.fst.get i
  have hd : From (@bundle n w) (fun z => idx n (pos z i)) (bits n*3) := by
    have sel := hs.select (h.snd.snd.snd.fst.get i) (h.snd.snd.fst.get i)
    rw [Nat.zero_add] at sel
    refine SparseLookup.from_eq sel ?_
    intro z
    change (if (z i).2 then idx n (before z i true) else idx n (before z i false)) =
      idx n (before z i (z i).2)
    cases (z i).2 <;> rfl
  have hx : From (@bundle n w) (fun z => idx n (freq z i false)) 0 := h.snd.snd.snd.snd.fst.get i
  have hy : From (@bundle n w) (fun z => idx n (freq z i true)) 0 := h.snd.snd.snd.snd.snd.get i
  have he (z : Input n w) : idx n (freq z i false) < idx n (freq z i true) ↔
      freq z i false < freq z i true := by
    have h₁ := freq_le z i false
    have h₂ := freq_le z i true
    exact idx_lt (by omega) (by omega)
  have hl : From (@bundle n w) (fun z => idx n (len z i)) (4*bits n+5+bits n*3) := by
    refine SparseLookup.from_eq (hx.max hy (fin_compare _)) ?_
    intro z
    by_cases e : freq z i false < freq z i true
    · rw [len,max_eq_right ((he z).mpr e).le,max_eq_right e.le]
    · rw [len,max_eq_left (le_of_not_gt (mt (he z).mp e)),max_eq_left (le_of_not_gt e)]

  have ha : From (@bundle n w) (fun z => anchor z i) (0+(4*bits n+5)+1) := by
    refine SparseLookup.from_eq (PrefixCircuit.gate (fun x y => decide (x = y)) hs
      (hy.compare hx (fin_compare _))) ?_
    intro z
    simp only [anchor,he]
  exact (hp.pair (hs.pair (hd.pair (hl.pair ha)))).weaken (by omega)

theorem finish_size (hn : 0 < n) (w : ℕ) :
    0+(13*budget n w+(7*charge n w+5*budget n w))+n*(30*bits n+32) ≤ n*rate n w := by
  let L := w+bits n+1
  have h : n*L ≤ n*L^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have h₂ : n*(30*bits n+32) ≤ n*(32*L) := Nat.mul_le_mul_left _ (by unfold L; omega)
  change 0+(13*(n*(2000000*L^3))+(7*(2+n*(100*L))+5*(n*(2000000*L^3))))+
      n*(30*bits n+32) ≤ n*(10000000000*L^3)
  nlinarith only [h,h₂,hn,Nat.le_mul_of_pos_right n (show 0 < L by unfold L; omega)]

theorem compile (n w : ℕ) :
    From (fun z : Input n w => z) marks (n*rate n w) := by
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    rw [zero_mul]
    exact From.wires (fun i => Fin.elim0 i)
  have hs : From (@src n w) side 0 := From.wires (fun i => ((From.self _).get i).snd)
  have r := (frame_cost h w).trans (counter_cost n w)
  exact ((hs.pair r).trans (mark_cost n w)).weaken (finish_size h w)

end FourierSchur.QueryScan

end
end

-- Small Rows Locate
section

/-! A.7. Drop records have pairwise distinct zero-based indices.
Every other record has the reserved index k and zero payload. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner SmallCornersBits BitCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ} {s : Shape k}

def indexed (x y : Profile k) (j : Fin k) : Index k × Index k :=
  if dropAt x j.val then (ranks x j.val,y j) else (idx k k,0)

def keys (k : ℕ) (i : Fin (cap k)) : Index k := idx k i.val
def lookupValue (s : Shape k) (y : Profile k) (i : Fin (cap k)) : Index k :=
  if h : i.val < count s then y (ordered s ⟨i.val,h⟩).val else 0

theorem cap_k (k : ℕ) : cap k ≤ k+1 := by
  have h := Nat.sqrt_le (2*k)
  have : Nat.sqrt (2*k) ≤ k := by nlinarith
  exact Nat.succ_le_succ this

theorem keys_injective (k : ℕ) : Function.Injective (keys k) := by
  intro i j e
  have ei : i.val ≤ k := Nat.le_of_lt_succ (i.isLt.trans_le (cap_k k))
  have ej : j.val ≤ k := Nat.le_of_lt_succ (j.isLt.trans_le (cap_k k))
  have h := congrArg Fin.val e
  rw [keys,keys,idx_val ei,idx_val ej] at h
  exact Fin.ext h

theorem count_bound (s : Shape k) : count s ≤ k :=
  (Finset.card_le_univ _).trans (Fintype.card_fin k).le

theorem at_down (y : Profile k) (j : Down s) :
    indexed (profile s) y j.val = (keys k (down s j), y j.val) := by
  rw [indexed,if_pos ((drop_profile s _).mpr j.property),rank_profile s _ j.val.isLt.le,
    prior_addr,keys]

theorem selected (y : Profile k) (j : Down s) :
    lookupValue s y (down s j) = y j.val := by
  rw [lookupValue,dif_pos ((down_range _ _).mp ⟨j,rfl⟩)]
  change y (ordered s ((ordered s).symm j)).val = _
  rw [Equiv.apply_symm_apply]

theorem no_hit (y : Profile k) (i : Fin (cap k)) (h : keys k i = idx k k) :
    lookupValue s y i = 0 := by
  have hi : i.val ≤ k := Nat.le_of_lt_succ (i.isLt.trans_le (cap_k k))
  have he := congrArg Fin.val h
  rw [keys,idx_val hi,idx_val le_rfl] at he
  rw [lookupValue,dif_neg (by have := count_bound s; omega)]

theorem correct (s : Shape k) (y : Profile k) (j : Fin k) :
    let v := indexed (profile s) y j
    ∃ i : Index k, v.1 = i ∧ v.2 =
      (if h : i ∈ Set.range (keys k) then lookupValue s y h.choose else 0) := by
  intro v
  refine ⟨v.1,rfl,?_⟩
  by_cases hd : lengths s (j.val+1) < lengths s j.val
  · let u : Down s := ⟨j,hd⟩
    have hv : v = (keys k (down s u),y j) := at_down y u
    rw [hv]
    simp only
    have h : keys k (down s u) ∈ Set.range (keys k) := ⟨_,rfl⟩
    rw [dif_pos h,keys_injective k h.choose_spec,selected]
  · have hv : v = (idx k k,0) := if_neg (mt (drop_profile s _).mp hd)
    rw [hv]
    simp only
    split
    · rename_i h
      exact (no_hit y _ h.choose_spec).symm
    · rfl

theorem same_key (s : Shape k) (y : Profile k) (i j : Fin k)
    (e : (indexed (profile s) y i).1 = (indexed (profile s) y j).1) :
    (indexed (profile s) y i).2 = (indexed (profile s) y j).2 := by
  obtain ⟨u,hu,eu⟩ := correct s y i
  obtain ⟨v,hv,ev⟩ := correct s y j
  have he := hu.symm.trans (e.trans hv)
  rw [he] at eu
  exact eu.trans ev.symm

theorem hit (s : Shape k) (y : Profile k) (i : Fin (cap k)) :
    Match (indexed (profile s) y) (keys k i) (lookupValue s y i) := by
  constructor
  · intro j h
    obtain ⟨u,hu,eu⟩ := correct s y j
    have e := hu.symm.trans h
    rw [e] at eu
    have hr : keys k i ∈ Set.range (keys k) := ⟨i,rfl⟩
    rw [dif_pos hr,keys_injective k hr.choose_spec] at eu
    exact eu.le
  · intro hn
    have hi : i.val < count s := by
      by_contra h
      exact hn (dif_neg h)
    obtain ⟨j,rfl⟩ := (down_range _ _).mpr hi
    exact ⟨j.val,by rw [at_down],by rw [at_down,selected]⟩

end FourierSchur.SmallRows

end
end

-- Init Uniform
section

/-! # Algorithm 5.3. Live digits range over words and inactive digits are zero -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open scoped Classical
namespace FourierSchur.InitUniform
open Tableaux
variable {M d : ℕ}

abbrev Choices (k : Fin (M+1)) (d : ℕ) :=
  ∀ i : Fin M, ↥(Finset.Iic (boundDigit d k i))

theorem bound_val (hd : 2 ≤ d) (k : Fin (M+1)) (i : Fin M) (hi : i.val < k.val) :
    (boundDigit d k i).val = d-1 := by
  have := Nat.le_pow_clog (by decide : 1 < 2) d
  simp [boundDigit,hi,Fin.ofNat,w,Nat.mod_eq_of_lt (show d-1 < 2^(Nat.clog 2 d) by omega)]

theorem value_val (k : Fin (M+1)) (x : Word k.val d) (i : Fin M) (hi : i.val < k.val) :
    (value k x i).val = (x ⟨i.val,hi⟩).val := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) d
  simp [value,hi,Fin.ofNat,w,Nat.mod_eq_of_lt ((x ⟨i.val,hi⟩).isLt.trans_le h)]

theorem value_le (hd : 2 ≤ d) (k : Fin (M+1)) (x : Word k.val d) (i : Fin M) :
    value k x i ≤ boundDigit d k i := by
  by_cases hi : i.val < k.val
  · rw [Fin.le_def,value_val _ _ _ hi,bound_val hd _ _ hi]
    omega
  · simp [value,boundDigit,hi]

def index (k : Fin (M+1)) (i : Fin k.val) : Fin M := ⟨i.val,by omega⟩

theorem choice_lt (hd : 2 ≤ d) (k : Fin (M+1)) (y : Choices k d) (i : Fin k.val) :
    (y (index k i)).val.val < d := by
  have h := Fin.le_def.mp (Finset.mem_Iic.mp (y (index k i)).property)
  rw [bound_val hd k (index k i) i.isLt] at h
  omega

def words (hd : 2 ≤ d) (k : Fin (M+1)) : Word k.val d ≃ Choices k d where
  toFun x i := ⟨value k x i,Finset.mem_Iic.mpr (value_le hd k x i)⟩
  invFun y i := ⟨(y (index k i)).val.val, choice_lt hd k y i⟩
  left_inv x := by
    funext i
    exact Fin.ext (value_val k x (index k i) i.isLt)
  right_inv y := by
    funext i
    apply Subtype.ext
    apply Fin.ext
    by_cases hi : i.val < k.val
    · exact value_val k (fun j => ⟨(y (index k j)).val.val, choice_lt hd k y j⟩) i hi
    · have hy := Fin.le_def.mp (Finset.mem_Iic.mp (y i).property)
      simp [boundDigit,hi] at hy
      simp [value,hi,hy]

theorem count (hd : 2 ≤ d) (k : Fin (M+1)) :
    d^k.val = ∏ i, ((boundDigit d k i).val+1) := by
  have h : Fintype.card (Word k.val d) = d^k.val := by simp [Tableaux.Word]
  rw [← h,Fintype.card_congr (words hd k)]
  unfold Choices
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_coe,Fin.card_Iic]

theorem product (hd : 2 ≤ d) (k : Fin (M+1)) :
    (∏ i, (Real.sqrt (((boundDigit d k i).val:ℝ)+1):ℂ)⁻¹) = InitFlag.amplitude k.val d := by
  rw [InitFlag.amplitude,← Nat.cast_pow,count hd k,Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),Complex.ofReal_prod,Finset.prod_inv_distrib]
  simp only [Nat.cast_add,Nat.cast_one]

end FourierSchur.InitUniform
end

/-! # Algorithm 5.3. Tensor product identity on the encoded data array -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler FisherParallel GridTensorCore
open UniformDigitClean (init target)
variable {M d n : ℕ} {I : Type} [Fintype I]

def array (I : Type) [Fintype I] (n : ℕ) :
    GridTensorCore.Wires (fun _ : I => n) (width (I → Raw n)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc I n)

theorem read_array (x : I → Raw n) :
    read (array I n) (code x) = fun i => (x i).val := by
  funext i j
  exact code_loc x i j

theorem pure_array (x : I → Raw n) :
    state (array I n) (fun i => ket (x i).val) = ket (code x) := by
  apply PiLp.ext
  intro b
  rw [state_at]
  by_cases h : b = code x
  · subst b
    rw [read_array]
    simp [ket]
  · have hn := (read (array I n)).injective.ne h
    rw [read_array] at hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
    simp [ket,h]

theorem sum_eval (v : I → Space n) (x : Bits n) :
    (∑ i, v i) x = ∑ i, v i x := by
  rw [← UniformDigitCore.ket_read,inner_sum]
  simp only [UniformDigitCore.ket_read]

theorem distribute [DecidableEq I] (J : I → Type) [∀ i, Fintype (J i)] (x : ∀ i, J i → Raw n)
    (a : I → ℂ) :
    state (array I n) (fun i => a i • ∑ j, ket (x i j).val) =
      ∑ y : (∀ i, J i), (∏ i, a i) • ket (code (fun i => x i (y i))) := by
  apply PiLp.ext
  intro b
  rw [state_at,sum_eval]
  simp only [PiLp.smul_apply,smul_eq_mul,sum_eval,Finset.prod_mul_distrib,Fintype.prod_sum,
    ← pure_array,state_at,Finset.mul_sum]

theorem initial (d b : ℕ) (k : Fin (M+1)) :
    state (array (Fin M) (w d + w d + w d + m b))
      (fun i => init (boundDigit d k i) (m b)) = ket (code (start d b k)) :=
  pure_array (start d b k)

theorem final (hd : 2 ≤ d) (b : ℕ) (k : Fin (M+1)) :
    state (array (Fin M) (w d + w d + w d + m b))
      (fun i => target (boundDigit d k i) (m b)) =
    ∑ x : Tableaux.Word k.val d, InitFlag.amplitude k.val d • ket (code (dest b k x)) := by
  let S := fun i => Finset.Iic (boundDigit d k i)
  let x := fun i (j : ↥(S i)) => row (m b) (boundDigit d k i) j.val
  let a := fun i => (Real.sqrt (((boundDigit d k i).val:ℝ)+1):ℂ)⁻¹
  have hh (i : Fin M) :
      target (boundDigit d k i) (m b) = a i • ∑ j : ↥(S i), ket (x i j).val := by
    exact congrArg (fun v => a i • v) (Finset.sum_attach (S i)
      (fun j => ket (row (m b) (boundDigit d k i) j).val)).symm
  simp only [hh]
  rw [distribute (fun i => ↥(S i)) x a]
  unfold a
  rw [product hd]
  exact (Equiv.sum_comp (words hd k) (fun y : Choices k d =>
    InitFlag.amplitude k.val d • ket (code (fun i => x i (y i))))).symm

end FourierSchur.InitUniform
end

/-! # Algorithm 5.3. One uniform-word preparation for all lengths and permutations

The index register is passive. This keeps approximation errors for
different permutations or lengths in orthogonal subspaces.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler InitLayout
open UniformDigitClean (init target)
open UniformDigitIsometry (target_inner)
open UniformDigitCore (size)
open HodgeLift (mix passive)
variable {M d b : ℕ}

def budget (M d b : ℕ) := M * (UniformDigit.cost (w d) b + 14*w d)
def error (b : ℕ) := (2:ℝ)⁻¹ ^ (8*b)

theorem bound (M d b : ℕ) (_hm : 2 ≤ M) (_hd : 2 ≤ d) (hb : d ≤ 2^b) :
    budget M d b ≤ 10^50*M*(b+1)^20 := by
  rw [budget,mul_comm (10^50),mul_assoc]
  apply Nat.mul_le_mul_left
  apply (UniformDigitIsometry.cost_le (Nat.clog_le_of_le_pow hb)).trans
  exact Nat.mul_le_mul (by unfold UniformDigitIsometry.C; norm_num)
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem digit (l b : ℕ) (hl : 0 < l) :
    ∃ c : Circuit (size l (m b)), c.length ≤ UniformDigit.cost l b + 14*l ∧
      ∀ x : RoutingRecord.Word l, ‖run c (init x (m b)) - target x (m b)‖ ≤ error b := by
  obtain ⟨c,hc,he⟩ := UniformDigitClean.clean l b hl
  refine ⟨c,hc,fun x => ?_⟩
  let ψ := EuclideanSpace.single x (1 : ℂ)
  have hs (G : RoutingRecord.Word l → Space (size l (UniformDigit.steps b))) : ∑ y, ψ y • G y = G x := by
    rw [Finset.sum_eq_single x]
    · simp [ψ]
    · intro y _ hy; simp [ψ,hy]
    · simp
  have h := he (fun y => ψ y)
  change ‖run c (∑ y, ψ y • init y (UniformDigit.steps b)) - ∑ y, ψ y • target y (UniformDigit.steps b)‖ ≤
    ((2:ℝ)^b)⁻¹ ^ 8 * ‖ψ‖ at h
  rw [hs,hs,show ‖ψ‖ = 1 by simp [ψ],mul_one] at h
  rw [error,Nat.mul_comm 8,pow_mul,inv_pow]
  exact h

theorem norm_target {l : ℕ} (x : RoutingRecord.Word l) (n : ℕ) :
    ‖target x n‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),target_inner,if_pos rfl]
  simp

theorem parallel (M d b : ℕ) (hd : 2 ≤ d) :
    Close (fun k : Fin (M+1) => ket (code (start d b k)))
      (fun k => ∑ x : Tableaux.Word k.val d, InitFlag.amplitude k.val d • ket (code (dest b k x)))
      (budget M d b) (M * error b) := by
  obtain ⟨c,hc,he⟩ := digit (w d) b (Nat.clog_pos (by decide) hd)
  let L := array (Fin M) (size (w d) (m b))
  let X := fun (k : Fin (M+1)) i => init (boundDigit d k i) (m b)
  let Y := fun (k : Fin (M+1)) i => target (boundDigit d k i) (m b)
  have hx (k : Fin (M+1)) (i : Fin M) : ‖X k i‖ ≤ 1 := by simp [X,init,ket]
  have hy (k : Fin (M+1)) (i : Fin M) : ‖Y k i‖ ≤ 1 := norm_target _ _
  obtain ⟨C,hC,h⟩ := GridTensorCore.parallel L (fun _ => c) X Y (fun _ => error b) hx hy
    (fun k i => he (boundDigit d k i))
  refine ⟨_,le_rfl,le_rfl,Nat.le_add_right ..,Nat.le_add_right ..,C,?_,?_⟩
  · rw [hC,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact Nat.mul_le_mul_left M hc
  · intro k
    rw [ReachPad_self,ReachPad_self]
    dsimp only
    rw [← initial d b k,← final hd b k]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h k

theorem unit (a : Input M) : ∑ z, ‖a.val z‖^2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Index M => ℂ) (WithLp.toLp 2 a.val)
  rw [a.property,one_pow] at h
  exact h.symm

theorem uniform (M d b : ℕ) (_hm : 2 ≤ M) (hd : 2 ≤ d) (_hb : d ≤ 2^b) :
    Close (fun a : Input M => ∑ z, a.val z • ket (join (code (data z)) (code (start d b z.1))))
      (fun a => ∑ z, a.val z • ∑ x : Tableaux.Word z.1.val d,
        InitFlag.amplitude z.1.val d • ket (join (code (data z)) (code (dest b z.1 x))))
      (budget M d b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by
  have h := (parallel M d b hd).reindex (fun z : Index M => z.1)
  have p := HodgeLift.coherent h (by unfold error; positivity) (fun z => code (data z))
    (Encoding.inj.comp (data_injective M)) (fun a : Input M => a.val) unit
  unfold mix passive at p
  simp only [map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at p
  exact p

end FourierSchur.InitUniform
end

end

-- Hodge Packed
section

/-! # D.3. Normalized alternating expansion on both sides of the complement -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec RectHodge
variable {N v d k n : ℕ} {m : Word k v} {u : Word n v}

def scale (m : Word k v) : ℂ := (Real.sqrt (Fintype.card (Stab m)):ℂ)

theorem scale_ne (m : Word k v) : scale m ≠ 0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.mpr (stab_pos m)).ne'

theorem scale_sq (m : Word k v) : scale m * scale m = (Fintype.card (Stab m):ℂ) := by
  rw [scale,← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem scale_norm (m : Word k v) : ‖scale m‖^2 = (Fintype.card (Stab m):ℝ) := by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem scale_factor (m : Word k v) (u : Word n v) :
    (factor m u:ℂ) = scale m * scale u := by
  rw [factor,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  rfl

theorem scaled_hodge {a : Word k d} {b : Word n d} {y : Word k d} {z : Word n d}
    {f : Word n d → ℂ} (hf : fills m u a b) (ha : alt u f) (hy : fills m u y z) :
    scale m * hodge m u a b f y = scale u * f z * kernel m u a b y z := by
  change scale m * (raw m u a b f y / (factor m u:ℂ)) = _
  rw [on_fiber hf ha hy,scale_factor,← scale_sq,← mul_div_assoc]
  apply (div_eq_iff (mul_ne_zero (scale_ne m) (scale_ne u))).mpr
  ring

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

def wedge (m : Word k v) (x : Word k d) (G : Word k d → E) :=
  ∑ p : Stab m, Coset.amp (Stab m) • sign p.val • G (x ∘ p.val)

theorem expand_wedge (hm : Monotone m) {f : Word k d → ℂ} (ha : alt m f)
    (G : Word k d → E) :
    ∑ x, f x • G x =
      ∑ x : Ordered m d, (scale m * f x.val) • wedge m x.val G := by
  rw [HodgeOrbit.expand hm ha]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wedge,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul,smul_smul]
  congr 1
  change sign p.val * f x.val = scale m * f x.val * (scale m)⁻¹ * sign p.val
  field_simp [scale_ne]

theorem scaled_norm (hm : Monotone m) {f : Word k d → ℂ} (ha : alt m f) :
    ∑ x : Ordered m d, ‖scale m * f x.val‖^2 = ∑ w, ‖f w‖^2 := by
  have h := Fintype.sum_of_injective _ (HodgeOrbit.injective d hm)
    (fun q => ‖f (HodgeOrbit.act q)‖^2) (fun w => ‖f w‖^2)
  rw [Fintype.sum_prod_type] at h
  have he : ∀ w ∉ Set.range (HodgeOrbit.act (d:=d) (m:=m)), ‖f w‖^2 = 0 := by
    intro w hw
    have hh : f w = 0 := by
      by_contra hn
      obtain ⟨y,hy,p,hp⟩ := HodgeOrbit.representative hm (RectDet.injective ha hn)
      exact hw ⟨(⟨y,hy⟩,p),hp.symm⟩
    simp [hh]
  rw [← h he (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul,mul_pow,scale_norm]
  have h₁ (p : Stab m) : ‖f (HodgeOrbit.act (x,p))‖^2 = ‖f x.val‖^2 := by
    rw [HodgeOrbit.act,ha _ p.property,norm_mul,sign_abs,one_mul]
  simp only [h₁,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

abbrev Index (N d v : ℕ) := Σ i : Config N d v, Ordered i.u d

def edge (r : Index N d v) := r.1.joined r.2

def leftCoeff (f : Input N d v) (r : Index N d v) : ℂ :=
  scale r.1.u * f.val r.1 r.2.val

def phase (r : Index N d v) : ℂ :=
  kernel r.1.m r.1.u r.1.a r.1.b (r.1.mate r.2).val r.2.val

def rightCoeff (f : Input N d v) (r : Index N d v) : ℂ := leftCoeff f r * phase r

theorem expanded_unit {I : Type} [Fintype I] (k : I → ℕ) (m : ∀ i, Word (k i) v)
    (hm : ∀ i, Monotone (m i)) (f : ∀ i, Word (k i) d → ℂ) (hf : ∀ i, alt (m i) (f i)) :
    ∑ r : Σ i, Ordered (m i) d, ‖scale (m r.1) * f r.1 r.2.val‖^2 =
      ∑ i, ∑ z, ‖f i z‖^2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact scaled_norm (hm i) (hf i)

theorem left_unit (f : Input N d v) : ∑ r, ‖leftCoeff f r‖^2 = 1 :=
  (expanded_unit (fun i : Config N d v => i.n) (fun i => i.u) (fun i => i.hu)
    f.val f.property.1).trans f.property.2

theorem right_unit (f : Input N d v) : ∑ r, ‖rightCoeff f r‖^2 = 1 := by
  rw [← left_unit f]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rightCoeff,norm_mul,phase,kernel_abs r.1.hf (r.1.mate_full r.2),mul_one]

theorem left_expansion (f : Input N d v) (G : ∀ i : Config N d v, Word i.n d → E) :
    ∑ i, ∑ z, f.val i z • G i z =
      ∑ r, leftCoeff f r • wedge r.1.u r.2.val (G r.1) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => expand_wedge i.hu (f.property.1 i) (G i)

theorem right_expansion (f : Input N d v) (G : ∀ i : Config N d v, Word i.k d → E) :
    ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • G i y =
      ∑ r, rightCoeff f r • wedge r.1.m (r.1.mate r.2).val (G r.1) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := f.property.1 i
  rw [expand_wedge i.hm (alternating i.hf ha), ← Equiv.sum_comp i.mate]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scaled_hodge i.hf ha (i.mate_full z)]
  rfl

theorem left_unique : Function.Injective
    (fun r : Index N d v => (r.1.C,CosetPad.pad r.1.hn r.2.val)) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  obtain rfl := Config.injective (Prod.mk.inj h).1
  obtain rfl : z = w := Subtype.ext (CosetPad.pad_injective i.hn (Prod.mk.inj h).2)
  rfl

theorem right_unique : Function.Injective
    (fun r : Index N d v => (r.1.C,CosetPad.pad r.1.hk (r.1.mate r.2).val)) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  obtain rfl := Config.injective (Prod.mk.inj h).1
  obtain rfl : z = w := i.mate.injective
    (Subtype.ext (CosetPad.pad_injective i.hk (Prod.mk.inj h).2))
  rfl

end FourierSchur.HodgeData
end

/-! # D.3. Coherent preparation of an arbitrary family of alternating orbit sums -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeSpread
open Model NandCompiler BitCircuit RectSpec RoutingCircuit HodgeRoute HodgeLift HodgeData
open Tableaux (Word)
open CosetPad (pad perm)
open CosetCode (images)
open ShuffleLift (slot_ket)
open GridFlagAux (code_pair pack_turn)
variable {I A T : Type} [Encoding T] {N d v : ℕ}

def price (N v : ℕ) (δ : ℝ) := CosetCode.m N + SchurFront.cosetBill N (v+N) δ +
  HodgeParity.cost N

def signed (k : I → ℕ) (hk : ∀ i, k i ≤ N) (m : ∀ i, Word (k i) v) (i : I) :=
  ∑ p : Stab (m i), Coset.amp (Stab (m i)) • sign p.val •
    ket (code (pad (hk i) (m i),images (perm (hk i) p.val)))

theorem prepare (hN : 2 ≤ N) (k : I → ℕ) (hk : ∀ i, k i ≤ N) (m : ∀ i, Word (k i) v)
    (hm : ∀ i, Monotone (m i)) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun i => ket (code (pad (hk i) (m i)))) (signed k hk m) (price N v δ) δ := by
  let D := fun i => Stab (m i)
  have hp := ((HodgeParity.reach N).reindex
    (fun q : Σ i, D i => perm (hk q.1) q.2.val)).left
      (fun q => code (pad (hk q.1) (m q.1)))
  have hs := hp.sum (J := D) (fun i _ => Coset.amp (D i))
  have ht : Reach (fun i => ∑ p : Stab (m i), Coset.amp (Stab (m i)) •
      ket (code (pad (hk i) (m i),images (perm (hk i) p.val))))
      (signed k hk m) (HodgeParity.cost N) := by
    simp only [slot_ket,pack_turn,map_smul,sign_perm] at hs
    unfold signed
    simp only [code_pair]
    exact hs
  exact ((HodgePrepare.prepare hN k hk m hm δ hδ hδ').trans ht.close).mono le_rfl (by simp)

def payload (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N) (x : ∀ i, Word (k i) d) :=
  fun i => code (c i,pad (hk i) (x i))

def spread (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d) :=
  fun i => wedge (m i) (x i) (fun y => ket (code (c i,pad (hk i) y)))

theorem deliver (hN : 2 ≤ N) (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d)
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0) :
    Reach (passive (payload c k hk x) (signed k hk m))
      (spread c k hk m x) (lastFee T N d v) := by
  let D := fun i => Stab (m i)
  let j : (Σ i, D i) → I := Sigma.fst
  have h := HodgeRoute.last hN (fun q => c (j q)) (fun q => k (j q)) (fun q => hk (j q))
    (fun q => m (j q)) (fun q => x (j q)) (fun q => q.2) (fun q => hm (j q))
    (fun q => hx (j q)) (hc.restrict j)
  have hs := h.sum (J := D) (fun i p => Coset.amp (D i) * sign p.val)
  unfold passive payload signed spread wedge
  simp only [map_sum,map_smul,slot_ket,pack_turn,
    code_pair,smul_smul]
  simp only [code_pair] at hs
  exact hs

def cost (T : Type) [Encoding T] (N d v : ℕ) (δ : ℝ) :=
  firstFee T N d v + price N v δ + lastFee T N d v

theorem coherent_spread [Fintype I] (hN : 2 ≤ N)
    (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d)
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0)
    (hi : Function.Injective (fun i => (c i,pad (hk i) (x i))))
    (a : A → I → ℂ) (ha : ∀ b, ∑ i, ‖a b i‖^2 = 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (fun i => ket (payload c k hk x i)) a)
      (mix (spread c k hk m x) a) (cost T N d v δ) δ := by
  have h₀ : Reach (fun i => ket (payload c k hk x i))
      (passive (payload c k hk x) (fun i => ket (code (pad (hk i) (m i)))))
      (firstFee T N d v) := by
    have ht := HodgeRoute.first c (fun i => pad (hk i) (x i)) _ hc
    unfold passive payload
    simp only [slot_ket,pack_turn,code_pair]
    simp only [code_pair] at ht
    exact ht
  have h₁ := HodgeLift.coherent (prepare hN k hk m hm δ hδ hδ') hδ.le
    (payload c k hk x) (Encoding.inj.comp hi) a ha
  have h₂ := deliver hN c k hk m x hm hx hc
  exact (((exact_mix h₀ a).close.trans h₁).trans (exact_mix h₂ a).close).mono le_rfl (by simp)

end FourierSchur.HodgeSpread
end

/-! # D.3. Coherent lifting to the two sides of the complement -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeCircuit
open Model BitCircuit NandCompiler RoutingCircuit RectSpec HodgeData
open HodgeCode (reg)
open HodgeLift (mix exact_mix)
open CosetPad (pad)
variable {N d v : ℕ} {δ : ℝ}

def leftSorted (r : Index N d v) := ket (code (r.1.C, pad r.1.hn r.2.val))
def rightSorted (r : Index N d v) := ket (code (r.1.C, pad r.1.hk (r.1.mate r.2).val))

def leftWord (p : Σ i : Config N d v, Tableaux.Word i.n d) :=
  ket (code (p.1.C,pad p.1.hn p.2))

def rightWord (p : Σ i : Config N d v, Tableaux.Word i.k d) :=
  ket (code (p.1.C,pad p.1.hk p.2))

def leftPacked (f : Input N d v) :=
  ∑ i : Config N d v, ∑ z, f.val i z • leftWord ⟨i,z⟩

def rightPacked (f : Input N d v) :=
  ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • rightWord ⟨i,y⟩

theorem pack_left (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (source (N:=N) (v:=v) hd) leftPacked (HodgePort.cost N d v) := by
  have h := exact_mix (HodgePort.input N d v hN hd)
    (fun f : Input N d v => fun p => f.val p.1 p.2)
  unfold mix at h
  simp only [Fintype.sum_sigma] at h
  exact h

theorem pack_right (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (target (N:=N) (v:=v) hd) rightPacked (HodgePort.cost N d v) := by
  have h := exact_mix (HodgePort.output N d v hN hd)
    (fun f : Input N d v => fun p => hodge p.1.m p.1.u p.1.a p.1.b (f.val p.1) p.2)
  unfold mix at h
  simp only [Fintype.sum_sigma] at h
  exact h

def spreadBill (N d v : ℕ) := HodgeSpread.cost (HodgeCode.Control N d v) N d v

theorem expand_left (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (leftSorted (N:=N) (d:=d) (v:=v)) leftCoeff) leftPacked (spreadBill N d v δ) δ := by
  let c := fun r : Index N d v => r.1.C
  let k := fun r : Index N d v => r.1.n
  let hk := fun r : Index N d v => r.1.hn
  let m := fun r : Index N d v => r.1.u
  let x := fun r : Index N d v => r.2.val
  have he : @leftPacked N d v = mix (HodgeSpread.spread c k hk m x) leftCoeff := by
    funext f
    exact left_expansion f (fun i z => leftWord ⟨i,z⟩)
  rw [he]
  exact HodgeSpread.coherent_spread hN c k hk m x (fun r => r.1.hu) (fun r => r.2.property)
    (From.self c).snd.snd.fst left_unique _ left_unit δ hδ hδ'

theorem expand_right (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (rightSorted (N:=N) (d:=d) (v:=v)) rightCoeff) rightPacked (spreadBill N d v δ) δ := by
  let c := fun r : Index N d v => r.1.C
  let k := fun r : Index N d v => r.1.k
  let hk := fun r : Index N d v => r.1.hk
  let m := fun r : Index N d v => r.1.m
  let x := fun r : Index N d v => (r.1.mate r.2).val
  have he : @rightPacked N d v = mix (HodgeSpread.spread c k hk m x) rightCoeff := by
    funext f
    exact right_expansion f (fun i y => rightWord ⟨i,y⟩)
  rw [he]
  exact HodgeSpread.coherent_spread hN c k hk m x (fun r => r.1.hm)
    (fun r => (r.1.mate r.2).property) (From.self c).snd.fst right_unique _ right_unit δ hδ hδ'

end FourierSchur.HodgeCircuit
end

end

-- Schur Variable Budget
section

/-! Theorem 3.1. One logarithmic exponent for coherent lengths, including
the extension of the alphabet from d to d+n and all wiring costs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurVariableBudget
open SchurBudget (Controlled times plus argument power constant)

def extra (b : ℕ) := 200000*(b+1) + 50000000000*(b+1)^4

theorem control : Controlled extra :=
  plus (times (constant 200000) (plus argument (constant 1)))
    (times (constant 50000000000) (power 4 (plus argument (constant 1))))

theorem alphabet (n d : ℕ) (hd : 2 ≤ d) :
    Nat.clog 2 (d+n) ≤ Nat.clog 2 d * (Nat.clog 2 (n+1)+1) := by
  have h : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have h₁ : d+n ≤ 2^(Nat.clog 2 d + Nat.clog 2 (n+1)) := by
    rw [pow_add]
    exact (show d+n ≤ d*(n+1) by nlinarith).trans
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply (Nat.clog_le_of_le_pow h₁).trans
  rw [Nat.mul_add,Nat.mul_one,add_comm]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h) _

theorem overhead (n d : ℕ) (hd : 2 ≤ d) :
    100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)
      + 50000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^4 ≤
    n*Nat.clog 2 d*extra (Nat.clog 2 (n+1)) := by
  have hm : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have h₁ : Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1 ≤
      2*(Nat.clog 2 d*(Nat.clog 2 (n+1)+1)) := by
    have ha := Nat.le_mul_of_pos_left (Nat.clog 2 (n+1)+1) hm
    have hb := alphabet n d hd
    omega
  have h₂ := Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.le_succ n))) 4
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
    (Nat.mul_le_mul_left _ h₂)).trans (le_of_eq (by simp only [extra,Nat.succ_eq_add_one]; ring))

theorem absorb {R : ℝ} (hR : 2 ≤ R) (p q : ℕ) :
    R^p + R^q ≤ R^(max p q+1) := by
  have hr : 1 ≤ R := by linarith
  rw [pow_succ]
  refine (add_le_add (pow_le_pow_right₀ hr (le_max_left p q))
    (pow_le_pow_right₀ hr (le_max_right p q))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hR (by positivity)

theorem full (tariff : Polynomial ℕ) :
    ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ∃ L : ℕ, 32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 ∧
      ((SchurFront.budget n (d+n) (δ/3) + 100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)
        + (50000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^4
          + 4*(n*Nat.clog 2 (d+n)*tariff.eval L)) : ℕ):ℝ)
        ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by
  obtain ⟨p,hp⟩ := SchurBudget.full tariff
  obtain ⟨q,hq⟩ := control
  obtain ⟨r,hr⟩ := plus argument (constant 1)
  refine ⟨max (r+p) q + 1,fun n d δ hn hd hδ hδ' => ?_⟩
  obtain ⟨L,hL,herr,hcost⟩ := hp n (d+n) δ hn (by omega) hδ hδ'
  refine ⟨L,hL,herr,?_⟩
  let R := Real.log (2*n/δ)
  let b := Nat.clog 2 (n+1)
  let a := Nat.clog 2 d
  let A := Nat.clog 2 (d+n)
  let front := SchurFront.budget n (d+n) (δ/3)
  let tail := 4*(n*A*tariff.eval L)
  let wire := 100000*n*(A+b+1)
  let back := 50000000000*n*a*(Nat.clog 2 n + 1)^4
  obtain ⟨hR,hb⟩ := HeightBudget.scale hn hδ hδ'
  have hR₀ : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 2).trans hR
  have hb' : (b:ℝ) ≤ 8*R := by unfold b R; linarith
  have hA : (A:ℝ) ≤ (a:ℝ) * R^r := by
    have hnat : (A:ℝ) ≤ (a:ℝ) * ((b+1:ℕ):ℝ) := by
      exact_mod_cast alphabet n d hd
    exact hnat.trans (mul_le_mul_of_nonneg_left (hr b R hR hb') (by positivity))
  have hu : ((front+tail:ℕ):ℝ) ≤ (n:ℝ)*(a:ℝ)*R^(r+p) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)) (pow_nonneg hR₀ p)).trans_eq
      (by rw [pow_add]; ring))
    exact (Nat.cast_le (α:=ℝ)).mpr
      (Nat.add_le_add_right (Nat.le_add_right front _) tail) |>.trans hcost
  have hv : ((wire+back:ℕ):ℝ) ≤ (n:ℝ)*(a:ℝ)*R^q := by
    refine ((Nat.cast_le (α:=ℝ)).mpr (overhead n d hd)).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hq b R hR hb') (by positivity)
  change ((front+wire+(back+tail):ℕ):ℝ) ≤ (n:ℝ)*(a:ℝ)*R^(max (r+p) q + 1)
  rw [show front+wire+(back+tail) = (front+tail)+(wire+back) by ring,Nat.cast_add]
  exact (add_le_add hu hv).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (absorb hR _ _) (by positivity))

end FourierSchur.SchurVariableBudget

end
end

-- Schur Wiring Parallel
section

/-! # Section 3.1. Uniform error for superpositions over all word lengths -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler Control BitCircuit GateBounds
open Coset (fullJ Perm Sorted)
open Tableaux (Word)
open ShuffleLift (slot slot_run slot_block)
open GridFlagAux (turn)
open scoped Classical InnerProductSpace

variable {n d a t N : ℕ} {δ : ℝ}

def state (x : Word n d → ℂ) := load (SchurCode.code n d).input x

def lifted (x : Word n d → ℂ) :=
  ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ x μ g •
    ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

theorem state_smul (z : ℂ) (x : Word n d → ℂ) : state (z • x) = z • state x := by
  simp only [state,input_expansion,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]

theorem lifted_smul (z : ℂ) (x : Word n d → ℂ) : lifted (z • x) = z • lifted x := by
  simp only [lifted,Finset.smul_sum,fullJ,Coset.J,Pi.smul_apply,smul_eq_mul,smul_smul,
    mul_left_comm]

theorem relative (c : Circuit N) (hx : (SchurCode.code n d).wires ≤ N)
    (hy : CosetCode.n n d + (FourierCode.code n).wires ≤ N)
    (h : ∀ x : UnitInput n d, ‖run c (ReachPad hx (state x.val)) -
      ReachPad hy (lifted x.val)‖ ≤ δ) (x : Word n d → ℂ) :
    ‖run c (ReachPad hx (state x)) - ReachPad hy (lifted x)‖ ≤ δ*‖state x‖ := by
  by_cases hz : ‖state x‖ = 0
  · have he : x = 0 := by
      funext j
      have hj := SchurCode.load_on_code (SchurCode.code n d).input x j
      rw [← hj]
      change state x _ = _
      rw [norm_eq_zero.mp hz]
      rfl
    rw [hz,mul_zero,norm_eq_zero.mp hz,he]
    simp [lifted,fullJ,Coset.J]
  let z : ℂ := (‖state x‖ : ℂ)⁻¹
  have hn : ‖z‖ = ‖state x‖⁻¹ := by simp [z]
  have hu : ‖state (z • x)‖ = 1 := by
    rw [state_smul,norm_smul,hn,inv_mul_cancel₀ hz]
  have he := h ⟨z • x,hu⟩
  simp only [state_smul,lifted_smul,map_smul,← smul_sub,norm_smul,hn] at he
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp he

def keep (k : Fin (n+1)) (v : Space a) :=
  slot (turn (flat (width (Fin (n+1))) a)) (code k) v

theorem series_norm (v : Fin (n+1) → Space a) :
    ‖∑ k, keep k (v k)‖^2 = ∑ k, ‖v k‖^2 := by
  rw [UniformDigit.pythagoras]
  · simp only [keep,LinearIsometry.norm_map]
  intro i j hij
  let e := turn (flat (width (Fin (n+1))) a)
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  change ⟪split e (slot e (code i) (v i)) l,split e (slot e (code j) (v j)) l⟫_ℂ = _
  rw [slot_block,slot_block]
  by_cases hl : l = code i
  · have hne : code i ≠ code j := fun h => hij (Encoding.inj h)
    simp [hl,hne]
  simp [hl]

def extendInput (x : VariableInput n d) (k : Fin (n+1)) :=
  CosetPad.input (Nat.le_of_lt_succ k.isLt) (x.val k)

def wireStart (x : VariableInput n d) := ∑ k, keep k (state (extendInput x k))
def wireEnd (x : VariableInput n d) := ∑ k, keep k (lifted (extendInput x k))

theorem extent_norm (x : VariableInput n d) :
    (∑ k, ‖state (extendInput x k)‖^2) = 1 := by
  rw [← x.property]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [state,SchurCode.load_norm_sq]
  symm
  refine Fintype.sum_of_injective _ (CosetPad.pad_injective (Nat.le_of_lt_succ k.isLt)
    (d:=d)) _ _ ?_ ?_
  · intro y hy
    simp [extendInput,CosetPad.input,hy]
  · intro y
    simp [extendInput,CosetPad.input_pad]

theorem parallel (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (wireStart (n:=n) (d:=d)) wireEnd (budget n (d+n) δ) δ := by
  obtain ⟨N,hx,hy,hn',hm',c,hc,he⟩ := front n (d+n) hn (by omega) δ hδ hδ'
  let t := width (Fin (n+1))
  let e := turn (flat t N)
  refine ⟨t+N,Nat.add_le_add_left hx t,Nat.add_le_add_left hy t,
    by omega,by omega,place e c,by rw [place_length]; exact hc,?_⟩
  intro x
  let r (k : Fin (n+1)) :=
    run c (ReachPad hx (state (extendInput x k))) - ReachPad hy (lifted (extendInput x k))
  have hp (k : Fin (n+1)) :
      run (place e c) (ReachPad (Nat.add_le_add_left hx t) (keep k (state (extendInput x k)))) -
      ReachPad (Nat.add_le_add_left hy t) (keep k (lifted (extendInput x k))) =
        keep k (r k) := by
    unfold keep r
    rw [Reach.pad_front hx,Reach.pad_front hy,slot_run,map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
  simp only [wireStart,wireEnd,map_sum,← Finset.sum_sub_distrib,hp]
  rw [series_norm]
  calc
    _ ≤ ∑ k, δ^2 * ‖state (extendInput x k)‖^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (relative c hx hy he (extendInput x k)) 2
    _ = δ^2 := by rw [← Finset.mul_sum,extent_norm,mul_one]

end FourierSchur.SchurFront

end
end

-- Krovi Middle
section

/-! Appendix J. The coherent spectator is the sorted multiset, while
the Fourier register always has the same length n. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Control GateBounds Tableaux SchurSlice SchurMiddle
open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux (turn pack_turn)
variable {n d a : ℕ} {δ : ℝ}

def frame (n d a : ℕ) : Layout (S n d + (W n+a)) (W n+a) (S n d) :=
  turn (flat (S n d) (W n+a))

theorem room (n d a : ℕ) : S n d + W n ≤ S n d + (W n+a) :=
  Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem on_slice {c : Circuit (W n+a)} (hc : Fourier n a c δ)
    (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖run c (clean _ a (src x μ)) - clean _ a (dst x μ)‖ ≤ δ * ‖src x μ‖ := by
  have hs : source (Coset.fullJ x μ) = src x μ := image_list _
  have ht : target (Coset.fullJ x μ) = dst x μ := by
    change load (FourierCode.code n).output (qft YoungForm.young (block x μ)) = _
    rw [block_qft,slice_load]
    rfl
  simpa only [hs,ht] using relative hc (Coset.fullJ x μ)

theorem spectra {c : Circuit (W n+a)} (hc : Fourier n a c δ) (hδ : 0 ≤ δ)
    (v : UnitInput n d) :
    ‖run (place (frame n d a) c) (ReachPad (room n d a) (held v.val src)) -
      ReachPad (room n d a) (held v.val dst)‖ ≤ δ := by
  let e := frame n d a
  let r (μ : Sorted n d) := run c (clean _ a (src v.val μ)) - clean _ a (dst v.val μ)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have hpad (μ : Sorted n d) (u : Space (W n)) :
      ReachPad (room n d a) (slot (turn (flat (S n d) (W n))) (label μ) u) =
        slot e (label μ) (clean _ a u) := by
    exact (Reach.pad_front (Nat.le_add_right (W n) a) (label μ) u).trans
      (by rw [ReachPad_add]; rfl)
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
      exact pow_le_pow_left₀ (norm_nonneg _) (on_slice hc v.val μ) 2
    _ = δ^2 := by rw [← Finset.mul_sum,norm_sq,v.property,one_pow,mul_one]

theorem middle {c : Circuit (W n+a)} (hc : Fourier n a c δ) (hδ : 0 ≤ δ)
    (v : UnitInput n d) :
    ‖run (place (frame n d a) c) (ReachPad (room n d a) (input v)) -
      ReachPad (room n d a) (output v)‖ ≤ δ := by
  have hi : held v.val src = input v := by
    simp only [held,src,map_sum,map_smul,slot_ket,pack_turn]
    rfl
  have ho : held v.val dst = output v := by
    simp only [held,dst,map_sum,map_smul,slot_ket,pack_turn]
    rfl
  rw [← hi,← ho]
  exact spectra hc hδ v

end FourierSchur.Krovi

end
end

-- Rect FJ Slice
section

/-! # Lemma 5.2. Width support of each length and content block

All estimates are homogeneous. A zero block imposes no normalization
requirement on the Fourier call. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open scoped Classical
variable {n d v k a : ℕ} {δ : ℝ}

def synthesis (ψ : SchurLabel k d → ℂ) : Word k d → ℂ :=
  ∑ l, ψ l • Canonical.basis l

theorem transform_synthesis (ψ : SchurLabel k d → ℂ) :
    Canonical.transform (synthesis ψ) = ψ := by
  obtain ⟨x,rfl⟩ := Canonical.schur_bijective.surjective ψ
  rw [synthesis,Canonical.inversion]

theorem synthesis_norm (ψ : SchurLabel k d → ℂ) :
    ∑ x, ‖synthesis ψ x‖^2 = ∑ l, ‖ψ l‖^2 := by
  have h := Canonical.inner (synthesis ψ) (synthesis ψ)
  rw [transform_synthesis] at h
  apply Complex.ofReal_injective
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using h.symm

theorem spectral_zero (ψ : SchurLabel k d → ℂ)
    (hs : ∀ l, ¬ width l.1 ≤ v → ψ l = 0)
    (μ : Coset.Sorted k (Fin d)) (L : FourierLabel k) (hL : ¬ width L.1 ≤ v) :
    CosetJoint.image (synthesis ψ) μ L.1 L.2.1 L.2.2 = 0 := by
  rw [synthesis,CosetJoint.superposition]
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases e : L.1 = l.1
  · rw [hs l (by rw [← e]; exact hL),zero_smul]
  · by_cases hμ : μ = SchurBasis.μ l.2.1
    · simp [CosetJoint.joint,hμ,Coset.column,e]
    · simp [CosetJoint.joint,hμ]

theorem valid (k : Fin (n+1)) (ψ : SchurLabel k.val d → ℂ)
    (hs : ∀ l, ¬ width l.1 ≤ v → ψ l = 0) (μ : Sorted k d) :
    (narrow Main.data n v).valid (src k (synthesis ψ) μ) (dst k (synthesis ψ) μ) := by
  let x := synthesis ψ
  refine ⟨block k x μ,?_,(slice_load k (FourierCode.code n).input (Coset.fullJ x μ)).symm,?_⟩
  · change ∀ L : Pairs n, ¬ width L.2.1 ≤ v → qft YoungForm.young (block k x μ) L = 0
    rw [block_qft]
    rintro ⟨i,L⟩ hL
    by_cases h : i = k
    · subst i
      simp only [slice,dite_true]
      exact spectral_zero ψ hs μ L hL
    · simp [slice,h]
  · change dst k x μ = load (FourierCode.code n).output (qft YoungForm.young (block k x μ))
    rw [block_qft,slice_load]
    rfl

theorem scale (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) (z : ℂ) :
    (narrow Main.data n v).valid (z • s) (z • t) := by
  obtain ⟨x,hx,h₁,h₂⟩ := h
  have hq : qft Main.data.R (z • x) = z • qft Main.data.R x := by
    change qft YoungForm.young (z • x) = z • qft YoungForm.young x
    rw [← Coherent.transform_apply,← Coherent.transform_apply,Matrix.mulVec_smul]
  refine ⟨z • x,?_,by rw [h₁,Physical.load_smul]; rfl,by rw [h₂,hq,Physical.load_smul]; rfl⟩
  intro L hL
  rw [hq,Pi.smul_apply,hx L hL,smul_zero]

theorem norm_eq (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) :
    ‖s‖ = ‖t‖ := by
  obtain ⟨x,_,h₁,h₂⟩ := h
  rw [h₁,h₂]
  exact (Coherent.load_norm (FourierCode.code n).input x).trans
    ((Coherent.qft_norm x).symm.trans
      (Coherent.load_norm (FourierCode.code n).output (qft YoungForm.young x)).symm)

theorem scaled (c : Circuit (W n+a))
    (hc : ∀ s t : Space (W n), (narrow Main.data n v).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) :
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

end FourierSchur.RectFJ

end
end

-- Discrete Gaussian Main Mean
section

/-! A clean Fourier sandwich implementing the signed average of a threshold
predicate. The exponentially long sum denotes amplitudes, not a gate table. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model SmallReflection
open NandCompiler (ket zeros left right join)
open Control (pack flat split_pack)
open GridFlagAux (turn pack_turn)
open BinaryQFT (transform number run_at)
open FlagFourier (coeff coeff_sq transform_zero inverse_zero)
variable {n t : ℕ}

def draw (n t : ℕ) := SchurControl.carry n (transform t)

def mixer (f : Bits (n+t) → Bool) : UnitaryOn (n+t) :=
  (run (draw n t)).trans ((phase f false).trans (run (SchurControl.carry n (dagger (transform t)))))

def average (f : Bits (n+t) → Bool) (x : Bits n) : ℂ :=
  (∑ y : Bits t, weight (f (join x y)) false) / (2:ℂ)^t

theorem spread (v : Space n) (x : Bits n) (y : Bits t) :
    run (draw n t) (clean n t v) (join x y) = coeff t * v x := by
  change split (flat n t) (run (draw n t) _) y x = _
  rw [split_pack,← pack_turn,← split_pack,draw,SchurControl.carry,Control.place_run,run_at]
  have cs (i : Bits t) : split (flat n t) (clean n t v) i = if i = zeros t then v else 0 :=
    clean_block v i
  simp only [split_pack (turn _),pack_turn,← split_pack (flat _ _),cs]
  rw [Finset.sum_eq_single (zeros t)]
  · rw [transform_zero,if_pos rfl]
  · intro i _ hi
    rw [if_neg hi,PiLp.zero_apply,mul_zero]
  · simp

theorem mean (v : Space n) (f : Bits (n+t) → Bool) (x : Bits n) :
    split (flat n t) (mixer f (clean n t v)) (zeros t) x = v x * average f x := by
  rw [mixer,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    split_pack,← pack_turn,← split_pack,SchurControl.carry,Control.place_run,run_at]
  simp only [inverse_zero,split_pack,pack_turn,phase_apply]
  rw [average,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change coeff t * (weight (f (join x y)) false *
    run (draw n t) (clean n t v) (join x y)) = _
  rw [spread,← coeff_sq]
  ring

def below (k : Bits n → ℕ) (t : ℕ) (z : Bits (n+t)) :=
  decide (number (z ∘ right n t) < k (z ∘ left n t))

theorem below_join (k : Bits n → ℕ) (x : Bits n) (y : Bits t) :
    below k t (join x y) = decide (number y < k x) := by
  have hl : join x y ∘ left n t = x := funext (NandCompiler.join_left _ _)
  have hr : join x y ∘ right n t = y := funext (NandCompiler.join_right _ _)
  rw [below,hl,hr]

theorem sum_cut {a m : ℕ} (h : a ≤ m) :
    (∑ i : Fin m, if i.val < a then (1:ℂ) else -1) = 2*a-m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then (1:ℂ) else -1),DyadicSign.range_sign _ _ h]

theorem below_mean (k : Bits n → ℕ) (x : Bits n) (h : k x ≤ 2^t) :
    average (below k t) x = (2 * k x - (2:ℂ)^t) / (2:ℂ)^t := by
  rw [average]
  congr 1
  have hs := sum_cut h
  push_cast at hs
  rw [← hs]
  refine Fintype.sum_equiv (MPSCoordinates.index t) _ _ fun y => ?_
  rw [below_join]
  change _ = if number y < k x then _ else _
  by_cases e : number y < k x <;> simp [weight,e]

end FourierSchur.DiscreteGaussianMain

end
end

-- Schur Variable
section

/-! # The middle of Algorithm 4.1 with one call at coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.SchurVariable
open Model NandCompiler Tableaux GateBounds
open SchurControl SchurVariableSlice SchurFront
open scoped Classical
variable {n d : ℕ} {δ g : ℝ}

abbrev R (n d : ℕ) := ∀ k : Fin (n+1), Sorted k d → Word n (d+n)
abbrev u (n : ℕ) := BitCircuit.width (Fin (n+1))
abbrev t (n d : ℕ) := BitCircuit.width (Word n (d+n))

def keep (r : R n d) (a : VariableInput n d)
    (f : ∀ k : Fin (n+1), (Word k.val d → ℂ) → Sorted k d → Space (W n)) :=
  store (fun k : Fin (n+1) => BitCircuit.code k)
    (fun k => store (fun μ => BitCircuit.code (r k μ)) (f k (a.val k)))

theorem joint (r : R n d) (hr : ∀ k, Function.Injective (r k))
    (hf : (short Main.data n d).has g δ) (he : 0 ≤ δ) :
    Routed (fun a => keep r a src) (fun a => keep r a dst) g δ := by
  obtain ⟨b,c,hc,h⟩ := hf
  change Circuit (W n+b) at c
  have hw := Nat.le_add_right (W n) b
  have ht := Nat.add_le_add_left hw (t n d)
  have hu := Nat.add_le_add_left ht (u n)
  refine ⟨_,hu,hu,carry (u n) (carry (t n d) c),?_,fun a => ?_⟩
  · rw [length,length]
    exact hc
  apply (sq_le_sq₀ (norm_nonneg _) he).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => BitCircuit.code (r k μ)) :=
    BitCircuit.Encoding.inj.comp (hr k)
  unfold keep
  rw [difference ht _ hi]
  calc
    _ ≤ ∑ k, δ^2 * (∑ x, ‖a.val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hj k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k (a.val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (SchurMiddle.scaled c h _ _ (valid k (a.val k) μ)) 2
    _ = δ^2 := by rw [← Finset.mul_sum,a.property,mul_one]

def onImages (r : R n d) (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ g : Perm k.val, Coset.fullJ (a.val k) μ g •
    ket (variableFrame k (r k μ) g)

def onLabels (r : R n d) (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
    CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket
      (join (BitCircuit.code k) (join (BitCircuit.code (r k μ)) ((FourierCode.code n).output ⟨k,L⟩)))

theorem execute (r : R n d) (hr : ∀ k, Function.Injective (r k))
    (hf : (short Main.data n d).has g δ) (he : 0 ≤ δ) :
    Routed (onImages r) (onLabels r) g δ := by
  have h := joint r hr hf he
  simp only [keep,store,src,dst,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

end FourierSchur.SchurVariable

end
end

-- Small Cycle Control
section

/-! A.7. Control by a comparison of the retained digit. The flag is
uncomputed after each adjacent action, on all coherent branches. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Model Control BitCircuit NandCompiler GridFlagAux RoutingCircuit
open ShuffleLift (slot slot_ket slot_block)
variable {k n t B : ℕ} {X : Type}

def tagged (b : Bits t) (x : Space n) := slot (turn (flat t n)) b x

theorem change_tag {a b : X → Bits t}
    (h : Reach (fun i => ket (a i)) (fun i => ket (b i)) B) (x : X → Space n) :
    Reach (fun i => tagged (a i) (x i)) (fun i => tagged (b i) (x i)) B := by
  have h' := (h.reindex (fun i : Σ _ : X, Bits n => i.1)).right (fun i => i.2)
  have hh := Reach.sum h' (fun i => fun j => x i j)
  have e (w : Bits t) (v : Space n) :
      (∑ j, v j • slot (flat t n) j (ket w)) = tagged w v := by
    unfold tagged
    conv_rhs => rw [← expand v]
    simp only [map_sum,map_smul,slot_ket,pack_turn]
  simp only [e] at hh
  exact hh

theorem on_flag {x y : X → Space n} (h : Reach x y B)
    (b : X → Bits (t+1)) (s : Layout (t+1) 1 t) :
    Reach (fun i => tagged (b i) (x i))
      (fun i => tagged (b i) (if b i (s (.inl 0)) then y i else x i)) (22*B) := by
  obtain ⟨N,hn,_,h₁,_,c,hc,hU⟩ := h
  let e := turn (flat (t+1) N)
  obtain ⟨d,hd,hV⟩ := controlled_circuit c true
  refine ⟨(t+1)+N,Nat.add_le_add_left hn _,Nat.add_le_add_left hn _,by omega,by omega,
    place (promote e s) d,by rw [place_length];omega,fun i => ?_⟩
  unfold tagged
  rw [Reach.pad_front hn,Reach.pad_front hn]
  apply (split e).injective
  apply PiLp.ext
  intro v
  rw [promote_control e s _ _ d hV]
  simp only [e,slot_block]
  by_cases hv : v = b i
  · subst v
    simp only [if_true, hU]
    split <;> rfl
  · simp [hv]

abbrev Digit (k : ℕ) := Fin (k+1)
abbrev bits (k : ℕ) := width (Digit k)
abbrev registers (k : ℕ) := bits k + 1

def off (d : Digit k) : Bits (registers k) := code (d,false)
def mark (i d : Digit k) : Bits (registers k) := code (d,decide (d < i))

theorem off_injective (k : ℕ) : Function.Injective (@off k) := by
  intro d e h
  exact congrArg Prod.fst (Encoding.inj (show code (d,false) = code (e,false) from h))

def price (k : ℕ) :=
  192 * ((0+(2+0+(4*bits k+5))) + (0+2)) + 3 * (registers k + registers k)

theorem compute (i : Digit k) :
    Reach (fun d => ket (off d)) (fun d => ket (mark i d)) (price k) := by
  let a := fun d : Digit k => (d,false)
  let b := fun d : Digit k => (d,decide (d < i))
  have f := From.self a
  have g := From.self b
  have u := fin_compare (k+1)
  unfold Compare at u
  exact Reach.of_from (f.fst.pair (((SchurFront.from_const a i).pair f.fst).map u))
    (g.fst.pair (SchurFront.from_const b false))

def charge (k B : ℕ) := price k + 22*B + price k

theorem controlled {x y : X → Space n} (h : Reach x y B) (d : X → Digit k) (i : Digit k) :
    Reach (fun j => tagged (off (d j)) (x j))
      (fun j => tagged (off (d j)) (if d j < i then y j else x j)) (charge k B) := by
  let s : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
  have hf := on_flag h (fun j => mark i (d j)) s
  have eq (j : X) : mark i (d j) (s (.inl 0)) = decide (d j < i) := by
    unfold mark
    rw [code_pair]
    exact pack_right (flat (bits k) 1) (code (decide (d j < i))) (code (d j)) 0
  simp only [eq,decide_eq_true_eq] at hf
  have H := (compute i).reindex d
  exact ((change_tag H x).trans hf).trans
    (change_tag H.symm (fun j => if d j < i then y j else x j))

end FourierSchur.SmallCycleControl

end
end

-- Tensor Shuffle
section

/-! # A shuffle with arbitrary retained data and physical word registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorShuffle
open Model Coset CosetCode BitCircuit NandCompiler SchurControl
open ShuffleRow ShuffleControl
open scoped Classical

variable {k d t u r : ℕ} {δ : ℝ}

def start (ψ : Row k d) : Space (n k d) := ∑ μ, ψ μ • ket (code μ.val)
def finish (ψ : Row k d) : Space (n k d) :=
  ∑ x, symmetric k (Fin d) ψ x • ket (code x)

theorem room (k d u r : ℕ) : n k d ≤ body k d u r := by
  unfold body base
  omega

theorem padded (x : Letters k d) :
    ReachPad (room k d u r) (ket (code x)) = ket (payload u r x) := by
  rw [ReachPad_ket,payload,ShuffleControl.padded,Reach.leading_join (code x),
    Reach.leading_more (code x) (Nat.le_add_right _ _),
    Reach.leading_more (code x) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))]
  rfl

theorem prepare (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (he : 0 < δ) (he' : δ ≤ 1/10) :
    ∃ N, ∃ h : n k d ≤ N, ∃ c : Circuit N, c.length ≤ MultisetShuffle.budget k d δ ∧
      ∀ ψ : Row k d,
        ‖run c (ReachPad h (start ψ)) - ReachPad h (finish ψ)‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨u,r,_,_,_,_,_,c,hc,_,h⟩ := MultisetShuffle.shuffle k d hd δ he he'
  refine ⟨_,room k d u r,c,hc,fun ψ => ?_⟩
  have e := (h ψ).1
  rw [← ShuffleEncoding.rowStart_eq,← ShuffleEncoding.data_eq] at e
  have h₁ : ReachPad (room k d u r) (start ψ) = ShuffleEncoding.rowStart k d u r ψ := by
    simp only [start,map_sum,map_smul,padded]
    rfl
  have h₂ : ReachPad (room k d u r) (finish ψ) =
      ShuffleEncoding.data k d u r (symmetric k (Fin d) ψ) := by
    simp only [finish,map_sum,map_smul,padded]
    rfl
  rw [h₁,h₂]
  exact e

variable {I X : Type} [Fintype I]

theorem joint (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (q : I → Bits t) (hq : Function.Injective q) (ψ : X → I → Row k d)
    (hn : ∀ x, ∑ i, ‖ψ x i‖^2 ≤ 1) :
    Routed (fun x => store q (fun i => start (ψ x i)))
      (fun x => store q (fun i => finish (ψ x i))) (MultisetShuffle.budget k d δ) δ := by
  obtain ⟨N,h,c,hc,hh⟩ := prepare k d hd δ he he'
  have hu := Nat.add_le_add_left h t
  refine ⟨_,hu,hu,carry t c,?_,fun x => ?_⟩
  · rw [SchurControl.length]
    exact_mod_cast hc
  apply (sq_le_sq₀ (norm_nonneg _) he.le).mp
  rw [difference h q hq]
  calc
    _ ≤ ∑ i, δ^2 * ‖ψ x i‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hh _) 2
    _ ≤ δ^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (hn x)

end FourierSchur.TensorShuffle

end
end

-- Decode Cost
section

/-! # Theorem 4.2. Error and size on arbitrary coherent Schur amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.DecodePhysical
open Model NandCompiler BitCircuit
open Tableaux hiding width
open DecodeBridge
open DecodeWiring (fee)
open CosetCode (w sortCost)
open LabelConversion (digits)
open RefineCode (Prepared)
variable {n d K a : ℕ} {δ : ℝ}

theorem stage_width (n d a : ℕ) :
    M n d a = n*(w n+w n+w d) + n*(w n+w n) + a + n*(w n+w n) := by
  unfold M Stage
  simp only [width_product,width_function,Fintype.card_fin]
  rfl

theorem sort_units (hn : 2 ≤ n) (d : ℕ) :
    2*(4*n*fee n) + 2 + ((n*4+1)*(digits n*2+2)) + 4 + 6 +
      (n*w d+(n*4+1)*digits n) + (n*(w n+w n+w d)+n*(w n+w n)+n*(w n+w n)) ≤
      sortCost n d := by
  have he : digits n ≤ w n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := CosetCode.cap n
    omega
  have h₁ := Nat.mul_le_mul_left n (Nat.pow_le_pow_left he 2)
  have h₂ := Nat.mul_le_mul_left n he
  have h₃ := Nat.le_mul_of_pos_left (digits n) (show 0 < n by omega)
  have h₄ : n*(w d + w n + 1) ≤ n*(w d + w n + 1)*(w n + 1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h₅ := Nat.mul_le_mul_right ((w n + 1)^2)
    (Nat.le_mul_of_pos_right n (show 0 < w d + w n + 1 by omega))
  unfold fee sortCost
  nlinarith only [hn,h₁,h₂,h₃,h₄,h₅,Nat.zero_le (n*w n),Nat.zero_le (n*w d)]

theorem bound (hn : 2 ≤ n) (ha : a ≤ K) (d : ℕ) :
    extra n d a ≤ 2000*sortCost n d+4*K ∧
    2*cost n d a + K ≤ 2000*sortCost n d+4*K := by
  have h := sort_units hn d
  have h' := DecodeRoute.bill_le hn d
  unfold extra cost firstFee lastFee M
  rw [input_width,show width (Stage n d a) = _ from stage_width n d a]
  change 2*(4*n*fee n) + 2 + ((n*4+1)*(digits n*2+2)) + 4 + 6 +
      (n*Nat.clog 2 d+(n*4+1)*digits n) + _ ≤ _ at h
  omega

def budget (n d K : ℕ) := 2000*sortCost n d+4*K

theorem budget_le (n : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 4000000000*n*w d*(w n+1)^3+4*K := by
  have h : 1 ≤ w d := Nat.clog_pos (by decide) hd
  have he : w d + w n + 1 ≤ 2*w d*(w n+1) := by nlinarith
  unfold budget sortCost
  have h' := Nat.mul_le_mul_left (2000 * (1000000*n) * (w n+1)^2) he
  nlinarith only [h']

def Decoded (n d B : ℕ) (δ : ℝ) : Prop :=
  ∃ u, u ≤ B ∧ ∃ c : Circuit (W n d+u), c.length ≤ B ∧ (dagger c).length ≤ B ∧
    ∀ α : SchurLabel n d → ℂ,
      let x := clean _ u (∑ l, α l • src l)
      let y := clean _ u (∑ l, α l • dst l)
      ‖run c x-y‖ ≤ δ*‖WithLp.toLp 2 α‖ ∧
      ‖run (dagger c) y-x‖ ≤ δ*‖WithLp.toLp 2 α‖

theorem decode (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : Prepared n d K δ) :
    Decoded n d (budget n d K) δ := by
  obtain ⟨a,ha,c,hc,he⟩ := compile hn hd hδ hp
  have hb := bound hn ha d
  refine ⟨extra n d a,hb.1,c,hc.trans hb.2,by rw [dagger_cost]; exact hc.trans hb.2,?_⟩
  intro α x y
  refine ⟨he α,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he α

end FourierSchur.DecodePhysical

end
end

-- Original Alphabet Gaussian
section

/-! # Exact arithmetic of the two-qubit alphabet

Both real coordinates of every matrix entry are rational. This also
certifies algebraicity over the rationals of the complex entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix Model Model.Generation
open scoped Matrix.Norms.L2Operator

def Gaussian (z : ℂ) : Prop :=
  (∃ a : ℚ, z.re = (a : ℝ)) ∧ (∃ b : ℚ, z.im = (b : ℝ))

namespace Gaussian
variable {z w : ℂ}

theorem of_rat (a : ℚ) : Gaussian (a : ℂ) :=
  ⟨⟨a,by simp⟩,⟨0,by simp⟩⟩

theorem zero : Gaussian 0 := by simpa using of_rat 0
theorem one : Gaussian 1 := by simpa using of_rat 1
theorem unitI : Gaussian Complex.I := ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩

theorem add (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z+w) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hw
  exact ⟨⟨a+c,by simp [ha,hc]⟩,⟨b+d,by simp [hb,hd]⟩⟩

theorem sub (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z-w) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hw
  exact ⟨⟨a-c,by simp [ha,hc]⟩,⟨b-d,by simp [hb,hd]⟩⟩

theorem mul (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z*w) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hw
  exact ⟨⟨a*c-b*d,by simp [ha,hb,hc,hd]⟩,⟨a*d+b*c,by simp [ha,hb,hc,hd]⟩⟩

theorem conjugate (hz : Gaussian z) : Gaussian (star z) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz
  exact ⟨⟨a,by simp [ha]⟩,⟨-b,by simp [hb]⟩⟩

theorem pow (hz : Gaussian z) (n : ℕ) : Gaussian (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n h => rw [pow_succ]; exact h.mul hz

theorem algebraic (hz : Gaussian z) : IsAlgebraic ℚ z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hz
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (n:=2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have h := Complex.re_add_im z
  rw [ha,hb,Complex.ofReal_ratCast,Complex.ofReal_ratCast] at h
  exact h ▸ (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul hi)

theorem at_single {ι : Type} [DecidableEq ι] (i j k l : ι) (hz : Gaussian z) :
    Gaussian (single i j z k l) := by
  rw [single_apply]
  split
  · exact hz
  · exact zero

end Gaussian

theorem axis_gaussian {ι : Type} [Fintype ι] [DecidableEq ι] (t : Tag ι) (k l : ι) :
    Gaussian ((axis t).P k l) := by
  have hs (i j : ι) {z : ℂ} (h : Gaussian z) := Gaussian.at_single i j k l h
  unfold axis
  split
  · rw [axial_eq]
    exact hs _ _ Gaussian.one
  · rw [between_eq]
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    have hb : Gaussian (tone t.2.2) := by
      cases t.2.2
      · exact Gaussian.one
      · exact Gaussian.unitI
    have hh : Gaussian (1/2 : ℂ) := by simpa using Gaussian.of_rat (1/2)
    exact hh.mul (((hs _ _ Gaussian.one).add (hs _ _ hb.conjugate)).add
      ((hs _ _ hb).add (hs _ _ Gaussian.one)))

theorem signed_gaussian (b : Bool) : Gaussian (phase (signed b)) := by
  have h : Gaussian (phase angle) := by
    rw [angle_value]
    exact (show Gaussian (3/5 : ℂ) by simpa using Gaussian.of_rat (3/5)).add
      ((show Gaussian (4/5 : ℂ) by simpa using Gaussian.of_rat (4/5)).mul Gaussian.unitI)
  cases b
  · exact h
  · rw [signed,if_pos rfl,phase_neg]
    exact h.conjugate

theorem matrix_gaussian (u : Label) (i j : Bits 2) :
    Gaussian ((corrected u).val i j) := by
  change Gaussian ((phase (-signed u.2) • spin (axis u.1) (4*signed u.2)) i j)
  have h : phase (4*signed u.2) = phase (signed u.2)^4 := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  rw [phase_neg,spin,h]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  have h₁ : Gaussian ((1 : Mat (Bits 2)) i j) := by
    rw [Matrix.one_apply]
    split
    · exact Gaussian.one
    · exact Gaussian.zero
  have ha := signed_gaussian u.2
  exact ha.conjugate.mul (h₁.add (((ha.pow 4).sub Gaussian.one).mul (axis_gaussian _ _ _)))

theorem gate_entry (u : Label) (i j : Bits 2) :
    entry 2 (gate u) i j = (corrected u).val i j := by
  change ((corrected u).val *ᵥ Pi.single j 1) i = _
  rw [mulVec,dotProduct_single,mul_one]

theorem library_gaussian (v : Fin (library.count+1)) (i j : Bits 2) :
    Gaussian (entry 2 (library.gate v) i j) := by
  change Gaussian (entry 2 (gate (code.symm v)) i j)
  rw [gate_entry]
  exact matrix_gaussian _ _ _

theorem library_algebraic (v : Fin (library.count+1)) (i j : Bits 2) :
    IsAlgebraic ℚ (entry 2 (library.gate v) i j) :=
  (library_gaussian v i j).algebraic

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- TM Eval Machine
section

/-! # A.6. Polynomial-time evaluation by suffix iteration

The loop runs over the actual number of gates, with a quadratic bound
on the tape containing each intermediate Gaussian integer matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library SKCompiler TMLetter TMList SKEvaluateCore
open EffectiveLibraryBits Polynomial

variable {G : Alphabet} {n : ℕ}
variable [Data (Letter G n)] [Data (Numerators n)]

def sweepBudget : Polynomial ℕ :=
  4*X + 2 + 64*(2*((X+6)*(X+1)+2+2))

theorem snapshot_bound (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (hs : ∀ (A : Numerators n) (b : ℕ),
      (∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) →
      size A ≤ (2^n)^2 * (2*(b+2)))
    (t : Input G n) (j : ℕ) (hj : j ≤ t.2.vals.length) :
    size (snapshot Y t j) ≤ sweepBudget.eval (size t) := by
  have hm : t.2.vals.length ≤ size t.2 := count_le code t.2.vals
  have hi := size_pair t.1 t.2
  rw [size_list] at hi
  change size t = _ at hi
  have hq : t.1.length ≤ size t := by omega
  have ht : t.2.vals.length ≤ size t := by omega
  have hw : width t.1.length t.2.vals.length ≤ (size t+6)*(size t+1)+2 := by
    unfold width
    gcongr
  have hc : ((2:ℕ)^n)^2 ≤ 64 :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hn) 2).trans (by decide)
  have hh := hs (snapshot Y t j).2.2 _ (snapshot_size hn Y hy t j)
  have hh' : size (snapshot Y t j).2.2 ≤ 64*(2*((size t+6)*(size t+1)+2+2)) :=
    hh.trans (Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)))
  have he : size (snapshot Y t j) = 2*size t + 1 + (2*j + 1 + size (snapshot Y t j).2.2) := by
    rw [snapshot,size_pair t _,size_pair (List.replicate j false) _,size_list,List.length_replicate]
  simp only [sweepBudget,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  omega

theorem fast_begin (hi : Fast (fun q : List Bool => initial n q.length)) :
    Fast (beginState (G := G) (n := n)) := by
  have h := fast_id (α := Input G n)
  exact h.pair ((fast_length.comp h.snd).pair (hi.comp h.fst))

theorem fast_advance (Y : Access) (d : Letter G n)
    (hp : Fast (fun z : Letter G n × List Bool =>
      place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)))
    (hm : Fast (fun z : Numerators n × Numerators n => multiply z.1 z.2)) :
    Fast (TMEval.advance Y d) := by
  have h := fast_id (α := State G n)
  have hk := h.snd.fst.tail
  have hg := (fast_get d).comp (h.fst.snd.pair hk)
  have hA := hp.comp (hg.pair h.fst.fst)
  exact h.fst.pair (hk.pair (hm.comp (h.snd.snd.pair hA)))

theorem fast_raw (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (hi : Fast (fun q : List Bool => initial n q.length))
    (hp : Fast (fun z : Letter G n × List Bool =>
      place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)))
    (hm : Fast (fun z : Numerators n × Numerators n => multiply z.1 z.2))
    (hs : ∀ (A : Numerators n) (b : ℕ),
      (∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) →
      size A ≤ (2^n)^2 * (2*(b+2))) :
    Fast (fun t : Input G n => raw (feed Y n) t.1.length (t.2.vals.map Letter.g)) := by
  by_cases hd : Nonempty (Letter G n)
  · obtain ⟨d⟩ := hd
    have hk := fast_length.comp (fast_id (α := Input G n)).snd
    have h := EffectiveLibraryBits.iterate hk (fast_begin hi)
      (fast_advance Y d hp hm) sweepBudget (by
        intro t j hj
        rw [List.length_replicate] at hj
        rw [run_snapshot _ _ _ _ hj]
        exact snapshot_bound hn Y hy hs t _ (by omega))
    simpa only [List.length_replicate,run_raw] using h.snd.snd
  · have hz (t : Input G n) : t.2.vals = [] := by
      cases t.2.vals with
      | nil => rfl
      | cons a _ => exact (hd ⟨a⟩).elim
    have he (t : Input G n) :
        raw (feed Y n) t.1.length (t.2.vals.map Letter.g) = initial n t.1.length := by
      rw [hz t]
      rfl
    simp only [he]
    exact hi.comp (fast_id (α := Input G n)).fst

theorem finish (Y : Access)
    (hr : Fast (fun t : Input G n => raw (feed Y n) t.1.length (t.2.vals.map Letter.g)))
    (hf : Fast (fun z : List Bool × Numerators n =>
      fun i j => SKEvaluate.rounded (z.1.length+1) (z.2 i j))) :
    Fast (fun z : Input G n => source Y n (z.2.vals.map Letter.g) z.1.length) := by
  have h := fast_id (α := Input G n)
  have hm := fast_length.comp h.snd
  have hq := fast_precision h.fst hm
  have hw := fast_shift hq hm
  have hA := hr.comp (hq.pair h.snd)
  have he := hf.comp (hw.pair hA)
  simp only [List.length_replicate] at he
  simp only [source,SKEvaluate.eval,List.length_map,cache_eq]
  exact he

end FourierSchur.TMEval

end
end

-- TM Parse
section

/-! The target parser returns the actual wire addresses in active-wire
order. The final component has exactly the format used by TMMatrix. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMParse
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput

variable {n : ℕ}

theorem extract_record (g : Gate n) (A : Numerators g.active) :
    extract (record g A) = (decide (g.active = 2),wire g 0,wire g 1,code A) := by
  rw [TMMatrix.record_eq]
  exact extract_heading g _ (clean_entries A)

theorem extract_slot (s : Slot n) (p : ℕ) :
    extract (s.tape p) = (decide (s.g.active = 2),wire s.g 0,wire s.g 1,code (s.read p)) :=
  extract_record s.g (s.read p)

theorem wire_valid (g : Gate n) (i : Fin g.active) :
    wire g i.val = (g.wires (.inl i)).val := dif_pos i.isLt

theorem wire_zero (g : Gate n) (h : g.active = 1) : wire g 1 = 0 :=
  (one_heading g h).2

theorem wire_distinct (g : Gate n) (h : g.active = 2) : wire g 0 ≠ wire g 1 := by
  let i : Fin g.active := ⟨0,by omega⟩
  let j : Fin g.active := ⟨1,by omega⟩
  have hne : i ≠ j := fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e)
  change wire g i.val ≠ wire g j.val
  rw [wire_valid,wire_valid]
  exact fun e => hne (Sum.inl.inj (g.wires.injective (Fin.ext e)))

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}

theorem split_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => code (N i,Rows.mk ((L i).map (fun s => s.tape (p i))))) := by
  have hw := split_fast.apply (u:=fun i => description (L i) (p i)) h
  simp only [split_description] at hw
  exact hw

theorem extract_writes (s : ∀ i, Slot (N i)) (p : ι → ℕ)
    (h : Writes w x (fun i => (s i).tape (p i))) :
    Writes w x (fun i => code (decide ((s i).g.active = 2),wire (s i).g 0,
        wire (s i).g 1,code ((s i).read (p i)))) := by
  have hw := extract_fast.apply (u:=fun i => (s i).tape (p i)) h
  simp only [extract_slot] at hw
  exact hw

end FourierSchur.TMParse

end
end

-- TM Transpose Size
section

/-! # Width and unary gate count from any target description -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput
open EffectiveLibraryLoop (unary)

variable {n : ℕ}

def gateCount (t : Tape) := List.replicate (TMParse.split t).2.vals.length false

theorem gateCount_fast : Fast gateCount :=
  fast_length.comp TMParse.split_fast.snd

theorem gateCount_description (L : List (Slot n)) (p : ℕ) :
    gateCount (description L p) = List.replicate L.length false := by
  simp only [gateCount,TMParse.split_description,List.length_map]

def arity (t : Tape) := (TMParse.split t).1

theorem arity_fast : Fast arity := TMParse.split_fast.fst

theorem arity_description (L : List (Slot n)) (p : ℕ) :
    arity (description L p) = n := by rw [arity,TMParse.split_description]

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}

theorem count_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => unary (L i).length) := by
  have hw := gateCount_fast.apply (u:=fun i => description (L i) (p i)) h
  simpa only [gateCount_description,unary_code] using hw

theorem arity_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => code (N i)) := by
  have hw := arity_fast.apply (u:=fun i => description (L i) (p i)) h
  simpa only [arity_description] using hw

end FourierSchur.TMTranspose

end
end

-- TM Place
section

/-! # A.6. The output tapes for placed local words and the closing padding

The header names the two possible target wires and the new flag wire.
The precision is the length of a Boolean string. The word length is
represented by the actual list of library letters.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TMPlace
open Model Model.Generation Library EffectiveLibraryBits Control LibrarySynthesis
open TMLetter TMNet TMPlaceCore
open SKCompiler (Access)
variable {G : Alphabet} {n k a : ℕ}

def print (Y : Access) (p : ℕ) (g : Gate n) : Tape := record g (Y g.active g.U p)

def emit (Y : Access) (k : ℕ) (z : ℕ × ℕ × ℕ × List Bool × W G (k+1)) : Tape :=
  z.2.2.2.2.vals.flatMap (fun l => localGate Y k ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),l))

theorem fast_dispatch_list {A B C D E : Type} [Data A] [Data B] [Data C] [Data D] [Data E]
    {f : (A × B × C × D) × E → Tape} (hf : Fast f) :
    Fast (fun z : A × B × C × D × TMList.Rows E =>
      z.2.2.2.2.vals.flatMap (fun l => f ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),l))) := by
  have hi := fast_id (α:=A × B × C × D × TMList.Rows E)
  have ht := hi.fst.pair (hi.snd.fst.pair (hi.snd.snd.fst.pair hi.snd.snd.snd.fst))
  exact (TMList.fast_emit hf).comp (ht.pair hi.snd.snd.snd.snd)

theorem fast_emit (Y : Access) (h : SKInput.Supplied G Y) (k : ℕ) :
    Fast (emit (G:=G) Y k) :=
  fast_dispatch_list (A:=ℕ) (B:=ℕ) (C:=ℕ) (D:=List Bool) (E:=Letter G (k+1))
    (fast_localGate Y h k)

theorem flag_left (e : Layout n k a) (i : Fin k) :
    withFlag e (.inl (flat k 1 (.inl i))) = flat n 1 (.inl (e (.inl i))) := by
  simp [withFlag,promote,nest,flat]

theorem flag_right (e : Layout n k a) (i : Fin 1) :
    withFlag e (.inl (flat k 1 (.inr i))) = flat n 1 (.inr i) := by
  simp [withFlag,promote,lastFlag,nest,flat]

theorem addresses (g : Gate n) (p : List Bool) :
    addr g.active (n,TMParse.wire g 0,TMParse.wire g 1,p) =
      (fun i => (withFlag g.wires (.inl i)).val) := by
  funext i
  obtain ⟨i,rfl⟩ := (flat g.active 1).surjective i
  cases i with
  | inl i =>
    rw [flag_left]
    change (if i.val = g.active then n else
      if i.val = 0 then TMParse.wire g 0 else TMParse.wire g 1) =
      (g.wires (.inl i)).val
    rw [if_neg (ne_of_lt i.isLt),← show TMParse.wire g i.val = (g.wires (.inl i)).val
      from dif_pos i.isLt]
    have ha := g.arity
    by_cases hi : i.val = 0
    · rw [if_pos hi,hi]
    · rw [if_neg hi,show i.val = 1 by omega]
  | inr i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [flag_right]
    change (if g.active + 0 = g.active then n else _) = n + 0
    rw [if_pos (Nat.add_zero g.active),Nat.add_zero]

theorem emit_eq (Y : Access) (g : Gate n) (p : List Bool) (w : W G (g.active+1)) :
    emit Y g.active (n,TMParse.wire g 0,TMParse.wire g 1,p,w) =
      (place (withFlag g.wires) (out w)).flatMap (print Y p.length) := by
  simp only [emit,place,out,List.flatMap_map,localGate,addresses]
  exact congrArg (fun f => w.vals.flatMap f) (funext fun l =>
    render_eq Y (withFlag g.wires) l.g p.length)

def extra (B : SKCompiler.Data G) (Y : Access) (z : ℕ × List Bool × List Bool) : Tape :=
  let D := SKAlgorithm.extra B z.1 z.2.2.length
  (D ++ Model.dagger D).flatMap (print Y z.2.1.length)

theorem last_address (n : ℕ) :
    (fun _ : Fin 1 => n) = (fun i => (lastFlag n (.inl i)).val) := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem fast_last (Y : Access) (h : SKInput.Supplied G Y) (g : Gate 1) (hg : g.U ∈ G g.active) :
    Fast (fun z : ℕ × List Bool × List Bool =>
      print Y z.2.1.length (placeGate (lastFlag z.1) g)) := by
  have hi := fast_id (α:=ℕ × List Bool × List Bool)
  have e : (fun z : ℕ × List Bool × List Bool =>
      print Y z.2.1.length (placeGate (lastFlag z.1) g)) =
      fun z => render Y g (fun _ => z.1) z.2.1.length := by
    funext z
    rw [last_address,render_eq]
    rfl
  rw [e]
  exact fast_render (α:=ℕ × List Bool × List Bool) Y h g hg (u:=fun z _ => z.1) (p:=fun z => z.2.1) (fun _ => hi.fst) hi.snd.fst

theorem fast_extra (hG : Closed G) (B : SKCompiler.Data G) (Y : Access)
    (h : SKInput.Supplied G Y) : Fast (extra B Y) := by
  have hi := fast_id (α:=ℕ × List Bool × List Bool)
  have h₁ := TMPlaceCore.replicate hi.snd.snd (fast_last Y h B.letter B.mem)
  have h₂ := TMPlaceCore.replicate hi.snd.snd
    (fast_last Y h B.letter.dagger (hG _ _ B.mem))
  unfold extra SKAlgorithm.extra Model.dagger
  simp only [List.flatMap_append,List.reverse_replicate]
  simp only [List.flatMap_def,List.map_replicate]
  exact TMPlaceCore.cat h₁ h₂

theorem records (C : Circuit n) {Y : Access} (hY : SKCompiler.Reliable G Y)
    (p : ℕ) (h : Allowed G C) :
    List.Forall₂ (Describes p) C (C.map (print Y p)) := by
  induction C with
  | nil => exact .nil
  | cons g C ih =>
    exact .cons ⟨_,hY _ _ (h g List.mem_cons_self) p,rfl⟩
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem describes {ι : Type} {width : ι → ℕ} (D : ∀ i, Circuit (width i)) {Y : Access}
    (hY : SKCompiler.Reliable G Y) (t : ι × ℕ) (h : Allowed G (D t.1)) :
    EffectiveLibraryTime.describes D t
      (unsigned (width t.1) ++ (D t.1).flatMap (print Y t.2)) :=
  ⟨_,records (D t.1) hY t.2 h,by rw [List.flatMap_def]⟩

end FourierSchur.TMPlace

end
end

-- TM Index
section

/-! # Address calculation and access to fixed-size and growing tables -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMIndex
open Computability Model Generation Library EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryArithmetic
open TMList TMNet TMStage
variable {α β : Type} [Data α] [Data β] {G : Alphabet} {n : ℕ}

def u (i : ℕ) := List.replicate i false

theorem length (i : ℕ) : (u i).length = i := List.length_replicate

theorem u_fast {f : α → ℕ} (hf : Writes (size : α → ℕ) code (fun a => unary (f a))) :
    Fast (fun a => u (f a)) := by
  unfold Fast u
  simp only [unary_code]
  exact hf

theorem add_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => u (f a + c)) := by
  have h := hf.append (fast_const (u c))
  simpa only [u,List.replicate_add] using h

theorem sub_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => u (f a - c)) := by
  have ht := count hf
  simp only [length] at ht
  exact u_fast (EffectiveLibrarySigned.sub ht (fast_const (unary c)))

def divide : Reader Bool where
  initial := false
  next b _ := !b
  emit b _ := if b then [.bit false] else []
  finish _ := []

theorem half_scan (k : ℕ) : read divide (unary k) = unary (k / 2) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    rw [unary_succ,unary_succ,show (k+2)/2 = k/2+1 by omega,unary_succ]
    exact congrArg (List.cons _) (half_scan k)

theorem half {f : α → ℕ} (hf : Fast (fun a => u (f a))) :
    Fast (fun a => u (f a/2)) := by
  have ht := count hf
  simp only [length] at ht
  have hh := ht.then_apply (poly_read divide)
  simp only [half_scan] at hh
  exact u_fast hh

theorem lt_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => decide (f a < c)) := by
  have ht := count hf
  simp only [length] at ht
  have hh := u_fast (EffectiveLibrarySigned.sub (m := fun _ => c)
    (fast_const (unary c)) ht)
  have he (a : α) : decide (f a < c) = !(u (c-f a)).isEmpty := by
    by_cases h : f a < c
    · have e : c-f a = c-f a-1+1 := by omega
      rw [decide_eq_true h,e,u,List.replicate_succ]
      rfl
    · rw [decide_eq_false h,Nat.sub_eq_zero_of_le (by omega : c ≤ f a)]
      rfl
  simp only [he]
  exact hh.nonempty

theorem get (d : β) {f : α → Rows β} {j : α → ℕ} (hf : Fast f)
    (hj : Fast (fun a => u (j a))) :
    Fast (fun a => ((f a).vals[j a]?).getD d) := by
  have h := (fast_get d).comp (hf.pair hj)
  simpa only [length] using h

theorem choose {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Fast (fun a => decide (p a))) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by
  simpa only [decide_eq_true_eq] using hp.branch hf hg

end FourierSchur.TMIndex

end
end

-- TM Stage Size
section

/-! A.6. Space used by the bottom-up synthesis state. The bound holds for
every input tape, even if its entries do not approximate any target. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMStageSize
open Model Generation Library SpecialLibrary EffectiveLibraryBits
open TMList TMNet TMStage SKDictionary SKSelect SKSchedule SKReadout Polynomial
variable {G : Alphabet} {n b : ℕ}

theorem rows_bound {α : Type} [Data α] {B : ℕ} (xs : Rows α)
    (hx : ∀ x ∈ xs.vals, size x ≤ B) :
    size xs ≤ xs.vals.length * (2*B+1) := by
  rcases xs with ⟨xs⟩
  change (store code xs).length ≤ xs.length * (2*B+1)
  induction xs with
  | nil => simp [store]
  | cons a xs ih =>
    rw [store_cons,pack_length,List.length_cons,Nat.succ_mul xs.length (2*B+1)]
    have ha : (code a).length ≤ B := hx a List.mem_cons_self
    have ht := ih (fun x h => hx x (List.mem_cons_of_mem _ h))
    omega

def record (G : Alphabet) (n : ℕ) := 2 * Nat.card (TMLetter.Letter G n) + 1

theorem word_bound (w : W G n) : size w ≤ (out w).length * record G n := by
  have h := rows_bound (B := Nat.card (TMLetter.Letter G n)) w
    (fun a _ => (TMLetter.size_lt a).le)
  simpa only [record,out,List.length_map] using h

theorem pick_length {D : Table n} {M : Read n} {k : ℕ}
    (z : ℕ → Numerators n) (hd : Valid G D b) :
    let c := SKProgram.lookup M z k D
    Allowed G c ∧ SU (run c) ∧ c.length ≤ b :=
  pick_ok (fun c => decide (SKReadout.Close (M c (k+32)) (z (k+32)) (65536+2))) hd

theorem program_length (h : Closed G) {M : Read n} {D : Table n}
    (hn : n ≤ 3) (hd : SKBuild.Seed G D b) (hm : Sound G M)
    (z : ℕ → Numerators n) (k : ℕ) :
    let c := SKProgram.program M D z k
    Allowed G c ∧ SU (run c) ∧ c.length ≤ (k+1)*limit b k := by
  induction k with
  | zero =>
    rw [SKProgram.program]
    exact pick_length z (increase hd.1 (by rw [Nat.zero_add,Nat.one_mul]; exact base _ _))
  | succ k ih =>
    let c := SKProgram.program M D z k
    obtain ⟨ha,hs,hl⟩ := ih
    have h₁ : Valid G [c] ((k+1)*limit b (k+1)) := by
      intro w hw
      rw [List.mem_singleton] at hw
      subst w
      exact ⟨ha,hs,hl.trans (Nat.mul_le_mul_left _ (monotone b (Nat.le_succ _)))⟩
    have hv := (SKBuild.correct hm h hn hd (k+1) (k+1) le_rfl).1
    have h₂ := h₁.combine_tables hv
    rw [← Nat.succ_mul] at h₂
    rw [SKProgram.program]
    exact pick_length z h₂

def count (T : Book G n) := (view T).length + Fintype.card (SKSelect.Address n)

theorem table_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    (t : Book G n) {j k : ℕ} (hj : j ≤ k) (ht : view t = SKBuild.build M (view T) j j) :
    size t ≤ count T * (2 * (limit b k * record G n) + 1) := by
  have hc : t.vals.length ≤ count T := by
    have hb := SKBuild.size M (view T) j j
    rw [← ht] at hb
    simpa only [view,List.length_map,count] using hb
  refine (rows_bound (B := limit b k * record G n) t ?_).trans (Nat.mul_le_mul_right _ hc)
  intro w hw
  have hw' : out w ∈ SKBuild.build M (view T) j j := by
    rw [← ht]
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  have h₁ := ((SKBuild.correct hm h hn hd j j le_rfl).1 _ hw').2.2
  exact (word_bound w).trans (Nat.mul_le_mul_right _ (h₁.trans (monotone _ hj)))

theorem history_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    {L : History G n} {k : ℕ} (hl : Good M T k L) :
    size L ≤ k * (2*(count T * (2*(limit b k * record G n)+1))+1) := by
  refine (rows_bound (B := count T * (2*(limit b k * record G n)+1)) L ?_).trans_eq (by rw [hl.1])
  intro t ht
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ht
  have hj' : j < k := hl.1 ▸ hj
  have et : atScale T L j = t := by rw [atScale,List.getElem?_eq_getElem hj,he]; rfl
  have hu := hl.2 j hj'
  rw [et] at hu
  exact table_bound h M T hn hd hm t hj'.le hu

theorem current_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    (A : Input n) (k : ℕ) :
    size (stage h M T A k).2 ≤ k*limit b k*record G n := by
  cases k with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact le_rfl
  | succ k =>
    apply (word_bound _).trans
    rw [realizes h M T A (feed A) k (fun _ _ => rfl)]
    exact Nat.mul_le_mul_right _ ((program_length h hn hd hm (feed A) k).2.2.trans
      (Nat.mul_le_mul_left _ (monotone b (Nat.le_succ _))))

def poly (T : Book G n) (b : ℕ) : Polynomial ℕ :=
  let L := C b * (X+1)^25
  2*(X*(2*(C (count T) * (2*(L*C (record G n))+1))+1))+1 + X*L*C (record G n)

theorem bounded (h : Closed G) (M : SKSelect.Read n) (T : TMNet.Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (TMNet.view T) b) (hm : SKSelect.Sound G M) :
    ∃ P : Polynomial ℕ, ∀ A : TMStage.Input n, ∀ k,
      EffectiveLibraryBits.size (TMStage.stage h M T A k) ≤ P.eval k := by
  refine ⟨poly T b,fun A k => ?_⟩
  have h₁ := history_bound h M T hn hd hm (history h M T A k)
  have h₂ := current_bound h M T hn hd hm A k
  change size ((stage h M T A k).1,(stage h M T A k).2) ≤ _
  rw [size_pair]
  simp only [poly,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat,eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _) h₂

end FourierSchur.TMStageSize

end
end

-- A2 TM Loop
section

/-! # A.2. A bounded iteration rule for exact binary fractions

A single addition or multiplication increases the maximum component
length by at most the next operand length plus one.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMRequest (value_lt size_bound size_int)
open Polynomial

abbrev Pair := ℤ × ℤ

def height (r : Pair) := max (size r.1.natAbs) (size r.2.natAbs)

def plus (r s : Pair) : Pair := (r.1*s.2 + s.1*r.2,r.2*s.2)

def times (r s : Pair) : Pair := (r.1*s.1,r.2*s.2)

theorem size_height (r : Pair) : size r ≤ 3*height r+4 := by
  obtain ⟨a,b⟩ := r
  rw [size_pair,size_int,size_int]
  simp only [height]
  omega

theorem height_size (r : Pair) : height r ≤ size r := by
  obtain ⟨a,b⟩ := r
  rw [size_pair,size_int,size_int]
  simp only [height]
  omega

theorem magnitude_mul {r s : ℤ} {i j : ℕ}
    (hr : size r.natAbs ≤ i) (hs : size s.natAbs ≤ j) :
    (r*s).natAbs < 2^(i+j) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt
    ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hr))
    ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hs))

theorem height_plus (r s : Pair) : height (plus r s) ≤ height r + height s + 1 := by
  have h₁ : (r.1*s.2).natAbs < 2^(height r + height s) :=
    magnitude_mul (le_max_left _ _) (le_max_right _ _)
  have h₂ : (s.1*r.2).natAbs < 2^(height r + height s) := by
    rw [mul_comm]
    exact magnitude_mul (le_max_right _ _) (le_max_left _ _)
  have h₃ : (r.2*s.2).natAbs < 2^(height r + height s) :=
    magnitude_mul (le_max_right _ _) (le_max_right _ _)
  refine max_le (size_bound _ _ ?_) ((size_bound _ _ h₃).trans (Nat.le_succ _))
  change (r.1*s.2 + s.1*r.2).natAbs < _
  rw [pow_succ]
  exact (Int.natAbs_add_le _ _).trans_lt (by omega)

theorem height_times (r s : Pair) : height (times r s) ≤ height r + height s + 1 := by
  refine le_trans (b:=height r+height s) (max_le ?_ ?_) (Nat.le_succ _)
  · exact size_bound _ _ (magnitude_mul (le_max_left _ _) (le_max_left _ _))
  · exact size_bound _ _ (magnitude_mul (le_max_right _ _) (le_max_right _ _))

theorem plus_fast : Fast (fun r : Pair × Pair => plus r.1 r.2) := by
  have h := fast_id (α:=Pair × Pair)
  exact (int_add.comp ((int_mul.comp (h.fst.fst.pair h.snd.snd)).pair
    (int_mul.comp (h.snd.fst.pair h.fst.snd)))).pair (int_mul.comp (h.fst.snd.pair h.snd.snd))

theorem times_fast : Fast (fun r : Pair × Pair => times r.1 r.2) := by
  have h := fast_id (α:=Pair × Pair)
  exact (int_mul.comp (h.fst.fst.pair h.snd.fst)).pair (int_mul.comp (h.fst.snd.pair h.snd.snd))

def fold (op : Pair → Pair → Pair) (seed : Pair) (f : ℕ → Pair) : ℕ → Pair
  | 0 => seed
  | j+1 => op (fold op seed f j) (f j)

theorem fold_bound {op : Pair → Pair → Pair} (seed : Pair) (f : ℕ → Pair)
    (hh : ∀ r s, height (op r s) ≤ height r + height s + 1)
    {j K : ℕ} (hf : ∀ k < j, size (f k) ≤ K) :
    height (fold op seed f j) ≤ height seed + j * (K+1) := by
  induction j with
  | zero => simp [fold]
  | succ j ih =>
    rw [fold,Nat.succ_mul]
    refine (hh _ _).trans ?_
    have h := ih (fun k hk => hf k (by omega))
    have h' := (height_size _).trans (hf j (by omega))
    omega

variable {α : Type} [Data α] {n : α → ℕ}

def update (op : Pair → Pair → Pair) (f : α → ℕ → Pair)
    (v : α × Ix × Pair) : α × Ix × Pair :=
  (v.1,⟨v.2.1.val+1⟩,op v.2.2 (f v.1 v.2.1.val))

omit [Data α] in
theorem transition {op : Pair → Pair → Pair} (seed : Pair) {f : α → ℕ → Pair}
    (a : α) (j : ℕ) :
    (update op f)^[j] (a,⟨0⟩,seed) = (a,⟨j⟩,fold op seed (f a) j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem fold_fast (hn : Small n) (op : Pair → Pair → Pair) (seed : Pair)
    (ho : Fast (fun r : Pair × Pair => op r.1 r.2))
    (hh : ∀ r s, height (op r s) ≤ height r + height s + 1)
    (f : α → ℕ → Pair) (hf : Fast (fun s : α × Ix => f s.1 s.2.val)) :
    Fast (fun a => fold op seed (f a) (n a)) := by
  have hi := fast_id (α:=α × Ix × Pair)
  have hj := (Small.of_fast hi.snd.fst).add (Small.const 1)
  have hu : Fast (update op f) :=
    hi.fst.pair (Fast.pair (show Fast (fun z : α × Ix × Pair => Ix.mk (z.2.1.val+1)) from hj)
      (ho.comp (hi.snd.snd.pair (hf.comp (hi.fst.pair hi.snd.fst)))))
  obtain ⟨P,hP⟩ := hn.bound
  obtain ⟨Q,hQ⟩ := Writes.output_bound hf
  let K := Q.comp (2*X + 1 + P)
  let A := 2*X + 1 + (2*P + 1 + (3*(C (height seed) + P*(K+1))+4))
  have h := EffectiveLibraryBits.iterate hn.digits
    (fast_id.pair (fast_const (Ix.mk 0,seed))) hu A
  have h' := h (by
    intro a j hj
    rw [List.length_replicate] at hj
    have hp := hj.trans (hP a)
    have hk (k : ℕ) (hk : k < j) : size (f a k) ≤ K.eval (size a) := by
      refine (hQ (a,⟨k⟩)).trans ?_
      rw [show K = Q.comp (2*X + 1 + P) from rfl,eval_comp]
      apply EffectiveLibraryOutput.poly_mono
      simp only [size_pair,size_ix,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
      omega
    have hz := (fold_bound seed (f a) hh hk).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)
    rw [transition,size_pair,size_pair,size_ix]
    simp only [A,eval_add,eval_mul,eval_ofNat,eval_X,eval_one,eval_C]
    have := (size_height _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hz) 4)
    omega)
  have h'' := h'.snd.snd
  simp only [List.length_replicate,transition] at h''
  exact h''

end FourierSchur.A2TM

end
end

-- A2 TM Sqrt
section

/-! # A.2. Binary fixed-point square roots on the finite-alphabet machine

The precision and input scale are unary. The signed input may be arbitrarily
long. A negative input is sent to zero, agreeing with `Real.sqrt`.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.A2TMSqrt
open EffectiveLibraryBits EffectiveLibraryBinary A2TM

/-- The denominator of the output is 2^(p+1). -/
def numerator (d p : ℕ) (x : ℤ) : ℤ :=
  Nat.sqrt (x.toNat * (2^(p+1))^2 / 2^d)

theorem power {α : Type} [Data α] {n : α → ℕ} (hn : Small n) :
    Fast (fun a => (2:ℕ)^n a) := by
  simpa only [List.length_replicate] using TMMultiplyShift.power_nat.comp hn.digits

theorem fast {α : Type} [Data α] {d p : α → ℕ} {x : α → ℤ}
    (hd : Small d) (hp : Small p) (hx : Fast x) :
    Fast (fun a => numerator (d a) (p a) (x a)) := by
  have ht : Fast (fun a => (x a).toNat) := by
    have e (z : ℤ) : z.toNat = EffectiveLibraryBinary.posPart z := by unfold EffectiveLibraryBinary.posPart; split <;> omega
    simp only [e]
    exact positive.comp hx
  have hb := power (hp.add (Small.const 1))
  have hm := nat_mul.comp (ht.pair (nat_mul.comp (hb.pair hb)))
  simp only [numerator,sq]
  exact nat_cast.comp (TMPair.nat_sqrt.comp (TMDiv.nat_div.comp (hm.pair (power hd))))

theorem machine : Fast (fun a : (Ix × Ix) × ℤ => numerator a.1.1.val a.1.2.val a.2) := by
  have h := fast_id (α:=(Ix × Ix) × ℤ)
  exact fast (Small.of_fast h.fst.fst) (Small.of_fast h.fst.snd) h.snd

theorem bounds (d p : ℕ) (x : ℤ) :
    (numerator d p x:ℝ) / 2^(p+1) ≤ Real.sqrt ((x:ℝ)/2^d) ∧
    Real.sqrt ((x:ℝ)/2^d) < ((numerator d p x:ℝ)+1) / 2^(p+1) := by
  by_cases hx : 0 ≤ x
  · let y := Nat.sqrt (x.toNat * (2^(p+1))^2 / 2^d)
    have h0 : 0 < (2:ℕ)^d := by positivity
    have h₁ : y^2 * 2^d ≤ x.toNat * (2^(p+1))^2 :=
      (Nat.le_div_iff_mul_le h0).mp (Nat.sqrt_le' _)
    have h₂ : x.toNat * (2^(p+1))^2 < (y+1)^2 * 2^d :=
      (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_sqrt' _)
    have he : (x:ℝ) = (x.toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hx).symm
    have hy : (numerator d p x:ℝ) = (y:ℝ) := by simp only [numerator,Int.cast_natCast,y]
    rw [he,hy]
    constructor
    · apply Real.le_sqrt_of_sq_le
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h₁
    · rw [Real.sqrt_lt (by positivity) (by positivity),div_pow,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h₂
  · have hn : (x:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hx)
    rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn (by positivity))]
    simp only [numerator,show x.toNat = 0 by omega,zero_mul,Nat.zero_div,Nat.sqrt_zero,
      Nat.cast_zero,Int.cast_zero,zero_div,zero_add]
    exact ⟨le_rfl,by positivity⟩

theorem accuracy (d p : ℕ) (x : ℤ) :
    |(numerator d p x:ℝ) / 2^(p+1) - Real.sqrt ((x:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by
  obtain ⟨hl,hu⟩ := bounds d p x
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  rw [add_div,one_div] at hu
  have h : ((2:ℝ)^(p+1))⁻¹ ≤ (2^p)⁻¹ :=
    inv_anti₀ (by positivity) (by rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^p by positivity])
  linarith

end FourierSchur.A2TMSqrt

end
end

-- Twist Tree Parallel
section

/-! # Lemma 6.3. Site and alphabet levels on the mixed word space

This gives an operator factorization, first into commuting rotation
layers and then into commuting bisection layers. The level count is
separate from the cost of simulating a regularized matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites PrefixCoordinates
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S]
section
variable [LinearOrder α] {d : S → Bool} {h : ℝ} {I I' : Finset α}
  {A B E E' : Finset S} {X Y : Op (Space S α)}

def Slice (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (X : Op (Space S α)) : Prop :=
  ∃ (A B : Finset S) (K J : Finset α), Disjoint A B ∧ A ∪ B ⊆ E ∧ K ⊆ I ∧
    C d A B K J h X

theorem Slice.mono (hx : Slice d h E I X) (he : E ⊆ E') (hi : I ⊆ I') :
    Slice d h E' I' X := by
  obtain ⟨A,B,K,J,hab,hs,hk,hc⟩ := hx
  exact ⟨A,B,K,J,hab,hs.trans he,hk.trans hi,hc⟩

theorem Slice.commutes (hx : Slice d h E I X) (hy : Slice d h E' I' Y)
    (hd : Disjoint I I' ∨ Disjoint E E') : Commute X Y := by
  obtain ⟨A,B,K,J,hab,hs,hk,hc⟩ := hx
  obtain ⟨A',B',K',J',hab',hs',hk',hc'⟩ := hy
  exact cc hab hab' hc hc' (hd.imp (fun h => h.mono hk hk') (fun h => h.mono hs hs'))

theorem alphabet_rounds {t : Tree I} (hab : Disjoint A B) (hu : Product d A B h t X) :
    Rounds (Slice d h (A ∪ B) I) (depth t) X := by
  induction t generalizing X with
  | leaf =>
    rw [Product] at hu
    rw [hu,depth]
    exact Rounds.empty _
  | @branch I J l r il ir =>
    rw [Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    rw [depth]
    have hr := (ir hR).mono (le_max_right (depth l) (depth r))
    have hl := (il hL).mono (le_max_left (depth l) (depth r))
    refine Rounds.seq (Rounds.par hr hl ?_ ?_ ?_) (Rounds.single ?_)
    · exact fun _ h => h.mono (Subset.refl _) (filter_subset _ _)
    · exact fun _ h => h.mono (Subset.refl _) (filter_subset _ _)
    · exact fun _ hx _ hy => hx.commutes hy (.inl (disjoint_children I J).symm)
    · exact ⟨A,B,I,J,hab,Subset.refl _,Subset.refl _,hW⟩

theorem site_rounds [Nonempty α] (d : S → Bool) (h : ℝ) (t : Tree I)
    {s : Site S} (hs : s.Valid) :
    Rounds (Slice d h s.support I) (height s * depth t) (eval d h t s) := by
  induction s with
  | empty | leaf =>
    rw [height,zero_mul,eval]
    exact Rounds.empty _
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    have hR := (ir hr).mono (Nat.mul_le_mul_right (depth t) (le_max_right (height l) (height r)))
    have hL := (il hl).mono (Nat.mul_le_mul_right (depth t) (le_max_left (height l) (height r)))
    rw [height,Nat.succ_mul,eval,Site.support_node]
    refine Rounds.seq (Rounds.par hR hL ?_ ?_ ?_) (alphabet_rounds hd (cut_product d h t hd))
    · exact fun _ h => h.mono subset_union_right (Subset.refl _)
    · exact fun _ h => h.mono subset_union_left (Subset.refl _)
    · exact fun _ hx _ hy => hx.commutes hy (.inr hd.symm)

end

variable [LinearOrder α] [Nonempty α]

theorem comb_rounds (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : Tree I) (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      (∀ n, (widths t n).card ≤ 2) ∧ s.Valid ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2 * Nat.clog 2 k ∧
      (∀ l ∈ ls, Layer Prod.fst I h l) ∧
      Rounds (Slice Prod.fst h univ I) ((Nat.clog 2 k+2) * Nat.clog 2 I.card)
        (eval Prod.fst h t s) ∧
      eval Prod.fst h t s * ls.flatten.reverse.prod = eval Prod.fst h t (comb k) := by
  obtain ⟨t,ho,hb,hd⟩ := balanced_tree I
  obtain ⟨s,ls,hv,he,hs,hn,hl,ha⟩ := balanced_action k I h
  refine ⟨t,s,ls,ho,hb,hd,two_sizes hb,hv,he,hs,hn,hl,?_,ha t⟩
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hm := site_rounds Prod.fst h t hv
  rw [hu,hd] at hm
  exact hm.mono (Nat.mul_le_mul_right _ hs)

end FourierSchur.TwistTree

end
end

-- Two Groups Sectors
section

/-!
# Lemma 6.3. Prefix sectors for the actual comb transport

The only reassociation exposes a sibling pair at the end of its prefix.
All conjugations in the resulting formula are elements of the classical
prefix permutation algebra.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsSectors
open Finset PrefixCoordinates PrefixWords TwoGroupsProjector TwoGroupsTree
open TwistTree TwoGroupsLines TwoGroupsSibling

variable {k d n u : ℕ} {i j : Fin k} {b : Bool} {W : O k d} {q : ℝ}

theorem generator (hr : Relation q b u W) (hw : W ∈ unitary (O k d)) (hu : u+1 < n) :
    star W * G q k d b u * W ∈ algebra b n := by
  have he := hr.pull hw
  rw [shift,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,
    Unitary.star_mul_self_of_mem hw] at he
  rw [eq_sub_of_add_eq he]
  exact sub_mem ((algebra b n).smul_mem
    (add_mem (adjacent k d b hu) ((algebra b n).smul_mem (one_mem _) _)) _)
    ((algebra b n).smul_mem (one_mem _) _)

variable [Nonempty (Fin d)] {t : TwistTree.Tree (univ : Finset (Fin d))}

theorem prefix_generator (h : ℝ) (ht : Ordered t) (b : Bool)
    (hij : i.val+1 = j.val) (hn : j.val < n) :
    let S := eval Prod.fst h t (comb k)
    star S * G (Real.exp (-Real.pi*h)) k d b i.val * S ∈ algebra b n := by
  obtain ⟨s,X,hm,hp,hs⟩ := comb_sibling (d:=d) h b hij
  have hm' := hm.correct t (comb_valid k)
  have he := sibling (b:=b) h ht hij hs (hm.valid (comb_valid k))
  have hg := generator he (eval_unitary Prod.fst h t s) (n:=n) (by omega)
  have hmX : X ∈ algebra b n := by
    apply Motion.prefix (h:=h)
    refine hp.mono fun a ha => ?_
    simp only [positions,mem_filter,mem_univ,true_and] at ha ⊢
    exact ⟨ha.1,lt_of_lt_of_le ha.2 hn⟩
  dsimp only
  rw [← hm',star_mul,mul_assoc (star X),mul_assoc (star X),← mul_assoc _ _ X]
  exact mul_mem (star_mem hmX) (mul_mem hg hmX)

theorem sectors (T : HeckeTensor.Realization k d) (h : ℝ) (ht : Ordered t) :
    PhaseLogSectors.Sectors (Real.exp (-Real.pi*h))
      ((op k d).symm (eval Prod.fst h t (comb k)) * PhaseLogHecke.atParameter T 0) := by
  apply PrefixSector.sectors T (eval_unitary _ _ _ _)
  intro b n u hn hu
  exact prefix_generator h ht b (i:=⟨u,by omega⟩) (j:=⟨u+1,hu⟩) rfl hn

end FourierSchur.TwoGroupsSectors

end
end

-- Seed Image
section

/-!
# Lemma 6.3. Reassociators preserve the classical image, including mixed blocks

The mixed contractions intertwine adjacent classical generators by moving
their defining site. Starting from the matching vector, each contraction
thus carries the entire generated subspace into the same subspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedImage

open PrefixCoordinates PrefixWords SeedFrame SeedClassical SeedCoupling MixedConnection
open HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogJucys
open SiteConnection Finset TwistSites Matrix

variable {k d : ℕ} {T : Realization k d} {v w : V k d}

structure Good (T : Realization k d) (v : V k d) : Prop where
  base : P T v = v
  mixed : ∀ i j : Fin k, P T (atom d (false,i) (true,j) v) = atom d (false,i) (true,j) v

theorem Good.plus (hv : Good T v) (hw : Good T w) : Good T (v+w) := by
  exact ⟨by rw [map_add,hv.base,hw.base],fun i j =>
    by rw [map_add,map_add,hv.mixed,hw.mixed]⟩

theorem Good.scale (hv : Good T v) (c : ℂ) : Good T (c • v) := by
  exact ⟨by rw [map_smul,hv.base],fun i j =>
    by rw [map_smul,map_smul,hv.mixed]⟩

theorem Good.move (hv : Good T v) {p q : Fin k} (hpq : p.val+1 = q.val) :
    Good T (G 1 k d false p.val v) := by
  have hc (x : V k d) : P T (G 1 k d false p.val x) = G 1 k d false p.val (P T x) :=
    congrArg (fun M : O k d => M x) (classical T false p.val).eq.symm
  refine ⟨by rw [hc,hv.base],fun i j => ?_⟩
  have he := congrArg (fun M : O k d => M v) (covariant (d:=d) p q hpq i j)
  simp only [mul_apply_eq_comp] at he
  rw [he,hc,hv.mixed]

theorem Good.adjoin {X : Mat k d} (hv : Good T (vec X)) (B : HeckeForm.Blocks k) :
    Good T (vec (T.L 1 B * X)) := by
  have hB : B ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) :=
    T.generated 1 one_pos ▸ Algebra.mem_top
  induction hB using Algebra.adjoin_induction generalizing X with
  | mem B h =>
    obtain ⟨u,rfl⟩ := h
    rw [T.generator 1 one_pos,← vec_left]
    by_cases hu : u+1 < k
    · exact hv.move (p:=⟨u,by omega⟩) (q:=⟨u+1,hu⟩) rfl
    · change Good T (G 1 k d false u (vec X))
      rw [G,PrefixSector.beyond _ _ _ _ hu,map_one]
      exact hv
  | algebraMap c =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      Matrix.one_mul,vec_smul]
    exact hv.scale c
  | add a b _ _ ha hb =>
    rw [map_add,Matrix.add_mul,vec_add]
    exact (ha hv).plus (hb hv)
  | mul a b _ _ ha hb =>
    rw [map_mul,Matrix.mul_assoc]
    exact ha (hb hv)

theorem good (T : Realization k d) (x : Labels k d) :
    Good T (pack (PrefixTableau.col T x)) := by
  have hv : Good T (vec 1) := ⟨P_identity T,initial T⟩
  have hu := hv.adjoin (unit x.2.1 x.2.2)
  rw [Matrix.mul_one] at hu
  rw [PrefixTableau.col_eq]
  exact hu.scale _

theorem atom_star {r s : Sites k} (hrs : r ≠ s) (d : ℕ) :
    star (atom d r s) = atom d r s := by
  exact omega_self (oriented_star Prod.fst r) (oriented_star Prod.fst s)
    (oriented_commute Prod.fst hrs) _

theorem atom_invariant (T : Realization k d) {r s : Sites k} (hrs : r ≠ s) :
    Commute (atom d r s) (P T) := by
  obtain ⟨b,i⟩ := r
  obtain ⟨c,j⟩ := s
  cases b <;> cases c
  · exact same T false (by simpa using hrs)
  · exact commutes T (atom_star hrs d) fun x => (good T x).mixed i j
  · rw [atom_comm d hrs]
    exact commutes T (atom_star hrs.symm d) fun x => (good T x).mixed j i
  · exact same T true (by simpa using hrs)

variable {A B D : Finset (Sites k)} {h : ℝ} {W : O k d}

theorem pole_invariant (T : Realization k d) (hab : Disjoint A B) (h : ℝ) :
    Commute (pole Prod.fst A B univ h) (P T) := by
  rw [pole,Connection.residue]
  refine Commute.smul_left (Commute.smul_left ?_ _) _
  simp only [coupling,omega,MixedConnection.block,Finset.sum_mul,Finset.mul_sum]
  rw [reorder B A]
  refine Commute.sum_left _ _ _ fun s hs => Commute.sum_left _ _ _ fun r hr => ?_
  exact atom_invariant T (show r ≠ s from fun he => Finset.disjoint_left.mp hab (he ▸ hr) hs)

theorem invariant (T : Realization k d) (hab : Disjoint A B) (hbd : Disjoint B D)
    (hw : reassociate Prod.fst A B D univ h W) : Commute W (P T) := by
  exact ConnectionCommute.Phi.invariant hw (pole_invariant T hab h) (pole_invariant T hbd h)

end FourierSchur.SeedImage

end
end

-- Half Route Base
section

/-! # Algorithm 5.3. Coherent pair registers at an alphabet change -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HalfRoute
open Model NandCompiler BitCircuit SchurFront RectRegisters
open AlphabetMask (Pair)
variable {M j d : ℕ}

abbrev Ix (M d : ℕ) := Σ i : Fin (M+1), Pair i.val d
abbrev Side (M d : ℕ) := Fin (M+1) × Tableaux.Word M d
abbrev Layout (M d : ℕ) := Side M d × Side M d

def extend (h : j ≤ d) (x : Ix M j) : Ix M d := ⟨x.1,InitHalving.pair h x.2⟩

def data (hd : 2 ≤ d) (x : Ix M d) : Layout M d :=
  ((x.1,zeroWord hd x.1 x.2.1),(x.1,zeroWord hd x.1 x.2.2))

theorem data_injective (hd : 2 ≤ d) : Function.Injective (data (M:=M) hd) := by
  rintro ⟨k,x,y⟩ ⟨l,u,v⟩ e
  have hk : k = l := congrArg (fun z => z.1.1) e
  subst l
  have hx : x = u := by
    funext i
    have h := congrFun (congrArg (fun z => z.1.2) e) (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
    simpa only [data,zeroWord,Fin.coe_castLE,dif_pos i.isLt] using h
  have hy : y = v := by
    funext i
    have h := congrFun (congrArg (fun z => z.2.2) e) (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
    simpa only [data,zeroWord,Fin.coe_castLE,dif_pos i.isLt] using h
  subst u v
  rfl

def enc (M d : ℕ) (hd : 2 ≤ d) : Ix M d ↪ Bits (A M d + A M d) :=
  ⟨fun x => code (data hd x), Encoding.inj.comp (data_injective hd)⟩

theorem enc_apply (hd : 2 ≤ d) (x : Ix M d) : enc M d hd x =
    join (variableWord hd x.1 x.2.1) (variableWord hd x.1 x.2.2) := by
  change code (data hd x) = _
  rw [data,GridFlagAux.code_pair,GridFlagAux.code_pair,GridFlagAux.code_pair]
  rfl

end FourierSchur.HalfRoute

end
end

-- Rect Slide
section

/-! # Lemma 5.2. Moving a variable cut to the first position -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectSlide
open Tableaux (Word)
open BitCircuit RoutingCircuit
variable {N d : ℕ} {X A : Type} [Encoding A]
  {x : X → A} {l : X → Fin (N+1)} {w : X → Word N d}

def slide (z : Fin d) (b : Bool) (q : ℕ) (w : Word N d) (i : Fin N) : Fin d :=
  if b then (if h : i.val + q < N then w ⟨i.val+q,h⟩ else z)
  else (if h : q ≤ i.val then w ⟨i.val-q,by omega⟩ else z)

theorem slide_zero (z : Fin d) (b : Bool) (w : Word N d) : slide z b 0 w = w := by
  funext i
  simp [slide,i.isLt]

theorem slide_add (z : Fin d) (b : Bool) (p q : ℕ) (w : Word N d) :
    slide z b (p+q) w = slide z b q (slide z b p w) := by
  funext i
  cases b
  · simp only [slide,Bool.false_eq_true,if_false]
    split_ifs <;> first | rfl | omega | congr 2; omega
  · simp only [slide,if_true]
    split_ifs <;> first | rfl | omega | congr 2; omega

theorem slide_fixed (z : Fin d) (b : Bool) (q : ℕ)
    (hw : From x w 0) : From x (fun i => slide z b q (w i)) (N*2) := by
  apply From.tab
  intro j
  unfold slide
  split
  · split
    · exact (hw.get _).weaken (by decide)
    · exact LabelRankBits.const _ _
  · split
    · exact (hw.get _).weaken (by decide)
    · exact LabelRankBits.const _ _

def charge (N d : ℕ) := N*2 + width (Word N d)*3

theorem bit_step (z : Fin d) (b : Bool) (q : ℕ) (hq : q < Nat.clog 2 (N+1))
    (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => if (l i).val.testBit q then slide z b (2^q) (w i) else w i)
      (charge N d) := by
  have ht : From x (fun i => (l i).val.testBit q) 0 := by
    have he := hl.bit ⟨q,hq⟩
    simp only [LabelRankBits.code_fin] at he
    exact he
  simpa only [charge,Nat.zero_add,Nat.add_zero] using (ht.pair ((slide_fixed z b (2^q) hw).pair hw)).map (select _)

theorem low_step (z : Fin d) (b : Bool) (q r : ℕ) (w : Word N d) :
    slide z b (r % 2^(q+1)) w =
      if r.testBit q then slide z b (2^q) (slide z b (r%2^q) w)
      else slide z b (r%2^q) w := by
  rw [pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (r/2^q) with e|e
  · simp [e]
  · simp [e,slide_add]

theorem dynamic (z : Fin d) (b : Bool)
    (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => slide z b (l i).val (w i)) (Nat.clog 2 (N+1)*charge N d) := by
  have aux (q : ℕ) (hq : q ≤ Nat.clog 2 (N+1)) :
      From x (fun i => slide z b ((l i).val%2^q) (w i)) (q*charge N d) := by
    induction q with
    | zero => simpa only [pow_zero, Nat.mod_one, slide_zero, Nat.zero_mul] using hw
    | succ q ih =>
      let a := fun i => (l i,slide z b ((l i).val%2^q) (w i))
      have ha : From x a (q*charge N d) := by
        simpa only [Nat.zero_add] using hl.pair (ih (by omega))
      have h := From.self a
      rw [Nat.succ_mul]
      simp only [low_step]
      exact ha.trans (bit_step z b q hq h.fst h.snd)
  have h (i : X) : (l i).val < 2^Nat.clog 2 (N+1) :=
    (l i).isLt.trans_le (Nat.le_pow_clog (by decide) _)
  simpa only [Nat.mod_eq_of_lt (h _)] using aux _ le_rfl

def compareBill (N : ℕ) := 2+(4*Nat.clog 2 (N+1)+5)

theorem lt_cost (hl : From x l 0) (j : Fin (N+1)) :
    From x (fun i => decide (j < l i)) (compareBill N) := by
  have h := (hl.pair (LabelRankBits.const x j)).map (show HasCost _ _ from fin_compare (N+1))
  simpa only [Nat.zero_add,compareBill] using h

def revBill (N : ℕ) := 2+N*(compareBill N+2+Nat.clog 2 (N+1)*3)

theorem rev (hl : From x l 0) :
    From x (fun i => Fin.rev (l i)) (revBill N) := by
  let f := fun (q : ℕ) (i : X) => Fin.rev (⟨min q (l i).val,by omega⟩ : Fin (N+1))
  have aux (q : ℕ) (hq : q ≤ N) :
      From x (f q) (2+q*(compareBill N+2+Nat.clog 2 (N+1)*3)) := by
    induction q with
    | zero =>
      simp [f]
      exact LabelRankBits.const _ _
    | succ q ih =>
      let j : Fin (N+1) := ⟨q,by omega⟩
      let r : Fin (N+1) := ⟨q+1,by omega⟩
      have h := ((lt_cost hl j).pair ((LabelRankBits.const x (Fin.rev r)).pair
        (ih (by omega)))).map (select (Fin (N+1)))
      simp only [decide_eq_true_eq] at h
      have he : f (q+1) = fun i => if j < l i then Fin.rev r else f q i := by
        funext i
        split <;> apply congrArg Fin.rev <;> apply Fin.ext <;>
          simp only [Fin.lt_def,j,r] at * <;> omega
      rw [he,Nat.succ_mul]
      exact h.weaken (by change compareBill N + (2+_) + Nat.clog 2 (N+1)*3 ≤ _; omega)
  have he : f N = fun i => Fin.rev (l i) := by
    funext i
    apply congrArg Fin.rev
    exact Fin.ext (min_eq_right (Nat.le_of_lt_succ (l i).isLt))
  rw [← he]
  exact aux N le_rfl

def splice (q : Fin (N+1)) (a b : Word N d) : Word N d :=
  fun i => if i.val < q.val then a i else b i

def maskBill (N d : ℕ) := N*(compareBill N + Nat.clog 2 d*3)

theorem splice_cost {r : X → Word N d} (hl : From x l 0) (hw : From x w 0) (hr : From x r 0) :
    From x (fun i => splice (l i) (w i) (r i)) (maskBill N d) := by
  apply From.tab
  intro j
  have h := (lt_cost hl j.castSucc).select (hw.get j) (hr.get j)
  simp only [decide_eq_true_eq] at h
  exact h

def splitBill (N d : ℕ) :=
  2+maskBill N d + revBill N + Nat.clog 2 (N+1)*charge N d

def parts (z : Fin d) (q : Fin (N+1)) (w : Word N d) :=
  (splice q w (fun _ => z), Fin.rev q, slide z true q.val w)

theorem parts_cost (z : Fin d) (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => parts z (l i) (w i)) (splitBill N d) := by
  have hm : From x (fun i => splice (l i) (w i) (fun _ => z)) (2+maskBill N d) := by
    have hh := (hl.pair hw).pair (LabelRankBits.const x (fun _ : Fin N => z))
    have g := From.self (fun i => ((l i,w i),fun _ : Fin N => z))
    exact hh.trans (splice_cost g.fst.fst g.fst.snd g.snd)
  exact (hm.pair ((rev hl).pair (dynamic z true hl hw))).weaken (by unfold splitBill; omega)

def fuse (z : Fin d) (q : Fin (N+1)) (w r : Word N d) :=
  splice q w (slide z false q.val r)

theorem fuse_cost (z : Fin d) {r : X → Word N d} (hl : From x l 0)
    (hw : From x w 0) (hr : From x r 0) :
    From x (fun i => fuse z (l i) (w i) (r i)) (splitBill N d) := by
  have h := (hl.pair hw).pair (dynamic z false hl hr)
  have g := From.self (fun i => ((l i,w i),slide z false (l i).val (r i)))
  exact (h.trans (splice_cost g.fst.fst g.fst.snd g.snd)).weaken (by unfold splitBill; omega)

end FourierSchur.RectSlide

end
end

-- Rect Wire Base
section

/-! # D.3. Physical records for the two tableaux and the completed list of cells -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectWire
open RectRegisters BitCircuit GateBounds

variable {N d v : ℕ}

abbrev Packet (N : ℕ) := LabelConversion.Packed (N*4+1) (Fin (N+1))

def pkt (p : GateBounds.Pairs N) : Packet N := ⟨FourierCode.fields (FourierCode.pairs p)⟩

theorem pkt_code (p : GateBounds.Pairs N) :
    code (pkt p) = (FourierCode.code N).output p := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=N*4+1) (n:=bits (N+1))).surjective i
  refine (SchurCode.pack_bit (fun j => code ((pkt p).data j)) a b).trans ?_
  rw [LabelConversion.code_fin]
  symm
  apply FourierCode.at_bit
  change b.val + bits (N+1)*a.val = _
  rw [Nat.mul_comm]

def copy (i : Item N d v) : Packet N := pkt ⟨i.l,i.r,i.Q,i.Q⟩

theorem copy_code (i : Item N d v) : code (copy i) = i.copyQ :=
  pkt_code _

def order (i : Item N d v) (j : Fin N) : Fin v × Fin d :=
  (Fin.append i.ms i.us (Fin.cast i.size.symm j),
    Fin.append i.a i.b (Fin.cast i.size.symm j))

theorem order_left (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    order i j = (i.ms ⟨j.val,hj⟩,i.a ⟨j.val,hj⟩) := by
  have h : Fin.cast i.size.symm j = Fin.castAdd i.n (⟨j.val,hj⟩ : Fin i.l.val) := rfl
  rw [order,h,Fin.append_left,Fin.append_left]

theorem order_right (i : Item N d v) (j : Fin N) (hj : i.l.val ≤ j.val) :
    order i j = (i.us ⟨j.val-i.l.val,by have := i.size; omega⟩,
      i.b ⟨j.val-i.l.val,by have := i.size; omega⟩) := by
  let p : Fin i.n := ⟨j.val-i.l.val,by have := i.size; omega⟩
  have h : Fin.cast i.size.symm j = Fin.natAdd i.l.val p := by
    apply Fin.ext
    exact (Nat.add_sub_of_le hj).symm
  rw [order,h,Fin.append_right,Fin.append_right]

end FourierSchur.RectWire

end
end

-- Cut Law Times
section

/-! # Prefix observations on the two sides of a threshold cut -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open AlphabetMask (Mask)
open AlphabetRestriction (lengths lengths_zero lengths_mono)
open PathMarginals (turn prefixPath)
open ThresholdProject (chosenMask)
open Tableaux (row height)
open Finset

variable {k d c m r : ℕ}

theorem input_count (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i = (univ.filter (fun a : Fin k => a.val < f ∧
      (row ((turn b p).2.1.val.symm a)).val = i)).card := by
  let T := (turn b p).2.1
  change HighestWeight.shapeWeight (YoungPrefix.shape (Nat.min_le_right f k) T)
    (i+1) (Fin.last i) = _
  rw [YoungPrefix.shape_weight]
  refine card_bij (fun a _ => T.val a) ?_ (fun _ _ _ _ h => T.val.injective h) ?_
  · intro a ha
    obtain ⟨h,hi⟩ := mem_filter.mp ha
    have hf : (T.val a).val < min f k := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,(lt_min_iff.mp hf).1,?_⟩
    change (row (T.val.symm (T.val a))).val = i
    rw [Equiv.symm_apply_apply]
    exact hi
  · intro a ha
    obtain ⟨hf,hi⟩ := (mem_filter.mp ha).2
    refine ⟨T.val.symm a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩,
      T.val.apply_symm_apply _⟩
    rw [Equiv.apply_symm_apply]
    exact lt_min hf a.isLt

theorem input_le (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i ≤ k := by
  rw [input_count]
  exact (card_filter_le _ _).trans_eq (by simp)

theorem output_le (f : ℕ) (b : Bool) (z : Residual k r d) (i : ℕ) :
    output f b z i ≤ k :=
  (input_le _ _ _ _).trans (Nat.le_of_lt_succ z.1.1.isLt)

theorem input_zero (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) (hi : c ≤ i) :
    input f b p i = 0 := by
  rw [input_count]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  let z := (turn b p).2.1.val.symm a
  have hl : (row z).val < height (turn b p).1.val := le_sup
    (f := fun z : Fin k × Fin k => z.1.val+1) z.property
  exact ((hl.trans_le (turn b p).1.property).trans_le hi).ne (mem_filter.mp ha).2.2

theorem input_mono (f : ℕ) (b : Bool) (p : Labels k c) : Antitone (input f b p) :=
  lengths_mono _

theorem input_total (f : ℕ) (hf : k ≤ f) (b : Bool) (p : Labels k c) :
    input f b p = lengths p.1.val := by
  funext i
  have h : (turn b p).1 = p.1 := by cases b <;> rfl
  rw [input_count,← h]
  let T := (turn b p).2.1
  symm
  refine card_bij (fun a _ => T.val a) ?_ (fun _ _ _ _ e => T.val.injective e) ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,(T.val a).isLt.trans_le hf,?_⟩
    change (row (T.val.symm (T.val a))).val = i
    rw [Equiv.symm_apply_apply]
    exact (mem_filter.mp ha).2
  · intro a ha
    exact ⟨T.val.symm a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.2⟩,
      T.val.apply_symm_apply _⟩

theorem time_total (f : ℕ) (hf : k ≤ f) (u : Mask k r m) : time f u = m := by
  rw [time,filter_true_of_mem,card_univ,Fintype.card_fin]
  intro a _
  obtain ⟨i,h⟩ := u.property.full a
  exact ⟨i,i.isLt.trans_le hf,h⟩

theorem output_total (f : ℕ) (hf : k ≤ f) (b : Bool) (z : Residual k r d) :
    output f b z = lengths z.2.1.val := by
  rw [output,time_total _ hf,input_total _ le_rfl]

theorem mask_time (k n : ℕ) (u : Mask (k+n) r m) :
    time k u = MaskPrefix.size k n u := by
  unfold time MaskPrefix.size
  congr 1
  ext a
  simp only [mem_filter,mem_univ,true_and,MaskPrefix.early]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i.val,hi⟩,h⟩
  · rintro ⟨i,h⟩
    exact ⟨Fin.castAdd n i,i.isLt,h⟩

theorem input_shape {f : ℕ} (hf : f ≤ k) (b : Bool) (p : Labels k c) :
    input f b p = RowCut.pad (ThresholdBasis.shape hf b p) := by
  conv_lhs => rw [← RowCut.pad_trunc (input_zero f b p)]
  have he {m n : ℕ} (hm : m ≤ k) (hn : n ≤ k) (h : m = n) :
      ThresholdBasis.shape hm b p = ThresholdBasis.shape hn b p := by
    subst n
    rfl
  exact congrArg RowCut.pad (he (Nat.min_le_right f k) hf (min_eq_left hf))

theorem output_shape (k n : ℕ) (b : Bool) (z : Residual (k+n) r d) :
    output k b z = RowCut.pad (ThresholdBasis.shape
      (MaskPrefix.size_le k n (chosenMask b z.1)) b z.2) := by
  rw [output,mask_time,input_shape (MaskPrefix.size_le _ _ _)]

end FourierSchur.CutLaw

end
end

-- Cut Ratio Delete
section

/-! The one-row insertion relation in Lemma 5.6. Slots are strictly
increasing maps so the kept cells and letters have the original order. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioDelete
open Tableaux HeckeEncoding HeckeSplit
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open BottomSort (rowAt)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

def row (p : Labels k c) (b : Bool) (i : Fin k) : ℕ :=
  rowAt (turn b p).2.1 i

structure Deletes (d : ℕ) (p : Labels k (d+1)) (a : Labels m d)
    (e : Bool → Fin m → Fin k) : Prop where
  mono : ∀ b, StrictMono (e b)
  kept : ∀ b i, i ∈ Set.range (e b) ↔ row p b i ≠ d
  rows : ∀ b i, row p b (e b i) = row a b i

def Aligned (p : Labels k (r+d+1)) (y : Residual k r (d+1)) : Prop :=
  ∀ b i, row p b i = r+d ↔
    ∃ j, (chosenMask b y.1).val i = Sum.inr j ∧ row y.2 b j = d

def Inserts (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∃ e f, Deletes (r+d) p a e ∧ Deletes d y.2 z.2 f ∧
    (∀ b i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) ((chosenMask b z.1).val i)) ∧
    Aligned p y

theorem row_lt (p : Labels k c) (b : Bool) (i : Fin k) : row p b i < c :=
  (BottomSort.row_bound _ _).trans_le (turn b p).1.property

theorem row_count (p : Labels k c) (b : Bool) (i : ℕ) :
    lengths p.1.val i = (univ.filter fun x => row p b x = i).card := by
  cases b
  · exact BottomSort.count_positions i p.2.1
  · exact BottomSort.count_positions i p.2.2

theorem rowOf_deletes {s : Shape (m+n)} {u : Shape m} {P : SYT s} {A : SYT u}
    {σ : BottomRoute.Perm (m+n)} (h : LastRow.Deletes d P A σ) :
    (∀ i, i ∈ Set.range (BottomRoute.slots m n σ) ↔ rowAt P i ≠ d) ∧
    (∀ i, rowAt P (BottomRoute.slots m n σ i) = rowAt A i) := by
  constructor
  · intro i
    obtain ⟨a,rfl⟩ := σ.surjective i
    rw [ne_eq,h.steps,not_le]
    constructor
    · rintro ⟨j,hj⟩
      have he : Fin.castAdd n j = a := σ.injective hj
      rw [← he]
      exact j.isLt
    · intro ha
      exact ⟨⟨a.val,ha⟩,congrArg σ (Fin.ext rfl)⟩
  · intro i
    exact congrArg (fun a : Fin (m+n) × Fin (m+n) => a.1.val) (h.cells i).symm

def Extends (e : Fin m → Fin k) (x : Word m d) (X : Word k (d+1)) : Prop :=
  (∀ i, X (e i) = (x i).castSucc) ∧ ∀ i, i ∉ Set.range e → X i = Fin.last d

theorem extends_iff (σ : BottomRoute.Perm (m+n)) (x : Word m d) (X : Word (m+n) (d+1)) :
    Extends (BottomRoute.slots m n σ) x X ↔ X = BottomRoute.word n σ x := by
  constructor
  · intro h
    funext i
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective a
    · exact (h.1 j).trans (LastRow.word_slot n σ x j).symm
    · exact (h.2 _ (by
        rintro ⟨u,hu⟩
        have he : Fin.castAdd n u = Fin.natAdd m j := σ.injective hu
        have := congrArg (@Fin.val (m+n)) he
        simp at this
        omega)).trans (LastRow.word_last n σ x j).symm
  · rintro rfl
    refine ⟨LastRow.word_slot n σ x,?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective a
    · exact (hi ⟨j,rfl⟩).elim
    · exact LastRow.word_last n σ x j

open HeckeFactor (encode)
open CutRatioSmall (gamma gamma_sq gamma_pos)

def Formula (t : ℝ) (d : ℕ) (p : Labels k (d+1)) (a : Labels m d)
    (e : Bool → Fin m → Fin k) : Prop :=
  ∀ (x y : Word m d) (X Y : Word k (d+1)), Extends (e false) x X → Extends (e true) y Y →
    encode k (d+1) t (X,Y) p = (gamma t d p : ℂ) * encode m d t (x,y) a

theorem delete_eval_aux (ht : 1 < t) (p : Labels (m+n) (d+1)) (hn : lengths p.1.val d = n) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e ∧ Formula t d p a e := by
  obtain ⟨u,hu,A,B,σ,τ,g,hP,hQ,_,_,hg,hg2,_,h⟩ :=
    LastRow.lemma_D_5 (k := m) (n := n) ht p.1.property hn p.2.1 p.2.2
  let a : Labels m d := ⟨⟨u,hu⟩,A,B⟩
  let e := fun b : Bool => if b then BottomRoute.slots m n τ else BottomRoute.slots m n σ
  obtain ⟨hp₁,hp₂⟩ := rowOf_deletes hP
  obtain ⟨hq₁,hq₂⟩ := rowOf_deletes hQ
  refine ⟨a,e,⟨?_,?_,?_⟩,?_⟩
  · rintro (_|_) <;> first | exact hP.mono | exact hQ.mono
  · rintro (_|_) <;> first | exact hp₁ | exact hq₁
  · rintro (_|_) <;> first | exact hp₂ | exact hq₂
  · intro x y X Y hX hY
    have he : g = gamma t d p := by
      have he' : g ^ 2 = gamma t d p ^ 2 := hg2.trans (gamma_sq ht p).symm
      nlinarith [gamma_pos ht p]
    rw [(extends_iff σ _ _).mp hX,(extends_iff τ _ _).mp hY,← he]
    exact h x y

theorem delete_eval (ht : 1 < t) (p : Labels k (d+1)) (hm : m + lengths p.1.val d = k) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e ∧ Formula t d p a e := by
  generalize he : lengths p.1.val d = n at hm
  subst k
  exact delete_eval_aux ht p he

theorem deletes_exists (ht : 1 < t) (p : Labels k (d+1)) (hm : m + lengths p.1.val d = k) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e := by
  obtain ⟨a,e,h,_⟩ := delete_eval ht p hm
  exact ⟨a,e,h⟩

end FourierSchur.CutRatioDelete

end
end

-- Cut Width Law
section

/-! # Residual width under the iterated deletion law

The shifted comparison for each step bounds overwidth by survival of
the diagram to the right of the width cutoff. The probability that an
entire diagram disappears is a ratio of principal Schur specializations. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthLaw
open RowCut Finset CutWidthOrder
variable {q : ℝ} {d r v : ℕ} {a b : Shape}

def over (v : ℕ) (a : Shape) : ℝ := if v < a 0 then 1 else 0
def gone (a : Shape) : ℝ := if a 0 = 0 then 1 else 0

theorem expect_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) {f : Shape → ℝ} (hf : 0 ≤ f)
    (d r : ℕ) : 0 ≤ CutLaw.expect q d f r := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    intro a
    change 0 ≤ CutLaw.expect q d f (r+1) a
    rw [CutLaw.expect]
    exact sum_nonneg fun x _ => mul_nonneg (prob_nonneg hq hq' _ _ _) (ih x)

theorem over_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (v d r : ℕ) :
    0 ≤ CutLaw.expect q d (over v) r := by
  refine expect_nonneg hq hq' ?_ _ _
  intro a
  change 0 ≤ over v a
  unfold over
  split <;> norm_num

theorem compare (hq : 0 < q) (hq' : q < 1) (aa : Antitone a) (ab : Antitone b)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hb : ∀ i, d+r ≤ i → b i = 0)
    (hab : a ≤ shift v b) :
    CutLaw.expect q d (over v) r a ≤ CutLaw.expect q d (over 0) r b := by
  induction r generalizing a b with
  | zero =>
    have h : a 0 ≤ b 0 + v := hab 0
    simp only [CutLaw.expect,over]
    split_ifs <;> first | omega | norm_num
  | succ r ih =>
    rw [CutLaw.expect,CutLaw.expect]
    exact compare_step hq hq' aa ab ha hb hab (over_nonneg hq.le hq'.le v d r)
      (over_nonneg hq.le hq'.le 0 d r) (fun _ _ hx hy hz hw he => ih hx hy hz hw he)

theorem exhaustive (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    (ha : ∀ i, d+r ≤ i → a i = 0) :
    CutLaw.expect q d (over 0) r a + CutLaw.expect q d gone r a = 1 := by
  induction r generalizing a with
  | zero =>
    rcases Nat.eq_zero_or_pos (a 0) with h|h
    · simp [CutLaw.expect,over,gone,h]
    · simp [CutLaw.expect,over,gone,h,h.ne']
  | succ r ih =>
    rw [CutLaw.expect,CutLaw.expect,← sum_add_distrib, ← prob_sum (d+r) hq hq' aa]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hz⟩ := (supportSet_iff (n:=d+r) ha x).mp hx
    rw [← mul_add, ih (between_antitone hi) hz, mul_one]

theorem cannot_finish
    (ha : ∀ i, d+r ≤ i → a i = 0) (h : a r ≠ 0) :
    CutLaw.expect q d gone r a = 0 := by
  induction r generalizing a with
  | zero => simp [CutLaw.expect, gone, h]
  | succ r ih =>
    rw [CutLaw.expect]
    apply sum_eq_zero
    intro x hx
    obtain ⟨hi,hz⟩ := (supportSet_iff (n:=d+r) ha x).mp hx
    have he := (hi r).1
    rw [ih hz (by omega), mul_zero]

theorem disappear (hq : 0 < q) (hq' : q < 1) (d : ℕ) (aa : Antitone a)
    (ha : ∀ i, r ≤ i → a i = 0) :
    CutLaw.expect q d gone r a = Z r q a / Z (d+r) q a := by
  induction r generalizing a with
  | zero =>
    rw [CutLaw.expect, gone, if_pos (ha 0 le_rfl), hook_ratio hq hq' (h:=0) le_rfl
      (Nat.zero_le (d+0)) aa ha]
    simp [hook]
  | succ r ih =>
    have ha' : ∀ i, d+r+1 ≤ i → a i = 0 := fun i hi => ha i (by omega)
    have hs : supportSet r a ⊆ supportSet (d+r) a := by
      intro x hx
      obtain ⟨hi,hz⟩ := (supportSet_iff ha x).mp hx
      exact (supportSet_iff ha' x).mpr ⟨hi,fun i h => hz i (by omega)⟩
    rw [CutLaw.expect, ← sum_subset hs]
    · have he : ∀ x ∈ supportSet r a,
          prob (d+r) q a x * CutLaw.expect q d gone r x =
            prob r q a x * (Z (r+1) q a / Z (d+r+1) q a) := by
        intro x hx
        obtain ⟨hi,hz⟩ := (supportSet_iff ha x).mp hx
        have hsum : ∑ i ∈ range r, x i = ∑ i ∈ range (d+r), x i :=
          sum_subset (range_mono (Nat.le_add_left _ _))
            (fun i _ hi => hz i (le_of_not_gt (mt mem_range.mpr hi)))
        have h₁ := (Z_pos hq hq' aa (r+1)).ne'
        have h₂ := (Z_pos hq hq' (between_antitone hi) (d+r)).ne'
        rw [ih (between_antitone hi) hz,prob,prob,← hsum]
        field_simp
      rw [sum_congr rfl he, ← sum_mul, prob_sum r hq hq' aa, one_mul]
      rfl
    · intro x hx hn
      obtain ⟨hi,hz⟩ := (supportSet_iff ha' x).mp hx
      have hab := between_antitone hi
      have hxr : x r ≠ 0 := by
        intro he
        exact hn ((supportSet_iff ha x).mpr ⟨hi,fun i h => Nat.eq_zero_of_le_zero
          ((hab h).trans_eq he)⟩)
      rw [cannot_finish hz hxr, mul_zero]

theorem hook_comparison (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hv : ∀ i, r ≤ i → a i ≤ v) :
    CutLaw.expect q d (over v) r a ≤ 1 - Z r q (drop v a) / Z (d+r) q (drop v a) := by
  have hab : a ≤ shift v (drop v a) := by
    intro i
    change a i ≤ a i-v+v
    omega
  have ab : Antitone (drop v a) := fun _ _ h => Nat.sub_le_sub_right (aa h) v
  have hb : ∀ i, r ≤ i → drop v a i = 0 := fun i hi => Nat.sub_eq_zero_of_le (hv i hi)
  have hb' : ∀ i, d+r ≤ i → drop v a i = 0 := fun i hi => hb i (by omega)
  have e := exhaustive (d:=d) (r:=r) hq hq' ab hb'
  rw [disappear hq hq' d ab hb] at e
  rw [← eq_sub_of_add_eq e]
  exact compare hq hq' aa ab ha hb' hab

/-- Under the area cutoff, the nonempty part of the excess diagram
has height strictly less than half the original alphabet. -/
theorem excess_height (aa : Antitone a) {u M : ℕ} (hu : 0 < u)
    (ha : ∀ i, u ≤ i → a i = 0) (hm : ∑ i ∈ range u, a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ u*v) :
    ∃ h : ℕ, 2*h < u ∧ (∀ i, h ≤ i → a i ≤ v) ∧ (∑ i ∈ range h, drop v a i) ≤ M := by
  rcases hv with he|he
  · exact ⟨0,by omega,fun i _ => (aa (Nat.zero_le i)).trans he, by simp⟩
  let S := (range u).filter fun i => v < a i
  have hh : 2*S.card < u := RowCut.excess_height hu he a hm
  refine ⟨S.card,hh,?_,?_⟩
  · intro i hi
    by_contra! h
    have hiu : i < u := by
      by_contra! h'
      rw [ha i h'] at h
      omega
    have hs : range (i+1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_range.mpr (hji.trans_lt hiu), h.trans_le (aa hji)⟩
    have hc := card_le_card hs
    rw [card_range] at hc
    omega
  · refine le_trans (b:=∑ i ∈ range S.card, a i) ?_ ?_
    · exact sum_le_sum fun i _ => Nat.sub_le _ _
    exact (sum_le_sum_of_subset (range_mono (by omega))).trans hm

/-- The concrete witnesses for the operator estimate. The exponent
is at least the ceiling of one quarter of the initial alphabet size. -/
theorem width_witness (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    {M : ℕ} (hu : 0 < d+r) (hd : 4*d ≤ d+r)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hm : ∑ i ∈ range (d+r), a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ (d+r)*v) :
    ∃ h : ℕ, h ≤ r ∧ (d+r+3)/4 ≤ r+1-h ∧
      (∀ i, h ≤ i → drop v a i = 0) ∧ (∑ i ∈ range h, drop v a i) ≤ M ∧
      CutLaw.expect q d (over v) r a ≤ 1 - Z r q (drop v a) / Z (d+r) q (drop v a) := by
  obtain ⟨h,hh,hz,hs⟩ := excess_height aa hu ha hm hv
  exact ⟨h,by omega,by omega,fun i hi => Nat.sub_eq_zero_of_le (hz i hi),hs,
    hook_comparison hq hq' aa ha (fun i hi => hz i (by omega))⟩

theorem width_probability (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    {M : ℕ} (hu : 0 < d+r) (hd : 4*d ≤ d+r)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hm : ∑ i ∈ range (d+r), a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ (d+r)*v) :
    CutLaw.expect q d (over v) r a ≤ (M:ℝ) * q^((d+r+3)/4) := by
  obtain ⟨h,hh,hg,hz,hs,hw⟩ := width_witness hq hq' aa hu hd ha hm hv
  have ab : Antitone (drop v a) := fun _ _ h => Nat.sub_le_sub_right (aa h) v
  apply (hw.trans (hook_bound hq hq' hh (Nat.le_add_left r d) ab hz)).trans
  exact mul_le_mul (by exact_mod_cast hs) (pow_le_pow_of_le_one hq.le hq'.le hg)
    (pow_nonneg hq.le _) (Nat.cast_nonneg _)

end FourierSchur.CutWidthLaw

end
end
