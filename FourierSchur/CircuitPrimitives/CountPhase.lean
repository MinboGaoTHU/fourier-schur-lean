import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Foundations.FreeWords
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.TwoGroupCoupling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.RepresentationTheory.YoungClassification

-- Count Phase
section

/-! E.2. Binary powers of a scalar rotation give a physical phase oracle.
The rotation is compiled once per count bit. Its workspace may be
nonzero on the error component, even at intermediate iterations. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountPhase
open Model Control
open BinaryQFT (number label)
open ZMod (stdAddChar)
open Finset
open GridFlagAux (branch)
open ExactThree (zeroBits)
open CountErase

variable {n b K : ℕ} {δ : ℝ}

theorem digit (c : Circuit n) (i : Fin b) :
    ∃ d : Circuit (n+b), d.length ≤ 22*c.length ∧
      ∀ (x : Space (n+b)) (t : Bits b),
        split (flat n b) (run d x) t =
          if t i then run c (split (flat n b) x t) else split (flat n b) x t := by
  obtain ⟨d,hd,h⟩ := controlled_circuit c true
  let f := bitLayout i
  refine ⟨place (promote (flat n b) f) d, by rw [place_length]; exact hd,?_⟩
  intro x t
  obtain ⟨u,v,rfl⟩ := GridFlagAux.pack_surj f t
  have hv : pack f u v i = v 0 := by
    have h' := pack_left f u v 0
    rw [show f (.inl 0) = i from bitLayout_index i] at h'
    exact h'
  rw [hv,← split_promote,place_run,h,split_promote]

def root (i : Fin b) : ℂ := stdAddChar ((2:ZMod (2^b))^i.val)

def letters (t : Bits b) (s : Finset (Fin b)) : ℂ :=
  ∏ j ∈ s, if t j then root j else 1

theorem letters_norm (t : Bits b) (s : Finset (Fin b)) : ‖letters t s‖ = 1 := by
  unfold letters
  rw [norm_prod]
  apply prod_eq_one
  intro i _
  split <;> simp [root]

theorem letters_sum (t : Bits b) (s : Finset (Fin b)) :
    letters t s = stdAddChar ((∑ j ∈ s, 2^j.val*(t j).toNat : ℕ) : ZMod (2^b)) := by
  induction s using Finset.induction_on with
  | empty => simp [letters]
  | @insert j s hj ih =>
    rw [sum_insert hj,Nat.cast_add,AddChar.map_add_eq_mul,← ih]
    unfold letters
    rw [prod_insert hj]
    cases h : t j <;> simp [root]

theorem letters_univ (t i : Bits b) :
    letters t univ ^ number i = stdAddChar (label b t * label b i) := by
  have he : letters t univ = stdAddChar (label b t) := by
    change letters t univ = stdAddChar (number t : ZMod (2^b))
    rw [MPSCoordinates.number_sum,letters_sum]
  rw [he,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
  rfl

theorem accumulation (v : Bits b → Space n) (hδ : 0 ≤ δ)
    (h : ∀ j : Fin b, ∃ c : Circuit n, c.length ≤ K ∧
      ∀ i, ‖run c (v i) - root j ^ number i • v i‖ ≤ δ)
    (s : Finset (Fin b)) :
    ∃ (c : Circuit (n+b)) (R : Bits b → UnitaryOn n),
      c.length ≤ s.card * (22*K) ∧ run c = multiplex (flat n b) R ∧
      ∀ i t, ‖R t (v i) - letters t s ^ number i • v i‖ ≤ (s.card:ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],fun _ => LinearIsometryEquiv.refl ℂ _,by simp,?_,?_⟩
    · apply LinearIsometryEquiv.ext
      intro x
      apply (split (flat n b)).injective
      apply PiLp.ext
      intro t
      rw [multiplex_block]
      rfl
    · simp [letters]
  | @insert j s hj ih =>
    obtain ⟨c,R,hc,hr,he⟩ := ih
    obtain ⟨u,hu,hf⟩ := h j
    obtain ⟨d,hd,hg⟩ := digit u j
    let W := fun t : Bits b => if t j then (R t).trans (run u) else R t
    refine ⟨c ++ d,W,?_,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hj,add_mul,one_mul]
      omega
    · apply LinearIsometryEquiv.ext
      intro x
      apply (split (flat n b)).injective
      apply PiLp.ext
      intro t
      rw [run_append,hg,hr,multiplex_block,multiplex_block]
      unfold W
      split <;> rfl
    intro i t
    have hw : letters t (insert j s) = (if t j then root j else 1)*letters t s := by
      exact prod_insert hj
    rw [hw,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases ht : t j = true
    · rw [if_pos ht,mul_comm (root j),mul_pow,← smul_smul]
      change ‖(if t j then (R t).trans (run u) else R t) (v i) - _‖ ≤ _
      rw [if_pos ht,LinearIsometryEquiv.trans_apply]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (run u (letters t s ^ number i • v i)) _).trans
        (add_le_add ?_ ?_)
      · rw [← map_sub,LinearIsometryEquiv.norm_map]
        exact he i t
      · rw [map_smul,← smul_sub,norm_smul,norm_pow,letters_norm,one_pow,one_mul]
        exact hf i
    · simp only [W,if_neg ht,one_mul]
      exact (he i t).trans (le_add_of_nonneg_right hδ)

theorem erase_occupation (v : Bits b → Space n) (hδ : 0 ≤ δ)
    (h : ∀ j : Fin b, ∃ c : Circuit n, c.length ≤ K ∧
      ∀ i, ‖run c (v i) - root j ^ number i • v i‖ ≤ δ) :
    ∃ d : Circuit (n+b), d.length ≤ b*(22*K) + 2*(b^2+b) ∧
      ∀ i, ‖run d (branch i (v i)) - branch (zeroBits b) (v i)‖ ≤ (b:ℝ)*δ := by
  obtain ⟨c,R,hc,hr,he⟩ := accumulation v hδ h univ
  simp only [card_univ,Fintype.card_fin] at hc he
  refine ⟨erase (n:=n) (b:=b) c,(erase_cost (n:=n) (b:=b) c).trans
    (Nat.add_le_add_right hc _),?_⟩
  intro i
  apply erase_bound c i (v i) R hr (by positivity)
  simpa only [letters_univ] using he i

end FourierSchur.CountPhase

end
end

-- Count Parallel
section

/-! E.2. Stable erasure on a coherent array. Conditional amplitudes
on all other wires serve as coefficients for one slot. This avoids
charging a factor for the dimension of the entire occupation space. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CountParallel
open Model Control GridFlagAux GridTensorCore
open ExactThree (zeroBits)
open Finset
open scoped Classical

variable {n b N a : ℕ} {X ι : Type} [Fintype ι] {δ : ℝ}

def low (v : Bits b → Space n) (i : Bits b) := branch i (v i)
def erased (v : Bits b → Space n) (i : Bits b) := branch (zeroBits b) (v i)

theorem coeff (v : Bits b → Space n) (hv : ∀ i, 1/2 ≤ ‖v i‖) (x : Bits b → ℂ) (i : Bits b) :
    ‖x i‖ ≤ 2*‖∑ j, x j • low v j‖ := by
  let z := ∑ j, x j • low v j
  have he : split (flat n b) z i = x i • v i := by
    unfold z low
    rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    simp [map_smul,PiLp.smul_apply,branch_at]
  have hh : ‖x i‖ * ‖v i‖ ≤ ‖z‖ := by
    rw [← norm_smul,← he,← (split (flat n b)).norm_map z]
    exact PiLp.norm_apply_le _ _
  change _ ≤ 2*‖z‖
  linarith [mul_le_mul_of_nonneg_left (hv i) (norm_nonneg (x i))]

def factor (b : ℕ) (δ : ℝ) := (2:ℝ)^b * 2 * δ

theorem local_error (v : Bits b → Space n) (hv : ∀ i, 1/2 ≤ ‖v i‖)
    (c : Circuit (n+b))
    (h : ∀ i, ‖run c (low v i) - erased v i‖ ≤ δ) (x : Bits b → ℂ) :
    ‖run c (∑ i, x i • low v i) - ∑ i, x i • erased v i‖ ≤
      factor b δ * ‖∑ i, x i • low v i‖ := by
  rw [map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let z := ∑ j, x j • low v j
  calc
    _ ≤ ∑ _i : Bits b, (2*‖z‖)*δ := by
      apply sum_le_sum
      intro i _
      rw [map_smul,← smul_sub,norm_smul]
      exact mul_le_mul (coeff v hv x i) (h i) (norm_nonneg _) (by positivity)
    _ = _ := by simp [factor,Bits,nsmul_eq_mul,z]; ring

theorem group (S : Finset X) (f : X → Bits b) (β : X → ℂ) (w : Bits b → Space n) :
    ∑ x ∈ S, β x • w (f x) =
      ∑ i, (∑ x ∈ S, if i = f x then β x else 0) • w i := by
  simp only [sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_smul]

variable (L : Wires (fun _ : ι => n+b) N)
  (v : Bits b → Space n) (c : Circuit (n+b))
  (S : Finset X) (f : X → ι → Bits b) (α : X → ℂ)

def oneSlot (s : Finset ι) (x : X) (i : ι) : Space (n+b) :=
  if i ∈ s then erased v (f x i) else low v (f x i)

def partialState (s : Finset ι) :=
  ∑ x ∈ S, α x • state L (oneSlot v f s x)

theorem split_state (i : ι) (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (t : Bits a) (w : ι → Space (n+b)) :
    split e (state L w) t =
      (∏ j ∈ univ.erase i, w j (read L (pack e t (zeroBits _)) j)) • w i := by
  apply PiLp.ext
  intro x
  rw [split_pack,state_at,← mul_prod_erase _ _ (mem_univ i),PiLp.smul_apply,smul_eq_mul,mul_comm]
  have hx : read L (pack e t x) i = x := by
    funext k
    rw [read_at,← he,pack_left]
  rw [hx]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have h := off_slot L i e he (pack e t (zeroBits _)) x (mem_erase.mp hj).1
  have he' : overwrite e (pack e t (zeroBits _)) x = pack e t x := by
    simp [overwrite,pack]
  rw [he'] at h
  exact congrArg (w j) h

theorem coefficient (s : Finset ι) (i : ι) (hi : i ∉ s)
    (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩) (t : Bits a) :
    ∃ β : Bits b → ℂ,
      split e (partialState L v S f α s) t = ∑ k, β k • low v k ∧
      split e (partialState L v S f α (insert i s)) t = ∑ k, β k • erased v k := by
  let γ := fun x => α x * ∏ j ∈ univ.erase i,
    oneSlot v f s x j (read L (pack e t (zeroBits _)) j)
  refine ⟨fun k => ∑ x ∈ S, if k = f x i then γ x else 0,?_,?_⟩
  · rw [← group S (fun x => f x i) γ (low v)]
    unfold partialState
    rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,PiLp.smul_apply,split_state L i e he,smul_smul]
    exact congrArg (γ x • ·) (if_neg hi)
  · rw [← group S (fun x => f x i) γ (erased v)]
    unfold partialState
    rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,PiLp.smul_apply,split_state L i e he,smul_smul]
    have h (j : ι) (hj : j ≠ i) : oneSlot v f (insert i s) x j = oneSlot v f s x j := by
      simp [oneSlot,hj]
    have hi' : oneSlot v f (insert i s) x i = erased v (f x i) := if_pos (mem_insert_self _ _)
    rw [hi']
    unfold γ
    congr 2
    exact prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]

theorem step (s : Finset ι) (i : ι) (hi : i ∉ s)
    (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (hv : ∀ j, 1/2 ≤ ‖v j‖) (hδ : 0 ≤ δ)
    (h : ∀ j, ‖run c (low v j) - erased v j‖ ≤ δ) :
    ‖run (place e c) (partialState L v S f α s) - partialState L v S f α (insert i s)‖ ≤
      factor b δ * ‖partialState L v S f α s‖ := by
  have hn : 0 ≤ factor b δ := by unfold factor; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split e).norm_map,map_sub,← (split e).norm_map (partialState L v S f α s),
    PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro t _
  obtain ⟨β,h₁,h₂⟩ := coefficient L v S f α s i hi e he t
  rw [PiLp.sub_apply,place_run,h₁,h₂,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (local_error v hv c h β) _

theorem synthesis (hv : ∀ j, 1/2 ≤ ‖v j‖) (hδ : 0 ≤ δ)
    (h : ∀ j, ‖run c (low v j) - erased v j‖ ≤ δ)
    (hsmall : 2*Fintype.card ι*factor b δ ≤ 1)
    (s : Finset ι) :
    ∃ d : Circuit N, d.length = s.card * c.length ∧
      ∀ α : X → ℂ, ‖run d (partialState L v S f α ∅) - partialState L v S f α s‖ ≤
        2*(s.card:ℝ)*factor b δ * ‖partialState L v S f α ∅‖ := by
  have hn : 0 ≤ factor b δ := by unfold factor; positivity
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,fun _ => ?_⟩
    simp [run]
  | @insert i s hi ih =>
    obtain ⟨d,hd,hr⟩ := ih
    obtain ⟨a,e,he⟩ := slot L i
    refine ⟨d ++ place e c,?_,?_⟩
    · rw [List.length_append,place_length,hd,card_insert_of_notMem hi,add_mul,one_mul]
    intro α
    let x := partialState L v S f α ∅
    let y := partialState L v S f α s
    have ht : 2*(s.card:ℝ)*factor b δ ≤ 1 := by
      refine le_trans ?_ hsmall
      gcongr
      exact card_le_univ s
    have hy : ‖y‖ ≤ 2*‖x‖ := by
      have eq := norm_le_norm_sub_add y (run d x)
      rw [norm_sub_rev,LinearIsometryEquiv.norm_map] at eq
      have hs : ‖run d x - y‖ ≤ ‖x‖ :=
        (hr α).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
      linarith
    rw [run_append,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run (place e c) y) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    refine (add_le_add (hr α) ((step L v c S f α s i hi e he hv hδ h).trans
      (mul_le_mul_of_nonneg_left hy hn))).trans ?_
    unfold x
    exact le_of_eq (by ring)

end FourierSchur.CountParallel

end
end

-- Grid Tensor
section

/-!
# Lemma E.2, simultaneous preparation of all grid slots

The physical ordering is all data, then all scratch, then all controls.
Wire selections use the existing bit encoding for arrays and the disjoint
union of the possibly unequal scratch registers.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.GridTensor
open Model Control ExactThree BitCircuit GridTensorCore
open GridFlagAux (branch branch_at)

variable {ι X : Type} [Fintype ι] {u v : ι → ℕ} {m n q : ℕ}

def array (ι : Type) [Fintype ι] (m : ℕ) :
    Wires (fun _ : ι => m) (width (ι → BitVec m)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc ι m)

def scratch (t : ι → ℕ) : Wires t (∑ i, t i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

theorem read_code (b : ι → BitVec m) : read (array ι m) (code b) = fun i => code (b i) := by
  funext i j
  exact code_loc b i j

def tensor (v : ι → Space m) : Space (width (ι → BitVec m)) :=
  state (array ι m) v

theorem tensor_code (v : ι → Space m) (u : ι → BitVec m) :
    tensor v (code u) = ∏ i, v i (code (u i)) := by
  rw [tensor,state_at,read_code]

theorem tensor_norm (v : ι → Space m) : ‖tensor v‖ = ∏ i, ‖v i‖ :=
  state_norm _ _

def merge (L : Wires u m) (R : Wires v n) : Wires (fun i => u i + v i) (m+n) :=
  ((Equiv.sigmaCongrRight (fun i => (flat (u i) (v i)).symm)).trans
    (Equiv.sigmaSumDistrib _ _)).trans ((Equiv.sumCongr L R).trans (flat m n))

omit [Fintype ι] in
theorem merge_left (L : Wires u m) (R : Wires v n) (i : ι) (k : Fin (u i)) :
    merge L R ⟨i,flat (u i) (v i) (.inl k)⟩ = flat m n (.inl (L ⟨i,k⟩)) := by
  simp [merge]

omit [Fintype ι] in
theorem merge_right (L : Wires u m) (R : Wires v n) (i : ι) (k : Fin (v i)) :
    merge L R ⟨i,flat (u i) (v i) (.inr k)⟩ = flat m n (.inr (R ⟨i,k⟩)) := by
  simp [merge]

omit [Fintype ι] in
theorem read_pack (L : Wires u m) (R : Wires v n) (x : Bits m) (y : Bits n) (i : ι) :
    read (merge L R) (pack (flat m n) y x) i =
      pack (flat (u i) (v i)) (read R y i) (read L x i) := by
  funext k
  obtain ⟨j,rfl⟩ := (flat (u i) (v i)).surjective k
  cases j with
  | inl j => rw [read_at,merge_left,pack_left,pack_left,read_at]
  | inr j => rw [read_at,merge_right,pack_right,pack_right,read_at]

theorem branch_pack (y r : Bits n) (x : Bits m) (ψ : Space m) :
    branch y ψ (pack (flat m n) r x) = if r = y then ψ x else 0 := by
  rw [← split_pack,branch_at]
  split_ifs <;> rfl

theorem branch_norm (y : Bits n) (ψ : Space m) : ‖branch y ψ‖ = ‖ψ‖ := by
  change ‖(split (flat m n)).symm (PiLp.single 2 y ψ)‖ = _
  rw [LinearIsometryEquiv.norm_map,PiLp.norm_single]

theorem state_branch (L : Wires u m) (R : Wires v n) (y : Bits n) (ψ : ∀ i, Space (u i)) :
    state (merge L R) (fun i => branch (read R y i) (ψ i)) = branch y (state L ψ) := by
  apply PiLp.ext
  intro b
  obtain ⟨r,x,rfl⟩ := GridFlagAux.pack_surj (flat m n) b
  rw [state_at,branch_pack]
  simp only [read_pack,branch_pack]
  by_cases h : r = y
  · subst r
    simp [state_at]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read R).injective.ne h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem state_clean (L : Wires u m) (R : Wires v n) (ψ : ∀ i, Space (u i)) :
    state (merge L R) (fun i => clean (u i) (v i) (ψ i)) = clean m n (state L ψ) :=
  state_branch L R (zeroBits n) ψ

theorem state_zero (L : Wires u m) :
    state L (fun i => ket (zeroBits (u i))) = ket (zeroBits m) := by
  apply PiLp.ext
  intro b
  rw [state_at]
  by_cases h : b = zeroBits m
  · subst b
    have hzero (i : ι) : read L (zeroBits m) i = zeroBits (u i) := rfl
    simp [hzero,ket]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read L).injective.ne h)
    change read L b i ≠ zeroBits (u i) at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
    simp [ket,h]

theorem parallel (t : ι → ℕ) (C : ∀ i, Circuit (m+t i+q)) (v : X → ι → Space m)
    (label : X → ι → BitVec q) (δ : ι → ℝ)
    (h : ∀ i x, ‖run (C i) (branch (code (label x i)) (ket (zeroBits (m+t i)))) -
      branch (code (label x i)) (clean m (t i) (v x i))‖ ≤ δ i)
    (hv : ∀ x i, ‖v x i‖ ≤ 1) :
    ∃ T : ℕ, T ≤ ∑ i, t i ∧
      ∃ D : Circuit (width (ι → BitVec m) + T + width (ι → BitVec q)),
        D.length ≤ ∑ i, (C i).length ∧
        ∀ x, ‖run D (branch (code (label x))
          (ket (zeroBits (width (ι → BitVec m)+T)))) -
          branch (code (label x)) (clean (width (ι → BitVec m)) T (tensor (v x)))‖ ≤
            ∑ i, δ i := by
  let L := merge (array ι m) (scratch t)
  let R := array ι q
  let a := fun x i => branch (code (label x i)) (ket (zeroBits (m+t i)))
  let b := fun x i => branch (code (label x i)) (clean m (t i) (v x i))
  have ha (x : X) (i : ι) : ‖a x i‖ ≤ 1 := by unfold a; rw [branch_norm,ket_norm]
  have hb (x : X) (i : ι) : ‖b x i‖ ≤ 1 := by
    unfold b
    rw [branch_norm,LinearIsometry.norm_map]
    exact hv _ _
  obtain ⟨D,hD,he⟩ := GridTensorCore.parallel (merge L R) C a b δ ha hb (fun x i => h i x)
  refine ⟨∑ i, t i,le_rfl,D,hD.le,?_⟩
  intro x
  have h₁ := state_branch L R (code (label x)) (fun i => ket (zeroBits (m+t i)))
  have h₂ := state_branch L R (code (label x)) (fun i => clean m (t i) (v x i))
  rw [show read R (code (label x)) = _ from read_code (label x),state_zero] at h₁
  rw [show read R (code (label x)) = _ from read_code (label x),
    show state L (fun i => clean m (t i) (v x i)) = _ from
      state_clean (array ι m) (scratch t) (v x)] at h₂
  have hh := he x
  unfold a b at hh
  rw [h₁,h₂] at hh
  exact hh

end FourierSchur.GridTensor

end
end

-- C One Address
section

/-! C.1. Boolean updates and two-outcome rotations on arbitrary subregisters. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneAddress
open Model NandCompiler BitCircuit RoutingCircuit

variable {X A B ι : Type} [Encoding A] [Encoding B] {N m n a s : ℕ}

def view (e : ι ≃ Fin N) (x : ι → Bool) : Bits N := x ∘ e.symm

theorem at_wire (e : ι ≃ Fin N) (x : ι → Bool) (i : ι) : view e x (e i) = x i :=
  congrArg x (e.symm_apply_apply i)

def Sep (x : Fin n → ι) (y : Fin m → ι) : Prop := ∀ i j, x i ≠ y j

theorem sep_append {x : Fin n → ι} {y : Fin m → ι} {z : Fin a → ι} :
    Sep (Fin.append x y) z ↔ Sep x z ∧ Sep y z := by
  constructor
  · intro h
    exact ⟨fun i j => by simpa using h (Fin.castAdd _ i) j,
      fun i j => by simpa using h (Fin.natAdd _ i) j⟩
  rintro ⟨h,g⟩ i j
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> first | apply h | apply g

theorem append_inj {x : Fin n → ι} {y : Fin m → ι}
    (hx : Function.Injective x) (hy : Function.Injective y) (he : Sep x y) :
    Function.Injective (Fin.append x y) := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right] at h
  · exact congrArg _ (hx h)
  · exact (he _ _ h).elim
  · exact (he _ _ h.symm).elim
  · exact congrArg _ (hy h)

theorem read_append (f : ι → Bool) (x : Fin n → ι) (y : Fin m → ι) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  cases i using Fin.addCases <;> simp

theorem read_pair (f : ι → Bool) (x : Fin (width A) → ι) (y : Fin (width B) → ι)
    (u : A) (v : B) (hx : f ∘ x = code u) (hy : f ∘ y = code v) :
    f ∘ Fin.append x y = code (u,v) := by
  rw [read_append,hx,hy]
  rfl

/-- The input addresses are read-only and may repeat. Work is restored
exactly. The output is written to an initially blank register. -/
theorem write (e : ι ≃ Fin N) {u : X → A} {v : X → B} (h : From u v s)
    (x : Fin (width A) → ι) (y : Fin (width B) → ι) (z : Fin a → ι)
    (ha : 16*s ≤ a) (hy : Function.Injective y) (hz : Function.Injective z)
    (hxy : Sep x y) (hxz : Sep x z) (hyz : Sep y z) :
    ∃ c : Circuit N, c.length ≤ 192*s+width B ∧ ∀ (i : X) (b r : ι → Bool),
      b ∘ x = code (u i) → (∀ j, b (y j) = false) → (∀ j, b (z j) = false) →
      r ∘ y = code (v i) → (∀ l, (∀ j, y j ≠ l) → r l = b l) →
      run c (ket (view e b)) = ket (view e r) := by
  obtain ⟨f,⟨q,hq,d,hd⟩,hf⟩ := h
  obtain ⟨t,ht,p,hp⟩ := FanInTwo.lower d
  let r : Fin t → Fin a := Fin.castLE (show t ≤ a by omega)
  have hr : Function.Injective r := fun _ _ h => Fin.ext (congrArg (@Fin.val a) h)
  obtain ⟨c,hc,h⟩ := Bennett.compile_at p (e ∘ x) (e ∘ y) (e ∘ z ∘ r)
    (e.injective.comp hy) (e.injective.comp (hz.comp hr))
    (fun i j => e.injective.ne (hxy i j)) (fun i j => e.injective.ne (hxz i (r j)))
    (fun i j => e.injective.ne (hyz i (r j)))
  refine ⟨c,by omega,?_⟩
  intro i b v hb hby hbz hv hfr
  obtain ⟨out,hout,hy',hframe⟩ := h (view e b) (fun j => (at_wire _ _ _).trans (hbz _))
  rw [hout]
  apply congrArg ket
  have he : view e b ∘ (e ∘ x) = code (u i) := by
    rw [← hb]
    exact funext fun j => at_wire e b _
  funext l
  obtain ⟨l,rfl⟩ := e.surjective l
  rw [at_wire]
  by_cases h : ∃ j, y j = l
  · obtain ⟨j,rfl⟩ := h
    have h₀ : view e b ((e ∘ y) j) = false := (at_wire _ _ _).trans (hby _)
    exact (hy' j).trans (by rw [he,hp,hd,hf,h₀,Bool.false_xor]; exact (congrFun hv j).symm)
  · rw [hframe _ (fun j => e.injective.ne (fun hj => h ⟨j,hj⟩)),at_wire]
    exact (hfr l (not_exists.mp h)).symm

theorem rotate (e : ι ≃ Fin N) (w : Fin n → ι) (hw : Function.Injective w)
    (c : Circuit n) :
    ∃ d : Circuit N, d.length = c.length ∧
      ∀ (x : ι → Bool) (y : Bool → ι → Bool) (a : Bool → ℂ),
        run c (ket (x ∘ w)) = (∑ b : Bool, a b • ket (y b ∘ w)) →
        (∀ b l, (∀ j, w j ≠ l) → y b l = x l) →
        run d (ket (view e x)) = (∑ b : Bool, a b • ket (view e (y b))) := by
  obtain ⟨t,l,hl⟩ := layout_exists (⟨e ∘ w,e.injective.comp hw⟩ : Fin n ↪ Fin N)
  refine ⟨Control.place l c,Control.place_length _ _,?_⟩
  intro x y a h hfr
  let s := (splitBits l (view e x)).1
  have he (r : ι → Bool) (hr : ∀ i, (∀ j, w j ≠ i) → r i = x i) :
      view e r = Control.pack l s (r ∘ w) := by
    funext i
    obtain ⟨i,rfl⟩ := l.surjective i
    cases i with
    | inl j =>
      rw [Control.pack_left,hl]
      exact at_wire _ _ _
    | inr j =>
      rw [Control.pack_right]
      change r _ = x _
      apply hr
      intro k hk
      have h₀ : l (.inl k) = l (.inr j) := by
        rw [hl]
        exact (congrArg e hk).trans (e.apply_symm_apply _)
      exact Sum.inl_ne_inr (l.injective h₀)
  rw [he x (fun _ _ => rfl),← ShuffleLift.slot_ket,ShuffleLift.slot_run,h,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,ShuffleLift.slot_ket,he _ (hfr b)]

end FourierSchur.COneAddress

end
end

-- C One Coherent
section

/-! C.1. From individual coefficient bounds to an operator bound for all
superpositions indexed by distinct retained classical controls. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneCoherent
open Model NandCompiler BitCircuit Finset

variable {X I J : Type} [Encoding I] [Fintype J] {m a u v : ℕ} {input : J → I}
  (hinj : Function.Injective input)

theorem join_inj {x y : Bits u} {z w : Bits v} (h : join x z = join y w) : x = y ∧ z = w := by
  exact ⟨funext fun i => (join_left x z i).symm.trans ((congrFun h _).trans (join_left y w i)),
    funext fun i => (join_right x z i).symm.trans ((congrFun h _).trans (join_right y w i))⟩

def super (key : J → I) (f : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) : Space (width I+m) :=
  ∑ i, ∑ z, (ψ i * f i z) • ket (join (code (key i)) z)

include hinj in
theorem energy (f : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) :
    ‖super input f ψ‖^2 = ∑ i, ‖ψ i‖^2 * (∑ z, ‖f i z‖^2) := by
  let key (q : J × Bits m) := join (code (input q.1)) q.2
  have hk : Function.Injective key := by
    intro j k h
    obtain ⟨h₁,h₂⟩ := join_inj h
    exact Prod.ext (hinj (Encoding.inj h₁)) h₂
  have he := ShuffleLift.norm_basis key hk (fun q => ψ q.1 * f q.1 q.2)
  rw [Fintype.sum_prod_type] at he
  rw [super,he,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,mul_sum]

theorem difference (key : J → I) (f g : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) :
    super key f ψ - super key g ψ = super key (fun i z => f i z - g i z) ψ := by
  simp only [super,mul_sub,sub_smul,sum_sub_distrib]

def source (k : ℕ) : EuclideanSpace ℂ J →ₗᵢ[ℂ] Space (width I+k) where
  toFun ψ := ∑ i, ψ i • ket (join (code (input i)) (zeros k))
  map_add' ψ φ := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' c ψ := by simp only [smul_sum,PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
  norm_map' ψ := ShuffleLift.norm_basis (fun i => join (code (input i)) (zeros k))
    (fun _ _ h => hinj (Encoding.inj (join_inj h).1)) ψ.ofLp

def target (d : J → Bits m → ℝ) (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1) :
    EuclideanSpace ℂ J →ₗᵢ[ℂ] Space (width I+m) where
  toFun ψ := super input (fun i z => (Real.sqrt (d i z) : ℂ)) ψ
  map_add' ψ φ := by simp only [super,PiLp.add_apply,add_mul,add_smul,sum_add_distrib]
  map_smul' c ψ := by
    simp only [super,smul_sum,PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
  norm_map' ψ := by
    change ‖super input (fun i z => (Real.sqrt (d i z) : ℂ)) ψ‖ = ‖ψ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),energy hinj,PiLp.norm_sq_eq_of_L2]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hd _ _),hs,mul_one]

theorem run_source (c : Circuit (width I+m+a)) (f : J → Bits m → ℂ)
    (h : ∀ i, run c (ket (join (join (code (input i)) (zeros m)) (zeros a))) =
      ∑ z, f i z • ket (join (join (code (input i)) z) (zeros a))) (ψ : EuclideanSpace ℂ J) :
    run c (clean _ a (source hinj m ψ)) = clean _ a (super input f ψ) := by
  change run c (clean _ a (∑ i, ψ i • ket (join (code (input i)) (zeros m)))) = _
  simp only [super,map_sum,map_smul,clean_ket,h,smul_sum,mul_smul]

theorem realize (c : Circuit (width I+m+a)) (f : J → Bits m → ℂ)
    (h : ∀ i, run c (ket (join (join (code (input i)) (zeros m)) (zeros a))) =
      ∑ z, f i z • ket (join (join (code (input i)) z) (zeros a)))
    (d : J → Bits m → ℝ) (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, ∑ z, ‖f i z - (Real.sqrt (d i z) : ℂ)‖^2 ≤ δ^2) :
    Implements c ((clean _ a).comp (source hinj m)) ((clean _ a).comp (target hinj d hd hs)) δ := by
  intro ψ hψ
  change ‖run c (clean _ a (source hinj m ψ)) -
    clean _ a (super input (fun i z => (Real.sqrt (d i z) : ℂ)) ψ)‖ ≤ δ
  rw [run_source hinj _ _ h,← map_sub,LinearIsometry.norm_map,difference,
    ← sq_le_sq₀ (norm_nonneg _) hδ,energy hinj]
  calc
    _ ≤ ∑ i, ‖ψ i‖^2 * δ^2 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,← PiLp.norm_sq_eq_of_L2,hψ,one_pow,one_mul]

end FourierSchur.COneCoherent

end
end

-- Shuffle Wire
section

/-! # Lemma 4.4. Moving the image subregister onto the coset wires -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
namespace FourierSchur.ShuffleWire

variable {I J : Type} {n k a m : ℕ}

def route (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) (j : Fin k) : Fin (n+k) :=
  if h : j ∈ Set.range p then left n k (q h.choose) else right n k j

theorem route_hit (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) (i : Fin m) :
    route p q (p i) = left n k (q i) := by
  have h : p i ∈ Set.range p := ⟨i,rfl⟩
  rw [route,dif_pos h,p.injective h.choose_spec]

theorem route_inj (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) :
    Function.Injective (route p q) := by
  intro i j h
  by_cases hi : i ∈ Set.range p
  · obtain ⟨u,rfl⟩ := hi
    rw [route_hit] at h
    by_cases hj : j ∈ Set.range p
    · obtain ⟨v,rfl⟩ := hj
      rw [route_hit] at h
      exact congrArg p (q.injective (left_inj _ _ h))
    · rw [route,dif_neg hj] at h
      exact (separate _ _ _ _ h).elim
  · rw [route,dif_neg hi] at h
    by_cases hj : j ∈ Set.range p
    · obtain ⟨v,rfl⟩ := hj
      rw [route_hit] at h
      exact (separate _ _ _ _ h.symm).elim
    · rw [route,dif_neg hj] at h
      exact right_inj _ _ h

def Reads (p : Fin m ↪ Fin k) (z : Bits m → Bits k) : Prop :=
  (∀ x i, z x (p i) = x i) ∧ ∀ x j, j ∉ Set.range p → z x j = z (zeros m) j

theorem layout (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n)
    (z : Bits m → Bits k) (f : I → Bits m → Bits n)
    (hp : Reads p z) (hz : z (zeros m) = zeros k)
    (hq : ∀ i, Reads q (f i)) (hf : Function.Injective (fun i => f i (zeros m))) :
    ∃ a, ∃ e : Layout (n+k) k a, ∃ r : I → Bits a, Function.Injective r ∧
      ∀ i x, pack e (r i) (z x) = join (f i x) (zeros k) := by
  obtain ⟨a,e,he⟩ := layout_exists (⟨route p q,route_inj p q⟩ : Fin k ↪ Fin (n+k))
  let r := fun i (j : Fin a) => join (f i (zeros m)) (zeros k) (e (.inr j))
  have h (i : I) (x : Bits m) : pack e (r i) (z x) = join (f i x) (zeros k) := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j =>
      rw [pack_left,he]
      change z x j = join _ _ (route p q j)
      by_cases hj : j ∈ Set.range p
      · obtain ⟨l,rfl⟩ := hj
        rw [route_hit,join_left,hp.1,(hq i).1]
      · rw [route,dif_neg hj,join_right,hp.2 x j hj,hz]
    | inr j =>
      rw [pack_right]
      unfold r
      obtain ⟨v,hv⟩ := (flat n k).surjective (e (.inr j))
      cases v with
      | inl l =>
        change left n k l = e (.inr j) at hv
        rw [← hv,join_left,join_left]
        apply ((hq i).2 x l _).symm
        rintro ⟨t,rfl⟩
        have h' := he (p t)
        change e (.inl (p t)) = route p q (p t) at h'
        rw [route_hit,hv] at h'
        cases e.injective h'
      | inr l =>
        change right n k l = e (.inr j) at hv
        rw [← hv,join_right,join_right]
  refine ⟨a,e,r,?_,h⟩
  intro i j heq
  apply hf
  have he' := h i (zeros m)
  rw [heq,h] at he'
  funext l
  exact ((join_left _ _ l).symm.trans
    ((congrFun he'.symm (left n k l)).trans (join_left _ _ l)))

def Window (f : I → Bits m → Bits n) : Prop :=
  ∃ q : Fin m ↪ Fin n, ∀ i, Reads q (f i)

theorem identity (I : Type) (m : ℕ) : Window (fun (_ : I) (x : Bits m) => x) := by
  refine ⟨Function.Embedding.refl _,fun _ => ⟨fun _ _ => rfl,?_⟩⟩
  exact fun _ j hj => (hj ⟨j,rfl⟩).elim

theorem Window.back {f : I → Bits m → Bits n} (h : Window f) (v : I → Bits k) :
    Window (fun i x => join (f i x) (v i)) := by
  obtain ⟨q,hq⟩ := h
  let p : Fin m ↪ Fin (n+k) := ⟨left n k ∘ q,(left_inj n k).comp q.injective⟩
  refine ⟨p,fun i => ⟨fun x j => (join_left _ _ _).trans ((hq i).1 x j),?_⟩⟩
  intro x j hj
  obtain ⟨a,rfl⟩ := (flat n k).surjective j
  cases a with
  | inl l =>
    change join _ _ (left n k l) = join _ _ (left n k l)
    rw [join_left,join_left]
    exact (hq i).2 _ _ (fun ⟨t,ht⟩ => hj ⟨t,congrArg (left n k) ht⟩)
  | inr l =>
    change join _ _ (right n k l) = join _ _ (right n k l)
    rw [join_right,join_right]

theorem Window.front {f : I → Bits m → Bits n} (h : Window f) (v : I → Bits k) :
    Window (fun i x => join (v i) (f i x)) := by
  obtain ⟨q,hq⟩ := h
  let p : Fin m ↪ Fin (k+n) := ⟨right k n ∘ q,(right_inj k n).comp q.injective⟩
  refine ⟨p,fun i => ⟨fun x j => (join_right _ _ _).trans ((hq i).1 x j),?_⟩⟩
  intro x j hj
  obtain ⟨a,rfl⟩ := (flat k n).surjective j
  cases a with
  | inl l =>
    change join _ _ (left k n l) = join _ _ (left k n l)
    rw [join_left,join_left]
  | inr l =>
    change join _ _ (right k n l) = join _ _ (right k n l)
    rw [join_right,join_right]
    exact (hq i).2 _ _ (fun ⟨t,ht⟩ => hj ⟨t,congrArg (right k n) ht⟩)

end FourierSchur.ShuffleWire

end
end

-- Count Cells
section

/-! E.2. Identification of the tensor of E.1 output amplitudes with
the many-coordinate cell averages used by the rounded shears. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountCells
open MeasureTheory Grid Shears ShearDisplacement ShearCells ShearTranslation OccupationSigned
open Finset

variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I]

def one (u : ℕ) (k : ZMod N × ZMod N) : ℂ :=
  tensor u (spacing N) (signed k.1) (signed k.2)

def many (u : I → ℕ) (k : Code N I) : ℂ := ∏ i, one (u i) (k i)

theorem one_eq (u : ℕ) (k : ZMod N × ZMod N) :
    one u k = (spacing N:ℂ)⁻¹ * ∫ z in {z | inCell k z}, occupation u z := by
  let s := cell (spacing N) (signed k.1) ×ˢ cell (spacing N) (signed k.2)
  have hi : IntegrableOn (GridGaussian.wave u) s := by
    exact ((GridAverages.wave_cont u).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have he : ∫ z in {z | inCell k z}, occupation u z =
      ∫ x in s, GridGaussian.wave u x := by
    have h := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding (occupation u) {z | inCell k z}
    exact h.symm
  rw [he,Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hi
  unfold s at hi ⊢
  rw [setIntegral_prod (GridGaussian.wave u) hi]
  unfold one tensor encode
  rw [integral_smul,smul_smul,← sq,inv_pow,Real.sq_sqrt (spacing_pos N).le,
    Complex.real_smul,Complex.ofReal_inv]

theorem many_eq [DecidableEq I] (u : I → ℕ) (k : Code N I) :
    many u k = (spacing N:ℂ)⁻¹ ^ Fintype.card I * ∫ z in boxC k, array u z := by
  let S := fun i => {z | inCell (k i) z}
  have he : (volume : Measure (I → ℂ)).restrict (boxC k) =
      Measure.pi (fun i => volume.restrict (S i)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℂ)) S
  unfold many
  simp only [one_eq,prod_mul_distrib,prod_const,card_univ]
  rw [he]
  exact congrArg (_ * ·) (integral_fintype_prod_eq_prod
    (μ := fun i => volume.restrict (S i)) (fun i => occupation (u i))).symm

theorem tensor_amplitude [DecidableEq I] (u v : I → ℕ) (k : Code N I × Code N I) :
    amplitude k (fun p => array u p.1 * array v p.2) = many u k.1 * many v k.2 := by
  rw [amplitude,CellPermutation.sample,tile,Measure.volume_eq_prod,setIntegral_prod_mul,
    many_eq,many_eq]
  rw [Complex.ofReal_pow, Complex.ofReal_pow,← pow_mul,mul_comm 2, pow_mul,
    ← inv_pow,← inv_pow]
  ring

end FourierSchur.CountCells

end
end

-- Grid Flag Signed
section

/-! E.1. A single pair of NOT gates changes the origin on both grid axes.
It is independent of the retained count, including for coherent inputs. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridFlagSigned
open Model Control MPSCoordinates MPSControl
open Grid GridWindow GridGaussian OccupationPreparation OccupationSigned
open GridFlagAux (turn pack_turn pack_surj)
open Toffoli (flipAt)

theorem shared (p : ℕ) (hp : 0 < p) :
    ∃ c : Circuit (p+p), c.length ≤ 2 ∧ ∀ u : ℕ,
      run c (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let e := flat (p+1) (p+1)
  let i := Fin.last p
  obtain ⟨c,hc,h⟩ := negate_bit i
  refine ⟨place (turn e) c ++ place e c,?_,?_⟩
  · rw [List.length_append,place_length,place_length]
    omega
  intro u
  apply PiLp.ext
  intro v
  obtain ⟨y,x,rfl⟩ := pack_surj e v
  rw [run_append,← split_pack e,place_run,h,split_pack e,← pack_turn e (flipAt i x) y]
  rw [← split_pack (turn e),place_run,h,split_pack (turn e),pack_turn]
  unfold e i
  rw [plane_at,tensor_eq _ _ _ _ (spacing_pos _),signed_index,signed_index,signed_at]

variable {n k t : ℕ}

theorem clean_place (c : Circuit n) (v : Space n) :
    run (place (flat n t) c) (clean n t v) = clean n t (run c v) := by
  apply (split (flat n t)).injective
  apply PiLp.ext
  intro j
  rw [place_run]
  unfold flat
  rw [clean_block,clean_block]
  split <;> simp

theorem loaded_place (c : Circuit n) (f : Bits k → Space n) (α : Space k) :
    run (place (flat (n+t) k) (place (flat n t) c)) (loaded (fun j => clean n t (f j)) α) =
      loaded (fun j => clean n t (run c (f j))) α := by
  apply (split (flat (n+t) k)).injective
  apply PiLp.ext
  intro j
  rw [place_run,loaded_at,loaded_at,map_smul,clean_place]

theorem convert {κ b a t : ℕ} (hκ : 2 ≤ κ)
    (G : Circuit (2*κ+2*κ+t+(b+a))) (ε : ℝ)
    (h : ∀ α : Space b, ‖run G (start (2*κ+2*κ+t) (clean b a α)) -
      loaded (fun j => clean (2*κ+2*κ) t (family κ b ((splitBits (flat b a) j).2)))
        (clean b a α)‖ ≤ ε * ‖α‖) :
    ∃ H : Circuit (2*κ+2*κ+t+(b+a)), H.length ≤ G.length+2 ∧
      ∀ α : Space b, ‖run H (start (2*κ+2*κ+t) (clean b a α)) -
        loaded (fun j => clean (2*κ+2*κ) t (signedFamily κ b ((splitBits (flat b a) j).2)))
          (clean b a α)‖ ≤ ε*‖α‖ := by
  obtain ⟨c,hc,he⟩ := shared (2*κ) (by omega)
  let C := place (flat (2*κ+2*κ+t) (b+a)) (place (flat (2*κ+2*κ) t) c)
  refine ⟨G ++ C,?_,?_⟩
  · unfold C
    rw [List.length_append,place_length,place_length]
    exact Nat.add_le_add_left hc _
  intro α
  have hw (i : Bits b) : run c (family κ b i) = signedFamily κ b i :=
    he (BinaryQFT.number i)
  have hs := loaded_place (t:=t) c
    (fun j => family κ b ((splitBits (flat b a) j).2)) (clean b a α)
  simp only [hw] at hs
  rw [run_append,← hs,← map_sub,LinearIsometryEquiv.norm_map]
  exact h α

end FourierSchur.GridFlagSigned

end
end

-- Grid Endpoint Threshold
section

/-! # Appendix G. The inverse-power grid scale and frequency reflection -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse DuhamelPower Finset
variable {ι : Type*} {L k D H c : ℕ} {ν K C₀ r M B : ℝ}
variable {E A : ℕ → Field ι} {S : Seed ι} {U : ℝ → Series ι}

theorem assemble_threshold (hL : 4 ≤ L) (hD : D+5 ≤ H) (hc : c+13 ≤ H)
    (hρ : 0 < ((L:ℝ)^D)⁻¹) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L:ℝ)^(c*L))
    (hs : ((L:ℝ)^D)⁻¹*M ≤ 1/8) (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν ((L:ℝ)^H)⁻¹ K C₀ E S) :
    GridConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ K C₀ S (U 1) ∧
    weight L ((L:ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse - U 1) ≤
      ((L:ℝ)^(2*L))⁻¹ := by
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h₂ : 0 < (L:ℝ) := by linarith
  have hz : 0 < ((L:ℝ)^H)⁻¹ := by positivity
  have hz' : ((L:ℝ)^H)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  have hzρ : ((L:ℝ)^H)⁻¹ ≤ ((L:ℝ)^D)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h₁ (by omega))
  obtain ⟨hsmall,herr⟩ := rate hL hD hc hC hm
  obtain ⟨hg,ha⟩ := assemble hL hk hν hK hC hz hz' hzρ hs hr hrM h0 h hd hl hsmall
  exact ⟨hg,ha.trans herr⟩

theorem swap_modes {X : Type*} [AddCommMonoid X] (f : ℤ → X) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, f (-m)) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, f m := by
  refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _ n _ he
    exact neg_injective he
  · intro m hm
    refine ⟨-m,?_,neg_neg _⟩
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _
    rfl

theorem negative_frequency {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (a : ℤ → ℝ → X) (ν t : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m ((-ν)*t) • a (-m) t) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m (ν*t) • a m t := by
  refine Eq.trans ?_ (swap_modes (fun m => phase m (ν*t) • a m t))
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [phase,neg_mul,mul_neg]

theorem swap_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℤ → ℝ → X) (p : ℕ) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, ‖iteratedDeriv p (a (-m)) t‖) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ‖iteratedDeriv p (a m) t‖ :=
  swap_modes (fun m => ‖iteratedDeriv p (a m) t‖)

end FourierSchur.GridSymbol

end
end

-- Grid Endpoint Words
section

/-! # G.3. Endpoint polynomials in the truncated word subalgebra -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset PowerSeries Pulse
variable {ι : Type*} {L k : ℕ} {B r M t ν ρ K C₀ z : ℝ}

theorem endpoint_words {E : ℕ → Field ι} (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hp : ∀ n ≤ L, ∀ t θ w, DuhamelDynkin.Pure n (E n t θ w))
    (ht : t ≤ 1) (θ : ℝ) :
    ∃ (N : ℕ) (a : PowerSeries (Jet ι L)), Bounded N a ∧
      (∀ j ≤ N, Majorized M j (coeff j (1-a))) ∧
      (∀ w : ℂ, FreeWords.eval N w a = cut L (PowerSeries.mk fun n => E n t θ w)) ∧
      ∀ j, coeff j a ∈ words ι L := by
  have blocks (n : ℕ) :
      ∃ (d : ℕ) (a : ℕ → Poly ι), 0 < n → n ≤ L →
        (∀ j, mass (a j)*r^j ≤ M^n) ∧
        ∀ k ≥ d, ∀ w : ℂ, ∑ j ∈ range (k+1), w^j • a j = E n t θ w := by
    by_cases hh : 0 < n ∧ n ≤ L
    · obtain ⟨d,a,ha⟩ := (h n hh.1 hh.2).coefficients hr ht θ
      exact ⟨d,a,fun _ _ => ha⟩
    exact ⟨0,0,fun hn hl => (hh ⟨hn,hl⟩).elim⟩
  choose d a ha using blocks
  let N := (range (L+1)).sup d
  let D : ℕ → Series ι := fun j => PowerSeries.mk fun n => if n = 0 then 0 else select n (a n j)
  let F : PowerSeries (Jet ι L) := PowerSeries.mk fun j => if j ≤ N then cut L (D j) else 0
  have hc (j : ℕ) (hj : j ≤ N) : coeff j F = cut L (D j) := by
    unfold F
    rw [coeff_mk,if_pos hj]
  refine ⟨N,1+F,?_,?_,?_,?_⟩
  · intro j hj
    rw [map_add,bounded_one j hj]
    unfold F
    rw [coeff_mk,if_neg (not_le.mpr hj),zero_add]
  · intro j hj
    rw [show (1:PowerSeries (Jet ι L)) - (1+F) = -F by abel,map_neg,hc j hj]
    refine ⟨-D j,map_neg _ _,?_,?_⟩
    · simp [D]
    intro n hn hl
    rw [map_neg,mass_neg]
    unfold D
    rw [coeff_mk,if_neg hn.ne']
    exact (select_mass n _).trans (unweight hr hrM j n ((ha n hn hl).1 j))
  · intro w
    have he : FreeWords.eval N w F = cut L (∑ j ∈ range (N+1), w^j • D j) := by
      rw [FreeWords.eval,map_sum]
      apply sum_congr rfl
      intro j hj
      rw [hc j (by simpa using hj),map_smul]
    have he' : FreeWords.eval N w (1+F) = 1 + FreeWords.eval N w F := by
      conv_rhs => lhs; rw [← FreeWords.eval_one (N:=N) w]
      simp only [FreeWords.eval,map_add,smul_add,sum_add_distrib]
    rw [he',he,← map_one (cut L),← map_add,cut_eq]
    intro n hn
    rw [map_add,coeff_one,map_sum,coeff_mk]
    by_cases hn0 : n = 0
    · subst n
      simp [D,h0]
    have hd : d n ≤ N := le_sup (f:=d) (mem_range.mpr (by omega))
    simp only [if_neg hn0,zero_add,coeff_smul,D,coeff_mk]
    have hs := congrArg (select n) ((ha n (by omega) hn).2 N hd w)
    simpa only [map_sum,map_smul,select_fixed (hp n hn t θ w)] using hs
  · intro j
    rw [map_add,coeff_one]
    refine (words ι L).add_mem ?_ ?_
    · split
      · exact (words ι L).one_mem
      exact (words ι L).zero_mem
    by_cases hj : j ≤ N
    · rw [hc j hj]
      have hD : Homogeneous (D j) := by
        intro n
        rw [show D j = PowerSeries.mk (fun n => if n = 0 then 0 else select n (a n j)) from rfl,
          coeff_mk]
        split
        · simp [DuhamelDynkin.Pure]
        exact select_pure n _
      exact ⟨representative L (D j),hD.representative_eq⟩
    rw [show coeff j F = 0 by simp [F,hj]]
    exact (words ι L).zero_mem

variable {S : Seed ι} {E A : ℕ → Field ι} {U : ℝ → Series ι} {hρ : 0 < ρ}

theorem prepare_words (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hp : ∀ n ≤ L, ∀ t θ w, DuhamelDynkin.Pure n (E n t θ w))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν z K C₀ E S) :
    ∃ (N : ℕ) (a b : PowerSeries (Jet ι L)), Ready hρ N L k ν z K C₀ M E S U a b ∧
      ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L := by
  have hm := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r*M) hr
  obtain ⟨n,a,ha,hma,ea,wa⟩ := endpoint_words hr hrM h0 h hp (t:=1) le_rfl (ν*1)
  obtain ⟨m,b,hb,hmb,eb,wb⟩ := endpoint_words hr hrM h0 h hp (t:=0) zero_le_one (ν*0)
  refine ⟨max n m,a,b,⟨ha.weaken (le_max_left _ _),hb.weaken (le_max_right _ _),
    fun j _ => major_pad ha hm hma j,fun j _ => major_pad hb hm hmb j,
    hl.at_endpoint (by simp) ha (le_max_left _ _) ea,
    hl.at_endpoint (by simp) hb (le_max_right _ _) eb,?_⟩,fun j => ⟨wa j,wb j⟩⟩
  obtain ⟨D,hD⟩ := hd.bounded
  rw [← eval_origin a n,← eval_origin b m,ea,eb]
  exact cancel hρ E A U hd.initial hd.grid hd.target hd.grid_cont hd.target_cont hD

end FourierSchur.GridSymbol

end
end

-- Grid Solve
section

/-!
# Lemma G.3. Inverse translation on noncommutative coefficients

Apply scalar inverse averaging mode by mode and test the derivative
against arbitrary linear maps into complex normed spaces.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords Finset

variable {ι : Type} {B C D ν r : ℝ} {L n j k : ℕ} {m : ℤ}
  {F G H : Field ι}

def Step (k L : ℕ) (ν r D : ℝ) (F H : Field ι) : Prop :=
  ∀ (t θ w : ℝ), 0 < w → w ≤ r → t + w^k*(a ν+w) ≤ 1 →
    mass (H (t+w^k*(a ν+w)) (θ+w^k*b ν) w - H t θ w -
      ((w^k*(a ν+w):ℝ):ℂ) • F t θ w) ≤ D*(w/r)^(2*L)

theorem Step.weaken (h : Step k L ν r C F H) (hd : C ≤ D) : Step k L ν r D F H :=
  fun t θ w hw hw' ht => (h t θ w hw hw' ht).trans
    (mul_le_mul_of_nonneg_right hd (Even.pow_nonneg (even_two_mul _) _))

theorem Step.add {I : Field ι} (h : Step k L ν r C F H) (h' : Step k L ν r D G I) :
    Step k L ν r (C+D) (F+G) (H+I) := by
  intro t θ w hw hw' ht
  simp only [Pi.add_apply,smul_add]
  rw [show ∀ x y z s p q : Poly ι, x + y - (z+s) - (p+q) =
    (x-z-p)+(y-s-q) from fun _ _ _ _ _ _ => by abel,add_mul]
  exact (mass_add _ _).trans (add_le_add (h t θ w hw hw' ht) (h' t θ w hw hw' ht))

theorem observe_start (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) (t θ w : ℝ) :
    observe Probe.start ν k m j f t θ w = (w:ℂ)^j * phase m θ * f t := by
  simp [observe, Probe.start,ray]

theorem solve_atom {u : Poly ι} (h : Params L k ν B r) (hn : n ≤ L)
    {f : ℝ → ℂ} (hm : m.natAbs ≤ n) (hu : mass u ≤ 1)
    (hf : Profile (4*L-2*j) B True C f) :
    ∃ H : Field ι, Expansion (4*L) B r n True (48*(C*r^j)) H ∧
      tangent ν H (atom f m j u) ∧ Step k L ν r (4*(C*r^j)) (atom f m j u) H := by
  obtain ⟨A,he,hd,hs⟩ := solve_observation h hn hm hu Probe.start hf
  refine ⟨_,he,?_,?_⟩
  · intro V _ _ T t
    have hd' := (hd t).smul_const (T u)
    simpa only [map_smul,observe_start,Complex.ofReal_zero,atom] using hd'
  intro t θ w hw hw' ht
  have h' := hs t θ w hw hw' ht
  rw [observe_start] at h'
  simp only [atom,smul_smul,← sub_smul,mass_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans h'

theorem solve (h : Params L k ν B r) (hn : n ≤ L)
    (hf : Expansion (4*L) B r n True C F) :
    ∃ H : Field ι, Expansion (4*L) B r n True (48*C) H ∧ tangent ν H F ∧
      Step k L ν r (4*C) F H := by
  induction hf with
  | zero =>
    rw [mul_zero,mul_zero]
    refine ⟨0,.zero,?_,?_⟩
    · intro V _ _ T t
      simp only [Pi.zero_apply,map_zero]
      exact hasDerivAt_const _ _
    · intro t θ w hw hw' ht
      simp
  | one hu hm hf => exact solve_atom h hn hm hu hf
  | @add C D f g _ _ ih ig =>
    obtain ⟨H,he,hd,hs⟩ := ih
    obtain ⟨I,he',hd',hs'⟩ := ig
    rw [mul_add,mul_add]
    refine ⟨H+I,he.add he',?_,hs.add hs'⟩
    intro V _ _ T t
    simp only [Pi.add_apply,map_add]
    exact (hd V T t).add (hd' V T t)
  | weaken _ h' ih =>
    obtain ⟨H,he,hd,hs⟩ := ih
    exact ⟨H,he.weaken (by gcongr),hd,hs.weaken (by gcongr)⟩

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Norm
section

/-! # Uniform jet mass estimates from the grid coefficient bounds -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset GridPrimitive
variable {ι : Type} {N n L k : ℕ} {C B ρ M r ν w t θ : ℝ}
  {F : Field ι} {A E : ℕ → Field ι}

theorem Expansion.flat_eval (h : Expansion N B r n True C F) (ht : t ≤ -1)
    (θ : ℝ) (z : ℂ) : F t θ z = 0 := by
  induction h with
  | zero => rfl
  | one _ _ hf => simp [atom,hf.zero trivial t ht]
  | add _ _ ih ih' => simp [ih,ih']
  | weaken _ _ ih => exact ih

theorem Expansion.mass_eval (h : Expansion N B r n True C F) (ht : t ≤ 1)
    (θ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) : mass (F t θ z) ≤ C := by
  induction h with
  | zero => exact mass_zero.le
  | @one f m j u D hu hm hf =>
    rw [atom,mass_smul,norm_mul,norm_mul,unit_phase,mul_one,norm_pow]
    refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
    rw [mul_comm]
    exact mul_le_mul (hf.norm _ ht) (pow_le_pow_left₀ (norm_nonneg _) hz j)
      (pow_nonneg (norm_nonneg _) _) hf.nonneg
  | add _ _ ih ih' => exact (mass_add _ _).trans (add_le_add ih ih')
  | weaken _ h ih => exact ih.trans h

theorem total_before_E (h₀ : E 0 = 1)
    (hE : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (ht : t ≤ -1) (θ : ℝ) (z : ℂ) : total L E t θ z = 1 := by
  rw [total,← map_one (cut L),cut_eq]
  intro n hn
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases h : n = 0
  · subst n; simp [h₀]
  rw [if_neg h]
  exact (hE n (Nat.pos_of_ne_zero h) hn).flat_eval ht _ _

theorem total_before_A (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ht : t ≤ -1) (θ : ℝ) (z : ℂ) : total L A t θ z = 0 := by
  rw [total,← map_zero (cut L),cut_eq]
  intro n hn
  rw [PowerSeries.coeff_mk,map_zero]
  by_cases h : n = 0
  · subst n; simp [h₀]
  exact (hA n (Nat.pos_of_ne_zero h) hn).flat_eval ht _ _

theorem jet_coeff_bound {u : Series ι} (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (hC : 0 ≤ C) (hu : ∀ n ≤ L, mass (PowerSeries.coeff n u) ≤ M^n * C) :
    jetMass ρ (cut L u) ≤ 2*C := by
  have hm : 0 ≤ M := le_trans zero_le_one hM
  rw [jetMass_cut,weight]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (half_geometric (ρ*M) (by positivity) (by linarith) (L+1)) hC)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro n hn
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu n (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)

theorem total_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ht : t ≤ 1) (θ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    jetMass ρ (total L A t θ z) ≤ 2 := by
  refine (jet_coeff_bound (u := PowerSeries.mk fun n => A n t θ z)
    hρ hM hs zero_le_one ?_).trans_eq (mul_one _)
  intro n hn
  rw [PowerSeries.coeff_mk,mul_one]
  by_cases h : n = 0
  · subst n; simp [h₀]
  exact (hA n (Nat.pos_of_ne_zero h) hn).mass_eval ht θ hz

theorem slope_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (hr : 0 ≤ r)
    (h₀ : A 0 = 0) (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ν : ℝ) (ht : t ≤ 1) : jetMass ρ (specialize L A t (ν*t) 0) ≤ 2 :=
  total_mass hρ hM hs h₀ hA ht _ (by simpa using hr)

theorem total_defect (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (h : ∀ n ≤ L, mass (E n (t+w^k*(a ν+w)) (θ+w^k*b ν) w - E n t θ w -
      ((w^k*(a ν+w):ℝ):ℂ) • ((∑ p ∈ antidiagonal n, A p.1 * E p.2) t θ w))
        ≤ M^n * (w/r)^(2*L)) :
    jetMass ρ (total L E (t+w^k*(a ν+w)) (θ+w^k*b ν) w -
      (1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w) * total L E t θ w) ≤
        2*(r⁻¹)^(2*L) * w^(2*L) := by
  rw [add_mul,one_mul,smul_mul_assoc,← total_mul,← sub_sub]
  unfold total
  rw [← map_smul,← map_sub,← map_sub]
  refine (jet_coeff_bound hρ hM hs (C := (w/r)^(2*L)) (by
    apply Even.pow_nonneg; exact even_two_mul _) ?_).trans_eq ?_
  · intro n hn
    rw [map_sub,map_sub,PowerSeries.coeff_smul,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    exact h n hn
  rw [div_eq_mul_inv,mul_pow]
  ring

end FourierSchur.GridSymbol

end
end

-- Grid Seed Delta
section

/-! # G.3. Divide by the marked factor without dividing a function -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*}

def body (b : ι → ℂ) : List (Tag ι) → Poly ι
  | [] => 1
  | i :: l => (if i.2 then b i.1 • letter i.1 else letter i.1) * body b l

/-- The first marked letter omits the factor x. Words without a mark
contribute zero, including the empty word. -/
def delta (b : ι → ℂ) (x : ℂ) : List (Tag ι) → Poly ι
  | [] => 0
  | i :: l => if i.2 then (b i.1 • letter i.1) * body (fun j => x*b j) l
      else letter i.1 * delta b x l

theorem delta_spec (b : ι → ℂ) (x : ℂ) (l : List (Tag ι)) :
    x • delta b x l = body (fun i => x*b i) l - body (fun _ => 0) l := by
  induction l with
  | nil => simp [delta,body]
  | cons i l ih =>
    cases h : i.2
    · simp only [delta,body,h,Bool.false_eq_true,if_false,← mul_sub,← mul_smul_comm,ih]
    · simp only [delta,body,h,if_true,zero_smul,zero_mul,sub_zero,smul_mul_assoc,smul_smul]

theorem body_spec (b : ι → ℝ) (l : List (Tag ι)) :
    (l.map (tagged b)).prod = body (fun i => (b i:ℂ)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : i.2 <;> simp [body,tagged,active,ih,h]

def reduced (b : ι → ℂ) (x : ℂ) (P : Poly (Tag ι)) : Poly ι :=
  ∑ u ∈ P.coeff.support, P.coeff u • delta b x u.toList

theorem reduced_spec (b : ι → ℝ) (x : ℝ) (P : Poly (Tag ι)) :
    (x:ℂ) • reduced (fun i => (b i:ℂ)) x P =
      subst (fun i => x*b i) P - subst (fun _ => 0) P := by
  simp only [reduced,Finset.smul_sum,subst,MonoidAlgebra.lift_apply,Finsupp.sum,
    FreeMonoid.lift_apply,body_spec,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_comm,delta_spec,smul_sub]
  simp only [Complex.ofReal_mul,Complex.ofReal_zero]

theorem reduced_zero (b : ι → ℂ) (x : ℂ) :
    reduced b x 0 = (0 : Poly ι) := by simp [reduced]

theorem delta_zero (x : ℂ) (l : List (Tag ι)) :
    delta (fun _ => 0) x l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [delta,ih]

theorem reduced_flat (x : ℂ) (P : Poly (Tag ι)) :
    reduced (fun _ => 0) x P = 0 := by simp [reduced,delta_zero]

end FourierSchur.GridSeed

end
end

-- Grid Seed Quartic Cost
section

/-! # G.3. The quartic Lie element and its unscaled pulse costs -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*}

def treeForm : (p : Pulse.Tree ι) → LieForm ι (leaves p)
  | .letter i => .letter i
  | .fork p q => .bracket (treeForm p) (treeForm q)

theorem treeForm_value (p : Pulse.Tree ι) : (treeForm p).value letter = treeValue p := by
  induction p with
  | letter i => rfl
  | fork p q ih jh => simp only [treeForm,LieForm.value,ih,jh,treeValue]

theorem quartic_lie [Nonempty ι] (l : List (ℝ × Pulse.Tree ι))
    (hl : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ V : LieForm ι 4, V.value letter = quarticY l := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    let t : LieForm ι 2 := .bracket (.letter i) (.letter i)
    refine ⟨.scaleBy 0 (.bracket t t), ?_⟩
    simp [LieForm.value,quarticY]
  | cons r l ih =>
    obtain ⟨v,hv⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have ht : ∃ T : LieForm ι (leaves r.2), T.value letter = treeValue r.2 :=
      ⟨treeForm _,treeForm_value _⟩
    rw [hl r (List.mem_cons_self ..)] at ht
    obtain ⟨w,hw⟩ := ht
    refine ⟨.plus (.scaleBy r.1 w) v, ?_⟩
    rw [LieForm.value,LieForm.value,hw,hv]
    simp [quarticY]

theorem leaves_pos (p : Pulse.Tree ι) : 0 < leaves p := by
  induction p with
  | letter i => exact Nat.one_pos
  | fork p q ih jh => rw [leaves]; omega

theorem paint_cost (p : Pulse.Tree ι) (m : Bool) :
    Pulse.count (paint p m) ≤ leaves p * 2^(leaves p) := by
  induction p generalizing m with
  | letter i => norm_num [paint,Pulse.count,leaves]
  | fork p q ih jh =>
    rw [paint,Pulse.count,leaves,add_mul,mul_add]
    refine Nat.add_le_add ?_ ?_
    · calc
        _ ≤ 2 * (leaves p * 2^leaves p) := Nat.mul_le_mul_left 2 (ih m)
        _ = leaves p * 2^(leaves p + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (leaves_pos q) _))
    · calc
        _ ≤ 2 * (leaves q * 2^leaves q) := Nat.mul_le_mul_left 2 (jh false)
        _ = leaves q * 2^(leaves q + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (by have := leaves_pos p; omega))

theorem quartic_length (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4) :
    (quartic l).length ≤ 64*l.length := by
  induction l with
  | nil => simp [quartic]
  | cons r l ih =>
    have h := paint_cost r.2 true
    rw [hl r (List.mem_cons_self ..)] at h
    have ht := ih (fun t h => hl t (List.mem_cons_of_mem _ h))
    change (compile (paint r.2 true) r.1 1 ++ quartic l).length ≤ _
    rw [List.length_append,compile_count,List.length_cons]
    omega

theorem leaf_charge (p : Pulse.Tree ι) {M : ℝ} (hM : 1 ≤ M) (c : ℝ) (hc : |c| ≤ M) :
    charge id (compile p c 1) ≤ (Pulse.count p:ℝ) * M := by
  induction p generalizing c with
  | letter i => simpa [charge,compile,Pulse.count] using hc
  | fork p q ih jh =>
    rw [charge_compile,Pulse.count]
    push_cast
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (ih _ hc) (jh _ (by simpa using hM)))
      (by norm_num)

theorem quartic_charge (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    {M : ℝ} (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    charge id (quartic l) ≤ 64*l.length*M := by
  induction l with
  | nil => simp [quartic,charge]
  | cons r l ih =>
    have h := paint_cost r.2 true
    rw [hl r (List.mem_cons_self ..)] at h
    have hc := leaf_charge (paint r.2 true) hM r.1 (hb r (List.mem_cons_self ..))
    have h' : (Pulse.count (paint r.2 true):ℝ) ≤ 64 := by exact_mod_cast h
    have h'' := hc.trans (mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ M))
    have ht := ih (fun t hu => hl t (List.mem_cons_of_mem _ hu))
      (fun t hu => hb t (List.mem_cons_of_mem _ hu))
    change charge id (compile (paint r.2 true) r.1 1 ++ quartic l) ≤ _
    rw [charge_append,List.length_cons]
    push_cast
    linarith

end FourierSchur.GridSeed

end
end

-- Grid Seed Realize
section

/-! # G.3. Evaluation of marked pulse coefficients -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower DuhamelJet DuhamelSeries PowerSeries Finset

variable {ι : Type*}

theorem pulse_realize (b : ι → ℝ) (w c : ℝ) (i : Tag ι) (n : ℕ) :
    coeff n (pulseSeries i.1 (c*active b i*w)) =
      (w:ℂ)^n • subst b (coeff n (pulseSeries i c)) := by
  rw [pulseSeries,pulseSeries,coeff_mk,coeff_mk,map_smul,map_pow,subst_letter,
    tagged,smul_pow,smul_smul,smul_smul]
  congr 1
  simp only [factor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
  ring

theorem coeff_realize (v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) (n : ℕ) :
    coeff n (series (realize v b w).reverse) =
      (w:ℂ)^n • subst b (coeff n (series v.reverse)) := by
  induction v generalizing n with
  | nil =>
    by_cases hz : n = 0 <;> simp [realize,series,coeff_one,hz]
  | cons a v ih =>
    rcases a with ⟨i,c⟩
    change coeff n (series (((i.1,c*active b i*w) :: realize v b w).reverse)) = _
    rw [List.reverse_cons,List.reverse_cons,series_last,series_last,coeff_mul,coeff_mul,
      map_sum,smul_sum]
    apply sum_congr rfl
    intro p hp
    rw [pulse_realize,ih,map_mul,← mem_antidiagonal.mp hp,pow_add,smul_mul_assoc,
      mul_smul_comm,smul_smul]

theorem erased_coeff (v : Word (Tag ι))
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (n : ℕ) :
    subst (fun _ => 0) (coeff n (series v.reverse)) = coeff n 1 := by
  have he := coeff_realize v (fun _ => 0) 1 n
  rw [hv,Complex.ofReal_one,one_pow,one_smul] at he
  exact he.symm

theorem pulse_zero (i : ι) : unit i 0 = 1 := by
  apply Units.ext
  apply PowerSeries.ext
  intro n
  change coeff n (pulseSeries i 0) = coeff n 1
  cases n <;> simp [pulseSeries,factor]

def linearY (l : List ι) (b : ι → ℝ) : Poly ι :=
  (l.map fun i => (b i : ℂ) • letter i).sum

theorem linear_realize (l : List ι) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ x w : ℝ) :
    realize (linear l) (fun i => x*g t*c i t θ) w = linearSeed g c l t θ x w := by
  simp only [linear,realize,linearSeed,List.map_map,Function.comp_def,active,if_true]
  apply List.map_congr_left
  intro i _
  congr 1
  ring

theorem linear_erase (l : List ι) :
    series (realize (linear l) (fun _ => 0) 1).reverse = 1 := by
  rw [← run_series]
  induction l with
  | nil => simp [linear,realize,run]
  | cons i l ih =>
    change (↑(run unit ((i,1*(0:ℝ)*1)::realize (linear l) (fun _ => 0) 1)) : Series ι) = 1
    simp only [run,List.map_cons,List.prod_cons,mul_zero,zero_mul,pulse_zero,one_mul] at ih ⊢
    exact ih

theorem linear_lead (l : List ι) : ∃ P, Lead (series (linear l).reverse) 1 P ∧
    ∀ b : ι → ℝ, subst b P = linearY l b := by
  induction l with
  | nil => exact ⟨0,lead_one _,by simp [linearY]⟩
  | cons i l ih =>
    obtain ⟨P,hP,hb⟩ := ih
    refine ⟨(1:ℂ) • letter (i,true) + P,?_,?_⟩
    · change Lead (series (((i,true),1)::linear l).reverse) _ _
      rw [List.reverse_cons,series_last]
      simpa only [Complex.ofReal_one] using! (unit_one (i,true) 1).mul hP
    · intro b
      rw [one_smul,map_add,subst_letter,hb]
      simp [tagged,active,linearY]

end FourierSchur.GridSeed

end
end

-- Shear Gates Numbers
section

/-! # Exact integer dot products for rounded shears

Each grid center is encoded by the odd integer twice its signed index
plus one. The grid spacing cancels before rounding. The real and imaginary
dot products can therefore be evaluated modulo a fixed power of two.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesNumbers

open Finset Matrix ShearGatesWords ShearGatesDigits FiniteShears ShearDisplacement ShearCells
variable {n q p w b : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev GridCode (n q : ℕ) := Code (2^q) (Fin n × Fin n)

def grid (n q : ℕ) : Block n q ≃+ GridCode n q where
  toFun x ri := (toMod q (x.1 ri.2 ri.1), toMod q (x.2 ri.2 ri.1))
  invFun y := (fun i j => (toMod q).symm (y (j,i)).1, fun i j => (toMod q).symm (y (j,i)).2)
  left_inv x := by simp
  right_inv y := by funext ri; simp
  map_add' x y := by
    funext ri
    simp [Prod.mk_add_mk]

def gauss (X : ZPair n) : Mat n := Matrix.of fun i j => complexInteger (X.1 i j) (X.2 i j)

def scaled (b : ℕ) (X : ZPair n) : Mat n := ((2:ℂ)^b)⁻¹ • gauss X

def decode (b : ℕ) (x : Block n p) : Mat n := scaled b (read x)

theorem gauss_add (X Y : ZPair n) : gauss (X+Y) = gauss X + gauss Y := by
  ext i j
  exact (complexInteger_add _ _ _ _).symm

theorem gauss_mul (X Y : ZPair n) : gauss (zmul X Y) = gauss X * gauss Y := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [gauss, zmul, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, complexInteger_mul]
  simp only [complexInteger, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sum,
    sum_add_distrib, sum_sub_distrib, ← sum_mul]

def turned (t : Bool) (X : ZPair n) : ZPair n :=
  if t then (X.1ᵀ,X.2ᵀ) else (-X.1,X.2)

def operator (t : Bool) (U : Mat n) : Mat n := if t then Uᵀ else -(U.map star)

theorem scaled_turned (t : Bool) (b : ℕ) (X : ZPair n) :
    scaled b (turned t X) = operator t (scaled b X) := by
  cases t
  · ext i j
    simp [scaled, turned, operator, gauss, complexInteger, map_ofNat]
    ring
  · rfl

def offset (n : ℕ) : ZPair n := (Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 1))

def oddTable (x : Block n q) : ZPair n := read x + read x + offset n

theorem oddTable_entry (x : Block n q) (j r : Fin n) :
    gauss (oddTable x) j r = complexInteger (2*(x.1 j r).toInt+1) (2*(x.2 j r).toInt+1) := by
  simp [gauss, oddTable, offset, ShearGatesWords.read, ModularProduct.signed, two_mul]

theorem center_entry (hq : 1 ≤ q) (x : Block n q) (j r : Fin n) :
    position (grid n q x (r,j)) = gauss (oddTable x) j r * (Grid.spacing (2^q) : ℂ) / 2 := by
  rw [oddTable_entry]
  exact center_code hq _ _

theorem row_dot (hq : 1 ≤ q) (b : ℕ) (X : ZPair n) (x : Block n q) (r i : Fin n) :
    rows (scaled b X) (position ∘ grid n q x) (r,i) =
    gauss (zmul X (oddTable x)) i r * (Grid.spacing (2^q) : ℂ) / 2^(b+1) := by
  change ∑ j, scaled b X i j * position (grid n q x (r,j)) = _
  rw [gauss_mul, Matrix.mul_apply, sum_mul, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [center_entry hq, scaled, Matrix.smul_apply, smul_eq_mul, pow_succ]
  ring

def slice (q b : ℕ) (x : Block n w) : Block n q :=
  (fun i j => select q b (x.1 i j), fun i j => select q b (x.2 i j))

def shiftWords (w b : ℕ) (t : Bool) (a : Block n p) (x : Block n q) : Block n q :=
  slice q b (bmul (pack w (turned t (read a))) (pack w (oddTable x)))

theorem shift_exact (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (t : Bool) (a : Block n p) (x : Block n q) :
    grid n q (shiftWords w b t a x) =
      encodeDelta (2^q) (displacement (2^q) (operator t (decode b a)) (grid n q x)) := by
  let X := turned t (read a)
  let Z := zmul X (oddTable x)
  have he : operator t (decode b a) = scaled b X := (scaled_turned _ _ _).symm
  rw [shiftWords, bmul_pack, he]
  funext ri
  obtain ⟨r,i⟩ := ri
  have hd : displacement (2^q) (scaled b X) (grid n q x) (r,i) =
      (round ((Z.1 i r : ℝ) / 2^(b+1)), round ((Z.2 i r : ℝ) / 2^(b+1))) := by
    rw [displacement, row_dot hq]
    exact digit_scaling _ (Grid.spacing_pos _) _ _ _
  change (toMod q (select q b (BitVec.ofInt w (Z.1 i r))),
    toMod q (select q b (BitVec.ofInt w (Z.2 i r)))) = _
  rw [select_int hw, select_int hw, toMod_cast, toMod_cast, encodeDelta, hd]

end FourierSchur.ShearGatesNumbers

end
end

-- Design Interval Gap
section

/-! # Lemma 7.3. A uniform comparison for the physical nearest-neighbor walk -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk Finset

variable {I : Type*} [Fintype I] {t n k a i j ℓ : ℕ} {C : ℝ}
  (S : I → UnitaryOn 2)

theorem projection_congr {K L : Submodule ℂ (Vec t n)}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.starProjection = L.starProjection := by
  subst L
  rfl

theorem decreasing (t n : ℕ) : DesignGap.Decreasing (U t n) n := by
  intro i a j b hi ha hj hb
  exact antitone t hi (by omega) hj hb

theorem short (hi : i ≤ j) (hj : j ≤ n) (hC : 0 ≤ C)
    (hs : ∀ u v : Vec t (j-i), ‖u-(fixed (rep t (2^(j-i)))).starProjection u‖^2 ≤
      C * local_energy S t (j-i) u v) (x y : Vec t n) :
    ‖x - (U t n i j).starProjection x‖^2 ≤ C * local_energy S t n x y := by
  let e := layout i j n hi hj
  rw [projection_congr (U_eq (t:=t) hi hj),projection_congr (sector_eq (t:=t) e),distance]
  refine (sum_le_sum (fun r _ => hs (slice (block t e) r x) (slice (block t e) r y))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_energy S e (layout_val i j n hi hj) (by omega) x y) hC

theorem gap (hn : 2 ≤ n) (hl : 1 ≤ ℓ) (ha : DesignGap.Overlap (U t n) n ℓ)
    (hC : 0 ≤ C)
    (hs : ∀ b, 2 ≤ b → b ≤ 4*ℓ → ∀ u v : Vec t b,
      ‖u-(fixed (rep t (2^b))).starProjection u‖^2 ≤ C * local_energy S t b u v)
    (x y : Vec t n) :
    ‖x-(fixed (rep t (2^n))).starProjection x‖^2 ≤ (n:ℝ)^3 * C * local_energy S t n x y := by
  rw [← projection_congr (whole t n),mul_assoc]
  apply DesignGap.subspace_point _ hn hl (decreasing t n) ha x
    (mul_nonneg hC (energy_nonneg S x y))
  intro i j hi hj h
  exact short S (i:=i) (by omega) hj hC (hs (j-i) (by omega) h) x y

theorem fixed_physical (t n : ℕ) :
    fixed ((rep t _).comp (asMatrix n).toMonoidHom) = fixed (rep t (2^n)) := by
  ext x
  constructor
  · intro h G
    obtain ⟨V,rfl⟩ := (asMatrix n).surjective G
    exact h V
  intro h V
  exact h (asMatrix n V)

theorem comparison_iff :
    Comparison ((rep t _).comp (asMatrix n).toMonoidHom) (DesignLocal.letter S n) C ↔
    ∀ x y : Vec t n, ‖x-(fixed (rep t (2^n))).starProjection x‖^2 ≤
      C * local_energy S t n x y := by
  unfold Comparison
  rw [projection_congr (fixed_physical t n)]
  rfl

theorem comparison (hn : 2 ≤ n) (hl : 1 ≤ ℓ) (ha : DesignGap.Overlap (U t n) n ℓ)
    (hC : 0 ≤ C)
    (hs : ∀ b, 2 ≤ b → b ≤ 4*ℓ →
      Comparison ((rep t _).comp (asMatrix b).toMonoidHom) (DesignLocal.letter S b) C) :
    Comparison ((rep t _).comp (asMatrix n).toMonoidHom) (DesignLocal.letter S n)
      ((n:ℝ)^3*C) :=
  (comparison_iff S).mpr (gap S hn hl ha hC
    fun b h₁ h₂ => (comparison_iff S).mp (hs b h₁ h₂))

end FourierSchur.DesignInterval

end
end

-- Design Triple
section

/-! # Lemma 7.3. The two interval fixed spaces and the full permutation vectors

The same relabeling simultaneously works for the left, right and total
intervals. The decomposition only requires the middle block to be in
the stable range, and the untouched coordinates are arbitrary.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignTriple
open Model Control DesignInterval
open DesignGram (e)
open DesignWalk (fixed rep)
open scoped Classical

theorem triple {i a j b n t : ℕ} (hi : i < a) (ha : a < j) (hj : j < b)
    (hb : b ≤ n) (ht : t ≤ 2^(j-a)) :
    ∃ E : Ix t n ≃ (Ix t (a-i) × Ix t (j-a) × Ix t (b-j)) × Ix t (n-(b-i)),
      (∀ x ∈ U t n i j, ∀ r C, ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ A B,
        x (E.symm ((A,B,C),r)) =
          ∑ π, c π * (e (2^(a-i)) t π A * e (2^(j-a)) t π B)) ∧
      (∀ x ∈ U t n a b, ∀ r A, ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ B C,
        x (E.symm ((A,B,C),r)) =
          ∑ π, c π * (e (2^(j-a)) t π B * e (2^(b-j)) t π C)) ∧
      (∀ π r, WithLp.toLp 2 (fun w => if (E w).2 = r then
        e (2^(a-i)) t π (E w).1.1 * e (2^(j-a)) t π (E w).1.2.1 *
        e (2^(b-j)) t π (E w).1.2.2 else 0) ∈ U t n i b) := by
  have h : i ≤ b := by omega
  let f := layout i b n h hb
  have hp : (a-i)+(j-a) = j-i := by omega
  have hq : (j-a)+(b-j) = b-a := by omega
  have hu : (j-i)+(b-j) = b-i := by omega
  have hv : (a-i)+(b-a) = b-i := by omega
  have hf (p : Fin (b-i)) : (f (.inl p)).val = i+p.val := layout_val i b n h hb p
  refine ⟨coordinates t f hp hu,?_,?_,?_⟩
  · intro x hx r C
    have hn (p : Fin (j-i)) : (nest f (front hu) (.inl p)).val = i + p.val := by
      change (f (.inl (front hu (.inl p)))).val = _
      rw [hf,front_left]
    have ht' : t ≤ 2^(j-i) := ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hs := (mem_layout (by omega : i ≤ j) (by omega : j ≤ n) (nest f (front hu)) hn x).mp hx
    have hy := (nested_slice f (front hu) x (fixed (rep t (2^(j-i))))).mp hs r C
    obtain ⟨c,hc⟩ := fixed_coeff (front hp) ht' hy
    exact ⟨c,hc⟩
  · intro x hx r A
    have hn (p : Fin (b-a)) : (nest f (back hv) (.inl p)).val = a + p.val := by
      change (f (.inl (back hv (.inl p)))).val = _
      rw [hf,back_left]
      omega
    have ht' : t ≤ 2^(b-a) := ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hs := (mem_layout (by omega : a ≤ b) hb (nest f (back hv)) hn x).mp hx
    have hy := (nested_slice f (back hv) x (fixed (rep t (2^(b-a))))).mp hs r A
    obtain ⟨c,hc⟩ := fixed_coeff (front hq) ht' hy
    refine ⟨c,fun B C => ?_⟩
    change x ((block t f).symm ((from_left t hp hu).symm (A,B,C),r)) = _
    rw [coincide hp hq hu hv,right_symm]
    exact hc B C
  · intro π r
    exact (mem_layout h hb f hf _).mpr fun z => supported f hp hu π r z

end FourierSchur.DesignTriple

end
end

-- Twist Far
section

/-! # Lemma F.2. The large transverse edge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFar

open Set Filter Topology
open FourierSchur.Infinity FourierSchur.ConnectionCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistTransverse
open FourierSchur.TwistRectangle FourierSchur.TwistScale

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A} {F G H : A} {U : ℝ → ℝ → A}

def endpiece (X : Signal A) (V : ℝ → A) (t : ℝ) : A :=
  star (frame X.b t) * seg V (b t) t * frame X.value (b t)

def flip (U : ℝ → ℝ → A) (t x : ℝ) : A := U t (r t-x)

theorem endpoint (hf : X.limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => endpiece X (U t) t) (fun _ => F) := by
  have h := TwistEdges.short hf hu
  have h₁ := frame_units X.hb (fun t => t)
  have h₂ := frame_units (value_skew X) b
  refine (((Near.refl h₁.star).mul h).mul (Near.refl h₂)).congr .rfl ?_
  filter_upwards [h₁,h₂] with t ht hb
  simp only [mul_assoc,← mul_assoc (star (frame X.b _)) (frame X.b _),
    (Unitary.mem_iff.mp ht).1,(Unitary.mem_iff.mp hb).1,one_mul,mul_one]

theorem reflected
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across Y X (r t)) (flip U t) := by
  filter_upwards [hu] with t h
  have he : across Y X (r t) = fun x => -across X Y (r t) (r t-x) := by
    funext x
    rw [across,across,sub_sub_cancel,neg_sub]
  rw [he]
  exact h.reverse _ (fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩)

theorem middle (hg : Phi X.b Y.b G)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => trim X.b Y.b (seg (U t) t (r t-t)) t)
      (fun t => trim X.b Y.b G (r t)) := by
  have hp : ∀ᶠ t : ℝ in atTop, 0 < t ∧ 2*t < r t :=
    (eventually_ge_atTop (4:ℝ)).mono fun _ ht => ⟨by linarith,(bounds ht).2.2.2.2⟩
  obtain ⟨V,hv,h⟩ := transverse (s:=fun t => t) hg hp tr_small
  obtain ⟨C,_,hc⟩ := TwistMiddle.compare X Y
  have hm : ∀ᶠ t in atTop, Flow (Icc t (r t-t)) (across X Y (r t)) (U t) := by
    filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t hU ht
    have hbt := (bounds ht).2.2.2.1
    exact hU.restrict fun _ hx => ⟨hbt.trans hx.1,by linarith [hx.2]⟩
  refine Near.trans (Near.bound ?_ h.left C ?_) h
  · filter_upwards [hm,hp] with t hU ht
    have hle : t ≤ r t - t := by linarith [ht.2]
    exact trim_unit X.hb Y.hb (hU.seg (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)) _
  filter_upwards [hm,hv,hp] with t hU hV ht
  rw [trim_dist X.hb Y.hb]
  exact hc _ _ ht.1 ht.2.le _ _ hU hV

theorem join {P Q L M N X Y : A} (hp : P ∈ unitary A) (hq : Q ∈ unitary A) :
    star (star Q * N * Y) * (star Q * M * P) * (star P * L * X) =
      star Y * (star N * M * L) * X := by
  simp only [star_mul,star_star,mul_assoc,← mul_assoc P (star P),
    ← mul_assoc Q (star Q),(Unitary.mem_iff.mp hp).2,(Unitary.mem_iff.mp hq).2,one_mul]

theorem cut_eq {t : ℝ} (ht : 4 ≤ t)
    (hu : Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    star (endpiece Y (flip U t) t) * trim X.b Y.b (seg (U t) t (r t-t)) t *
      endpiece X (U t) t = cut X Y (U t) (r t) (b t) := by
  have hbt := (bounds ht).2.2.2.1
  have htr := (bounds ht).2.2.2.2
  have h₁ := hu.unit t ⟨hbt,by linarith⟩
  have h₂ := hu.unit (r t-t) ⟨by linarith,by linarith⟩
  rw [endpiece,endpiece,trim,join (frame_unitary _ X.hb _) (frame_unitary _ Y.hb _)]
  have he : star (seg (flip U t) (b t) t) = seg (U t) (r t-t) (r t-b t) :=
    seg_star _ _ _
  rw [he,seg_split h₂,seg_split h₁]
  rfl

theorem far (hf : X.limit F) (hh : Y.limit H) (hg : Phi X.b Y.b G)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => cut X Y (U t) (r t) (b t))
      (fun t => star H * trim X.b Y.b G (r t) * F) := by
  have h₁ := endpoint hf hu
  have h₂ := endpoint hh (reflected hu)
  refine ((h₂.star.mul (middle hg hu)).mul h₁).congr ?_ .rfl
  filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t ht h
  exact cut_eq h ht

end FourierSchur.TwistFar

end
end

-- Twist Fixed Cross
section

/-! # (F.5). Regularized transverse transport at a fixed separation -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A}
  {x b : ℝ} {U V : ℝ → A} {E : A}

def Transverse (X Y : Signal A) (x : ℝ) (E : A) : Prop :=
  E ∈ unitary A ∧ ∃ U, Flow (Ioo 0 x) (across X Y x) U ∧
    Tendsto (cut X Y U x) (𝓝[>] 0) (𝓝 E)

theorem cross_exists [Nontrivial A] (X Y : Signal A) (hx : 0 < x) :
    ∃ U, Flow (Ioo 0 x) (across X Y x) U := by
  have hm : x/2 ∈ Ioo 0 x := ⟨by linarith,by linarith⟩
  have hs (u : ℝ) (_ : u ∈ Ioo 0 x) : star (across X Y x u) = -across X Y x u := by
    rw [across,star_sub,coeff_skew,coeff_skew]
    abel
  have hc : ContinuousOn (across X Y x) (Ioo 0 x) :=
    ((smooth X).continuousOn.mono fun _ h => h.1).sub
      ((smooth Y).continuousOn.comp (continuousOn_const.sub continuousOn_id)
        (fun u h => sub_pos.mpr h.2))
  have hv (t : ℝ) (ht : t ∈ Ioo 0 x) :
      ∃ a r, x/2 ∈ Ioo a r ∧ t ∈ Ioo a r ∧ Icc a r ⊆ Ioo 0 x := by
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hm.1 ht.1)
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hm.2 ht.2)
    exact ⟨a,r,⟨(lt_min_iff.mp ha').1,(max_lt_iff.mp hr).1⟩,
      ⟨(lt_min_iff.mp ha').2,(max_lt_iff.mp hr).2⟩,
      fun _ hz => ⟨ha.trans_le hz.1,hz.2.trans_lt hr'⟩⟩
  obtain ⟨U,_,hu,hd⟩ := propagator _ _ hm _ hc hs hv
  exact ⟨U,hu,hd,hs⟩

theorem reflected (h : Flow (Ioo 0 x) (across X Y x) U) :
    Flow (Ioo 0 x) (across Y X x) (fun t => U (x-t)) := by
  have hm : ∀ t ∈ Ioo 0 x, x-t ∈ Ioo 0 x :=
    fun t ht => ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have he : (fun t => -across X Y x (x-t)) = across Y X x := by
    funext t
    rw [across,across,sub_sub_cancel,neg_sub]
  rw [← he]
  exact h.reverse x hm

theorem cross_endpoint (hx : 0 < x) (h : Flow (Ioo 0 x) (across X Y x) U) :
    ∃ u ∈ unitary A, Tendsto (stripped X.value U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc 0 (x/2), ‖stripped X.value U t - u‖ ≤ (cost X + (x/2)⁻¹*cost Y)*t := by
  have hsub : Ioc 0 (x/2) ⊆ Ioo 0 x := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  apply stripped_limit _ _ (value_skew X) (by positivity)
    (add_nonneg (nonneg X) (mul_nonneg (by positivity) (nonneg Y)))
    (fun t ht => h.unit t (hsub ht))
  intro t ht
  refine ⟨across X Y x t - t⁻¹ • X.value,?_,?_⟩
  · rw [across,sub_right_comm]
    refine (norm_sub_le _ _).trans (add_le_add (TwistSignal.remainder_bound X ht.1) ?_)
    refine (coeff_bound Y (sub_pos.mpr (hsub ht).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith [ht.2])) (nonneg Y)
  · rw [add_comm,sub_add_cancel]
    exact h.ode t (hsub ht)

theorem cut_formula (X Y : Signal A) (U : ℝ → A) (x b : ℝ) :
    cut X Y U x b = stripped Y.value (fun v => U (x-v)) b * star (stripped X.value U b) := by
  rw [cut,trim,seg,stripped,stripped,← frame_star (value_skew X),← frame_star (value_skew Y),
    star_mul,star_star]
  simp only [mul_assoc]

theorem transverse_exists [Nontrivial A] (X Y : Signal A) (hx : 0 < x) :
    ∃ E, Transverse X Y x E := by
  obtain ⟨U,hU⟩ := cross_exists X Y hx
  obtain ⟨u,hu,lu,_⟩ := cross_endpoint hx hU
  obtain ⟨v,hv,lv,_⟩ := cross_endpoint hx (reflected hU)
  refine ⟨v * star u,(unitary A).mul_mem hv (Unitary.star_mem hu),U,hU,?_⟩
  simp only [show cut X Y U x = _ from funext (cut_formula X Y U x)]
  exact lv.mul lu.star

theorem cut_eq (hU : Flow (Icc b (x-b)) (across X Y x) U)
    (hV : Flow (Ioo 0 x) (across X Y x) V) (hb : 0 < b) (hx : 2*b < x) :
    cut X Y U x b = cut X Y V x b := by
  have hs : Icc b (x-b) ⊆ Ioo 0 x :=
    fun _ ht => ⟨hb.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ hb)⟩
  have he := hU.compare (hV.restrict hs) (by linarith : b ≤ x-b)
    (C:=0) (fun _ _ => by simp)
  rw [zero_mul] at he
  rw [cut,cut,sub_eq_zero.mp (norm_le_zero_iff.mp he)]

end FourierSchur.TwistFixed

end
end

-- Twist Fixed Sides
section

/-! # (F.5). Longitudinal convergence on a fixed compact interval -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistCommute

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
  {a b r : ℝ} {U V : ℝ → A}

def shiftCost (Y : Signal A) (a : ℝ) :=
  ((a/2)⁻¹ + (a/2)⁻¹*a⁻¹)*cost Y

theorem shifted_bound (Y : Signal A) (hb : 0 < b) (ha : 2*b < a) {x : ℝ} (hx : a ≤ x) :
    ‖Y.coeff (x-b) - Y.coeff x‖ ≤ shiftCost Y a*b := by
  have hpos : 0 < a := by linarith
  have h₁ : (x-b)⁻¹ ≤ (a/2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have h₂ : x⁻¹ ≤ a⁻¹ := inv_anti₀ hpos hx
  have h₃ : 0 < x := hpos.trans_le hx
  refine (shift_bound Y hb (by linarith : b < x)).trans ?_
  rw [shiftCost,mul_right_comm _ (cost Y),add_mul _ _ b]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg Y)
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hb.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hb.le)

theorem side_bound (h : Balanced X Y Z) (hb : 0 < b) (ha : 2*b < a) (har : a ≤ r)
    (hu : Flow (Icc a r) (along Y Z b) U)
    (hv : Flow (Ioi 0) (combine Y Z).coeff V) :
    ‖side X U a r b - seg V a r‖ ≤ (shiftCost Y a*(r-a))*b := by
  have hX := frame_unitary _ (value_skew X) b
  have hV := hv.restrict (show Icc a r ⊆ Ioi 0 from
    fun _ hx => lt_of_lt_of_le (by linarith : 0 < a) hx.1)
  rw [side,trim,← conjugate_seg,mul_right_comm]
  apply (hu.conjugate hX).compare hV har
  intro x hx
  have hc : Commute ((combine Y Z).coeff x) (frame X.value b) :=
    ((h.coeff x).smul_right _).exp_right
  rw [conjugate_distance hX hc,along,coeff_add,add_sub_add_right_eq_sub]
  exact shifted_bound Y hb ha hx.1

theorem side_limit (h : Balanced X Y Z) (ha : 0 < a) (har : a ≤ r)
    {W : ℝ → ℝ → A}
    (hu : ∀ᶠ b in 𝓝[>] (0:ℝ), Flow (Icc a r) (along Y Z b) (W b))
    (hv : Flow (Ioi 0) (combine Y Z).coeff V) :
    Tendsto (fun b => side X (W b) a r b) (𝓝[>] 0) (𝓝 (seg V a r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun b => (shiftCost Y a*(r-a))*b) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=shiftCost Y a*(r-a))).mul hi
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hu,Ioo_mem_nhdsGT (show (0:ℝ) < a/2 by positivity)] with b hb hbe
  exact side_bound h hbe.1 (by linarith [hbe.2]) har hb hv

theorem long_exists [Nontrivial A] (X : Signal A) :
    ∃ V, V 1 = 1 ∧ Flow (Ioi 0) X.coeff V := by
  obtain ⟨V,hs,hu,hd,_⟩ := twist_regularization X.b X.p X.q X.hb X.hp
  exact ⟨V,hs,hu,hd,fun t _ => coeff_skew X t⟩

end FourierSchur.TwistFixed

end
end

-- Holomorphic Radial
section

/-!
# Lemma F.4, matching complex radial flows to the prescribed real ODEs

The finite-pole equation uses x = exp(-s)/2. The half-line equation
uses x = exp(±s), with a left rotation in the incoming chart.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HolomorphicRadial
open Set ModeDecomposition HolomorphicGauge HolomorphicRadialBase
open Connection (residue)

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {K : ℝ} {H J N : A}

theorem phi_full (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hJ : IsSelfAdjoint J)
    (hnH : ‖H‖ ≤ K) (hnJ : ‖J‖ ≤ K) :
    ∃ U : ℝ → ℂ → A,
      Radial K (fun s z => -Z (-H) z + (Real.exp (-s) /
        (1 - (1/2:ℝ)*Real.exp (-s))) • ((-1/2:ℝ) • Z J z)) U ∧
      ∀ (h : ℝ), h ∈ Ioo (-2:ℝ) 2 → ∀ V : ℝ → A, V (1/2) = 1 →
        (∀ t ∈ Ioo (0:ℝ) 1, V t ∈ unitary A) →
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt V
          (Connection.phi (residue h H) (residue h J) t * V t) t) →
        ∀ s > 0, U s h = V (Real.exp (-s) / 2) := by
  obtain ⟨U,hU,huniq⟩ := radial hK (left H J) (left_continuous H J)
    (left_bound hnH hnJ) (left_linear H J) (fun s _ h => left_skew hH hJ s h)
  refine ⟨U,hU,?_⟩
  intro h _ V hv₀ _ hv s hs
  refine huniq h (fun r => V (time r)) (by simpa [time] using hv₀) ?_ s hs
  intro r hr
  refine ((hv _ (time_mem hr)).scomp (h:=time) r (time_deriv r)).congr_deriv ?_
  rw [← smul_mul_assoc,left_pull H J r h hr]

theorem twist_full (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hN : IsSelfAdjoint N)
    (hnH : ‖H‖ ≤ K) (_hnN : ‖N‖ ≤ K) :
    ∃ U W : ℝ → ℂ → A,
      Radial K (fun s z => -Z (-H) z +
        (Real.exp (-s) / (1 - (0:ℝ)*Real.exp (-s))) • (Complex.I • N)) U ∧
      Radial K (fun s z => -(rotation N (Real.exp s) * Z H z * rotation N (-Real.exp s))) W ∧
      ∀ (h : ℝ), h ∈ Ioo (-2:ℝ) 2 → ∀ V : ℝ → A, V 1 = 1 →
        (∀ t > (0:ℝ), V t ∈ unitary A) →
        (∀ t > (0:ℝ), HasDerivAt V
          (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t) →
        ∀ s > 0, U s h = rotation N (-Real.exp (-s)) * V (Real.exp (-s)) ∧
          W s h = V (Real.exp s) := by
  obtain ⟨U,hU,hU'⟩ := inside_exists hK hH hN hnH
  obtain ⟨W,hW,hW'⟩ := outside_exists hK hH hN hnH
  refine ⟨fun s z => frame N s * U s z,W,frame_radial hN hU,hW,?_⟩
  intro h _ V hv₀ _ hv s hs
  have hi := hU' h (fun r => V (Real.exp (-r))) (by simpa using hv₀)
    (fun r _ => pull_inside hv r) s hs
  exact ⟨congrArg (frame N s * ·) hi,hW' h (fun r => V (Real.exp r))
    (by simpa using hv₀) (fun r _ => pull_outside hv r) s hs⟩

end FourierSchur.HolomorphicRadial

end
end

-- Holomorphic Step
section

/-!
# Lemma F.4. One step of the expansion at infinity

The off-diagonal equation is solved with J.  One chooses the equal-charge
blocks by applying the commutator resolvent.  The resulting next defect
has again vanishing equal-charge blocks.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicStep

open FourierSchur.ModeDecomposition
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicModes FourierSchur.HolomorphicSeries
open FourierSchur.HolomorphicBudget

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {E : ι → A} {n : ι → ℤ}
variable {K : ℝ} {B H : A}

theorem comm_Z (hB : number E n * B = B * number E n) (z : ℂ) :
    number E n * Z B z = Z B z * number E n := by
  rw [Z,mul_smul_comm,smul_mul_assoc,hB]

theorem P_Z (E : ι → A) (n : ι → ℤ) (H : A) (z : ℂ) : P E n (Z H z) = Z (P E n H) z := by
  rw [Z,map_smul,Z]

theorem P_idem (hE : Resolution E) (n : ι → ℤ) (T : A) : P E n (P E n T) = P E n T :=
  P_fixed hE (P_comm hE n T)

theorem P_source (hE : Resolution E) (hp : P E n H = B) (j : ℝ) (z : ℂ) (T : A) :
    P E n (source B H j z (P E n T)) = P E n (pencil (-B) j z T) := by
  have hc := comm_Z (P_comm hE n H) z
  rw [hp] at hc
  rw [source,HolomorphicFinite.pencil_neg,map_add,map_sub,map_add,map_sub,
    ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,P_mul_left hE hc,P_mul_left hE hc,
    P_mul_left hE (P_comm hE n T),P_mul_right hE hc,P_Z,hp,P_idem hE]

theorem source_sub (B H : A) (j : ℝ) (z : ℂ) (X Y : A) :
    source B H j z (X-Y) = source B H j z X - source B H j z Y := by
  simp only [source,smul_sub,mul_sub,sub_mul]
  abel

theorem source_diff {X : ℂ → A} (hx : DifferentiableOn ℂ X (Ω K)) (B H : A) (j : ℝ) :
    DifferentiableOn ℂ (fun z => source B H j z (X z)) (Ω K) :=
  ((hx.const_smul j).sub ((Zdiff B).differentiableOn.mul hx)).add
    (hx.mul (Zdiff H).differentiableOn)

theorem ad_sub_P (hE : Resolution E) (n : ι → ℤ) (X T : A) :
    ad (number E n) (X-P E n T) = ad (number E n) X := by
  rw [map_sub,ad_apply _ (P E n T),P_comm hE,sub_self,sub_zero]

variable [FiniteDimensional ℂ A]

theorem successor (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    {p : ℕ} (hi : p+1 ≤ order K) {S : ℂ → A} (hd : DifferentiableOn ℂ S (Ω K))
    (hs : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p) (h0 : ∀ z ∈ Ω K, P E n (S z) = 0) :
    ∃ W : ℂ → A, DifferentiableOn ℂ W (Ω K) ∧ ∀ z ∈ Ω K,
      Complex.I • ad (number E n) (W z) = S z ∧
      P E n (source B H (p+1:ℕ) z (W z)) = 0 ∧
      ‖W z‖ ≤ cap K p 16 ∧ ‖source B H (p+1:ℕ) z (W z)‖ ≤ majorant K (p+1) := by
  let Q := fun z => J E n (S z)
  let D := fun z => P E n (source B H (p+1:ℕ) z (Q z))
  let T := fun z => solve (-B) (p+1:ℕ) z (D z)
  have hk : 0 < K := by linarith
  have hnb : ‖-B‖ ≤ K := by rwa [norm_neg]
  have hq : DifferentiableOn ℂ Q (Ω K) := (J E n).differentiable.comp_differentiableOn hd
  have hD : DifferentiableOn ℂ D (Ω K) :=
    (P E n).differentiable.comp_differentiableOn (source_diff hq _ _ _)
  have ht : DifferentiableOn ℂ T (Ω K) :=
    (solve_diff hk hB.neg hnb (pencil_succ p)).clm_apply hD
  refine ⟨fun z => Q z - P E n (T z),
    hq.sub ((P E n).differentiable.comp_differentiableOn ht),fun z hz => ?_⟩
  have hq' : ‖Q z‖ ≤ cap K p (2+0) := step (J_norm hE hc _ _) (base (hs z hz))
  have hD' : ‖D z‖ ≤ cap K p (2+(6+(2+0))) :=
    step (P_norm hE hc _ _) (step (source_bound hK hb hh hz hi _) hq')
  have ht' := cap_solve hK hB.neg hnb hz hD'
  have hw : ‖Q z - P E n (T z)‖ ≤ cap K p 16 := by
    apply le_trans (cap_sub hK (by norm_num : (0:ℝ) ≤ 2+0)
      (by norm_num : (0:ℝ) ≤ 2+(1+(2+(6+(2+0))))) hq' (step (P_norm hE hc _ _) ht'))
    exact mono hK (by norm_num)
  refine ⟨?_,?_,hw,(step (source_bound hK hb hh hz hi _) hw).trans (finish hK (by norm_num))⟩
  · rw [ad_sub_P hE]
    change Complex.I • ad (number E n) (J E n (S z)) = S z
    rw [ad_J hE,h0 z hz,sub_zero]
  · rw [source_sub,map_sub,P_source hE hp]
    have he : pencil (-B) (p+1:ℕ) z (T z) = D z :=
      solves hk hB.neg hnb (pencil_succ p) hz _
    rw [he]
    exact sub_eq_zero.mpr (P_idem hE n _).symm

end FourierSchur.HolomorphicStep

end
end

-- Twist Tree Base
section

/-! # Appendix F. Products on a full binary alphabet tree

A cut uses its right alphabet as a mask. Splits into intervals are covered
by allowing every mask. A leaf represents at most one surviving letter.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites

inductive Tree {α : Type*} [DecidableEq α] : Finset α → Type _ where
  | leaf {K : Finset α} (hK : K.card ≤ 1) : Tree K
  | branch {K : Finset α} (J : Finset α) (l : Tree (left K J)) (r : Tree (right K J)) : Tree K

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {K : Finset α}

def Product (d : S → Bool) (A B : Finset S) (h : ℝ) {I : Finset α} :
    Tree I → Op (Space S α) → Prop
  | .leaf _, U => U = 1
  | .branch J l r, U => ∃ R L W,
    Product d A B h r R ∧ Product d A B h l L ∧ C d A B I J h W ∧ U = R * L * W

theorem exists_product [Nonempty α] (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (h : ℝ) (t : Tree K) : ∃ U, Product d A B h t U := by
  induction t with
  | leaf => exact ⟨1,by rw [Product]⟩
  | @branch K J l r hl hr =>
    obtain ⟨R,hR⟩ := hr
    obtain ⟨L,hL⟩ := hl
    obtain ⟨W,hW⟩ := exists_C d hab K J h
    refine ⟨R * L * W,?_⟩
    rw [Product]
    exact ⟨R,L,W,hR,hL,hW,rfl⟩

theorem product_unitary {d : S → Bool} {A B : Finset S} {h : ℝ}
    {t : Tree K} {U : Op (Space S α)} (hu : Product d A B h t U) :
    U ∈ unitary (Op (Space S α)) := by
  induction t generalizing U with
  | leaf =>
    rw [Product] at hu
    exact hu.symm ▸ (unitary _).one_mem
  | branch J l r hl hr =>
    rw [Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    exact (unitary _).mul_mem ((unitary _).mul_mem (hr hR) (hl hL)) hW.1

end FourierSchur.TwistTree

end
end

-- Two Groups Frame Sites
section

/-!
# Restricting mixed word blocks to two visible letters

The two letters may be separated by slots carrying an invariant vector.
The hypotheses below are ordinary actions of matrix units, prior to
introducing the ODE or either of its frames.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFrameSites
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection FourierSchur.SiteConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def act (b : Bool) (u v : α) (X : α → Space S α) (j : α) : Space S α :=
  if b then (if u = j then -X v else 0) else (if v = j then X u else 0)

structure Frame (o : S → Bool) (A D : Finset S) (a b : Bool)
    (X : α → α → Space S α) : Prop where
  left : ∀ u v i j, block o A u v (X i j) = act a u v (fun l => X l j) i
  right : ∀ u v i j, block o D u v (X i j) = act b u v (X i) j

variable {o : S → Bool} {A D : Finset S} {a b : Bool} {X : α → α → Space S α}

def freq (b : Bool) (J : Finset α) (j : α) : ℤ :=
  if j ∈ J then (if b then 1 else -1) else 0

theorem Frame.number (hx : Frame o A D a b X) (J : Finset α) (i j : α) :
    numberOp o D J (X i j) = -(freq b J j : ℂ) • X i j := by
  simp only [numberOp,SiteConnection.count, _root_.sum_apply,hx.right]
  cases b <;> by_cases hj : j ∈ J <;> simp [act,freq,hj]

theorem Frame.exchange (hx : Frame o A D b b X) (K : Finset α) (i j : α) :
    coupling o A D K (X i j) = if i ∈ K ∧ j ∈ K then X j i else 0 := by
  simp only [coupling,omega, _root_.sum_apply,mul_apply_eq_comp,hx.right]
  cases b <;> by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;>
    simp [act,apply_ite (block o A _ _),hx.left,hi,hj]

theorem Frame.contract (hx : Frame o A D false true X) (K : Finset α) (j : α) :
    coupling o A D K (X j j) = if j ∈ K then -(∑ i ∈ K, X i i) else 0 := by
  simp only [coupling,omega, _root_.sum_apply,mul_apply_eq_comp,hx.right]
  by_cases hj : j ∈ K <;> simp [act,apply_ite (block o A _ _),hx.left,hj]

theorem Frame.cup (hx : Frame o A D false true X) (had : Disjoint A D) (u v : α) :
    block o (A ∪ D) u v (∑ j, X j j) = 0 := by
  have hu : block o (A ∪ D) u v = block o A u v + block o D u v := by
    simp only [block,Finset.sum_union had]
  simp [hu,map_sum,hx.left,hx.right,act,Finset.sum_add_distrib]

end FourierSchur.TwoGroupsFrameSites

end
end

-- C Two Det Circuit
section

/-! C.2. A Boolean DAG for the division-free recurrence. All matrix
products are evaluated modulo the output register modulus. In particular
the previous matrix is shared between every entry at the next level. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.CTwoDet
open BitCircuit
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Encoding A] {w p k s : ℕ}

def gates (p : ℕ) := 16*(p+1)^3

theorem plus (p : ℕ) :
    HasCost (fun x : BitVec p × BitVec p => x.1 + x.2) (gates p) :=
  (BitArithmetic.add p).mono (by unfold gates; ring_nf; omega)

omit [Fintype ι] [DecidableEq ι] in
theorem summed (f : ι → A → BitVec p) (h : ∀ i, HasCost (f i) s) (S : Finset ι) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(s+gates p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasCost.const A (0 : BitVec p)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((plus p).comp ((h i).pair ih)).mono (by apply le_of_eq; ring)

omit [DecidableEq ι] in
theorem tabulate (f : A → Words ι p) (h : ∀ i j, HasCost (fun x => f x i j) s) :
    HasCost f (Fintype.card ι * (Fintype.card ι * s)) :=
  HasCost.tabulate (f:=fun i x => f x i)
    (fun i => HasCost.tabulate (f:=fun j x => f x i j) (h i))

def tr (x : Words ι p) := ∑ i, x i i

def mm (x : Words ι p × Words ι p) : Words ι p :=
  fun i j => ∑ k, x.1 i k * x.2 k j

def update (k : ℕ) (x : Words ι p) : Words ι p :=
  fun i j => tr x * (((1 : Matrix ι ι ℤ) i j) : BitVec p) +
    ((-((k:ℤ)+1)):BitVec p) * x i j

def trFee (r p : ℕ) := 2+r*(0+gates p)

def mmFee (r p : ℕ) := r*(r*(2+r*(gates p+gates p)))

def updateFee (r p : ℕ) :=
  r*(r*((trFee r p+2+gates p)+(2+0+gates p)+gates p))

def recurFee (r p k : ℕ) := 2+k*(mmFee r p+updateFee r p)

omit [DecidableEq ι] in
theorem trace_cost (ι : Type) [Fintype ι] (p : ℕ) :
    HasCost (tr (ι:=ι) (p:=p)) (trFee (Fintype.card ι) p) :=
  summed (s:=0) (fun i (x : Words ι p) => x i i)
    (fun i => ((HasCost.id (Words ι p)).get i).get i) Finset.univ

omit [DecidableEq ι] in
theorem product_cost (ι : Type) [Fintype ι] (p : ℕ) :
    HasCost (mm (ι:=ι) (p:=p)) (mmFee (Fintype.card ι) p) := by
  refine tabulate _ fun i j => ?_
  have h₁ := HasCost.fst (Words ι p) (Words ι p)
  have h₂ := HasCost.snd (Words ι p) (Words ι p)
  exact summed (fun l (x : Words ι p × Words ι p) => x.1 i l * x.2 l j)
    (s:=gates p) (fun l => by simpa only [Nat.zero_add,gates] using
      (BitArithmetic.mul p).comp (((h₁.get i).get l).pair ((h₂.get l).get j))) Finset.univ

theorem update_cost (ι : Type) [Fintype ι] [DecidableEq ι] (p k : ℕ) :
    HasCost (update (ι:=ι) (p:=p) k) (updateFee (Fintype.card ι) p) := by
  refine tabulate _ fun i j => ?_
  have h₁ := (BitArithmetic.mul p).comp ((trace_cost ι p).pair
    (HasCost.const (Words ι p) (((1 : Matrix ι ι ℤ) i j) : BitVec p)))
  have h₂ := (BitArithmetic.mul p).comp
    ((HasCost.const (Words ι p) ((-((k:ℤ)+1)):BitVec p)).pair
      (((HasCost.id (Words ι p)).get i).get j))
  have h := (plus p).comp (h₁.pair h₂)
  exact h

omit [DecidableEq ι] in
theorem cast_prod (p : ℕ) (M N : Matrix ι ι ℤ) :
    mm (encode p M,encode p N) = encode p (M*N) := by
  funext i j
  simp only [mm,encode,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]

omit [DecidableEq ι] in
theorem cast_tr (p : ℕ) (M : Matrix ι ι ℤ) : tr (encode p M) = (M.trace : BitVec p) := by
  simp only [tr,encode,Matrix.trace,Matrix.diag_apply,Int.cast_sum]

theorem cast_update (p k : ℕ) (M : Matrix ι ι ℤ) :
    update k (mm (encode p (recur M k),encode p M)) = encode p (recur M (k+1)) := by
  rw [cast_prod]
  funext i j
  rw [update,cast_tr]
  simp only [encode,recur,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_mul,
    Int.cast_add,Int.cast_one,Int.cast_sub]
  rw [neg_mul,sub_eq_add_neg]

omit [DecidableEq ι] in
theorem enlarge (ι : Type) [Fintype ι] (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (decode x)) 0 := by
  have he := tabulate (fun x : Words ι w => encode p (decode x)) (s:=0)
    (fun i j => ((((HasCost.id (Words ι w)).get i).get j).signExtend hw))
  simpa only [Nat.mul_zero] using he

theorem recurrence_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p k : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (recur (decode x) k))
      (recurFee (Fintype.card ι) p k) := by
  induction k with
  | zero => simpa only [recur,recurFee,Nat.zero_mul,Nat.add_zero] using
      HasCost.const (Words ι w) (encode p (1 : Matrix ι ι ℤ))
  | succ k ih =>
    have h := (update_cost ι p k).comp
      ((product_cost ι p).comp (ih.pair (enlarge ι p hw)))
    simp only [cast_update] at h
    exact h.mono (by unfold recurFee; apply le_of_eq; ring)

omit [DecidableEq ι] in
theorem scale_cost (ι : Type) [Fintype ι] (p : ℕ) (a : ℤ) :
    HasCost (fun x : Words ι p => fun i j => (a:BitVec p) * x i j)
      (Fintype.card ι*(Fintype.card ι*(2+0+gates p))) :=
  tabulate _ fun i j => (BitArithmetic.mul p).comp ((HasCost.const _ (a:BitVec p)).pair
    (((HasCost.id (Words ι p)).get i).get j))

theorem numerator_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (numerator (decode x)))
      (recurFee (Fintype.card ι) p (Fintype.card ι-1) +
        Fintype.card ι*(Fintype.card ι*(2+0+gates p))) := by
  have h := (scale_cost ι p (Fintype.card ι)).comp
    (recurrence_cost ι p (Fintype.card ι-1) hw)
  have he (M : Matrix ι ι ℤ) : encode p (numerator M) =
      fun i j => ((Fintype.card ι : ℤ):BitVec p) * encode p (recur M (Fintype.card ι - 1)) i j := by
    funext i j
    rw [encode,numerator,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]
    rfl
  simp only [he]
  exact h

theorem denominator_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => (denominator (decode x) : BitVec p))
      (recurFee (Fintype.card ι) p (Fintype.card ι-1)+0+
        mmFee (Fintype.card ι) p+trFee (Fintype.card ι) p) := by
  by_cases h : Fintype.card ι = 0
  · simp only [denominator,if_pos h]
    exact (HasCost.const _ _).mono (by unfold recurFee; omega)
  · have h' := (trace_cost ι p).comp ((product_cost ι p).comp
      ((recurrence_cost ι p (Fintype.card ι-1) hw).pair (enlarge ι p hw)))
    simpa only [denominator,if_neg h,cast_prod,cast_tr] using h'

theorem cost_bound (r p : ℕ) :
    recurFee r p (r-1) + r*(r*(2+0+gates p)) +
      (recurFee r p (r-1)+0+mmFee r p+trFee r p) ≤ 100000*(r+1)^8*(p+1)^3 := by
  have h : recurFee r p (r-1) ≤ recurFee r p r := by unfold recurFee; gcongr; omega
  apply le_trans (add_le_add (add_le_add_left h _) (add_le_add_left
    (add_le_add_left (add_le_add_left h _) _) _))
  unfold recurFee updateFee mmFee trFee gates
  ring_nf
  omega

theorem cost (ι : Type) [Fintype ι] [DecidableEq ι] {w : ℕ} (hw : 1 ≤ w) :
    HasCost (compute (ι:=ι) (w:=w)) (fee (Fintype.card ι) w) :=
  ((numerator_cost ι _ hw).pair (denominator_cost ι _ hw)).mono (cost_bound _ _)

end FourierSchur.CTwoDet

end
end

-- C Two Round Defs
section

/-! # C.2. Binary interfaces for the two rounded inverse operations -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoRound
open BitCircuit

abbrev W (w : ℕ) := ElementaryFixed.W w
abbrev M (I : Type) (w : ℕ) := I → I → W w

def decode {I : Type} {w : ℕ} (x : M I w) : Matrix I I ℝ :=
  Matrix.of (fun i j => ElementaryFixed.val (x i j))

def wide (w : ℕ) := 2*w+4+4
def determinantBits (r w : ℕ) := (r+1)*(wide w+2*r+5)+2
def full (r w : ℕ) := determinantBits r w+2*(2*w+4)+2*r+w+8
def subCost (d : ℕ) := 2+16*(d+1)^3+8*(d+1)^2
def mulCost (d : ℕ) := 2+16*(d+1)^3
def numCost (r v : ℕ) := 2+(r*r)*(2*(16*(v+1)^3)+16*(v+1)^3)
def signCost (w : ℕ) := 100*(2*w+5)^3
def clipCost (v p : ℕ) := 100*(v+p+2)^3

def scalarCost (r w L : ℕ) :=
  let v := full r w
  numCost r v + 3*mulCost v + ElementaryRatio.divCharge v w +
    ElementaryRatio.divCharge v (12*L+1) + signCost w + clipCost v (12*L+1)

def cost (r w L : ℕ) :=
  (r*(r*(2*subCost (wide w)))) + 100000*(r+1)^8*(determinantBits r w+1)^3 +
    (r*r+1)*scalarCost r w L

structure Kernel (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) where
  product : M I w × M I w × M I w × M I w → M I w
  finish : (L : ℕ) → I → I → M I w × M I w × M I w → BitVec (12*L+2)
  product_cost : HasCost product (cost (Fintype.card I) w 0)
  finish_cost (L : ℕ) (i j : I) : HasCost (finish L i j) (cost (Fintype.card I) w L)
  product_error (D F A B : M I w) (h : IsUnit (decode D - decode F).det) (i j : I)
      (ht : |(decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤ (2:ℝ)^w) :
      |decode (product (D,F,A,B)) i j - (decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤
        ((2:ℝ)^w)⁻¹
  finish_error (D F G : M I w) (h : IsUnit (decode D - decode F - decode G).det)
      (L : ℕ) (i j : I) :
      |((finish L i j (D,F,G)).toNat:ℝ)/2^(12*L+1) -
        min 1 (max 0 (((decode D - decode F - decode G)⁻¹ i j)/2))| ≤
        ((2:ℝ)^(12*L+1))⁻¹
  finish_bound (L : ℕ) (i j : I) (z : M I w × M I w × M I w) :
    (finish L i j z).toNat ≤ 2^(12*L+1)

end FourierSchur.CTwoRound

end
end

-- Elementary
section

/-! # Lemma A.2. Elementary functions on dyadic inputs

Theorems give Boolean DAG sizes and coherent reversible evaluation including
workspace. The radius R can be chosen as a fixed number or enlarged linearly
in the desired precision. Polynomial coefficients are hardwired constants. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.Elementary
open FourierSchur.Model FourierSchur.BitCircuit FourierSchur.NandCompiler
open FourierSchur.ElementaryFixed (W val)
open FourierSchur.ElementaryPolynomial FourierSchur.ElementaryArithmetic
open FourierSchur.ElementaryFunctions (input Bounded boundedCost logNode)
open FourierSchur.ElementarySeries (expTerms arcLength)
open FourierSchur.ElementaryRatio (signedVal divCharge sqrtCharge)
open FourierSchur.ElementaryRatio (division sqrtWord)

variable {A B : Type} [Encoding A] [Encoding B]

def Compiled (f : A → B) (s : ℕ) : Prop :=
  HasCost f s ∧
  ∃ g : Bits (width A) → Bits (width B), (∀ x, g (code x) = code (f x)) ∧
  ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
    c.length ≤ 192*s + width B ∧ Bennett.BothWays c (xorPerm g) ∧
    ∀ C : Submodule ℂ (Space (width A+width B)),
      CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0

theorem compile {c : A → B} {s : ℕ} (hc : HasCost c s) : Compiled c s :=
  ⟨hc,hc.coherent⟩

def Computes (read : B → ℝ) (target : A → ℝ) (domain : A → Prop) (s p : ℕ) : Prop :=
  ∃ c : A → B, Compiled c s ∧
    (∀ x, domain x → |read (c x) - target x| ≤ ((2:ℝ)^p)⁻¹) ∧
    (∀ x y, ¬ domain x → ¬ domain y → c x = c y)

theorem compact {w d p R n q : ℕ} {f : ℝ → ℝ}
    (hf : Bounded w d (p+1) R n q f) (hm : ∀ x : ℝ, |x| ≤ R → |f x| ≤ 2^q) :
    Computes (val (p:=p+q+1)) (fun x : BitVec w => f (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R n q) p := by
  obtain ⟨c,hc,he,ho⟩ := hf
  refine ⟨_, compile ((shorten_cost _ (p+q+1)).comp hc), fun x hx => ?_, ?_⟩
  · exact shorten_error (by unfold precision; omega) (hm _ hx) (he x hx)
  · intro x y hx hy
    rw [ho x hx, ho y hy]

theorem exponential (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+2*R+1)) (fun x : BitVec w => Real.exp (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) (2*R)) p := by
  refine compact (ElementaryFunctions.exponential w d (p+1) R hw) ?_
  intro x hx
  rw [abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (GridGaussian.exp_power_two R)

theorem sine (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1)) (fun x : BitVec w => Real.sin (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) 0) p := by
  exact compact (ElementaryFunctions.sine w d (p+1) R hw)
    (fun x _ => by simpa using Real.abs_sin_le_one x)

theorem cosine (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1)) (fun x : BitVec w => Real.cos (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) 0) p := by
  exact compact (ElementaryFunctions.cosine w d (p+1) R hw)
    (fun x _ => by simpa using Real.abs_cos_le_one x)

theorem arctangent (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1+1)) (fun x : BitVec w => Real.arctan (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (arcLength (p+1) R*2+2) 1) p := by
  refine compact (ElementaryFunctions.arctangent w d (p+1) R hw) ?_
  intro x _
  have ht := Real.arctan_mem_Ioo x
  rw [abs_le, pow_one]
  constructor <;> linarith [ht.1, ht.2, Real.pi_le_four]

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+(w+d)+1)) (fun x : BitVec w => Real.log (input d x))
      (fun x => 0 < input d x) (2+w*logNode w d (p+1)) p := by
  obtain ⟨c,hc,he,ho⟩ := ElementaryFunctions.logarithm w d (p+1) hw
  refine ⟨_, compile ((shorten_cost _ (p+(w+d)+1)).comp hc), fun x hx => ?_, ?_⟩
  · have hp : 0 < x.toInt := by
      change 0 < input d x at hx
      rw [input, lt_div_iff₀ (by positivity), zero_mul] at hx
      exact_mod_cast hx
    exact shorten_error (by unfold precision; omega) (ElementaryFunctions.log_magnitude d x hp)
      (he x hx)
  · intro x y hx hy
    rw [ho x (le_of_not_gt hx), ho y (le_of_not_gt hy)]

theorem arithmetic (w d : ℕ) (hw : 1 ≤ w) :
    Compiled (plus (w:=w)) (8*(w+4)^2) ∧
    Compiled (minus (w:=w)) (2+16*(w+4)^3+8*(w+4)^2) ∧
    Compiled (times (w:=w)) (16*(2*w+3)^3) ∧
    ∀ x y : BitVec w, decode d (plus (x,y)) = input d x + input d y ∧
      decode d (minus (x,y)) = input d x - input d y ∧
      decode (d+d) (times (x,y)) = input d x * input d y :=
  ⟨compile (plus_cost hw), compile (minus_cost hw), compile (times_cost hw),
    fun x y => ⟨plus_exact d x y, minus_exact d x y, times_exact d d x y⟩⟩

theorem square_root (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (fun y : BitVec (w+p+1) => (y.toNat:ℝ)/2^p)
      (fun x : BitVec w => Real.sqrt (input d x)) (fun x => 0 ≤ input d x)
      (sqrtCharge w d p) p := by
  refine ⟨sqrtWord d p, compile (ElementaryRatio.sqrt_cost w d p hw), ?_, ?_⟩
  · intro x hx
    rw [input, le_div_iff₀ (by positivity), zero_mul] at hx
    exact ElementaryRatio.sqrt_accuracy d p x (by exact_mod_cast hx)
  · intro x y hx hy
    have aux (z : BitVec w) (hz : ¬ 0 ≤ input d z) : (sqrtWord d p z).toNat = 0 := by
      have hn := lt_of_not_ge hz
      rw [input, div_lt_iff₀ (by positivity), zero_mul] at hn
      exact ElementaryRatio.sqrt_invalid d p z (by exact_mod_cast hn)
    exact BitVec.eq_of_toNat_eq ((aux _ hx).trans (aux _ hy).symm)

theorem divide (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (signedVal (n:=w+p+1) p)
      (fun z : BitVec w × BitVec w => input d z.1 / input d z.2)
      (fun z => input d z.2 ≠ 0) (divCharge w p) p := by
  refine ⟨division p, compile (ElementaryRatio.div_cost w p hw), ?_, ?_⟩
  · intro z hz
    have h : z.2.toInt ≠ 0 := by
      intro he
      exact hz (by simp [input,he])
    exact ElementaryRatio.div_accuracy d p z h
  · intro x y hx hy
    have aux (z : BitVec w) (hz : ¬ input d z ≠ 0) : z.toInt = 0 := by
      have hn := not_not.mp hz
      rw [input, div_eq_zero_iff] at hn
      exact_mod_cast hn.resolve_right (by positivity)
    exact (ElementaryRatio.div_invalid p x (aux _ hx)).trans
      (ElementaryRatio.div_invalid p y (aux _ hy)).symm

end FourierSchur.Elementary

end
end

-- SK Evaluate Local
section

/-! # A.6. Boolean evaluation from local coefficient records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateLocal
open Model Model.Generation SKEvaluateCore SKEvaluateWord SKEvaluateInput BitCircuit
open IntegerGates (wordCost arithmetic_gates word_le)

variable {n m w : ℕ}

theorem load_cost (hn : n ≤ 3) (w : ℕ) :
    HasCost (load (n:=n) (w:=w)) (32768*wordCost w) := by
  have hK := (arithmetic_gates w).pos
  refine (SKEvaluateCost.table (s:=512*wordCost w) hn load ?_).mono (by omega)
  intro i j
  let f (b : Site) (x : Record n w) := if x.1 i j b then x.2 b.1 b.2 else 0
  have hf (b : Site) : HasCost (f b) (8*wordCost w) := by
    have a := (((HasCost.fst (Address n) (Mat 2 w)).get i).get j).get b
    have z := ((HasCost.snd (Address n) (Mat 2 w)).get b.1).get b.2
    refine ((RoutingCircuit.select (Coeff w)).comp (a.pair (z.pair (HasCost.const _ 0)))).mono ?_
    rw [width_product, width_bitvec]
    have := word_le w
    omega
  have h₁ := MatrixCircuit.sum_cost (arithmetic_gates w)
    (fun b x => (f b x).1) (fun b => (HasCost.fst _ _).comp (hf b)) Finset.univ
  have h₂ := MatrixCircuit.sum_cost (arithmetic_gates w)
    (fun b x => (f b x).2) (fun b => (HasCost.snd _ _).comp (hf b)) Finset.univ
  have he : (fun x : Record n w => load x i j) =
      fun x => (∑ b, (f b x).1, ∑ b, (f b x).2) := by
    funext x
    apply Prod.ext <;> simp only [load, f, Prod.fst_sum, Prod.snd_sum]
  rw [he]
  refine (h₁.pair h₂).mono ?_
  rw [Finset.card_univ, show Fintype.card Site = 16 by simp [Site,Bits]]
  omega

def runLocal (n p m : ℕ) (r : Fin m → Record n (size p m)) : Mat n (size p m) :=
  machine n p m (fun i => load (r i))

theorem local_cost (hn : n ≤ 3) (p m : ℕ) :
    HasCost (runLocal n p m) (655360*(m+1)*(size p m+1)^3) := by
  let X := Fin m → Record n (size p m)
  have h := HasCost.tabulate (f:=fun i (r : X) => load (r i))
    (fun i => (load_cost hn _).comp ((HasCost.id _).get i))
  refine ((SKEvaluateCost.machine_cost hn p m).comp h).mono ?_
  rw [Fintype.card_fin,wordCost]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right m 1)) _).trans_eq (by ring)

theorem local_eq (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (SKEvaluate.precision p C.length))
      (SKEvaluate.precision p C.length)) :
    signed (runLocal n p C.length (records num C (size p C.length)
      (SKEvaluate.precision p C.length))) = SKEvaluate.eval num C p := by
  rw [runLocal,load_records]
  exact machine_eq hn num C p h

theorem local_accurate (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (SKEvaluate.precision p C.length))
      (SKEvaluate.precision p C.length)) :
    Accurate (run C) (signed (runLocal n p C.length (records num C (size p C.length)
      (SKEvaluate.precision p C.length)))) p := by
  rw [local_eq hn num C p h]
  exact SKEvaluate.accurate hn num C p h

end FourierSchur.SKEvaluateLocal

end
end

-- Refine Match Factor
section

/-! # Theorem 4.2. Exact factorization at every strictly sorted key record

The standard refinements alone exhaust the probability in the entire
fiber. Hence all remaining orders, including invalid tableaux, have
zero amplitude there. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

def fiber (l : Label n d) (K : Keys n h) :=
  univ.filter (fun J => RefineSorted.keys (sites l) J = K)

def hits (l : Label n d) (K : Keys n h) :=
  (univ.filter (Refines l.2)).image (fun T => unsort l T K)

theorem inj_refinements (l : Label n d) (K : Keys n h) (hk : good l K) :
    Set.InjOn (fun T => unsort l T K) ↑(univ.filter (Refines l.2)) := by
  intro T ht U hu he
  exact (unsort_injective l (mem_filter.mp ht).2 (mem_filter.mp hu).2 hk hk he).1

theorem hits_subset (l : Label n d) (K : Keys n h) (hk : good l K) :
    hits l K ⊆ fiber l K := by
  intro J hj
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,unsort_keys l T (mem_filter.mp hT).2 K hk⟩

theorem hits_mass (l : Label n d) (K : Keys n h) (hk : good l K) :
    (∑ J ∈ hits l K, weight (sites l) J) = weight (consecutive l) K := by
  rw [hits,sum_image (inj_refinements l K hk)]
  let c := (Canonical.vectors l.1 l.2).coeff
  have e : (∑ T with Refines l.2 T, c T ^ 2) = ∑ T, c T ^ 2 := by
    refine sum_subset (filter_subset _ _) fun T ht he => ?_
    have hn : ¬ Refines l.2 T := fun h => he (mem_filter.mpr ⟨ht,h⟩)
    simp only [c,(Canonical.vectors l.1 l.2).support T hn,zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ T with Refines l.2 T, c T ^ 2 * (StripLaw.denominator l.2 * Refinement.uniform K) :=
      sum_congr rfl fun T ht => unsort_weight l T (mem_filter.mp ht).2 K hk
    _ = _ := by
      rw [← sum_mul,e,show ∑ T, c T ^ 2 = 1 from (Canonical.vectors l.1 l.2).norm_sq,
        one_mul,consecutive_weight l K hk]

theorem unmatched_zero (l : Label n d) (K : Keys n h) (hk : good l K) (J : Keys n h)
    (hj : J ∈ fiber l K) (ht : J ∉ hits l K) : weight (sites l) J = 0 := by
  have hf : (∑ U ∈ fiber l K, weight (sites l) U) = weight (consecutive l) K :=
    RefineSorted.reference l K
  have he : ∑ U ∈ fiber l K \ hits l K, weight (sites l) U = 0 := by
    have e := sum_sdiff (hits_subset l K hk) (f := weight (sites l))
    rw [hf,hits_mass l K hk] at e
    linarith
  exact (sum_eq_zero_iff_of_nonneg (fun U _ => weight_nonneg (sites l) U)).mp he J
    (mem_sdiff.mpr ⟨hj,ht⟩)

theorem conditional_law (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T)
    (K : Keys n h) (hk : good l K) :
    weight (sites l) (unsort l T K) / (∑ J ∈ fiber l K, weight (sites l) J) =
      StripLaw.law l.2 T := by
  have hp : 0 < weight (consecutive l) K := by
    rw [consecutive_weight l K hk,Refinement.uniform,Fintype.card_fin]
    exact mul_pos (StripLaw.denominator_pos _) (by positivity)
  have hf : (∑ U ∈ fiber l K, weight (sites l) U) = weight (consecutive l) K :=
    RefineSorted.reference l K
  rw [hf,unsort_weight l T ht K hk,← consecutive_weight l K hk,
    mul_div_cancel_right₀ _ hp.ne',StripLaw.coefficient_sq]

theorem factor (l : Label n d) (K : Keys n h) (hk : good l K) :
    (∑ J ∈ fiber l K, (Real.sqrt (weight (sites l) J):ℂ) • ket (code (sorted l J))) =
      (Real.sqrt (weight (consecutive l) K):ℂ) •
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) • ket (code (data l,K,tab T)) := by
  let u := fun J : Keys n h =>
    (Real.sqrt (weight (sites l) J):ℂ) • ket (code (sorted l J))
  let v := fun T : SYT l.1 =>
    ((Canonical.vectors l.1 l.2).coeff T:ℂ) • ket (code (data l,K,tab T))
  have hu : (∑ J ∈ hits l K, u J) = ∑ J ∈ fiber l K, u J := by
    refine sum_subset (hits_subset l K hk) fun J hj ht => ?_
    simp only [u,unmatched_zero l K hk J hj ht,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  have hv : (∑ T with Refines l.2 T, v T) = ∑ T, v T := by
    refine sum_subset (filter_subset _ _) fun T ht he => ?_
    have hn : ¬ Refines l.2 T := fun h => he (mem_filter.mpr ⟨ht,h⟩)
    simp only [v,(Canonical.vectors l.1 l.2).support T hn,Complex.ofReal_zero,zero_smul]
  change (∑ J ∈ fiber l K, u J) = (Real.sqrt (weight (consecutive l) K):ℂ) • ∑ T, v T
  rw [← hu,← hv,hits,sum_image (inj_refinements l K hk),smul_sum]
  refine sum_congr rfl fun T ht => ?_
  have hT := (mem_filter.mp ht).2
  dsimp only [u,v]
  rw [sorted_unsort l T hT K hk,unsort_amplitude l T hT K hk,Complex.ofReal_mul,
    smul_smul,mul_comm]

end FourierSchur.RefineMatch

end
end

-- Schur Trim Data
section

/-! # Lemma 3.1. Reconstructing every padding cell from its sorted rank -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SchurTrim
open Tableaux RefinementPad
open LabelConversion (Packed Record raw tableau fullInput)
variable {n d : ℕ}

def extend (x : Label n d) := SchurPadLabel.extend (fits x) x.2
def padded (x : Label n d) : Layout n (d+n) := (x.1, fullInput (extend x))
def high (x : Label n d) := raw (tableau (extend x))
def tab (x : Label n d) := SchurCode.position (extend x)
def addr (x : Label n d) := (perm (fits x) x.2.1).symm
def flat (x : Label n d) := high x ∘ addr x
def flag (x : Label n d) (i : Fin n) := decide (d ≤ (high x i).2.val)

theorem read_flat (x : Label n d) (i : Fin n) :
    flat x i = ((source (fits x) x.2.1 i).val,
      (ssyt (fits x) x.2.2.1).val (source (fits x) x.2.1 i)) := by
  simp only [flat,Function.comp_apply,high,addr,raw,tableau,extend,SchurPadLabel.extend,
    address_eq]

theorem read_old (x : Label n d) (i : Fin n) (hi : i.val < x.1.val) :
    let r := raw (tableau x.2) ⟨i.val,hi⟩
    flat x i = (keep (fits x) r.1, Fin.castLE (Nat.le_add_right d n) r.2) := by
  rw [read_flat,source_of_lt _ _ i hi]
  exact Prod.ext rfl (Fin.ext (ssyt_old _ _ _))

variable [NeZero n]

theorem read_new (x : Label n d) (i : Fin n) (hi : x.1.val ≤ i.val) :
    flat x i = ((0,addr x i), Fin.natAdd d i) := by
  rw [read_flat]
  have hu := rank_new (fits x) x.2.1 i hi
  rw [source_of_ge _ _ i hi] at hu ⊢
  refine Prod.ext (Prod.ext (Fin.ext rfl) hu.symm) (Fin.ext ?_)
  rw [ssyt_extra,Fin.val_natAdd,Nat.add_sub_of_le hi]

theorem restore (x : Label n d) : Tuple.sort (flag x) = addr x := by
  apply sort_flags
  intro i
  change decide (d ≤ (flat x i).2.val) = _
  by_cases hi : i.val < x.1.val
  · rw [read_old x i hi]
    simp [not_le.mpr hi]
  · rw [read_new x i (le_of_not_gt hi)]
    simp [le_of_not_gt hi]

omit [NeZero n] in
theorem tab_old (x : Label n d) (i : Fin n) (hi : i.val < x.1.val) :
    tab x i = keep (fits x) (SchurCode.position x.2 ⟨i.val,hi⟩) := by
  change ((syt (fits x) x.2.2.2).val.symm (Fin.castLE (fits x) ⟨i.val,hi⟩)).val = _
  rw [syt_symm_old]
  rfl

theorem tab_new (x : Label n d) (i : Fin n) (hi : x.1.val ≤ i.val) :
    tab x i = (0,addr x i) := by
  change ((syt (fits x) x.2.2.2).val.symm i).val = _
  have hu := rank_new (fits x) x.2.1 i hi
  rw [source_of_ge _ _ i hi] at hu
  rw [syt_symm_extra _ _ i hi]
  exact Prod.ext (Fin.ext rfl) hu.symm

variable [NeZero d]

def rows (x : Label n d) := fun i => (records x i).1.1

theorem rows_eq (x : Label n d) (i : Fin n) :
    rows x i = row (source (fits x) x.2.1 i) := by
  by_cases hi : i.val < x.1.val
  · rw [rows,records,dif_pos hi,source_of_lt _ _ i hi]
    rfl
  · rw [rows,records,dif_neg hi,source_of_ge _ _ i (le_of_not_gt hi)]
    rfl

theorem insert (x : Label n d) : Tuple.sort (rows x) = (addr x).symm := by
  rw [funext (rows_eq x)]
  exact sort_rows _ _

theorem route (x : Label n d) : flat x ∘ Tuple.sort (rows x) = high x := by
  funext i
  rw [insert,flat,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply]

theorem restore_record (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then
      ((records x i).1,Fin.castLE (Nat.le_add_right d n) (records x i).2)
      else ((0,addr x i),Fin.natAdd d i)) = flat x i := by
  by_cases hi : i.val < x.1.val
  · rw [if_pos hi,records,dif_pos hi,read_old x i hi]
  · rw [if_neg hi,read_new x i (le_of_not_gt hi)]

omit [NeZero d] in
theorem restore_position (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then positions x i else (0,addr x i)) = tab x i := by
  by_cases hi : i.val < x.1.val
  · rw [if_pos hi,positions,dif_pos hi,tab_old x i hi]
  · rw [if_neg hi,tab_new x i (le_of_not_gt hi)]

end FourierSchur.SchurTrim

end
end

-- Small Valid Geometry
section

/-! # Lemma A.7. The local predecessor conditions decide the entire tableau promise -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux Finset
open scoped Classical
variable {k m : ℕ} {s : Shape k} {x : Array k m}

theorem Valid.bound (h : Valid x) (i : Fin k) (b : Bool) :
    edge b (x i) ≤ i.val := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases h.2 i b with hz|⟨j,hj,he⟩
    · omega
    have hs : edge b (x j) + 1 = edge b (x i) := by
      cases b
      · exact (show (x j).1.val + 1 = (x i).1.val ∧ (x j).2 = (x i).2 from he).1
      · exact (show (x j).1 = (x i).1 ∧ (x j).2.val + 1 = (x i).2.val from he).2
    have := ih j hj
    omega

theorem Valid.down (h : Valid x) (i : Fin k) (p : Point m) (hp : p ≤ x i) :
    ∃ j ≤ i, x j = p := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    change p.1 ≤ (x i).1 ∧ p.2 ≤ (x i).2 at hp
    rcases lt_or_eq_of_le hp.1 with hl|he
    · rcases h.2 i false with hz|⟨r,hr,hv⟩
      · change (x i).1.val = 0 at hz
        omega
      change (x r).1.val+1 = (x i).1.val ∧ (x r).2 = (x i).2 at hv
      obtain ⟨j,hj,hp⟩ := ih r hr ⟨by omega,by rw [hv.2]; exact hp.2⟩
      exact ⟨j,hj.trans hr.le,hp⟩
    rcases lt_or_eq_of_le hp.2 with hl|hf
    · rcases h.2 i true with hz|⟨r,hr,hv⟩
      · change (x i).2.val = 0 at hz
        omega
      change (x r).1 = (x i).1 ∧ (x r).2.val+1 = (x i).2.val at hv
      obtain ⟨j,hj,hp⟩ := ih r hr ⟨by rw [hv.1]; exact hp.1,by omega⟩
      exact ⟨j,hj.trans hr.le,hp⟩
    exact ⟨i,le_rfl,Prod.ext he.symm hf.symm⟩

theorem Valid.lt (h : Valid x) {i j : Fin k} (hp : x i < x j) : i < j := by
  obtain ⟨r,hr,he⟩ := h.down j _ hp.le
  obtain rfl := h.1 he
  exact lt_of_le_of_ne hr fun e => hp.ne (congrArg x e)

theorem valid_path (T : SYT s) : Valid (path T).data := by
  refine ⟨fun _ _ h => T.val.symm.injective (Subtype.ext h),?_⟩
  intro i b
  let q := T.val.symm i
  have h (p : Point k) (hp : p < q.val) : ∃ j < i, (path T).data j = p := by
    let c : Cell s := ⟨p,s.property.2 hp.le q.property⟩
    have hlt := T.property (show c < q from hp)
    change T.val c < T.val (T.val.symm i) at hlt
    rw [Equiv.apply_symm_apply] at hlt
    exact ⟨T.val c,hlt,by simp [path,c]⟩
  cases b
  · by_cases hz : q.val.1.val = 0
    · exact Or.inl hz
    let r : Fin k := ⟨q.val.1.val-1,by omega⟩
    have hr : r < q.val.1 := by change q.val.1.val-1 < q.val.1.val; omega
    obtain ⟨j,hj,he⟩ := h (r,q.val.2) (by
      exact lt_of_le_of_ne ⟨hr.le,le_rfl⟩ fun e => hr.ne (congrArg Prod.fst e))
    refine Or.inr ⟨j,hj,?_⟩
    rw [he]
    exact And.intro (show r.val+1 = q.val.1.val by change q.val.1.val-1+1 = _; omega) rfl
  · by_cases hz : q.val.2.val = 0
    · exact Or.inl hz
    let r : Fin k := ⟨q.val.2.val-1,by omega⟩
    have hr : r < q.val.2 := by change q.val.2.val-1 < q.val.2.val; omega
    obtain ⟨j,hj,he⟩ := h (q.val.1,r) (by
      exact lt_of_le_of_ne ⟨le_rfl,hr.le⟩ fun e => hr.ne (congrArg Prod.snd e))
    refine Or.inr ⟨j,hj,?_⟩
    rw [he]
    exact And.intro rfl (show r.val+1 = q.val.2.val by change q.val.2.val-1+1 = _; omega)

variable {u v : Array k k}

def shape (h : Valid u) : Shape k :=
  ⟨univ.image u,by rw [card_image_of_injective _ h.1,card_univ,Fintype.card_fin], by
    intro p q hqp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,hj⟩ := h.down i q hqp
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩⟩

def locate (h : Valid u) : Fin k ≃ Cell (shape h) :=
  Equiv.ofBijective (fun i => ⟨u i,mem_image_of_mem u (mem_univ i)⟩) (by
    refine ⟨fun _ _ e => h.1 (congrArg Subtype.val e),?_⟩
    intro p
    obtain ⟨i,_,he⟩ := mem_image.mp p.property
    exact ⟨i,Subtype.ext he⟩)

def tableau (h : Valid u) : SYT (shape h) :=
  ⟨(locate h).symm,by
    intro p q hpq
    apply h.lt
    change ((locate h) ((locate h).symm p)).val < ((locate h) ((locate h).symm q)).val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hpq⟩

theorem path_tableau (h : Valid u) : (path (tableau h)).data = u := rfl

theorem valid_pair_iff : PairValid u v ↔
    ∃ z : FourierLabel k, (label z).1.data = u ∧ (label z).2.data = v := by
  constructor
  · rintro ⟨hu,hv,h⟩
    have he : shape hu = shape hv := by
      apply Subtype.ext
      refine eq_of_subset_of_card_le ?_ ((shape hv).property.1.trans (shape hu).property.1.symm).le
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj⟩ := h i
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    have hs (a b : Shape k) (e : a = b) (T : SYT a) (Q : SYT b) :
        ∃ z : FourierLabel k, (label z).1.data = (path T).data ∧
          (label z).2.data = (path Q).data := by
      subst b
      exact ⟨⟨a,T,Q⟩,rfl,rfl⟩
    exact hs _ _ he (tableau hu) (tableau hv)
  rintro ⟨⟨s,T,Q⟩,rfl,rfl⟩
  refine ⟨valid_path T,valid_path Q,fun i => ⟨Q.val (T.val.symm i),?_⟩⟩
  simp [label,path]

end FourierSchur.SmallValid

end
end
