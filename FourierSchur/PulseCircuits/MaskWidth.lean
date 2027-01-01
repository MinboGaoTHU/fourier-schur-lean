import FourierSchur.PulseCircuits.Masks

-- Pulse Slot Mask Width
section

/-! The two width conditions of a physical slot are precisely the joint
conditions on its active words, for every assignment of the other sites. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Tableaux SiteWidth WordCasimir HaarPair
open scoped Classical
variable {n j D : ℕ} {s t : Finset (Fin n)}

def words (v : Register n j) : V n j := (vec n j).symm (fun w => v w)

theorem words_coeff (v : Register n j) (w : Word n j) :
    vec n j (words v) w = v w := congrFun ((vec n j).apply_symm_apply _) w

theorem words_apply (v : Register n j) : TransportWords.wordMap n j (words v) = v := by
  ext w
  exact words_coeff v w

theorem first_slice (z : Rest s t j) (v : Register n j) (y : Word t.card j) :
    first y (slice s t z v) = subword s (words v) (other s t z y) := by
  apply (vec _ _).injective
  funext x
  rw [read_first,subword_apply,words_coeff]
  rfl

theorem second_slice (hst : Disjoint s t) (z : Rest s t j) (v : Register n j)
    (x : Word s.card j) :
    second x (slice s t z v) = subword t (words v) (other t s (reverseRest z) x) := by
  apply (vec _ _).injective
  funext y
  rw [read_second,subword_apply,words_coeff]
  exact congrArg (fun w => v w) (merge_swap hst z x y)

theorem joint_width (hst : Disjoint s t) (z : Rest s t j) (v : Register n j)
    (hs : QueryPhysical.fits D s v) (ht : QueryPhysical.fits D t v) :
    slice s t z v ∈ space s.card t.card j D := by
  constructor
  · intro y
    rw [first_slice]
    exact hs _
  · intro x
    rw [second_slice hst]
    exact ht _

theorem supported {p K : ℕ} (v : QueryPhysical.Sections p K j)
    (hv : QueryPhysical.Supported D v) (c : QueryPhysical.Controls p K)
    (z : Rest (QueryPhysical.left c) (QueryPhysical.right c) j) :
    slice (QueryPhysical.left c) (QueryPhysical.right c) z (v c) ∈
      space (QueryPhysical.left c).card (QueryPhysical.right c).card j D := by
  by_cases h : v c = 0
  · rw [h,map_zero]; exact Submodule.zero_mem _
  exact joint_width (QueryPhysical.masks c).1 z (v c) (hv c h).2.1 (hv c h).2.2

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Evolution
section

/-! The physical swap and contraction generators intertwine with the
two-word operators at each spectator assignment. The identity passes to
the full real-time evolution by the operator power series. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 275000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Tableaux SiteWidth WordCasimir HaarPair Collective OriginalAlphabet
open QueryPrecision (direct)
open scoped Classical
variable {n j D : ℕ} {s t : Finset (Fin n)}

theorem direct_words (s : Finset (Fin n)) (i b : Fin j) (v : Register n j) :
    words (direct s i b v) = units s i b (words v) := by
  have h := QueryPrecision.direct_apply s i b (words v)
  rw [words_apply] at h
  rw [h]
  exact (vec n j).symm_apply_apply _

theorem slice_left (s t : Finset (Fin n)) (z : Rest s t j) (i b : Fin j) (v : Register n j) :
    slice s t z (direct s i b v) = fullEntries s.card t.card j false i b (slice s t z v) := by
  change _ = left i b (slice s t z v)
  ext ⟨x,y⟩
  have he : first y (slice s t z (direct s i b v)) = first y (left i b (slice s t z v)) := by
    rw [first_left,first_slice,first_slice,direct_words,SiteRestriction.units_subword]
  exact congrFun ((read_first _ _).symm.trans ((congrArg (vec s.card j) he).trans
    (read_first _ _))) x

theorem slice_right (hst : Disjoint s t) (z : Rest s t j) (i b : Fin j) (v : Register n j) :
    slice s t z (direct t i b v) = fullEntries s.card t.card j true i b (slice s t z v) := by
  change _ = right i b (slice s t z v)
  ext ⟨x,y⟩
  have he : second x (slice s t z (direct t i b v)) = second x (right i b (slice s t z v)) := by
    rw [second_right,second_slice hst,second_slice hst,direct_words,SiteRestriction.units_subword]
  exact congrFun ((read_second _ _).symm.trans ((congrArg (vec t.card j) he).trans
    (read_second _ _))) y

theorem slice_hamiltonian (hst : Disjoint s t) (z : Rest s t j)
    (dual : Bool) (v : Register n j) :
    slice s t z (QueryPrecision.interaction j s t dual v) =
      fullHamiltonian s.card t.card j dual (slice s t z v) := by
  cases dual <;> simp only [QueryPrecision.interaction,fullHamiltonian,Bool.false_eq_true,
    if_false,if_true,contractSum,swapSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,
    slice_left,slice_right hst]

theorem slice_evolution (hst : Disjoint s t) (z : Rest s t j)
    (dual : Bool) (D x : ℝ) (v : Register n j) :
    slice s t z (QueryPrecision.evolution (QueryPrecision.interaction j s t dual) D x v) =
      QueryPrecision.evolution (fullHamiltonian s.card t.card j dual) D x (slice s t z v) := by
  let c := (((-x/D:ℝ):ℂ) * Complex.I)
  have he (u : Register n j) : (c • fullHamiltonian s.card t.card j dual) (slice s t z u) =
      slice s t z ((c • QueryPrecision.interaction j s t dual) u) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul,slice_hamiltonian hst]
  exact (exp_intertwine (slice s t z) _ _ he v).symm

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Block
section

/-! Error of a signed pulse on the full physical output. Every other
time sector is proved zero, so the estimate includes all work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit Control ShuffleLift PulseGrid PulseCompact
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open scoped Classical Real
variable {k l j D M p : ℕ} {δ : ℝ} {dual : Bool}

def block (u : Bits (2*p+4)) (v : HaarPair.Joint k l j) :=
  slot (front (2*p+4) (rawBits k l j)) u (raw k l j v)

theorem query_block (hw : rawBits k l j ≤ M) (V : Circuit (2*p+4+M))
    (h : Signed.query p k l j D dual hw V δ) (u : Bits (2*p+4))
    (v : State k l j D) (ht : v ≠ 0 → |Signed.duration p u| ≤ 1) :
    ‖defect V (Nat.add_le_add_left hw (2*p+4)) (block u v.val)
        (block u (evolution k l j D dual (Signed.duration p u) v).val)‖ ≤ ‖v‖*δ := by
  let q := 2*p+4
  let ψ := slot (front q M) u (ReachPad hw (data v))
  let y := evolution k l j D dual (Signed.duration p u) v
  let z := run V ψ - slot (front q M) u (ReachPad hw (data y))
  have away (b : Bits q) (hb : b ≠ u) : split (front q M) z b = 0 := by
    have he := h b 0 ψ (fun hv => False.elim (hv rfl)) (by
      unfold ψ; rw [slot_block,if_neg hb]
      simp [Retained.data,raw])
    simp only [map_zero,Retained.data,raw,Submodule.coe_zero,norm_zero,zero_mul,sub_zero,norm_le_zero_iff] at he
    unfold z; rw [map_sub,PiLp.sub_apply,slot_block,if_neg hb,sub_zero]
    exact he
  have here : ‖split (front q M) z u‖ ≤ ‖v‖*δ := by
    have he := h u v ψ ht (by unfold ψ; rw [slot_block,if_pos rfl])
    unfold z
    rw [map_sub,PiLp.sub_apply,slot_block,if_pos rfl]
    exact he
  have he : ‖z‖ = ‖split (front q M) z u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    conv_lhs => rw [← (split (front q M)).norm_map z,PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single u]
    · intro b _ hb
      rw [away b hb,norm_zero,zero_pow (by decide)]
    · intro h'
      exact False.elim (h' (Finset.mem_univ _))
  unfold defect block front
  rw [Reach.pad_front hw,Reach.pad_front hw]
  exact he.trans_le here

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Error
section

/-! Summation over masked two-word sectors. Circuits are indexed only by
the two active lengths and the orientation, never by the amplitudes, the
site masks, the spectator assignments, or the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit PulseCompact QueryPhysical
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
variable {k l j D M p K : ℕ} {δ : ℝ}

abbrev Key (K : ℕ) := Fin (K+1) × Fin (K+1) × Bool
def key (c : Controls p K) : Key K :=
  (⟨(left c).card,Nat.lt_succ_iff.mpr (masks c).2.1⟩,
   ⟨(right c).card,Nat.lt_succ_iff.mpr (masks c).2.2⟩,c.2.1)

def piece (v : Sections p K j) (c : Controls p K)
    (z : Rest (left c) (right c) j) :=
  block (p:=p) (code c.1) (slice (left c) (right c) z (v c))

theorem part_error (v : Sections p K j) (hv : Supported D v) (c : Controls p K)
    (hw : rawBits (left c).card (right c).card j ≤ M) (V : Circuit (2*p+4+M))
    (hq : Signed.query p (left c).card (right c).card j D c.2.1 hw V δ)
    (z : Rest (left c) (right c) j) :
    ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖ ≤
      ‖slice (left c) (right c) z (v c)‖ * δ := by
  let w : State (left c).card (right c).card j D :=
    ⟨slice (left c) (right c) z (v c),supported v hv c z⟩
  have ht : w ≠ 0 → |Signed.duration p (code c.1)| ≤ 1 := by
    intro h
    rw [Signed.duration_code]
    apply (hv c ?_).1
    intro hz
    apply h
    apply Subtype.ext
    change slice (left c) (right c) z (v c) = 0
    rw [hz,map_zero]
  have he := query_block hw V hq (code c.1) w ht
  unfold piece pulse digital
  rw [slice_evolution (masks c).1]
  rw [Signed.duration_code] at he
  have he' := full_evolution c.2.1 D (ElementaryFixed.val c.1) w
  unfold Retained.evolution at he
  rw [← he'] at he
  exact he

theorem branch_error (v : Sections p K j) (hv : Supported D v) (c : Controls p K)
    (hw : rawBits (left c).card (right c).card j ≤ M) (V : Circuit (2*p+4+M))
    (hq : Signed.query p (left c).card (right c).card j D c.2.1 hw V δ) :
    ∑ z, ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖^2 ≤ ‖v c‖^2 * δ^2 := by
  rw [← slice_norm (masks c).1,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (part_error v hv c hw V hq z) _

theorem total_error (v : Sections p K j) (hv : Supported D v)
    (M : Key K → ℕ) (hw : ∀ b, rawBits b.1.val b.2.1.val j ≤ M b)
    (V : ∀ b, Circuit (2*p+4+M b))
    (hq : ∀ b, Signed.query p b.1.val b.2.1.val j D b.2.2 (hw b) (V b) δ) :
    (∑ c, ∑ z, ‖defect (V (key c)) (Nat.add_le_add_left (hw (key c)) (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖^2) ≤ ‖state v‖^2 * δ^2 := by
  rw [state_norm,Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => branch_error v hv c (hw (key c)) (V (key c)) (hq (key c))

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Family
section

/-! One collection of physical signed circuits covers all masks at once.
The cost here is the cost of each selected member. It does not charge a
multiplexer for the collection. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit PulseCompact QueryPhysical
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open PaddedPhysical (countPower)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
variable {j D p K L : ℕ} {A C σ : ℝ}

theorem digital_family (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ originalThreshold (A+1) C, ∀ p : ℕ, p+3 ≤ L^2 →
      ∀ (K D g r : ℕ),
        g = Moments.groupCount K (HaarFinalParam.bits L countPower D) →
        r = Moments.groupSize K (HaarFinalParam.bits L countPower D) →
        (D:ℝ) ≤ Real.exp (C*L) → ∀ j, 1 ≤ j → j ≤ D →
      ∃ M : Key K → ℕ, ∃ hw : ∀ b, rawBits b.1.val b.2.1.val j ≤ M b,
      ∃ V : ∀ b, Circuit (2*p+4+M b),
        (∀ b, (V b).length ≤ (p+3)*(22*originalPrice K b.1.val b.2.1.val g r L D
          (A+1) C σ F B s E)) ∧
        (∀ b, Signed.query p b.1.val b.2.1.val j D b.2.2 (hw b) (V b) (Real.exp (-A*L))) ∧
        ∀ v : Sections p K j, Supported D v →
          (∑ c, ∑ z, ‖defect (V (key c)) (Nat.add_le_add_left (hw (key c)) (2*p+4))
            (piece v c z) (piece (pulse D digital v) c z)‖^2) ≤
          ‖state v‖^2 * Real.exp (-A*L)^2 := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := Signed.digital hσ hA C
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht p hp K D g r hg hr hd j hj hj'
  choose M hw V h using fun b : Key K =>
    H L ht p hp K D g r hg hr hd b.1.val b.2.1.val j (by omega) (by omega) hj hj' b.2.2
  refine ⟨M,hw,V,fun b => (h b).1,fun b => (h b).2,?_⟩
  exact fun v hv => total_error v hv M hw V (fun b => (h b).2)

end FourierSchur.PulseSlot.Masked

end
end
