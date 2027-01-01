import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.Workspace.Ledger
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.ExteriorPowers.ExteriorFlowParameters
import FourierSchur.SparsePulses.Resources

-- Main Tensor Rate
section

/-! Binary precision for Lemma 3.3. Only integer ceilings of the fixed
exponents are used in the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform A2TM EffectiveLibraryBits
open ElementarySize (IsPolynomial index const)
open LabelConversion (digits)
variable {L a p : ℕ} {A c : ℝ}

def rate (A : ℝ) := 2 * ⌈A⌉₊
def demand (A : ℝ) (L : ℕ) := 2^(rate A * L)

theorem exp_bound (c : ℝ) (L : ℕ) :
    Real.exp (c * L) ≤ (2:ℝ)^(rate c * L) := by
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg (α:=ℝ) L)
  refine (Real.exp_le_exp.mpr hh).trans ?_
  rw [rate,mul_assoc,pow_mul,← Nat.cast_mul]
  have h : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_three]
  simpa only [← Real.exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (Real.exp_pos 1).le h (⌈c⌉₊*L)

theorem dim_bits (ha : (a:ℝ) ≤ Real.exp (c*L)) :
    Nat.clog 2 a ≤ rate c * L := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact_mod_cast ha.trans (exp_bound c L)

theorem demand_pos (A : ℝ) (L : ℕ) : 0 < demand A L := by unfold demand; positivity

theorem demand_bits (A : ℝ) (L : ℕ) : digits (12*demand A L) ≤ rate A * L + 4 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  have h := demand_pos A L
  unfold demand at h ⊢
  omega

theorem demand_error (A : ℝ) (L : ℕ) :
    1/(demand A L:ℝ) ≤ Real.exp (-A*L) := by
  rw [neg_mul,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [demand,Nat.cast_pow,Nat.cast_ofNat]
  exact exp_bound A L

theorem demand_child (A : ℝ) (hL : 1 ≤ L) :
    Real.exp (-((rate A:ℝ)+6)*L) ≤ 1/((3*(12*demand A L):ℕ):ℝ) := by
  rw [neg_mul,Real.exp_neg,← one_div]
  have hd := demand_pos A L
  apply one_div_le_one_div_of_le (by positivity)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h : ((3*(12*demand A L):ℕ):ℝ) ≤ (2:ℝ)^(rate A * L + 6) := by
    have hu : 3 * (12 * demand A L) ≤ 2^(rate A * L + 6) := by
      rw [pow_add]
      unfold demand
      omega
    exact_mod_cast hu
  refine h.trans ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he _).trans ?_)
  rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  linarith

theorem demand_fast {H : ℕ → ℕ} (A : ℝ) (h : Small H) :
    Fast (fun x => demand A (H x)) :=
  A2TMSqrt.power ((Small.const (rate A)).mul h)

def rowBudget (A c : ℝ) (C L : ℕ) :=
  L^⌈c⌉₊ + C*(rate c * L + (rate A * L + 4) + 1) + rate c * L + 2

theorem rowBudget_poly (A c : ℝ) (C : ℕ) :
    IsPolynomial (rowBudget A c C) := by
  have h := (const (rate c)).mul index
  have h' := ((const (rate A)).mul index).add (const 4)
  exact ((((index.pow ⌈c⌉₊).add ((const C).mul ((h.add h').add (const 1)))).add h).add
    (const 2))

theorem rowBudget_le (A : ℝ) (C : ℕ) (hL : 1 ≤ L)
    (ha : (a:ℝ) ≤ Real.exp (c*L)) (hp : (p:ℝ) ≤ (L:ℝ)^c) :
    p + C*(Nat.clog 2 a + digits (12*demand A L) + 1) + Nat.clog 2 a + 2 ≤
      rowBudget A c C L := by
  have h : p ≤ L^⌈c⌉₊ := by
    have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    have h₂ := hp.trans (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil c))
    rw [Real.rpow_natCast] at h₂
    exact_mod_cast h₂
  have hu := dim_bits ha
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_left C
    (Nat.succ_le_succ (Nat.add_le_add hu (demand_bits A L))))) hu) le_rfl

end FourierSchur.MainTensor

end
end

-- Main Tensor Error Address
section

/-! The mass of the four-call query list, weighted by the exact binary
tolerances sent to the children, and the error left for local arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open FourierSchur.Uniform (Instance)
variable {a s v : ℕ}

def quotaError (q : Instance) : ℝ := 1/(q.2.2:ℝ)

theorem disbursement (a s v : ℕ) :
    ((keys a s v).map quotaError).sum =
      (count a s:ℝ) * (1/((3*target a s v:ℕ):ℝ)) := by
  rw [query_list,List.map_append,List.map_replicate,List.map_replicate,List.sum_append,
    List.sum_replicate,List.sum_replicate,nsmul_eq_mul,nsmul_eq_mul,count,Nat.cast_add,add_mul]
  rfl

theorem count_le (a s : ℕ) : count a s ≤ 4*(a^2 / max 1 s + 1) := by
  have hv (i : ℕ) : visits i ≤ 4 := by unfold visits; split <;> decide
  rw [count,heads,mul_add,mul_one,mul_comm 4]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hv _)) (hv _)

theorem subcall_error (a s v : ℕ) :
    ((keys a s v).map quotaError).sum ≤ ((2:ℝ)^v)⁻¹ / 9 := by
  rw [disbursement,← target_limit a s v]
  have h : (count a s:ℝ) ≤ 4*(((a^2/max 1 s:ℕ):ℝ)+1) := by
    exact_mod_cast count_le a s
  have hp : 0 < target a s v := by have := target_large a s v; omega
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

theorem charge_precision (a s v : ℕ) :
    ((keys a s v).map quotaError).sum +
      (((a^2/max 1 s:ℕ):ℝ)+2) * (9/(target a s v:ℝ)) ≤ ((2:ℝ)^v)⁻¹ := by
  have he := subcall_error a s v
  have ht := target_limit a s v
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [he,ht,show 0 ≤ ((2:ℝ)^v)⁻¹ by positivity]

theorem tiny_children (ha : a ≤ 1) (s v : ℕ) : keys a s v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨⟨i,j⟩,hi,_⟩ := List.mem_map.mp hz
  have h : i = j := square_mem hi
  subst j
  have hk := child_range hi
  nlinarith [hk.1,hk.2.2]

theorem unit_segments (a v : ℕ) : keys a 0 v = [] ∧ keys a 1 v = [] := by
  simp [query_list,heads,visits,Nat.mod_one]

end FourierSchur.MainTensor

end
end

-- Exterior Sparse Sites
section

/-! Appendix I. The letters of a word identify the only groups whose
one-site exterior registers can change in a routed pulse. Bound the
other groups at the amplitude level, allowing entangled words. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (support mem_support)
open ExteriorHaar (Register W lettersByGroup)
open ExteriorPulse (Row Slot)
open HaarLoops (letterIndex)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K : ℕ}

abbrev Digits (p k : ℕ) := Tableaux.Word k (2*(2^p*1))

def home (i : Fin (2*(2^p*1))) : Fin (2^p) :=
  ((HaarExpand.alphabet (2^p) 1).symm i).2.1

def mark (a : Fin (2^p)) (i : Row 1) :=
  letterIndex (lettersByGroup (2^p) 1 (a,i))

theorem home_mark (a : Fin (2^p)) (i : Row 1) : home (mark a i) = a := by
  change ((HaarExpand.alphabet (2^p) 1).symm
    ((HaarExpand.alphabet (2^p) 1) (lettersByGroup (2^p) 1 (a,i)))).2.1 = a
  rw [Equiv.symm_apply_apply]
  exact ExteriorHaar.group_letter _ _

def sites (u : Digits p k) : Finset (Fin (2^p)) :=
  Finset.univ.image (fun t => home (u t))

theorem sites_card (u : Digits p k) : (sites u).card ≤ k := by
  unfold sites
  exact Finset.card_image_le.trans (by simp)

theorem sites_mem {a : Fin (2^p)} {u : Digits p k} {t : Fin k} {i : Row 1}
    (h : u t = mark a i) : a ∈ sites u :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,(congrArg home h).trans (home_mark _ _)⟩

theorem sites_edit {a : Fin (2^p)} {u : Digits p k} {t : Fin k} {i : Row 1}
    (h : u t = mark a i) (j : Row 1) :
    sites (Function.update u t (mark a j)) = sites u := by
  have he : (fun s => home (Function.update u t (mark a j) s)) = (fun s => home (u s)) := by
    funext s
    by_cases hs : s = t
    · subst s
      rw [Function.update_self,h,home_mark,home_mark]
    rw [Function.update_of_ne hs]
  unfold sites
  rw [he]

def visit (w : Bool) (u : Digits p k) (v : Digits p l) :=
  if w then sites v else sites u

theorem visit_card (w : Bool) (u : Digits p k) (v : Digits p l) (hk : k ≤ K) (hl : l ≤ K) :
    (visit w u v).card ≤ K := by
  cases w
  · exact (sites_card u).trans hk
  exact (sites_card v).trans hl

def Small (m : ℕ) (s : Finset (Fin (2^p))) (z : Register (2^p) 1) : Prop :=
  ∀ side, (support (payloads z side) \ s).card ≤ m

theorem Fits.small {z : Register (2^p) 1} (hz : Fits m z) (s : Finset (Fin (2^p))) :
    Small m s z :=
  fun side => (Finset.card_le_card Finset.sdiff_subset).trans (hz side)

theorem Small.fits {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    (hz : Small m s z) (hs : s.card ≤ K) : Fits (m+K) z := by
  intro side
  let A := support (payloads z side)
  have hsub : A ⊆ (A \ s) ∪ s := by
    intro b hb
    by_cases h : b ∈ s
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,h⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hz side) hs))

theorem small_restore {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    {a : Fin (2^p)} (ha : a ∈ s) (q : Bool) (j : Row 1)
    (hz : Small m s (z.1,Function.update z.2 (((q,a),0),0) j)) : Small m s z := by
  intro side
  refine (Finset.card_le_card ?_).trans (hz side)
  intro b hb
  obtain ⟨h,hb⟩ := Finset.mem_sdiff.mp hb
  have hne : (((side,b),(0:Fin 1)),(0:Fin 1)) ≠ (((q,a),0),0) := by
    intro e
    have he : b = a := congrArg (fun t : Slot (Bool × Fin (2^p)) 1 => t.1.1.2) e
    exact hb (he.symm ▸ ha)
  refine Finset.mem_sdiff.mpr ⟨?_,hb⟩
  rw [mem_support] at h ⊢
  simpa only [payloads,Function.update_of_ne hne] using h

def quiet (k l p m : ℕ) (w : Bool) : Submodule ℂ (W k l (2^p) 1) where
  carrier := {x | ∀ z u v, ¬ Small m (visit w u v) z → (x z).val (u,v) = 0}
  zero_mem' := by intro z u v _; rfl
  add_mem' := by
    intro x y hx hy z u v hz
    change (x z).val (u,v) + (y z).val (u,v) = 0
    rw [hx z u v hz,hy z u v hz,add_zero]
  smul_mem' := by
    intro c x hx z u v hz
    change c • (x z).val (u,v) = 0
    rw [hx z u v hz,smul_zero]

theorem Supported.quiet_mem {x : W k l (2^p) 1} (hx : Supported m x) (w : Bool) :
    x ∈ quiet k l p m w := by
  intro z u v hz
  rw [hx z (fun h => hz (h.small _))]
  rfl

theorem quiet_supported {x : W k l (2^p) 1} {w : Bool} (hx : x ∈ quiet k l p m w)
    (hk : k ≤ K) (hl : l ≤ K) : Supported (m+K) x := by
  intro z hz
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨u,v⟩
  exact hx z u v (fun h => hz (h.fits (visit_card w u v hk hl)))

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Request
section

/-! Canonical one-bit directory requests. The requested addresses
are exactly the groups of the selected word, including repetitions.
On a nonzero routed coefficient, adjoining all requested zero rows
fits in the same capacity that suffices at the end of the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame Requests occupied key opened blocked domain support
    request request_mem selected selected_once visible rows)
open ExteriorHaar (Register W)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K n : ℕ}

def make (R : Bool → Requests p K) (side : Bool) (z : Register (2^p) 1) (h : Fits m z) :
    Frame p 1 m K := ⟨payloads z side,R side,h side⟩

theorem request_occupied (u : Digits p k) (hk : k ≤ K) :
    occupied (request K u) = sites u := by
  ext a
  rw [request_mem hk,HaarTail.groupCountWord,Finset.card_pos,sites,Finset.mem_image]
  exact ⟨fun ⟨i,h⟩ => ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,
    fun ⟨i,hi,h⟩ => ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩⟩

abbrev requests (K : ℕ) (w : Bool) (u : Digits p k) (v : Digits p l) : Requests p K :=
  PulseSparse.requests K (w,u,v)

theorem requested (w : Bool) (u : Digits p k) (v : Digits p l) (hk : k ≤ K) (hl : l ≤ K) :
    occupied (requests K w u v) = visit w u v := by
  cases w
  · exact request_occupied u hk
  exact request_occupied v hl

theorem Small.domain_bound {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    (hz : Small n s z) (hs : s.card ≤ K) (side : Bool) (r : Requests p K)
    (hr : occupied r = s) : (domain (payloads z side) r).card ≤ n+K := by
  let A := support (payloads z side)
  have hsub : A ∪ s ⊆ (A \ s) ∪ s := by
    intro b hb
    by_cases h : b ∈ s
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hb).resolve_right h,h⟩)
  rw [domain,hr]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hz side) hs))

def exactRows (r : Requests p K) (x : PulseSparse.Modes p 1) (m : ℕ) :=
  rows m x (domain x r)

theorem opened_exact {r : Requests p K} {z : Register (2^p) 1}
    (hs : Fits m z) (side : Bool) (hc : (domain (payloads z side) r).card ≤ m) :
    let F := make (fun _ => r) side z hs
    blocked F = false ∧ (opened F).2.1 = exactRows r (payloads z side) m ∧
      ∀ a ∈ occupied r, ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key a,payloads z side a) := by
  intro F
  have hb : blocked F = false := decide_eq_false (Nat.not_lt.mpr hc)
  have he : visible F = domain (payloads z side) r := by
    rw [visible,hb]
    rfl
  refine ⟨hb,?_,?_⟩
  · rw [opened,he]
    rfl
  exact fun a ha => selected_once F hb a ha

theorem active_rows {x : W k l (2^p) 1} {w : Bool} (hx : x ∈ quiet k l p n w)
    (hk : k ≤ K) (hl : l ≤ K) (hcap : n+K ≤ m)
    (z : Register (2^p) 1) (u : Digits p k) (v : Digits p l)
    (ha : (x z).val (u,v) ≠ 0) :
    ∃ hs : Fits m z, ∀ side,
      let F := make (fun _ => requests K w u v) side z hs
      blocked F = false ∧
        (opened F).2.1 = exactRows (requests K w u v) (payloads z side) m ∧
        ∀ a ∈ visit w u v, ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key a,payloads z side a) := by
  have hz : Small n (visit w u v) z := Classical.byContradiction fun h => ha (hx z u v h)
  have h := visit_card w u v hk hl
  have hs : Fits m z := fun side => (hz.fits h side).trans hcap
  refine ⟨hs,fun side => ?_⟩
  have he := requested w u v hk hl
  have hu := opened_exact hs side ((hz.domain_bound h side _ he).trans hcap)
  exact ⟨hu.1,hu.2.1,fun a ha => hu.2.2 a (he.symm ▸ ha)⟩

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Stable
section

/-! Changing a requested exterior letter, including creating a new
excitation in a vacant row, leaves the entire opened directory fixed
except for the payload of its unique row. The physical bit is the
complement of the two-letter mode index. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame Requests occupied support key key_lt opened blocked visible
    opened_rep domain domain_same selected selected_iff selected_once rows)
open ExteriorHaar (Register W)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K n : ℕ}

def edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1)) :
    Register (2^p) 1 :=
  (z.1,fun s => if s.1.1 = (q,a) then finSumFinEquiv.symm u else z.2 s)

theorem edit_self (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) :
    edit z q a (finSumFinEquiv (z.2 (((q,a),0),0))) = z := by
  refine Prod.ext rfl ?_
  funext ⟨⟨h,i⟩,j⟩
  by_cases hh : h = (q,a)
  · subst h
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    simp only [edit,if_true,Equiv.symm_apply_apply]
  simp only [edit,hh,if_false]

theorem read_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1)) :
    (payloads (edit z q a u) q a).val.testBit 0 = (!u.val.testBit 0) := by
  simp only [payloads,edit,if_true]
  fin_cases u <;> decide

theorem off_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1))
    (f : Bool) (j : Fin (2^p)) (hj : (f,j) ≠ (q,a)) :
    payloads (edit z q a u) f j = payloads z f j := by
  simp only [payloads,edit,hj,if_false]

theorem domain_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1))
    (r : Requests p K) (ha : a ∈ occupied r) :
    domain (payloads (edit z q a u) q) r = domain (payloads z q) r := by
  apply domain_same
  intro j hj
  apply off_edit
  exact fun h => hj ((Prod.mk.inj h).2.symm ▸ ha)

theorem fits_edit {z : Register (2^p) 1} (hz : Fits m z) (q : Bool) (a : Fin (2^p))
    (r : Requests p K) (ha : a ∈ occupied r) (hc : (domain (payloads z q) r).card ≤ m)
    (u : Fin (1+1)) : Fits m (edit z q a u) := by
  intro f
  by_cases h : f = q
  · subst f
    have ht : support (payloads (edit z q a u) q) ⊆ domain (payloads (edit z q a u) q) r :=
      Finset.subset_union_left
    rw [domain_edit z q a u r ha] at ht
    exact (Finset.card_le_card ht).trans hc
  have he : payloads (edit z q a u) f = payloads z f :=
    funext fun j => off_edit z q a u f j (fun e => h (Prod.mk.inj e).1)
  rw [he]
  exact hz f

def Same (A B : Frame p 1 m K) : Prop :=
  A.q = B.q ∧ blocked A = blocked B ∧
    (fun j => ((opened A).2.1 j).1) = (fun j => ((opened B).2.1 j).1)

theorem Same.selected_eq {A B : Frame p 1 m K} (h : Same A B) : selected A = selected B := by
  funext i
  have hi : ((opened A).2.1 i).1 = ((opened B).2.1 i).1 := congrFun h.2.2 i
  apply Bool.eq_iff_iff.mpr
  rw [selected_iff,selected_iff,h.1,h.2.1,hi]

theorem same_of_domain {A B : Frame p 1 m K} (hq : A.q = B.q)
    (he : domain A.x A.q = domain B.x B.q) (hc : (domain B.x B.q).card ≤ m) :
    Same A B := by
  have hb : blocked A = blocked B := congrArg (fun S => decide (m < Finset.card S)) he
  have hh : blocked B = false := decide_eq_false (Nat.not_lt.mpr hc)
  refine ⟨hq,hb,?_⟩
  funext i
  simp only [opened,visible,hb,hh,Bool.false_eq_true,if_false,he]
  unfold rows
  split <;> rfl

theorem same_off {A B : Frame p 1 m K} (h : Same A B) (a : Fin (2^p)) {i : Fin m}
    (hi : ((opened B).2.1 i).1 = PulseSparse.key a) (ho : ∀ c, c ≠ a → A.x c = B.x c)
    (j : Fin m) (hj : j ≠ i) : (opened A).2.1 j = (opened B).2.1 j := by
  have hk : ((opened A).2.1 j).1 = ((opened B).2.1 j).1 := congrFun h.2.2 j
  rcases (opened_rep B).sound j with hB | ⟨c,_,hB⟩
  · rcases (opened_rep A).sound j with hA | ⟨c,_,hA⟩
    · exact hA.trans hB.symm
    rw [hA,hB] at hk
    exact ((key_lt c).ne hk).elim
  have hne : c ≠ a := by
    intro he
    subst c
    exact hj ((opened_rep B).unique j i a (congrArg Prod.fst hB) hi)
  refine Prod.ext hk ?_
  rw [hB] at hk ⊢
  exact ((opened_rep A).value j c hk).2.trans (ho c hne)

theorem edit_row {z : Register (2^p) 1} (hz : Fits m z) (q : Bool)
    (a : Fin (2^p)) (r : Requests p K) (ha : a ∈ occupied r)
    (hc : (domain (payloads z q) r).card ≤ m) :
    let B := make (fun _ => r) q z hz
    ∃ i : Fin m, selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a ∧
      ∀ u : Fin (1+1), ∃ h : Fits m (edit z q a u),
        let A := make (fun _ => r) q (edit z q a u) h
        Same A B ∧ selected A = selected B ∧
        ((opened A).2.1 i).2.val.testBit 0 = (!u.val.testBit 0) ∧
        ∀ j, j ≠ i → (opened A).2.1 j = (opened B).2.1 j := by
  intro B
  have hb : blocked B = false := decide_eq_false (Nat.not_lt.mpr hc)
  obtain ⟨i,⟨hi,hr⟩,_⟩ := selected_once B hb a ha
  have hk : ((opened B).2.1 i).1 = PulseSparse.key a := congrArg Prod.fst hr
  refine ⟨i,hi,hk,fun u => ⟨fits_edit hz q a r ha hc u,?_⟩⟩
  intro A
  have hs : Same A B := same_of_domain rfl (domain_edit z q a u r ha) hc
  refine ⟨hs,hs.selected_eq,?_,same_off hs a hk ?_⟩
  · have h := (opened_rep A).value i a ((congrFun hs.2.2 i).trans hk)
    rw [h.2]
    exact read_edit z q a u
  exact fun c h => off_edit z q a u q c (fun e => h (Prod.mk.inj e).2)

end FourierSchur.ExteriorJoin.Indexed

end
end
