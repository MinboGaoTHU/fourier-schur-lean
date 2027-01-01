import FourierSchur.ExteriorPowers.ExteriorFlow
import FourierSchur.HarmonicAnalysis.HaarActionPin
import FourierSchur.HarmonicAnalysis.HaarGramBound
import Mathlib.Analysis.InnerProductSpace.Adjoint

-- Exterior Seed Order
section

/-! Expansion of a commutator through an ordered list. Each occurrence
is distinguishable even when several physical entries coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock Collective
open scoped Classical
variable {V R : Type*} [DecidableEq V] [Ring R] {L : List V} {i j : V}

omit [Ring R] in
theorem replace_at {f : V → R} (s : V) (z : R) (h : s ∉ L) :
    (L.map (Function.update f s z)) = L.map f :=
  List.map_congr_left fun t ht => Function.update_of_ne (fun he : t = s => h (he ▸ ht)) _ _

theorem ordered_bracket (U : R) (f : V → R) (hL : L.Nodup) :
    bracket U (L.map f).prod =
      ∑ s ∈ L.toFinset, (L.map (Function.update f s (bracket U (f s)))).prod := by
  induction L with
  | nil => simp [bracket]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha : a ∉ l.toFinset),
      List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,Function.update_self,replace_at _ _ ha]
    have hp (P Q W : R) : bracket P (Q*W) = bracket P Q*W+Q*bracket P W := by
      unfold bracket
      noncomm_ring
    rw [hp,ih hl,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : a ≠ i := fun e => ha (e.symm ▸ List.mem_toFinset.mp hi)
    rw [List.map_cons,List.prod_cons,Function.update_of_ne h]

theorem map_replaced (f : V → R) (hL : L.Nodup) (hj : j ∈ L) :
    ∃ P Q : R, ∀ t, (L.map (Function.update f j t)).prod = P*t*Q := by
  obtain ⟨l,m,rfl⟩ := List.append_of_mem hj
  obtain ⟨hl,hm,hd⟩ := List.nodup_append.mp hL
  have hj' : j ∉ l := fun h => hd j h j List.mem_cons_self rfl
  refine ⟨(l.map f).prod,(m.map f).prod,fun t => ?_⟩
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,Function.update_self,
    replace_at _ _ hj',replace_at _ _ (List.nodup_cons.mp hm).1,mul_assoc]

omit [Ring R] in
theorem map_fused {f g : V → R} (_hi : i ∉ L) (i' : V)
    (h : ∀ u ∈ L, u ≠ i' → f u = g u) :
    L.map (Function.update f i' (g i')) = L.map g := by
  apply List.map_congr_left
  intro u hu
  by_cases he : u = i'
  · simp [he]
  rw [Function.update_of_ne he,h u hu he]

variable {Γ X : Type*} [DecidableEq Γ] {r : ℕ}

def word (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r) (i : V) :=
  entry X (γ i) (p i) (q i) (x i) (y i)

theorem fuse_right (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hi : i ∉ L) (j : V) :
    L.map (Function.update (word X p q γ x y) j (entry X (γ j) (p j) (q i) (x j) (y i))) =
      L.map (word X p (q ∘ Equiv.swap i j) γ x (y ∘ Equiv.swap i j)) := by
  have h := map_fused (f:=word X p q γ x y)
    (g:=word X p (q ∘ Equiv.swap i j) γ x (y ∘ Equiv.swap i j)) hi j
  simp only [word,Function.comp_apply,Equiv.swap_apply_right] at h
  exact h fun u hu huj => by rw [Equiv.swap_apply_of_ne_of_ne (fun e : u = i => hi (e ▸ hu)) huj]

theorem fuse_left (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hi : i ∉ L) (j : V) :
    L.map (Function.update (word X p q γ x y) j (entry X (γ j) (p i) (q j) (x i) (y j))) =
      L.map (word X (p ∘ Equiv.swap i j) q γ (x ∘ Equiv.swap i j) y) := by
  have h := map_fused (f:=word X p q γ x y)
    (g:=word X (p ∘ Equiv.swap i j) q γ (x ∘ Equiv.swap i j) y) hi j
  simp only [word,Function.comp_apply,Equiv.swap_apply_right] at h
  exact h fun u hu huj => by rw [Equiv.swap_apply_of_ne_of_ne (fun e : u = i => hi (e ▸ hu)) huj]

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Recursion
section

/-! Successive contractions reconnect one row to one column, in both
orientations. The right hand side retains the order of all other entries. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock Collective
open scoped Classical
variable {V Γ X : Type*} [DecidableEq V] [Fintype Γ] [DecidableEq Γ] {r : ℕ}
  {L : List V} {i j : V}

abbrev Kernel (Γ V : Type*) (r : ℕ) := (V → Γ) → (V → Fin r) → (V → Fin r) → ℂ

def right (i j : V) (p q : V → Bool) (f : Kernel Γ V r) : Kernel Γ V r :=
  fun γ x y =>
    if γ i = γ j ∧ p i = q j ∧ x i = y j then
      (r:ℂ)⁻¹ * f γ x (y ∘ Equiv.swap i j) else 0

def left (i j : V) (p q : V → Bool) (f : Kernel Γ V r) : Kernel Γ V r :=
  fun γ x y =>
    if γ i = γ j ∧ p j = q i ∧ x j = y i then
      (r:ℂ)⁻¹ * f γ (x ∘ Equiv.swap i j) y else 0

theorem split_entry (x₀ : X) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hL : L.Nodup) (hi : i ∉ L) (hj : j ∈ L) :
    let f := word X p q γ x y
    expect (vacuum Γ r x₀) (L.map (Function.update f j (bracket (f i) (f j)))).prod =
      right i j p q (moment x₀ L p (q ∘ Equiv.swap i j)) γ x y -
      left i j p q (moment x₀ L (p ∘ Equiv.swap i j) q) γ x y := by
  intro f
  let R := entry X (γ j) (p j) (q i) (x j) (y i)
  let T := entry X (γ j) (p i) (q j) (x i) (y j)
  obtain ⟨P,Q,h⟩ := map_replaced f hL hj
  have hr : moment x₀ L p (q ∘ Equiv.swap i j) γ x (y ∘ Equiv.swap i j) =
      expect (vacuum Γ r x₀) (P*R*Q) := by
    rw [← h R]
    unfold f R
    rw [fuse_right X p q γ x y hi j]
    rfl
  have hl : moment x₀ L (p ∘ Equiv.swap i j) q γ (x ∘ Equiv.swap i j) y =
      expect (vacuum Γ r x₀) (P*T*Q) := by
    rw [← h T]
    unfold f T
    rw [fuse_left X p q γ x y hi j]
    rfl
  rw [h,right,left,hr,hl]
  have he : bracket (f i) (f j) = (r:ℂ)⁻¹ •
      ((if γ i = γ j ∧ p i = q j ∧ x i = y j then R else 0) -
      (if γ i = γ j ∧ p j = q i ∧ x j = y i then T else 0)) := by
    simp only [f,word,entry,bracket_C,row_eq,R,T]
  rw [he]
  split_ifs <;> simp [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]

theorem empty_step (x₀ : X) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hL : L.Nodup) (hi : i ∉ L) (hp : p i = false) :
    moment x₀ (i::L) p q γ x y =
      ∑ j ∈ L.toFinset,
        (right i j p q (moment x₀ L p (q ∘ Equiv.swap i j)) γ x y -
         left i j p q (moment x₀ L (p ∘ Equiv.swap i j) q) γ x y) := by
  let f := word X p q γ x y
  change expect _ ((i::L).map f).prod = _
  rw [List.map_cons,List.prod_cons]
  have h : expect (vacuum Γ r x₀) (f i * (L.map f).prod) =
      expect (vacuum Γ r x₀) (bracket (f i) (L.map f).prod) := by
    rw [show f i = entry X (γ i) false (q i) (x i) (y i) by simp [f,word,hp]]
    exact expect_bracket _ _ _ _ _ _
  rw [h,ordered_bracket _ _ hL,map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    split_entry x₀ p q γ x y hL hi (List.mem_toFinset.mp hj)

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Match
section

/-! Tested matchings for the ordered contractions of a filled exterior power. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

def Fixed (L : List V) (π : Equiv.Perm V) : Prop := ∀ u, u ∉ L → π u = u

def test (L : List V) (π : Equiv.Perm V) (γ : V → Γ) (x y : V → Fin r) : Prop :=
  ∀ u ∈ L, γ u = γ (π u) ∧ x u = y (π u)

theorem Fixed.cons (h : Fixed L π) (i : V) : Fixed (i::L) π :=
  fun u hu => h u (fun hv => hu (List.mem_cons_of_mem _ hv))

theorem test_cons (h : Fixed L π) (hi : i ∉ L) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) π γ x y ↔ x i = y i ∧ test L π γ x y := by simp [test,h _ hi]

variable [DecidableEq V]

theorem Fixed.right (h : Fixed L π) (i : V) (hj : j ∈ L) :
    Fixed (i::L) (Equiv.swap i j * π) := by
  intro u hu
  simp only [List.mem_cons,not_or] at hu
  rw [Equiv.Perm.mul_apply,h u hu.2,Equiv.swap_apply_of_ne_of_ne hu.1
    (fun he => hu.2 (he.symm ▸ hj))]

theorem Fixed.left (h : Fixed L π) (i : V) (hj : j ∈ L) :
    Fixed (i::L) (π * Equiv.swap i j) := by
  intro u hu
  simp only [List.mem_cons,not_or] at hu
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hu.1
    (fun he => hu.2 (he.symm ▸ hj)),h u hu.2]

theorem swap_label {γ : V → Γ} (h : γ i = γ j) (u : V) :
    γ (Equiv.swap i j u) = γ u := by
  by_cases hi : u = i
  · simp [hi,h]
  by_cases hj : u = j
  · simp [hj,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem test_right (h : Fixed L π) (hi : i ∉ L) (j : V) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) (Equiv.swap i j * π) γ x y ↔
      (γ i = γ j ∧ x i = y j) ∧ test L π γ x (y ∘ Equiv.swap i j) := by
  simp only [test,List.forall_mem_cons,Equiv.Perm.mul_apply,h i hi,Equiv.swap_apply_left,
    Function.comp_apply]
  by_cases hγ : γ i = γ j
  · simp only [swap_label hγ]
  simp [hγ]

theorem test_left (h : Fixed L π) (hi : i ∉ L) (hj : j ∈ L) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) (π * Equiv.swap i j) γ x y ↔
      (γ i = γ j ∧ x j = y i) ∧ test L π γ (x ∘ Equiv.swap i j) y := by
  simp only [test,List.forall_mem_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Function.comp_apply]
  constructor
  · rintro ⟨a,b⟩
    have v := b j hj
    rw [Equiv.swap_apply_right,h i hi] at v
    refine ⟨⟨v.1.symm,v.2⟩,fun u hu => ?_⟩
    by_cases he : u = j
    · subst u
      rw [Equiv.swap_apply_right]
      exact ⟨v.1.trans a.1,a.2⟩
    specialize b u hu
    rw [Equiv.swap_apply_of_ne_of_ne (show u ≠ i from fun e => hi (e ▸ hu)) he] at b ⊢
    exact b
  rintro ⟨⟨hγ,hx⟩,b⟩
  have v := b j hj
  rw [Equiv.swap_apply_right] at v
  refine ⟨⟨hγ.trans v.1,v.2⟩,fun u hu => ?_⟩
  by_cases he : u = j
  · subst u
    rw [Equiv.swap_apply_right,h i hi]
    exact ⟨hγ.symm,hx⟩
  specialize b u hu
  rw [Equiv.swap_apply_of_ne_of_ne (show u ≠ i from fun e => hi (e ▸ hu)) he] at b ⊢
  exact b

variable [Fintype V]

theorem dist_left (π : Equiv.Perm V) (i j : V) :
    distance (π * Equiv.swap i j) ≤ distance π + 1 := by
  simpa [mul_assoc] using distance_step (π * Equiv.swap i j) i j

theorem dist_right (π : Equiv.Perm V) (i j : V) :
    distance (Equiv.swap i j * π) ≤ distance π + 1 := by
  rw [← distance_inv (Equiv.swap i j * π),mul_inv_rev,Equiv.swap_inv]
  simpa [distance_inv] using dist_left π⁻¹ i j

omit [DecidableEq V] in
theorem coeff_step {σ : Equiv.Perm V} {w : ℂ} [NeZero r]
    (h : ‖w‖ * (r:ℝ)^distance π ≤ 1) (hd : distance σ ≤ distance π + 1) :
    ‖(r:ℂ)⁻¹ * w‖ * (r:ℝ)^distance σ ≤ 1 := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hr₀ : (r:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(r:ℂ)⁻¹ * w‖ * (r:ℝ)^(distance π+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) (norm_nonneg _)
    _ = ‖w‖ * (r:ℝ)^distance π := by
      rw [norm_mul,norm_inv,Complex.norm_natCast,pow_succ]
      field_simp
    _ ≤ 1 := h

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Expansion
section

/-! Finite matchings with quantitative support, cardinality and weight bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] {n m : ℕ} {f g : Kernel Γ V r}

def Expansion (L : List V) (n : ℕ) (f : Kernel Γ V r) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ n ∧
    ∃ (ν : J → Equiv.Perm V) (w : J → ℂ),
      (∀ z, Fixed L (ν z)) ∧ (∀ z, ‖w z‖ * (r:ℝ)^distance (ν z) ≤ 1) ∧
      ∀ γ x y, f γ x y = ∑ z, if test L (ν z) γ x y then w z else 0

theorem Expansion.finite (h : Expansion L n f) :
    ∃ j, j ≤ n ∧ ∃ (ν : Fin j → Equiv.Perm V) (w : Fin j → ℂ),
      (∀ z, Fixed L (ν z)) ∧ (∀ z, ‖w z‖ * (r:ℝ)^distance (ν z) ≤ 1) ∧
      ∀ γ x y, f γ x y = ∑ z, if test L (ν z) γ x y then w z else 0 := by
  obtain ⟨J,hJ,hc,ν,w,hν,hw,hf⟩ := h
  let e := (Fintype.equivFin J).symm
  refine ⟨_,hc,ν ∘ e,w ∘ e,fun z => hν _,fun z => hw _,fun γ x y => ?_⟩
  rw [hf,← Equiv.sum_comp e]
  rfl

theorem Expansion.zero : Expansion L n (0 : Kernel Γ V r) := by
  refine ⟨Empty,inferInstance,by simp,Empty.elim,Empty.elim,
    fun z => Empty.elim z,fun z => Empty.elim z,fun γ x y => ?_⟩
  simp

theorem Expansion.mono (h : Expansion L n f) (hm : n ≤ m) : Expansion L m f := by
  obtain ⟨J,hJ,hj,h⟩ := h
  exact ⟨J,hJ,hj.trans hm,h⟩

theorem Expansion.add (hf : Expansion L n f) (hg : Expansion L m g) :
    Expansion L (n+m) (f+g) := by
  obtain ⟨J,hJ,hj,ν,w,hν,hw,hf⟩ := hf
  obtain ⟨K,hK,hk,μ,v,hμ,hv,hg⟩ := hg
  refine ⟨J ⊕ K,inferInstance,by rw [Fintype.card_sum]; exact Nat.add_le_add hj hk,
    Sum.elim ν μ,Sum.elim w v,?_,?_,fun γ x y => ?_⟩
  · rintro (z|z)
    · exact hν _
    · exact hμ _
  · rintro (z|z)
    · exact hw _
    · exact hv _
  · simp only [Pi.add_apply,hf,hg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    congr 1

theorem Expansion.neg (hf : Expansion L n f) : Expansion L n (-f) := by
  obtain ⟨J,hJ,hj,ν,w,hν,hw,hf⟩ := hf
  refine ⟨J,hJ,hj,ν,fun z => -w z,hν,by simpa only [norm_neg] using hw,fun γ x y => ?_⟩
  simp only [Pi.neg_apply,hf,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

theorem Expansion.sub (hf : Expansion L n f) (hg : Expansion L m g) :
    Expansion L (n+m) (f-g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Expansion.sum {ι : Type*} {s : Finset ι} {F : ι → Kernel Γ V r}
    (h : ∀ j ∈ s, Expansion L n (F j)) : Expansion L (s.card*n) (∑ j ∈ s, F j) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha,add_mul,one_mul,add_comm,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Expansion.diagonal (hf : Expansion L n f) (hi : i ∉ L) :
    Expansion (i::L) n (fun γ x y => if x i = y i then f γ x y else 0) := by
  obtain ⟨J,hJ,hj,ν,w,hν,hw,hf⟩ := hf
  refine ⟨J,hJ,hj,ν,w,fun z => (hν z).cons _,hw,fun γ x y => ?_⟩
  dsimp only
  by_cases he : x i = y i
  · rw [if_pos he,hf]
    apply Finset.sum_congr rfl
    intro z _
    apply if_congr _ rfl rfl
    rw [test_cons (hν z) hi γ x y,and_iff_right he]
  rw [if_neg he]
  symm
  apply Finset.sum_eq_zero
  intro z _
  exact if_neg (fun h => he ((test_cons (hν z) hi γ x y).mp h).1)

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Step
section

/-! Closure of admissible finite expansions under either contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] [DecidableEq V] [DecidableEq Γ] [NeZero r] {n : ℕ} {f : Kernel Γ V r}

theorem Expansion.right_step (hf : Expansion L n f) (hi : i ∉ L) (hj : j ∈ L)
    (p q : V → Bool) : Expansion (i::L) n (right i j p q f) := by
  by_cases hp : p i = q j
  · obtain ⟨J,hJ,hc,ν,w,hν,hw,hf⟩ := hf
    refine ⟨J,hJ,hc,fun z => Equiv.swap i j * ν z,fun z => (r:ℂ)⁻¹*w z,
      fun z => (hν z).right i hj,fun z => coeff_step (hw z) (dist_right _ _ _),
      fun γ x y => ?_⟩
    simp only [right,hp,true_and]
    by_cases h : γ i = γ j ∧ x i = y j
    · rw [if_pos h,hf,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_ite,mul_zero]
      apply if_congr _ rfl rfl
      rw [test_right (hν z) hi j γ x y,and_iff_right h]
    rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro z _
    exact if_neg (fun h' => h ((test_right (hν z) hi j _ _ _).mp h').1)
  have he : right i j p q f = 0 := by ext γ x y; simp [right,hp]
  rw [he]
  exact zero

theorem Expansion.left_step (hf : Expansion L n f) (hi : i ∉ L) (hj : j ∈ L)
    (p q : V → Bool) : Expansion (i::L) n (left i j p q f) := by
  by_cases hp : p j = q i
  · obtain ⟨J,hJ,hc,ν,w,hν,hw,hf⟩ := hf
    refine ⟨J,hJ,hc,fun z => ν z * Equiv.swap i j,fun z => (r:ℂ)⁻¹*w z,
      fun z => (hν z).left i hj,fun z => coeff_step (hw z) (dist_left _ _ _),
      fun γ x y => ?_⟩
    simp only [left,hp,true_and]
    by_cases h : γ i = γ j ∧ x j = y i
    · rw [if_pos h,hf,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_ite,mul_zero]
      apply if_congr _ rfl rfl
      rw [test_left (hν z) hi hj γ x y,and_iff_right h]
    rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro z _
    exact if_neg (fun h' => h ((test_left (hν z) hi hj _ _ _).mp h').1)
  have he : left i j p q f = 0 := by ext γ x y; simp [left,hp]
  rw [he]
  exact zero

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Moment
section

/-! Exact vacuum expansion in the original order, with ≤ 2^c c! matchings. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] [DecidableEq V] [Fintype Γ] [DecidableEq Γ] [NeZero r]

def count (n : ℕ) := 2^n * n.factorial

theorem count_mono : Monotone count := by
  intro n m hnm
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hnm) (Nat.factorial_le hnm)

theorem count_step (n : ℕ) : n * (count n + count n) ≤ count (n+1) := by
  unfold count
  rw [Nat.factorial_succ,pow_succ]
  calc
    _ = n*(2^n*2*n.factorial) := by ring
    _ ≤ (n+1)*(2^n*2*n.factorial) := Nat.mul_le_mul_right _ (Nat.le_succ n)
    _ = _ := by ring

theorem moment_expansion (x₀ : X) (p q : V → Bool) (hL : L.Nodup) :
    Expansion L (count L.length) (moment (Γ:=Γ) (r:=r) x₀ L p q) := by
  induction L generalizing p q with
  | nil =>
    refine ⟨Unit,inferInstance,by simp [count],fun _ => 1,fun _ => 1,?_,?_,?_⟩
    · simp [Fixed]
    · simp [distance_one]
    · simp [moment,expect_one,test]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hL
    rw [List.length_cons]
    cases hp : p i with
    | true =>
      have he : moment (Γ:=Γ) (r:=r) x₀ (i::L) p q = fun γ x y =>
          if q i = true ∧ x i = y i then moment x₀ L p q γ x y else 0 := by
        funext γ x y
        simp only [moment,List.map_cons,List.prod_cons,hp,expect_left (NeZero.ne r)]
      rw [he]
      by_cases hq : q i = true
      · simp only [hq,true_and]
        exact ((ih p q hL).diagonal hi).mono (count_mono (Nat.le_succ _))
      simp only [hq]
      exact Expansion.zero
    | false =>
      let F : V → Kernel Γ V r := fun j =>
        right i j p q (moment x₀ L p (q ∘ Equiv.swap i j)) -
        left i j p q (moment x₀ L (p ∘ Equiv.swap i j) q)
      have he : moment (Γ:=Γ) (r:=r) x₀ (i::L) p q = ∑ j ∈ L.toFinset, F j := by
        funext γ x y
        rw [empty_step x₀ p q γ x y hL hi hp]
        simp only [Finset.sum_apply,F,Pi.sub_apply]
      rw [he]
      have hc : L.toFinset.card * (count L.length + count L.length) ≤ count (L.length+1) := by
        rw [List.toFinset_card_of_nodup hL]
        exact count_step _
      refine Expansion.mono (Expansion.sum ?_) hc
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact ((ih p (q ∘ Equiv.swap i j) hL).right_step hi hj' p q).sub
        ((ih (p ∘ Equiv.swap i j) q hL).left_step hi hj' p q)

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Padded
section

/-! Identity slots become fixed points. The independent bank label is
checked in the scalar coefficient, before the Haar label sum. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

open HaarLoops
variable {b c g : ℕ}

def active (idle : Fin c → Bool) := (List.finRange c).filter (fun u => !(idle u))

theorem active_mem (idle : Fin c → Bool) (u : Fin c) :
    u ∈ active idle ↔ idle u = false := by simp [active]

theorem active_length (idle : Fin c → Bool) : (active idle).length ≤ c := by
  simpa only [active,List.length_finRange] using
    List.length_filter_le (fun u => !(idle u)) (List.finRange c)

theorem test_active (a idle : Fin c → Bool) (ν : Equiv.Perm (Fin c))
    (hν : Fixed (active idle) ν) (i o : Labels b c g r) :
    ((∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u)) ∧
      test (active idle) ν (fun u => (a u,o.1 (.inr u)))
        (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))) ↔
      auxMatch ν i o ∧ ∀ u, a u = a (ν u) := by
  have hf (u : Fin c) (hu : idle u = true) : ν u = u :=
    hν u (by simp [active_mem,hu])
  constructor
  · rintro ⟨hid,ht⟩
    constructor
    · intro u
      cases hu : idle u with
      | false =>
        obtain ⟨h,h'⟩ := ht u ((active_mem _ _).mpr hu)
        exact ⟨(Prod.mk.inj h).2,h'⟩
      | true =>
        rw [hf u hu]
        exact ⟨rfl,hid u hu⟩
    intro u
    cases hu : idle u with
    | false => exact (Prod.mk.inj (ht u ((active_mem _ _).mpr hu)).1).1
    | true => rw [hf u hu]
  rintro ⟨hm,ha⟩
  exact ⟨fun u hu => by simpa only [hf u hu] using (hm u).2,
    fun u _ => ⟨Prod.ext (ha u) (hm u).1,(hm u).2⟩⟩

theorem skip_idle (a p q idle : Fin c → Bool) (i o : Labels b c g r) :
    auxKernel a p q idle i o =
      if ∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u) then
        moment () (active idle) p q (fun u => (a u,o.1 (.inr u)))
          (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))
      else 0 := by
  simp only [auxKernel,slot,List.ofFn_eq_map,HaarQuadrature.skip_product,List.mem_finRange,
    true_implies,moment,active]
  split <;> simp

def selected (a : Fin c → Bool) (ν : Equiv.Perm (Fin c)) (w : ℂ) : ℂ :=
  if ∀ u, a u = a (ν u) then w else 0

theorem active_term (a idle : Fin c → Bool) (ν : Equiv.Perm (Fin c))
    (hν : Fixed (active idle) ν) (w : ℂ) (i o : Labels b c g r) :
    (if ∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u) then
      if test (active idle) ν (fun u => (a u,o.1 (.inr u)))
        (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u)) then w else 0 else 0) =
      auxTerm ν (selected a ν w) i o := by
  unfold auxTerm selected
  rw [← ite_and,← ite_and]
  exact if_congr (test_active a idle ν hν i o) rfl rfl

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Kernel
section

/-! Ordered exterior-vacuum kernel supplied to the open Haar diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.ExteriorSeed
open HaarOrder HaarLoops
open scoped Classical
variable {b c g r : ℕ} [NeZero r]

theorem aux_kernel (a p q idle : Fin c → Bool) :
    ∃ j, j ≤ 2^c*c.factorial ∧ ∃ ν : Fin j → Equiv.Perm (Fin c), ∃ w : Fin j → ℂ,
      (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
      ∀ i o : Labels b c g r, auxKernel a p q idle i o = ∑ z, auxTerm (ν z) (w z) i o := by
  have hL : (active idle).Nodup := (List.nodup_finRange c).filter _
  obtain ⟨j,hj,ν,w,hν,hw,hf⟩ :=
    (moment_expansion (Γ:=Bool × Fin g) (r:=r) () p q hL).finite
  refine ⟨j,hj.trans (count_mono (active_length idle)),ν,fun z => selected a (ν z) (w z),?_,?_⟩
  · intro z
    dsimp only [selected]
    split
    · exact hw z
    · simp
  intro i o
  rw [skip_idle,hf]
  by_cases h : ∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u)
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro z _
    have hz := active_term a idle (ν z) (hν z) (w z) i o
    rw [if_pos h] at hz
    exact hz
  rw [if_neg h]
  symm
  apply Finset.sum_eq_zero
  intro z _
  exact (active_term a idle (ν z) (hν z) (w z) i o).symm.trans (if_neg h)

theorem aux_kernel_norm (a p q idle : Fin c → Bool) (i o : Labels b c g r) :
    ‖auxKernel a p q idle i o‖ ≤ ↑(2^c*c.factorial : ℕ) := by
  obtain ⟨j,hj,ν,w,hw,hf⟩ := aux_kernel (b:=b) (g:=g) (r:=r) a p q idle
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  rw [hf]
  calc
    _ ≤ ∑ z, ‖auxTerm (ν z) (w z) i o‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin j, (1:ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold auxTerm
      split
      · exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr)).trans (hw z)
      simp
    _ = (j:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hj

end FourierSchur.ExteriorSeed

end
end

-- Exterior Flow Poly
section

/-! Exterior analogue of the finite sums in HaarPolyWeight and HaarFlowPoly.
Here auxiliary entries are complete group matrices. A product has a count
of exposed data factors in addition to its total degree. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ}
  {I : Type*} [Fintype I]

structure Seed (𝔸 : Type) [Ring 𝔸] [Algebra ℂ 𝔸] (g r : ℕ) where
  data : Bool → 𝔸
  aux : Bool → 𝔸
  num : Numerical g r → 𝔸

variable {Ω : Seed 𝔸 g r}

def Seed.pin (Ω : Seed 𝔸 g r) (X : 𝔸) :=
  ∑ i : Fin g, Ω.num (HaarFlow.projection r i) * X * Ω.num (HaarFlow.projection r i)

/-- The two active auxiliary alphabets count once in degree and never
increase the unpinched data count. -/
inductive Product (Ω : Seed 𝔸 g r) : ℕ → ℕ → 𝔸 → Prop
| empty : Product Ω 0 0 1
| numerical (N : Numerical g r) : Product Ω 0 0 (Ω.num N)
| data (w : Bool) : Product Ω 1 1 (Ω.data w)
| aux (w : Bool) : Product Ω 1 0 (Ω.aux w)
| mul {d u e v : ℕ} {X Y : 𝔸} :
    Product Ω d u X → Product Ω e v Y → Product Ω (d+e) (u+v) (X*Y)
| pinch {d u : ℕ} {X : 𝔸} :
    Product Ω d u X → u ≤ 1 → Product Ω d 0 (Ω.pin X)

structure Formula {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r : ℕ} (Ω : Seed 𝔸 g r) where
  degree : ℕ
  exposed : ℕ
  M : 𝔸
  valid : Product Ω degree exposed M

namespace Formula

def weight (P : Formula Ω) (R : ℝ) : ℝ :=
  R ^ P.degree * (g:ℝ)^P.exposed

def times (P Q : Formula Ω) : Formula Ω :=
  ⟨P.degree+Q.degree,P.exposed+Q.exposed,P.M*Q.M,P.valid.mul Q.valid⟩

theorem times_weight (P Q : Formula Ω) (R : ℝ) :
    (P.times Q).weight R = P.weight R * Q.weight R := by
  simp only [weight,times,pow_add]
  ring

def pin (P : Formula Ω) (h : P.exposed ≤ 1) : Formula Ω :=
  ⟨P.degree,0,Ω.pin P.M,P.valid.pinch h⟩

theorem pin_weight (P : Formula Ω) (h : P.exposed = 1) (R : ℝ) :
    P.weight R = g * (P.pin h.le).weight R := by
  simp [weight,pin,h,mul_comm]

def mass (P : I → Formula Ω) (z : I → ℂ) (R : ℝ) :=
  ∑ i, ‖z i‖ * (P i).weight R

end Formula

structure Poly {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r : ℕ} (Ω : Seed 𝔸 g r) where
  I : Type
  finite : Fintype I
  c : I → ℂ
  term : I → Formula Ω

attribute [instance] Poly.finite

namespace Poly
variable (P Q S : Poly Ω) (R : ℝ)

abbrev atom (p : Formula Ω) : Poly Ω :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => p⟩

abbrev empty (Ω : Seed 𝔸 g r) : Poly Ω :=
  atom ⟨0,0,1,Product.empty⟩

abbrev numerical (Ω : Seed 𝔸 g r) (A : Numerical g r) : Poly Ω :=
  atom ⟨0,0,Ω.num A,.numerical A⟩

abbrev times : Poly Ω where
  I := P.I × Q.I
  finite := inferInstance
  c i := P.c i.1 * Q.c i.2
  term i := (P.term i.1).times (Q.term i.2)

abbrev add (P Q : Poly Ω) : Poly Ω where
  I := P.I ⊕ Q.I
  finite := inferInstance
  c := Sum.elim P.c Q.c
  term := Sum.elim P.term Q.term

abbrev scale (z : ℂ) (P : Poly Ω) : Poly Ω :=
  {P with c := fun i => z * P.c i}

abbrev collect {J : Type} [Fintype J] (F : J → Poly Ω) : Poly Ω where
  I := Σ j, (F j).I
  finite := inferInstance
  c i := (F i.1).c i.2
  term i := (F i.1).term i.2

def mass : ℝ := Formula.mass P.term P.c R

def value (m : ℕ) : 𝔸 :=
  ∑ i, if (P.term i).degree ≤ m then P.c i • (P.term i).M else 0

def Order (d u : ℕ) : Prop := ∀ i, d ≤ (P.term i).degree ∧ (P.term i).exposed = u

abbrev pin (h : P.Order d 1) : Poly Ω :=
  {P with term := fun i => (P.term i).pin (h i).2.le}

theorem atom_order (p : Formula Ω) :
    (atom p).Order p.degree p.exposed := fun _ => ⟨le_rfl,rfl⟩

theorem empty_order : (empty Ω).Order 0 0 := fun _ => ⟨le_rfl,rfl⟩

theorem numerical_order (A : Numerical g r) :
    (numerical Ω A).Order 0 0 := fun _ => ⟨le_rfl,rfl⟩

theorem Order.times {P Q : Poly Ω} (h : P.Order d u) (h' : Q.Order e v) :
    (P.times Q).Order (d+e) (u+v) := by
  intro i
  exact ⟨Nat.add_le_add (h i.1).1 (h' i.2).1,congrArg₂ Nat.add (h i.1).2 (h' i.2).2⟩

theorem Order.scale {P : Poly Ω} (h : P.Order d u) (z : ℂ) :
    (scale z P).Order d u := h

theorem Order.add {P Q : Poly Ω} (h : P.Order d u) (h' : Q.Order d u) :
    (P.add Q).Order d u := by
  rintro (i|i)
  · exact h i
  · exact h' i

theorem Order.collect {J : Type} [Fintype J] {F : J → Poly Ω}
    (h : ∀ j, (F j).Order d u) : (Poly.collect F).Order d u :=
  fun i => h i.1 i.2

theorem Order.weaken {P : Poly Ω} (h : P.Order d u) (he : e ≤ d) :
    P.Order e u := fun i => ⟨he.trans (h i).1,(h i).2⟩

theorem Order.pin {P : Poly Ω} (h : P.Order d 1) :
    (P.pin h).Order d 0 := fun i => ⟨(h i).1,rfl⟩

theorem mass_nonneg (hR : 0 ≤ R) : 0 ≤ P.mass R := by
  unfold mass Formula.mass Formula.weight
  exact sum_nonneg fun _ _ => by positivity

theorem atom_mass (p : Formula Ω) : (atom p).mass R = p.weight R := by
  simp [mass,Formula.mass,atom]

theorem empty_mass : (empty Ω).mass R = 1 := by
  rw [empty,atom_mass]
  simp [Formula.weight]

theorem numerical_mass (A : Numerical g r) : (numerical Ω A).mass R = 1 := by
  rw [numerical,atom_mass]
  simp [Formula.weight]

theorem mass_times : (P.times Q).mass R = P.mass R * Q.mass R := by
  simp only [mass,Formula.mass,times,Fintype.sum_prod_type,norm_mul,Formula.times_weight]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem mass_add : (P.add Q).mass R = P.mass R + Q.mass R := by
  simp only [mass,Formula.mass,add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mass_scale (z : ℂ) : (scale z P).mass R = ‖z‖ * P.mass R := by
  simp only [mass,Formula.mass,scale,norm_mul,mul_sum,mul_assoc]

theorem mass_collect {J : Type} [Fintype J] (F : J → Poly Ω) :
    (collect F).mass R = ∑ j, (F j).mass R := by
  simp only [mass,Formula.mass,collect,Fintype.sum_sigma]

theorem mass_pin (h : P.Order d 1) : P.mass R = g * (P.pin h).mass R := by
  simp only [mass,Formula.mass,pin,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Formula.pin_weight _ (h i).2,mul_left_comm ‖P.c i‖]

theorem value_zero (h : P.Order d u) (hd : m < d) : P.value m = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (not_le.mpr (hd.trans_le (h i).1))

theorem value_atom (p : Formula Ω) :
    (atom p).value m = if p.degree ≤ m then p.M else 0 := by
  simp [atom,value]

theorem value_empty : (empty Ω).value m = 1 := by
  simp [empty,value_atom]

theorem value_add : (P.add Q).value m = P.value m + Q.value m := by
  simp only [value,add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem value_scale (z : ℂ) : (scale z P).value m = z • P.value m := by
  simp only [value,scale,smul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul]

theorem value_times_add :
    ((P.add Q).times S).value m = (P.times S).value m + (Q.times S).value m := by
  simp only [value,times,add,Fintype.sum_prod_type,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem value_times_scale (z : ℂ) :
    ((scale z P).times Q).value m = z • (P.times Q).value m := by
  simp only [value,times,scale,smul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul]

theorem value_times_collect {J : Type} [Fintype J] (F : J → Poly Ω) :
    ((collect F).times P).value m = ∑ j, ((F j).times P).value m := by
  simp only [value,times,collect,Fintype.sum_prod_type,Fintype.sum_sigma]

theorem value_assoc :
    ((P.times Q).times S).value m = (P.times (Q.times S)).value m := by
  simp only [value,times,Formula.times,Fintype.sum_prod_type,add_assoc,mul_assoc]
  rfl

theorem value_left_empty :
    ((empty Ω).times P).value m = P.value m := by
  simp [value,empty,times,Formula.times,atom,Fintype.sum_prod_type]

theorem value_left_numerical (A : Numerical g r) :
    ((numerical Ω A).times P).value m = Ω.num A * P.value m := by
  simp [value,numerical,times,Formula.times,atom,Fintype.sum_prod_type,mul_sum,
    mul_ite]

end Poly
end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Defect
section

/-! Appendix I. (H.4) for exterior products, following HaarFlowDefect and HaarFlowPin. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded projection)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : 𝔸 →ₗ[ℂ] E} {R δ ε M : ℝ}
  {P Q : Poly Ω} {A B : Module.End ℂ E}

def Defect (L : 𝔸 →ₗ[ℂ] E) (m : ℕ) (R : ℝ)
    (P : Poly Ω) (A : Module.End ℂ E) (δ : ℝ) : Prop :=
  ∀ S, ‖A (L (S.value m)) - L ((P.times S).value m)‖ ≤ δ * S.mass R

theorem Defect.mono (h : Defect L m R P A δ) (hR : 0 ≤ R) (he : δ ≤ ε) :
    Defect L m R P A ε := by
  intro S
  exact (h S).trans (mul_le_mul_of_nonneg_right he (S.mass_nonneg R hR))

theorem Defect.add (h : Defect L m R P A δ) (h' : Defect L m R Q B ε) :
    Defect L m R (P.add Q) (A+B) (δ+ε) := by
  intro S
  rw [Poly.value_times_add,map_add,LinearMap.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h S) (h' S))

theorem Defect.scale (h : Defect L m R P A δ) (z : ℂ) :
    Defect L m R (P.scale z) (z • A) (‖z‖ * δ) := by
  intro S
  rw [Poly.value_times_scale,map_smul,LinearMap.smul_apply,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h S) (norm_nonneg _)

/-- First line of (H.4), using ordinary matrix multiplication on the
exact side and the explicit weighted expansion on the other. -/
theorem Defect.mul (h : Defect L m R P A δ) (h' : Defect L m R Q B ε)
    (hA : Bounded M A) (hm : 0 ≤ M) :
    Defect L m R (P.times Q) (A*B) (M*ε + Q.mass R*δ) := by
  intro S
  rw [Poly.value_assoc,Module.End.mul_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A (L ((Q.times S).value m))) _).trans
  rw [← map_sub]
  apply (add_le_add ((hA _).trans (mul_le_mul_of_nonneg_left (h' S) hm)) (h _)).trans
  rw [Poly.mass_times]
  exact le_of_eq (by ring)

/-- The numerical action used in the polynomial calculus is exact and
contractive on the target space. -/
structure NumericalAction (Ω : Seed 𝔸 g r) (L : 𝔸 →ₗ[ℂ] E) where
  act : Numerical g r → Module.End ℂ E
  bound : ∀ N, Bounded 1 (act N)
  exact_action : ∀ N X, act N (L X) = L (Ω.num N * X)

namespace NumericalAction
variable (N : NumericalAction Ω L)

theorem numerical (C : Numerical g r) :
    Defect L m R (Poly.numerical Ω C) (N.act C) 0 := by
  intro S
  rw [Poly.value_left_numerical,N.exact_action,sub_self,norm_zero,zero_mul]

theorem left (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R ((Poly.numerical Ω C).times P) (N.act C*A) δ := by
  simpa only [one_mul,mul_zero,add_zero] using
    (N.numerical C).mul h (N.bound C) zero_le_one

theorem right (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R (P.times (Poly.numerical Ω C)) (A*N.act C) δ := by
  intro S
  rw [Poly.value_assoc,Module.End.mul_apply,N.exact_action,← Poly.value_left_numerical]
  simpa only [Poly.mass_times,Poly.numerical_mass,one_mul] using h ((Poly.numerical Ω C).times S)

end NumericalAction
theorem Poly.value_pin (P S : Poly Ω) (h : P.Order d 1) :
    ((P.pin h).times S).value m =
    ∑ a : Fin g, Ω.num (projection r a) *
      (P.times ((numerical Ω (projection r a)).times S)).value m := by
  simp only [value,times,pin,numerical,atom,Formula.times,Formula.pin,Fintype.sum_prod_type,
    zero_add,one_mul,Fintype.sum_unique,mul_sum,mul_ite,mul_zero,mul_smul_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hi : (P.term i).degree + (S.term j).degree ≤ m
  · simp only [if_pos hi,Seed.pin,sum_mul,smul_sum,mul_assoc]
  · simp [hi]

namespace NumericalAction
variable (N : NumericalAction Ω L)

def pinch (A : Module.End ℂ E) : Module.End ℂ E :=
  ∑ a : Fin g, N.act (projection r a) * (A * N.act (projection r a))

theorem pin (h : Defect L m R P A δ) (hp : P.Order d 1) :
    Defect L m R (P.pin hp) (N.pinch A) (g * δ) := by
  intro S
  rw [pinch,LinearMap.sum_apply,Poly.value_pin,map_sum,← sum_sub_distrib]
  have hh (a : Fin g) := N.left (N.right h (projection r a)) (projection r a)
  have H (a : Fin g) :
      ‖(N.act (projection r a) * (A * N.act (projection r a))) (L (S.value m)) -
        L (Ω.num (projection r a) *
          (P.times ((Poly.numerical Ω (projection r a)).times S)).value m)‖ ≤
        δ * S.mass R := by
    simpa only [Poly.value_left_numerical,Poly.value_assoc] using hh a S
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using sum_le_sum (s:=univ) (fun a _ => H a)

end NumericalAction

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Kernel
section

/-! Haar trace bound for the alternating tensor. The exterior matching family may have an extra factor 2^c. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

abbrev Kernel (b c g r : ℕ) := Labels b c g r → Labels b c g r → ℂ

def Resolution (A : Kernel b c g r) : Prop :=
  ∃ j, j ≤ 2^c*c.factorial ∧ ∃ ν : Fin j → Perm c, ∃ w : Fin j → ℂ,
    (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
    ∀ i o, A i o = ∑ z, auxTerm (ν z) (w z) i o

variable [NeZero g] [NeZero r]

def haarValue (B : Branch b c g r n) (A : Kernel b c g r) (k l : ℕ) : HaarTrace.Op (States k l g r) :=
  raw B.τ B.K B.left B.right (dataKernel k l B.dual B.which B.lo B.hi)
    A

theorem haar_bound (B : Branch b c g r n)
    {A : Kernel b c g r} (hA : Resolution A) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r) :
    ‖haarValue B A k l‖ ≤ (g:ℝ)^(n+1) * r * cost b c * 2^c := by
  obtain ⟨C,hc,hd⟩ := data_kernel (c:=c) hk hl hb B.dual B.which B.lo B.hi
  obtain ⟨j,hj,ν,w,hw,hf⟩ := hA
  have hD : dataKernel (c:=c) (g:=g) (r:=r) k l B.dual B.which B.lo B.hi =
      (fun i o => ∑ π, dataTerm π (C π) i o) := funext fun i => funext (hd i)
  have hF : A =
      (fun i o => ∑ z, auxTerm (ν z) (w z) i o) := funext fun i => funext (hf i)
  rw [haarValue,hD,hF,separate B.τ B.K B.left B.right
    (fun π => dataTerm π (C π)) (fun z => auxTerm (ν z) (w z))]
  calc
    _ ≤ ∑ _π : Perm b, ∑ _z : Fin j, (g:ℝ)^(n+1)*r*(3*b:ℝ)^(3*b) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun π _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      exact term_bound B.left B.right B.left_ok B.right_ok
        (B.syntax_ok.one_loop B.covers) B.syntax_ok B.covers π (ν z) (hc π) (hw z)
    _ = (g:ℝ)^(n+1)*r*(b.factorial*(j:ℝ)*(3*b:ℝ)^(3*b)) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Perm,Fintype.card_perm,Fintype.card_fin]
      ring
    _ ≤ _ := by
      have hj' : (j:ℝ) ≤ (2:ℝ)^c*c.factorial := by exact_mod_cast hj
      refine le_trans (b := (g:ℝ)^(n+1)*r*(b.factorial*((2:ℝ)^c*c.factorial)*(3*b:ℝ)^(3*b))) ?_ ?_
      · gcongr
      unfold cost
      exact le_of_eq (by ring)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Exp
section

/-! The exponential inequality of (H.4) for exterior products. We use the original vector-valued HaarFlow.hybrid on the finite cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded coeff coeff_initial coeff_deriv coeff_nonneg coeff_zero hybrid flow_bound)
namespace Poly
variable (P S : Poly Ω)

noncomputable def powers : ℕ → Poly Ω
  | 0 => empty Ω
  | n+1 => P.times (powers n)

abbrev series (m : ℕ) (t : ℝ) : Poly Ω :=
  collect fun n : Fin (m+1) => scale (coeff t n) (P.powers n)

theorem Order.powers {P : Poly Ω} (h : P.Order 1 0) (n : ℕ) :
    (P.powers n).Order n 0 := by
  induction n with
  | zero => exact empty_order
  | succ n ih => simpa only [Poly.powers,Nat.add_comm 1 n] using h.times ih

theorem Order.series {P : Poly Ω} (h : P.Order 1 0) (m : ℕ) (t : ℝ) :
    (P.series m t).Order 0 0 := by
  apply Order.collect
  exact fun i => ((h.powers i).weaken (Nat.zero_le _)).scale _

theorem mass_powers (R : ℝ) (n : ℕ) : (P.powers n).mass R = P.mass R ^ n := by
  induction n with
  | zero => rw [powers,empty_mass,pow_zero]
  | succ n ih => rw [powers,mass_times,ih,pow_succ']

theorem mass_series (m : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (P.series m t).mass R ≤ Real.exp (t * P.mass R) := by
  rw [series,mass_collect]
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (mul_nonneg ht (P.mass_nonneg R hR)) (m+1))
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mass_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg ht _),
    mass_powers,coeff,mul_pow,div_mul_eq_mul_div]

theorem value_series (t : ℝ) :
    ((P.series m t).times S).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers n).times S).value m := by
  rw [series,value_times_collect,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => value_times_scale _ _ _

theorem value_initial :
    ((P.series m 0).times S).value m = S.value m := by
  rw [value_series,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [coeff_zero,powers,value_left_empty]
  · intro n _ hn
    simp [coeff_initial,hn]

theorem value_end (h : P.Order 1 0) :
    ((P.powers (m+1)).times S).value m = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  have hd := ((h.powers (m+1)) i.1).1
  change ¬ ((P.powers (m+1)).term i.1).degree + (S.term i.2).degree ≤ m
  omega

theorem value_internal_sum {J : Type} [Fintype J] (F : J → Poly Ω) :
    (P.times ((collect F).times S)).value m =
      ∑ j, (P.times ((F j).times S)).value m := by
  simp only [value,times,collect,Fintype.sum_prod_type,Fintype.sum_sigma]
  exact sum_comm

theorem value_internal_scale (Q : Poly Ω) (z : ℂ) :
    (P.times ((scale z Q).times S)).value m = z • (P.times (Q.times S)).value m := by
  simp only [value,times,scale,smul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul,mul_left_comm]

/-- In a derivative the new copy of the generator can be moved through
the finite sum before applying the cutoff. -/
theorem value_insert (t : ℝ) :
    (P.times ((P.series m t).times S)).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers (n+1)).times S).value m := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [series,value_internal_sum]
  apply sum_congr rfl
  intro n _
  rw [value_internal_scale,powers,value_assoc]

end Poly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {A : Module.End ℂ E}

variable {L : 𝔸 →ₗ[ℂ] E} {R δ t : ℝ} {P : Poly Ω}

theorem series_derivative (U : Flow A) (h : P.Order 1 0) (S : Poly Ω) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (L (((P.series m v).times S).value m)))
      (U.U (t-s) (L ((P.times ((P.series m s).times S)).value m) -
        A (L (((P.series m s).times S).value m)))) s := by
  simp only [Poly.value_insert,Poly.value_series,map_sum,map_smul]
  have hh := hybrid U m (fun n => L (((P.powers n).times S).value m))
    (by rw [P.value_end S h,map_zero]) t s
  simpa only [map_sum,map_smul] using hh

/-- The exponential estimate of (H.4). The derivative uses only the
given unitary flow on each fixed vector and the truncated power series. -/
theorem Defect.series (h : Defect L m R P A δ) (U : Flow A) (hp : P.Order 1 0)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    Defect L m R (P.series m t) (U.U t).toLinearEquiv.toLinearMap
      (t * Real.exp (t * P.mass R) * δ) := by
  intro S
  let F (v : ℝ) := U.U (t-v) (L (((P.series m v).times S).value m))
  let G (v : ℝ) := U.U (t-v) (L ((P.times ((P.series m v).times S)).value m) -
      A (L (((P.series m v).times S).value m)))
  have hd (v : ℝ) : HasDerivAt F (G v) v := series_derivative U hp S t v
  have hg (v : ℝ) (hv : v ∈ Set.Ico 0 t) :
      ‖G v‖ ≤ δ * (Real.exp (t * P.mass R) * S.mass R) := by
    unfold G
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev]
    apply (h ((P.series m v).times S)).trans
    rw [Poly.mass_times]
    gcongr
    · exact S.mass_nonneg R hR
    · exact (P.mass_series m hR hv.1).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hv.2.le (P.mass_nonneg R hR)))
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v _ => (hd v).hasDerivWithinAt) hg t (Set.right_mem_Icc.mpr ht)
  have he : F t = L (((P.series m t).times S).value m) := by simp only [F,sub_self,U.zero]
  have hz : F 0 = U.U t (L (S.value m)) := by simp only [F,sub_zero,Poly.value_initial]
  rw [he,hz,norm_sub_rev,sub_zero] at hb
  exact hb.trans_eq (by ring)

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Mass
section

/-! Count Hermitian matrix moments before comparing the finite design with Haar integration. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable [NeZero g] [NeZero r]
omit [NeZero g] in
theorem aux_bound {A : Kernel b c g r} (hA : Resolution A) (i o : Labels b c g r) :
    ‖A i o‖ ≤ (2:ℝ)^c * c.factorial := by
  obtain ⟨j,hj,ν,w,hw,hm⟩ := hA
  rw [hm]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin j, (1:ℝ) := by
      apply sum_le_sum
      intro u _
      unfold auxTerm
      split
      · exact (le_mul_of_one_le_right (norm_nonneg _)
          (one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ r)))).trans (hw u)
      · simp
    _ ≤ _ := by simpa using (show (j:ℝ) ≤ (2:ℝ)^c * c.factorial by exact_mod_cast hj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero g] [NeZero r] in
theorem expanded_error (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    (D D' : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ)
    {δ : ℝ} (hd : ∀ i o, ‖D i o - D' i o‖ ≤ δ)
    (hf : ∀ i o, ‖F i o‖ ≤ (2:ℝ)^c * c.factorial) (hδ : 0 ≤ δ) :
    ‖raw τ K A B D F - raw τ K A B D' F‖ ≤
      ((g*r:ℕ):ℝ)^(2*(b+c)) * ((2:ℝ)^c * c.factorial * δ) := by
  unfold raw
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _o : Labels b c g r, ∑ _i : Labels b c g r, (2:ℝ)^c * c.factorial * δ := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun o _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases h : valid K i o
      · rw [if_pos h,if_pos h,← smul_sub,norm_smul,norm_mul,norm_mul]
        have hq := mul_le_one₀ (edge_bound A ha τ o.1 i.1) (norm_nonneg _)
          (edge_bound B hb τ o.2 i.2)
        exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hq).trans (hf i o))
          (hd i o) (norm_nonneg _) (by positivity)
      · rw [if_neg h,if_neg h,sub_zero,norm_zero]
        positivity
    _ = _ := by
      simp only [sum_const,card_univ,assign_card,nsmul_eq_mul]
      rw [Nat.cast_pow,two_mul,pow_add]
      ring

def finite (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right
    (fun i o => D.moment (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi)
      (lettersOf i) (lettersOf o)) A

theorem finite_error (B : Branch b c g r n) {A : Kernel b c g r} (hA : Resolution A) {D : Design (g*r)}
    (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ) (hb : b ≤ 4*m)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    ‖finite B A D k l - haarValue B A k l‖ ≤ mass (g*r) b c * δ * 2^c := by
  unfold finite haarValue
  have he (i o : Labels b c g r) := D.error hD hb _
    (kernel_bound hk hl B.dual B.which B.lo B.hi) hδ (lettersOf i) (lettersOf o)
  apply (expanded_error B.τ B.K B.left B.right B.left_ok B.right_ok _ _
    A he
    (aux_bound hA) (by positivity)).trans
  unfold mass
  exact le_of_eq (by ring)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Initial
section

/-! The last truncated degree and pinching of one exposed data factor. The initial estimates concern exterior entries, with the normalization of HaarFlow.Initial. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded err err_nonneg)
variable {ρ : ℝ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : 𝔸 →ₗ[ℂ] E} {tr : E →ₗ[ℂ] V}

structure Initial (Ω : Seed 𝔸 g r) (m : ℕ) (ρ : ℝ) (L : 𝔸 →ₗ[ℂ] E)
    (tr : E →ₗ[ℂ] V) : Prop where
  ge : 1 ≤ ρ
  input : ∀ p : Formula Ω, p.degree ≤ m + 1 →
    ‖L p.M‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight ρ
  trace : ∀ p : Formula Ω, p.degree ≤ m →
    ‖tr (L p.M)‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (ρ^2)

namespace Initial

theorem last [NeZero g] (h : Initial Ω m ρ L tr)
    (p q : Formula Ω) (hp : p.degree = 1) (hu : p.exposed ≤ 1)
    (hq : q.degree = m) :
    ‖L (p.M * q.M)‖ ≤ err m g r ρ * q.weight (ρ^2) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h.ge
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne g))
  apply (h.input (p.times q) (by simp [Formula.times,hp,hq,add_comm])).trans
  rw [Formula.times_weight]
  have hw : p.weight ρ ≤ ρ * g := by
    rw [Formula.weight,hp,pow_one]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hg hu).trans_eq (pow_one _)) hρ.le
  have hq' : 0 ≤ q.weight ρ := by unfold Formula.weight; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hq') (Real.sqrt_nonneg _)).trans
  rw [err,Formula.weight,Formula.weight,hq,← pow_mul,mul_comm 2,pow_mul,pow_two]
  exact le_of_eq (by field_simp; ring)

theorem bound (h : Initial Ω m ρ L tr) (P : Poly Ω) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * P.mass (ρ^2) := by
  simp only [Poly.value,Poly.mass,Formula.mass,map_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  by_cases hi : (P.term i).degree ≤ m
  · rw [if_pos hi,map_smul,map_smul,norm_smul,mul_left_comm (2*((g*r:ℕ):ℝ))]
    exact mul_le_mul_of_nonneg_left (h.trace _ hi) (norm_nonneg _)
  · rw [if_neg hi,map_zero,map_zero,norm_zero]
    unfold Formula.weight
    positivity

theorem cutoff [NeZero g] (h : Initial Ω m ρ L tr) (p : Formula Ω)
    (hp : p.degree = 1) (hu : p.exposed ≤ 1) (A : Module.End ℂ E)
    (ha : ∀ X, A (L X) = L (p.M * X)) :
    Defect L m (ρ^2) (Poly.atom p) A (err m g r ρ) := by
  intro S
  rw [ha]
  simp only [Poly.value,Poly.times,Poly.atom,Fintype.sum_prod_type,Fintype.sum_unique,
    one_mul,Formula.times,hp,Poly.mass,Formula.mass,mul_sum,map_sum]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have hn := err_nonneg m g r h.ge
  rcases lt_trichotomy (S.term i).degree m with hi | hi | hi
  · rw [if_pos hi.le,if_pos (by omega : 1 + (S.term i).degree ≤ m),mul_smul_comm,sub_self,norm_zero]
    unfold Formula.weight
    positivity
  · rw [if_pos hi.le,if_neg (by omega : ¬1 + (S.term i).degree ≤ m),map_zero,sub_zero,
      mul_smul_comm,map_smul,norm_smul,mul_left_comm (err m g r ρ)]
    exact mul_le_mul_of_nonneg_left (h.last p _ hp hu hi) (norm_nonneg _)
  · rw [if_neg hi.not_ge,if_neg (by omega : ¬1 + (S.term i).degree ≤ m),mul_zero,sub_self,norm_zero]
    unfold Formula.weight
    positivity

end Initial

variable {R v₀ t δ M : ℝ} {A B C : Module.End ℂ E}
def Approx (Ω : Seed 𝔸 g r) (L : 𝔸 →ₗ[ℂ] E) (m u : ℕ) (R w δ : ℝ)
    (A : Module.End ℂ E) : Prop :=
  ∃ P : Poly Ω, P.Order 1 u ∧ P.mass R ≤ w ∧ Defect L m R P A δ

namespace Approx

theorem mono {w w' δ' : ℝ} (h : Approx Ω L m u R w δ A) (hR : 0 ≤ R)
    (hw : w ≤ w') (hd : δ ≤ δ') :
    Approx Ω L m u R w' δ' A := by
  obtain ⟨P,hp,hP,ha⟩ := h
  exact ⟨P,hp,hP.trans hw,ha.mono hR hd⟩

theorem add {w : ℝ} (ha : Approx Ω L m u R w δ A)
    (hb : Approx Ω L m u R w δ B) :
    Approx Ω L m u R (2*w) (2*δ) (A+B) := by
  obtain ⟨P,hp,hP,hA⟩ := ha
  obtain ⟨Q,hq,hQ,hB⟩ := hb
  rw [two_mul,two_mul]
  exact ⟨_,hp.add hq,(P.mass_add Q R).trans_le (add_le_add hP hQ),hA.add hB⟩

theorem scale {w : ℝ} (h : Approx Ω L m u R w δ A) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Approx Ω L m u R w δ (z • A) := by
  obtain ⟨P,hp,hP,hA⟩ := h
  refine ⟨_,hp.scale z,?_,(hA.scale z).mono hR (mul_le_of_le_one_left hd hz)⟩
  rw [Poly.mass_scale]
  exact (mul_le_of_le_one_left (P.mass_nonneg R hR) hz).trans hP

theorem sandwich {w : ℝ} (h : Approx Ω L m u R w δ A)
    (N : NumericalAction Ω L) (a b : Numerical g r) :
    Approx Ω L m u R w δ (N.act a * A * N.act b) := by
  obtain ⟨P,hp,hP,hA⟩ := h
  refine ⟨_,?_,?_,N.right (N.left hA a) b⟩
  · simpa only [zero_add,add_zero] using
      ((Poly.numerical_order a).times hp).times (Poly.numerical_order b)
  · rwa [Poly.mass_times,Poly.mass_times,Poly.numerical_mass,Poly.numerical_mass,mul_one,one_mul]

theorem pin [NeZero g] (N : NumericalAction Ω L)
    (h : Approx Ω L m 1 R (g*v₀) δ A) :
    Approx Ω L m 0 R v₀ (g*δ) (N.pinch A) := by
  obtain ⟨P,hp,hP,ha⟩ := h
  rw [Poly.mass_pin _ _ hp] at hP
  have hg : (0:ℝ) < g := Nat.cast_pos.mpr (NeZero.pos g)
  exact ⟨_,hp.pin,le_of_mul_le_mul_left hP hg,N.pin ha hp⟩

end Approx

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Initial
section

/-! The exterior amplitude bound multiplies each of the two design estimates by the same explicit factor. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable [NeZero g] [NeZero r] {ι : Type*} [Fintype ι]
theorem mass_bound (B : ι → Branch b c g r n) (A : ι → Kernel b c g r) (hA : ∀ i, Resolution (A i)) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1) :
    ‖∑ i, w i • finite (B i) (A i) D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by
  have hh (i : ι) : ‖finite (B i) (A i) D k l‖ ≤
      ((g:ℝ)^(n+1)*r*cost b c + mass (g*r) b c*δ)*2^c := by
    have h0 := haar_bound (k:=k) (l:=l) (B i) (hA i) hk hl (by omega)
    have h1 := finite_error (k:=k) (l:=l) (B i) (hA i) hD hδ (by omega) hk hl
    rw [add_mul]
    exact two_terms (E:=Op (States k l g r)) h0 h1
  apply (weighted_bound (E:=Op (States k l g r)) (D:=((g:ℝ)^(n+1)*r*cost b c + mass (g*r) b c*δ)*2^c)
    (fun i => finite (B i) (A i) D k l) w hw hi (by unfold cost mass; positivity) hh).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let Y := ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u)
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (NeZero.one_le : 1 ≤ g)
  have hy : 1 ≤ Y := by
    have hgr : (1:ℝ) ≤ ((g*r:ℕ):ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ g*r)
    have h16 : (1:ℝ) ≤ 16*d := by exact_mod_cast (show 1 ≤ 16*d by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hgr
      (one_le_pow₀ h16)) (one_le_pow₀ hg)
  rw [mul_add]
  calc
    _ ≤ Y + Y := by
      apply add_le_add
      · calc
          _ = ((g*r:ℕ):ℝ) * ((2:ℝ)^(4*d)*cost b c) * (g:ℝ)^n := by
            rw [pow_succ,Nat.cast_mul]
            ring
          _ ≤ _ := by
            unfold Y
            have h1 := cost_budget hd hdeg
            have h2 := pow_le_pow_right₀ hg hn
            gcongr
      · rw [← mul_assoc]
        exact hsmall.trans hy
    _ = _ := by unfold Y; ring

theorem mass_trace (B : ι → Branch b c g r n) (A : ι → Kernel b c g r) (hA : ∀ i, Resolution (A i)) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • finite (B i) (A i) D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by
  let M := ∑ i, w i • finite (B i) (A i) D k l
  have h := mass_bound B A hA w hw hi hd hs hb hdeg hn hk hl hD hδ hsmall
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm ψ (M ψ)).trans
  rw [hψ,one_mul]
  apply (M.le_opNorm ψ).trans
  rw [hψ,mul_one]
  exact h

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Conjugate
section

/-! The two conjugations in Appendix I can be performed with the same
single-step defect factor as H.3. The first exponential sees weight v,
the second sees 2v. Only one data factor stays exposed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary
open HaarFlow (Bounded factor flow_bound conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {L : 𝔸 →ₗ[ℂ] E}
   {R M v t δ ε w z : ℝ} {A B C : Module.End ℂ E}

def charge (g : ℕ) (M δ ε : ℝ) := M*(g*δ/2) + 2*ε + 2*g^2*δ

theorem charge_nonneg (g : ℕ) (hM : 0 ≤ M) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    0 ≤ charge g M δ ε := by unfold charge; positivity

theorem twice_charge [NeZero g] (hM : 0 ≤ M) (hd : 0 ≤ δ) :
    charge g M δ (charge g M δ δ) ≤ factor g M * δ := by
  have hg : (1:ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  have h : M*(g/2) + 2*(M*(g/2)+2+2*g^2)+2*g^2 ≤ factor g M := by
    unfold factor
    nlinarith [mul_nonneg hM (Nat.cast_nonneg (α:=ℝ) g)]
  exact (le_of_eq (by unfold charge; ring :
    charge g M δ (charge g M δ δ) = (M*(g/2) + 2*(M*(g/2)+2+2*g^2)+2*g^2)*δ)).trans
    (mul_le_mul_of_nonneg_right h hd)

theorem one_charge [NeZero g] (hM : 0 ≤ M) (hd : 0 ≤ δ) :
    charge g M δ δ ≤ factor g M * δ := by
  refine le_trans ?_ (twice_charge hM hd)
  have h := charge_nonneg g hM hd hd
  unfold charge at *
  linarith [show 0 ≤ M * (g*δ/2) by positivity,show 0 ≤ 2*(g:ℝ)^2*δ by positivity]

theorem exp_two (hs : t*v ≤ 1/8) :
    Real.exp (t*(2*v)) ≤ 2 :=
  (Real.exp_le_exp.mpr (by nlinarith : t*(2*v) ≤ 1/2)).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem charge_bound {p q : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw' : w ≤ 2*g*v)
    (hp : p ≤ 2*v) (hq : q ≤ 2*v) :
    1 * (M*(t*Real.exp (t*q)*(2*(g*δ))) + Real.exp (t*q)*ε) +
      w*Real.exp (t*q)*(t*Real.exp (t*p)*(2*(g*δ))) ≤ charge g M δ ε := by
  have ep := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht)).trans (exp_two hs)
  have eq := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq ht)).trans (exp_two hs)
  rw [one_mul,charge]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hM)
    (mul_le_mul_of_nonneg_right eq he)) ?_
  · calc
      _ ≤ (1/8)*2*(2*(g*δ)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (2*g*v)*2*(t*2*(2*(g*δ))) := by gcongr
      _ = 16*(t*v)*(g^2*δ) := by ring
      _ ≤ 16*(1/8)*(g^2*δ) := by gcongr
      _ = _ := by ring

omit [IsScalarTower ℝ ℂ E] in
theorem conjugate_bound (U : Flow A) (V : Flow B) (hb : Bounded M C)
    (hM : 0 ≤ M) (t : ℝ) : Bounded M (conjugateAct U V C t) := by
  simpa only [one_mul,mul_one] using
    (flow_bound U t).mul (hb.mul (flow_bound V t) hM) zero_le_one

theorem Approx.conjugate (U : Flow A) (V : Flow B)
    (hA : Approx Ω L m 0 R z (2*(g*δ)) A)
    (hB : Approx Ω L m 0 R z (2*(g*δ)) B)
    (hC : Approx Ω L m u R w ε C) (hb : Bounded M C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8)
    (hw : w ≤ 2*g*v) (hz : z ≤ 2*v) :
    Approx Ω L m u R (w*Real.exp (t*(z+z))) (charge g M δ ε) (conjugateAct U V C t) := by
  obtain ⟨P,hp,hP,ha⟩ := hA
  obtain ⟨Q,hq,hQ,ha'⟩ := hB
  obtain ⟨T,hu,hT,hc⟩ := hC
  have hw₀ := (T.mass_nonneg R hR).trans hT
  have hp' := ha.series U hp hR (by positivity) ht
  have hq' := ha'.series V hq hR (by positivity) ht
  have hx := hp'.mul (hc.mul hq' hb hM) (flow_bound U t) zero_le_one
  refine ⟨_,?_,?_,hx.mono hR ?_⟩
  · simpa only [add_zero,zero_add] using (hp.series m t).times (hu.times (hq.series m t))
  · rw [Poly.mass_times,Poly.mass_times,mul_add,Real.exp_add,mul_left_comm w]
    have h₁ := (P.mass_series m hR ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hP ht))
    have h₂ := (Q.mass_series m hR ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ ht))
    exact mul_le_mul h₁ (mul_le_mul hT h₂ ((Q.series m t).mass_nonneg R hR) hw₀)
      (mul_nonneg (T.mass_nonneg R hR) ((Q.series m t).mass_nonneg R hR)) (Real.exp_pos _).le
  · rw [Poly.mass_times]
    refine le_trans ?_ (charge_bound hM hv ht hs ht' hd he hw (hP.trans hz) (hQ.trans hz))
    have h₂ := Q.mass_series m hR ht
    have h₀ := (Q.series m t).mass_nonneg R hR
    gcongr

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Seed
section

/-! Retained coherent design seeds with exterior contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
def seedValue (B : Branch b c g r n) (A : Kernel b c g r) (U : Group (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right (fun i o => ordered (fun j =>
    conjugateBlock U (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi j)
      (lettersOf i j) (lettersOf o j))) A

theorem seed_sum (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (k l : ℕ) :
    finite B A D k l =
      ∑ z, (D.p z:ℂ) • seedValue B A (D.U z) k l := by
  unfold finite seedValue raw Design.moment
  conv_rhs =>
    simp only [smul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro o _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : valid B.K i o
  · simp only [if_pos h,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  · simp [h]
theorem seed_expectation (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (ψ : States k l g r) :
    inner ℂ ψ (finite B A D k l ψ) = ∑ z,
      inner ℂ (retained D ψ z) (seedValue B A (D.U z) k l (retained D ψ z)) := by
  rw [seed_sum B A]
  simp only [_root_.sum_apply,inner_sum,_root_.smul_apply]
  exact sum_congr rfl fun z _ => (seed_pair (H:=States k l g r) (seedValue B A (D.U z) k l) _ (D.nonneg z) ψ).symm

/-- Expanded initial trace for any collection of permitted set assignments.
Each branch uses the same coherent seed. -/
theorem retained_trace_of_mass [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (A : ↥S → Kernel b c g r) (hA : ∀ i, Resolution (A i))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, seedValue (B i) (A i) (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by
  have h := mass_trace B A hA (fun _ => 1) (by simp) (subset_count hdeg S)
    hd hs hb hdeg hn hk hl hD hδ hsmall ψ hψ
  simp only [one_smul,_root_.sum_apply,inner_sum,seed_expectation] at h
  simp only [_root_.sum_apply,inner_sum]
  rw [sum_comm]
  exact h

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Step
section

/-! Applying (H.4) to ΠT' and K' in the order supplied by the exact
solution. We keep separate time signs for positive and negative pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary HaarLoops
open HaarFlow (Bounded factor conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {L : 𝔸 →ₗ[ℂ] E}
   {R M v t δ : ℝ} {X C : Module.End ℂ E}

def growth (v t : ℝ) := v * Real.exp (6*t*v)

theorem growth_ge (hv : 0 ≤ v) (ht : 0 ≤ t) : v ≤ growth v t :=
  le_mul_of_one_le_right hv (Real.one_le_exp_iff.mpr (by positivity))

variable [NeZero g]

theorem group_ge (g : ℕ) [NeZero g] : (1:ℝ) ≤ g :=
  by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)

theorem step (N : NumericalAction Ω L)
    (hX : Approx Ω L m 1 R (g*v) δ X)
    (hC : Approx Ω L m 0 R v δ C)
    (bx : Bounded M X) (bc : Bounded M C)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (Up : Flow (z • N.pinch X)) (Vp : Flow ((-z) • N.pinch X))
    (Uk : Flow ((-z) • (N.pinch X + C))) (Vk : Flow (z • (N.pinch X + C)))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8) :
    Approx Ω L m 1 R (g*growth v t) (factor g M*δ)
      (conjugateAct Uk Vk (conjugateAct Up Vp X t) t) ∧
    Approx Ω L m 0 R (growth v t) (factor g M*δ) (conjugateAct Uk Vk C t) := by
  have hg := group_ge g
  have hdg : δ ≤ g*δ := le_mul_of_one_le_left hd hg
  have hdg' : 0 ≤ g*δ := hd.trans hdg
  have hn : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hp₀ := hX.pin N
  have hp := hp₀.mono hR le_rfl (le_mul_of_one_le_left hdg' (by norm_num : (1:ℝ) ≤ 2))
  have hk := hp₀.add (hC.mono hR le_rfl hdg)
  have hu := hk.scale hn hR (by positivity)
  have hw := hk.scale hz hR (by positivity)
  have hv' : v ≤ 2*v := by linarith
  have hv'' : v ≤ g*v := le_mul_of_one_le_left hv hg
  have hx : g*v ≤ 2*g*v := by nlinarith
  have hl := Approx.conjugate Up Vp (hp.scale hz hR (by positivity)) (hp.scale hn hR (by positivity))
    hX bx hR hM hv hd hd ht hs ht' hx hv'
  have he : g*v*Real.exp (t*(v+v)) ≤ 2*g*v := by
    rw [← two_mul v]
    exact (mul_le_mul_of_nonneg_left (exp_two hs) (by positivity : 0 ≤ (g:ℝ)*v)).trans_eq (by ring)
  have h₂ := Approx.conjugate Uk Vk hu hw hl (conjugate_bound Up Vp bx hM t)
    hR hM hv hd (charge_nonneg g hM hd hd) ht hs ht' he le_rfl
  have h₁ := Approx.conjugate Uk Vk hu hw hC bc
    hR hM hv hd hd ht hs ht' (hv''.trans hx) le_rfl
  constructor
  · refine h₂.mono hR ?_ (twice_charge hM hd)
    rw [mul_assoc,← Real.exp_add,growth]
    exact le_of_eq (by rw [show t*(v+v)+t*(2*v+2*v)=6*t*v by ring]; ring)
  · exact h₁.mono hR (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith : t*(2*v+2*v) ≤ 6*t*v)) hv) (one_charge hM hd)

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Closed
section

/-! Closing the exterior trace with unrestricted set pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable (P : Closed b c g r n)

/-- Every set block of a genuine exterior entry can be nonzero. -/
def allows (z : Sets b c) : Prop :=
  ∀ j, P.idle j = true → (z (.inr j)).1 = (z (.inr j)).2

def choices : Finset (Sets b c) := univ.filter (fun z => allows P z ∧ P.linked z)

def flag (x : Fin 2) := decide (x = 1)

def kernel (z : Sets b c) : Kernel b c g r :=
  ExteriorSeed.auxKernel P.array (fun j => flag (z (.inr j)).1)
    (fun j => flag (z (.inr j)).2) P.idle

def expanded (U : Group (g*r)) (k l : ℕ) : Op (States k l g r) :=
  ∑ z : Sets b c, if allows P z then
    ∑ o, ∑ i, if valid P.K i o then
      (P.numericalWeight z i o * kernel P z i o) •
        P.dataProduct U z k l i o else 0
    else 0

theorem expanded_eq (U : Group (g*r)) (k l : ℕ) :
    expanded P U k l = ∑ z : ↥(choices P), seedValue (P.branch z.val) (kernel P z.val) U k l := by
  rw [sum_coe_sort (choices P) (fun z => seedValue (P.branch z) (kernel P z) U k l)]
  unfold expanded choices
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases ha : allows P z
  · rw [if_pos ha]
    by_cases h : P.linked z
    · rw [if_pos ⟨ha,h⟩]
      simp_rw [P.linked_weight h]
      rfl
    · rw [if_neg (fun hh => h hh.2)]
      simp [P.disconnected_weight h]
  · rw [if_neg ha,if_neg (fun hh => ha hh.1)]

/-- (H.1) in the cyclic index expansion of the initial trace. The
Lemmas 7.3 and H.1 hypotheses are numerical except for the balanced design
test. The products and their pinch structure are recorded in P. -/
theorem estimate_of_mass [NeZero g] [NeZero r]
    (hA : ∀ z, Resolution (kernel P z))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (expanded P (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by
  simp_rw [expanded_eq P]
  exact retained_trace_of_mass (choices P) (fun z => P.branch z.val) (fun z => kernel P z.val) (fun z => hA z.val)
    hd hs hb hdeg hn
    hk hl hD hδ hsmall ψ hψ

variable (Q : Closed b c g r n) (U : Group (g*r)) (ψ : States k l g r)

theorem expanded_move :
    expanded Q 1 k l (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (expanded Q U k l ψ) := by
  simp only [expanded,_root_.sum_apply,map_sum]
  apply sum_congr rfl
  intro z _
  split
  · simp only [_root_.sum_apply,map_sum]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro i _
    split
    · simp only [_root_.smul_apply,Q.data_move,map_smul]
    · simp
  · simp

open Assignment
section
variable (k l : ℕ) (U : Group (g*r))

def permits (w : Assignment b c g r) := allows Q (sets w) ∧ valid Q.K (lab w.1) (lab w.2)

def summand (w : Assignment b c g r) : Op (States k l g r) :=
  if permits Q w then
    (Q.numericalWeight (sets w) (lab w.1) (lab w.2) *
      kernel Q (sets w) (lab w.1) (lab w.2)) •
    Q.dataProduct U (sets w) k l (lab w.1) (lab w.2)
  else 0

theorem sum_assignments : expanded Q U k l = ∑ w, summand Q k l U w := by
  rw [← Equiv.sum_comp (Assignment.split b c g r).symm (summand Q k l U),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [Fintype.sum_prod_type]
  by_cases h : allows Q z
  · rw [if_pos h]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro i _
    let w := (Assignment.split b c g r).symm (z,o,i)
    have hw : permits Q w ↔ valid Q.K i o := and_iff_right h
    by_cases hv : valid Q.K i o
    · rw [if_pos hv,summand,if_pos (hw.mpr hv)]
      rfl
    · rw [if_neg hv,summand,if_neg (mt hw.mp hv)]
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun o _ => sum_eq_zero fun i _ => ?_
    rw [summand,if_neg (fun hw => h hw.1)]

end

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Unitary
section

/-! Use a concrete unitary exponential as the flow in the truncation
estimates. No power series acts on an unbounded generator here. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary NormedSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable (H : Op E)

theorem phase_add (s t : ℝ) : phase H (s+t) = phase H s * phase H t := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,add_smul,
    exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]

theorem phase_unitary (hH : IsSelfAdjoint H) (t : ℝ) : phase H t ∈ unitary (Op E) := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star H = H at hH
  simp [skewAdjoint.mem_iff,star_smul,hH]

def rotation (hH : IsSelfAdjoint H) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := fun x => phase H t x
  invFun := fun x => phase H (-t) x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := DFunLike.congr_fun (phase_cancel H t) x
  right_inv x := by
    have h := phase_cancel H (-t)
    rw [neg_neg] at h
    exact DFunLike.congr_fun h x
  norm_map' := ContinuousLinearMap.norm_map_of_mem_unitary (phase_unitary H hH t)

def flow (hH : IsSelfAdjoint H) (a : ℝ) :
    Flow ((a * Complex.I : ℂ) • H.toLinearMap) where
  U t := rotation H hH (t*a)
  zero x := by change phase H (0*a) x = x; simp [phase]
  add s t x := by
    change phase H ((s+t)*a) x = phase H (s*a) (phase H (t*a) x)
    rw [add_mul,phase_add]
    rfl
  deriv x t := by
    let B := (a * Complex.I : ℂ) • H
    have he : (fun s : ℝ => phase H (s*a)) = fun s : ℝ => exp (s • B) := by
      funext s
      rw [phase,Complex.ofReal_mul,mul_assoc,mul_smul,Complex.coe_smul]
    let ev := ((ContinuousLinearMap.apply ℂ E x : (Op E) →L[ℂ] E).restrictScalars ℝ)
    have h := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const B t)
    change HasDerivAt (fun s : ℝ => exp (s • B) x) (exp (t • B) (B x)) t at h
    change HasDerivAt (fun s : ℝ => phase H (s*a) x) (phase H (t*a) (B x)) t
    simp only [← congrFun he] at h
    exact h
  commute t x := by
    let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
    have he : Commute ((a*Complex.I : ℂ) • H) (phase H (t*a)) :=
      (((Commute.refl H).smul_left _).smul_right _).exp_right
    exact DFunLike.congr_fun he.eq x

theorem conjugate_flow (hH : IsSelfAdjoint H) (a t : ℝ) (X : Op E) :
    HaarFlow.conjugateAct (flow H hH a) (flow H hH (-a)) X.toLinearMap t =
      (evolve H (t*a) X).toLinearMap := by
  ext x
  change phase H (t*a) (X (phase H (t * -a) x)) = phase H (t*a) (X (phase H (-(t*a)) x))
  rw [mul_neg]

end FourierSchur.ExteriorFlow

end
end
