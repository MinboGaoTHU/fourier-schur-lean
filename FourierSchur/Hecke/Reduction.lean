import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import FourierSchur.Hecke.Algebra
import FourierSchur.Foundations.GateBounds
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Hecke Reduction
section

/-! Type A Hecke normal forms. The parameter c specializes to t − t⁻¹.
The argument simultaneously tracks a word in permutations and in the algebra.
A quadratic shortening gives a linear combination of two shorter words. -/

set_option autoImplicit false

noncomputable section
namespace FourierSchur.HeckeReduction
open Equiv FourierSchur.Orthogonality.TypeA

structure Relations {K B : Type} [Field K] [Ring B] [Algebra K B]
    (n : ℕ) (c : K) (s : ℕ → B) : Prop where
  quad : ∀ i, i+1 < n → s i * s i = c • s i + 1
  far : ∀ i j, i+1 < j → j+1 < n → s j * s i = s i * s j
  braid : ∀ i, i+2 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)
  outside : ∀ i, n ≤ i+1 → s i = 1

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
variable {n t i j : ℕ} {c : K} {s : ℕ → B}

theorem move_after (r : Relations n c s) (h : i < j) (hj : j + 1 < n) :
    s j * move s t i = move s t i * s j := by
  induction i with
  | zero => simp [move]
  | succ i ih =>
    by_cases ht : t ≤ i
    · rw [move_succ _ ht, ← mul_assoc, r.far i j h hj, mul_assoc, ih (by omega), mul_assoc]
    · simp [move,ht]

theorem move_before (r : Relations n c s) (ht : t ≤ j) (h : j + 1 < i) (hi : i < n) :
    s j * move s t i = move s t i * s (j+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : j + 1 = i
    · subst i
      rw [move_succ _ (show t ≤ j+1 by omega), move_succ _ ht,
        ← mul_assoc, ← mul_assoc, r.braid _ hi, mul_assoc, move_after (i := j) (j := j+1) r (by omega) hi]
      simp only [mul_assoc]
    · rw [move_succ _ (show t ≤ i by omega), ← mul_assoc, ← r.far j i (by omega) hi,
        mul_assoc, ih (by omega) (by omega), mul_assoc]

def path (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if t ≤ i then i :: path t i else []

theorem path_length (t i : ℕ) : (path t i).length = i - t := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    by_cases h : t ≤ i <;> simp [path, h, ih] <;> omega

theorem path_allowed (t : ℕ) (hi : i < n) : Allowed n t (path t i) := by
  induction i with
  | zero => simp [path,Allowed]
  | succ i ih =>
    by_cases h : t ≤ i
    · rw [path, if_pos h, allowed_cons]
      exact ⟨⟨h,hi⟩,ih (by omega)⟩
    · simp [path, h, Allowed]

theorem eval_path {M : Type} [Monoid M] (a : ℕ → M) (t i : ℕ) :
    eval a (path t i) = move a t i := by
  induction i with
  | zero => simp [eval, path, move]
  | succ i ih =>
    by_cases h : t ≤ i
    · rw [path, if_pos h, eval_cons, ih, move_succ _ h]
    · simp [path, move, eval, h]

theorem eval_append {M : Type} [Monoid M] (a : ℕ → M) (u v : List ℕ) :
    eval a (u ++ v) = eval a u * eval a v := by
  simp [eval]

theorem path_append_allowed (hi : i < n) {v : List ℕ} (hv : Allowed n (t+1) v) :
    Allowed n t (path t i ++ v) := by
  intro k hk
  rcases List.mem_append.mp hk with h|h
  · exact path_allowed t hi _ h
  · have := hv _ h
    omega

/-- Split off the image of the lowest active index without changing the length. -/
def Split (n t : ℕ) (s : ℕ → B) (w : List ℕ) : Prop :=
  ∃ i v, t ≤ i ∧ i < n ∧ Allowed n (t+1) v ∧
    w.length = (i-t) + v.length ∧
    eval (adjacent n) w = move (adjacent n) t i * eval (adjacent n) v ∧
    eval s w = move s t i * eval s v

/-- The quadratic branch of the reduction retains both linear-combination terms.
The second term also has the original permutation. -/
def Shorter (n t : ℕ) (c : K) (s : ℕ → B) (w : List ℕ) : Prop :=
  ∃ u v, Allowed n t u ∧ Allowed n t v ∧ u.length < w.length ∧ v.length < w.length ∧
    eval (adjacent n) w = eval (adjacent n) v ∧
    eval s w = c • eval s u + eval s v

theorem factor_or_shorten (r : Relations n c s) (ht : t < n)
    (w : List ℕ) (hw : Allowed n t w) : Split n t s w ∨ Shorter n t c s w := by
  induction w with
  | nil =>
    left
    refine ⟨t, [], le_rfl, ht, by simp [Allowed], by simp, ?_, ?_⟩ <;>
      rw [move_same, one_mul]
  | cons j w ih =>
    obtain ⟨⟨hj,hjn⟩,hw⟩ := allowed_cons.mp hw
    rcases ih hw with ⟨i,v,hit,hin,hv,hl,ep,es⟩ | ⟨u,v,hu,hv,hul,hvl,ep,es⟩
    · by_cases h : j = i
      · subst j
        left
        refine ⟨i+1, v, by omega, hjn, hv, by simp; omega, ?_, ?_⟩
        · rw [eval_cons, ep, move_succ _ hit, mul_assoc]
        · rw [eval_cons, es, move_succ _ hit, mul_assoc]
      by_cases h' : j+1 = i
      · subst i
        right
        refine ⟨w, path t j ++ v, hw, path_append_allowed (by omega) hv, by simp,
          by rw [List.length_append, path_length, List.length_cons]; omega, ?_, ?_⟩
        · rw [eval_cons, ep, move_succ _ hj, ← mul_assoc, ← mul_assoc,
            (adjacent_relations n).inv j hjn, one_mul, eval_append, eval_path]
        · rw [eval_cons, es, move_succ _ hj, ← mul_assoc, ← mul_assoc,
            r.quad j hjn, add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc,
            eval_append, eval_path, mul_assoc]
      by_cases h'' : i < j
      · left
        refine ⟨i,j::v,hit,hin,allowed_cons.mpr ⟨⟨by omega,hjn⟩,hv⟩,
          by simp; omega,?_,?_⟩
        · rw [eval_cons, ep, ← mul_assoc,
            Orthogonality.TypeA.move_after (adjacent_relations n) h'' hjn,
            eval_cons, mul_assoc]
        · rw [eval_cons, es, ← mul_assoc, move_after r h'' hjn, eval_cons, mul_assoc]
      · left
        refine ⟨i,(j+1)::v,hit,hin,
          allowed_cons.mpr ⟨⟨by omega,by omega⟩,hv⟩,by simp; omega,?_,?_⟩
        · rw [eval_cons, ep, ← mul_assoc,
            Orthogonality.TypeA.move_before (adjacent_relations n) hj (by omega) hin,
            eval_cons, mul_assoc]
        · rw [eval_cons, es, ← mul_assoc, move_before r hj (by omega) hin, eval_cons, mul_assoc]
    · right
      refine ⟨j::u, j::v, allowed_cons.mpr ⟨⟨hj,hjn⟩,hu⟩, allowed_cons.mpr ⟨⟨hj,hjn⟩,hv⟩,
        by simpa, by simpa, ?_, ?_⟩
      · rw [eval_cons, eval_cons, ep]
      · rw [eval_cons, eval_cons, eval_cons, es, mul_add, mul_smul_comm]

def Reduced (n t : ℕ) (w : List ℕ) : Prop :=
  Allowed n t w ∧ ∀ v, Allowed n t v → eval (adjacent n) w = eval (adjacent n) v →
    w.length ≤ v.length

theorem exists_reduced {g : Perm (Fin n)}
    (h : ∃ w, Allowed n t w ∧ eval (adjacent n) w = g) :
    ∃ w, Reduced n t w ∧ eval (adjacent n) w = g := by
  classical
  have he : ∃ l, ∃ w, Allowed n t w ∧ eval (adjacent n) w = g ∧ w.length = l :=
    let ⟨w,hw,ew⟩ := h
    ⟨w.length,w,hw,ew,rfl⟩
  obtain ⟨w,hw,ew,hl⟩ := Nat.find_spec he
  refine ⟨w,⟨hw,?_⟩,ew⟩
  intro v hv ev
  rw [hl]
  exact Nat.find_min' he ⟨v,hv,ev.symm.trans ew,rfl⟩

def word (g : Perm (Fin n)) : List ℕ :=
  (exists_reduced (generates g)).choose

theorem word_spec (g : Perm (Fin n)) :
    Reduced n 0 (word g) ∧ eval (adjacent n) (word g) = g :=
  (exists_reduced (generates g)).choose_spec

theorem split_reduced (r : Relations n c s) (ht : t < n) {w : List ℕ}
    (hw : Reduced n t w) :
    ∃ i v, t ≤ i ∧ i < n ∧ Reduced n (t+1) v ∧
      w.length = (i-t) + v.length ∧
      eval (adjacent n) w = move (adjacent n) t i * eval (adjacent n) v ∧
      eval s w = move s t i * eval s v := by
  rcases factor_or_shorten r ht w hw.1 with
      ⟨i,v,hit,hin,hv,hl,ep,es⟩ | ⟨_,v,_,hv,_,hl,ep,_⟩
  · refine ⟨i,v,hit,hin,⟨hv,?_⟩,hl,ep,es⟩
    intro u hu e
    have h := hw.2 _ (path_append_allowed hin hu) (by rw [ep, eval_append, eval_path, e])
    rw [List.length_append, path_length] at h
    omega
  · exact False.elim (not_lt.mpr (hw.2 v hv ep) hl)

theorem moves_unique (ht : t < n) {v w : List ℕ} (hit : t ≤ i) (hin : i < n)
    (hjt : t ≤ j) (hjn : j < n) (hv : Allowed n (t+1) v) (hw : Allowed n (t+1) w)
    (he : move (adjacent n) t i * eval (adjacent n) v =
      move (adjacent n) t j * eval (adjacent n) w) :
    i = j ∧ eval (adjacent n) v = eval (adjacent n) w := by
  have h := DFunLike.congr_fun he ⟨t,ht⟩
  rw [Perm.mul_apply, Perm.mul_apply, eval_fixes hv ht, eval_fixes hw ht,
    move_value hit hin, move_value hjt hjn] at h
  have hij : i = j := congrArg Fin.val h
  subst j
  exact ⟨rfl,mul_left_cancel he⟩

theorem empty_tail {w : List ℕ} (hw : Allowed n t w) (ht : ¬t < n) : w = [] := by
  cases w with
  | nil => rfl
  | cons j w =>
    have h := (allowed_cons.mp hw).1
    omega

/-- Independence of the chosen reduced expression (Matsumoto's property). -/
theorem reduced_unique {t : ℕ} (r : Relations n c s) {w v : List ℕ} (hw : Reduced n t w)
    (hv : Reduced n t v) (he : eval (adjacent n) w = eval (adjacent n) v) :
    eval s w = eval s v := by
  by_cases ht : t < n
  · obtain ⟨i,w',hit,hin,hw',_,ep,es⟩ := split_reduced r ht hw
    obtain ⟨j,v',hjt,hjn,hv',_,ep',es'⟩ := split_reduced r ht hv
    rw [ep,ep'] at he
    obtain ⟨rfl,he'⟩ := moves_unique ht hit hin hjt hjn hw'.1 hv'.1 he
    rw [es,es',reduced_unique r hw' hv' he']
  · rw [empty_tail hw.1 ht, empty_tail hv.1 ht]
termination_by n-t
decreasing_by omega

/-- Every nonreduced word admits a quadratic reduction after braid moves. -/
theorem reduced_or_shorter {t : ℕ} (r : Relations n c s) (w : List ℕ) (hw : Allowed n t w) :
    Reduced n t w ∨ Shorter n t c s w := by
  by_cases ht : t < n
  · rcases factor_or_shorten r ht w hw with ⟨i,v,hit,hin,hv,hl,ep,es⟩ | h
    · rcases reduced_or_shorter r v hv with hr | ⟨a,b,ha,hb,ha',hb',e,e'⟩
      · left
        refine ⟨hw,?_⟩
        intro u hu he
        obtain ⟨z,hz,ez⟩ := exists_reduced (g := eval (adjacent n) w) ⟨w,hw,rfl⟩
        have hzu := hz.2 u hu (ez.trans he)
        obtain ⟨j,y,hjt,hjn,hy,hl',ep',_⟩ := split_reduced r ht hz
        rw [ep', ep] at ez
        obtain ⟨rfl,he'⟩ := moves_unique ht hjt hjn hit hin hy.1 hv ez
        have hy' := hr.2 _ hy.1 he'.symm
        omega
      · right
        refine ⟨path t i ++ a,path t i ++ b,path_append_allowed hin ha,path_append_allowed hin hb,
          by rw [List.length_append,path_length]; omega,
          by rw [List.length_append,path_length]; omega,?_,?_⟩
        · rw [ep,e,eval_append,eval_path]
        · rw [es,e',eval_append,eval_append,eval_path,mul_add,mul_smul_comm]
    · exact Or.inr h
  · left
    exact ⟨hw, fun _ _ _ => by rw [empty_tail hw ht]; simp⟩
termination_by n-t
decreasing_by omega

theorem eval_mem_span (r : Relations n c s) (w : List ℕ) (hw : Allowed n 0 w) :
    eval s w ∈ Submodule.span K
      (Set.range (fun g : Perm (Fin n) => eval s (word g))) := by
  rcases reduced_or_shorter r w hw with h | ⟨u,v,hu,hv,_,_,_,he⟩
  · exact Submodule.subset_span ⟨eval (adjacent n) w,
      reduced_unique r (word_spec _).1 h (word_spec _).2⟩
  · rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (eval_mem_span r u hu))
      (eval_mem_span r v hv)
termination_by w.length
decreasing_by all_goals omega

def products (n : ℕ) (s : ℕ → B) : Submonoid B where
  carrier b := ∃ w, Allowed n 0 w ∧ eval s w = b
  one_mem' := ⟨[], by simp [Allowed], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u ++ v,?_,eval_append _ _ _⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hu i) (hv i)

theorem closure_le_products (r : Relations n c s) :
    Submonoid.closure (Set.range s) ≤ products n s := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : i+1 < n
  · exact ⟨[i],by simp [Allowed,h],by simp [eval]⟩
  · rw [r.outside _ (by omega)]
    exact (products n s).one_mem

theorem eval_mem_adjoin (K : Type) [Field K] [Algebra K B] (s : ℕ → B) (w : List ℕ) :
    eval s w ∈ Algebra.adjoin K (Set.range s) := by
  induction w with
  | nil => exact (Algebra.adjoin K (Set.range s)).one_mem
  | cons i w ih =>
    rw [eval_cons]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) ih

/-- The algebra is spanned by one reduced product per permutation. -/
theorem adjoin_eq_span (r : Relations n c s) :
    (Algebra.adjoin K (Set.range s)).toSubmodule =
      Submodule.span K (Set.range (fun g : Perm (Fin n) => eval s (word g))) := by
  apply le_antisymm
  · rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro b hb
    obtain ⟨w,hw,rfl⟩ := closure_le_products r hb
    exact eval_mem_span r w hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact eval_mem_adjoin _ _ _

theorem finite_adjoin (r : Relations n c s) :
    Module.Finite K (Algebra.adjoin K (Set.range s)) := by
  change Module.Finite K (Algebra.adjoin K (Set.range s)).toSubmodule
  rw [adjoin_eq_span r]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

theorem finrank_adjoin_le (r : Relations n c s) :
    Module.finrank K (Algebra.adjoin K (Set.range s)) ≤ n.factorial := by
  change Module.finrank K (Algebra.adjoin K (Set.range s)).toSubmodule ≤ _
  rw [adjoin_eq_span r]
  have h := finrank_range_le_card (R := K) (fun g : Perm (Fin n) => eval s (word g))
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact h

variable {C : Type} [Ring C] [Algebra K C] {u : ℕ → C}

theorem paired (r : Relations n c s) (r' : Relations n c u) :
    Relations n c (fun i => (s i,u i)) := by
  constructor
  · intro i hi
    exact Prod.ext (r.quad i hi) (r'.quad i hi)
  · intro i j hij hj
    exact Prod.ext (r.far i j hij hj) (r'.far i j hij hj)
  · intro i hi
    exact Prod.ext (r.braid i hi) (r'.braid i hi)
  · intro i hi
    exact Prod.ext (r.outside i hi) (r'.outside i hi)

/-- If one model attains the dimension bound, every other family satisfying the same
relations receives a unique representation of the model. Apply the dimension bound
to the simultaneous image in the product algebra. Its first projection is onto and
hence bijective. The second projection then gives the desired morphism. -/
theorem lift_existsUnique (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (r' : Relations n c u) :
    ∃! f : B →ₐ[K] C, ∀ i, f (s i) = u i := by
  let D := Algebra.adjoin K (Set.range (fun i => (s i,u i)))
  let _ : Module.Finite K D := finite_adjoin (paired r r')
  let x := fun i => (⟨(s i,u i), Algebra.subset_adjoin (Set.mem_range_self i)⟩ : D)
  let p : D →ₐ[K] B := (AlgHom.fst K B C).comp D.val
  let q : D →ₐ[K] C := (AlgHom.snd K B C).comp D.val
  have hs : Function.Surjective p := by
    have h : Algebra.adjoin K (Set.range s) ≤ p.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨x i,rfl⟩
    rw [htop] at h
    intro b
    exact h (show b ∈ (⊤ : Subalgebra K B) from trivial)
  have hsl : Function.Surjective p.toLinearMap := hs
  let _ : Module.Finite K B := Module.Finite.of_surjective p.toLinearMap hsl
  have he : Module.finrank K D = Module.finrank K B := by
    exact le_antisymm ((finrank_adjoin_le (paired r r')).trans_eq hdim.symm)
      (LinearMap.finrank_le_finrank_of_surjective hsl)
  have hp : Function.Bijective p :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hsl,hs⟩
  let e := AlgEquiv.ofBijective p hp
  let f : B →ₐ[K] C := q.comp e.symm.toAlgHom
  have hf : ∀ i, f (s i) = u i := by
    intro i
    change q (e.symm (e (x i))) = u i
    rw [e.symm_apply_apply]
    rfl
  refine ⟨f,hf,?_⟩
  intro g hg
  apply AlgHom.ext_of_adjoin_eq_top htop
  rintro _ ⟨i,rfl⟩
  exact (hg i).trans (hf i).symm

theorem reduced_span (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤) :
    Submodule.span K (Set.range (fun g : Perm (Fin n) => eval s (word g))) = ⊤ := by
  rw [← adjoin_eq_span r,htop]
  rfl

theorem reduced_linearIndependent (r : Relations n c s)
    (htop : Algebra.adjoin K (Set.range s) = ⊤) (hdim : Module.finrank K B = n.factorial) :
    LinearIndependent K (fun g : Perm (Fin n) => eval s (word g)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (reduced_span r htop).ge
  rw [Fintype.card_perm, Fintype.card_fin, hdim]

def reducedBasis (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) : Module.Basis (Perm (Fin n)) K B :=
  Module.Basis.mk (reduced_linearIndependent r htop hdim) (reduced_span r htop).ge

theorem reducedBasis_apply (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (g : Perm (Fin n)) :
    reducedBasis r htop hdim g = eval s (word g) := by
  rw [reducedBasis, Module.Basis.coe_mk]

/-- Every reduced expression evaluates to the basis element indexed by its permutation. -/
theorem eval_reduced (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) {w : List ℕ} (hw : Reduced n 0 w) :
    eval s w = reducedBasis r htop hdim (eval (adjacent n) w) := by
  rw [reducedBasis_apply]
  exact reduced_unique r hw (word_spec _).1 (word_spec _).2.symm

/-- Conversion from the factored quadratic relation printed in Appendix D. -/
theorem quadratic_iff {a : K} (ha : a ≠ 0) (x : B) :
    (x - algebraMap K B a) * (x + algebraMap K B a⁻¹) = 0 ↔
    x*x = (a-a⁻¹) • x + 1 := by
  rw [sub_mul, mul_add, mul_add, ← map_mul, mul_inv_cancel₀ ha, map_one,
    ← Algebra.commutes a⁻¹ x, sub_smul, Algebra.smul_def, Algebra.smul_def]
  rw [sub_eq_zero]
  constructor
  · intro h
    rw [eq_sub_of_add_eq h]
    abel
  · intro h
    rw [h]
    abel

theorem map_eval (f : B →ₐ[K] C) (hf : ∀ i, f (s i) = u i) (w : List ℕ) :
    f (eval s w) = eval u w := by
  induction w with
  | nil => exact map_one f
  | cons j w ih => rw [eval_cons, eval_cons, map_mul, hf, ih]

/-- Any two full models are uniquely isomorphic by matching their generators. -/
theorem full_models_equivalent (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (r' : Relations n c u)
    (htop' : Algebra.adjoin K (Set.range u) = ⊤) (hdim' : Module.finrank K C = n.factorial) :
    ∃! e : B ≃ₐ[K] C, ∀ i, e (s i) = u i := by
  obtain ⟨f,hf,hf'⟩ := lift_existsUnique r htop hdim r'
  obtain ⟨g,hg,_⟩ := lift_existsUnique r' htop' hdim' r
  have hfg : f.comp g = AlgHom.id K C := by
    apply AlgHom.ext_of_adjoin_eq_top htop'
    rintro _ ⟨i,rfl⟩
    exact (congrArg f (hg i)).trans (hf i)
  have hgf : g.comp f = AlgHom.id K B := by
    apply AlgHom.ext_of_adjoin_eq_top htop
    rintro _ ⟨i,rfl⟩
    exact (congrArg g (hf i)).trans (hg i)
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf,hf,?_⟩
  intro e he
  ext x
  exact DFunLike.congr_fun (hf' e.toAlgHom he) x

end FourierSchur.HeckeReduction

end
end

-- Hecke Form
section

/-! The normalized Hecke action on all standard Young tableaux. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeForm
open Tableaux Matrix Hecke YoungRelations
section Local
variable {k : ℕ} {s : Shape k} {i j l r : Fin k} {t : ℝ}

theorem q_one (ht : 0 < t) : qInteger t 1 = 1 := by
  simpa [qInteger_zero] using qInteger_succ ht 0

theorem q_add (ht : 0 < t) (a b : ℤ) :
    qInteger t (a+b) = t^a * qInteger t b + t^(-b) * qInteger t a := by
  by_cases h : t = 1
  · simp [h, qInteger, add_comm]
  have hn : t - t⁻¹ ≠ 0 := by
    intro e
    have q := sub_eq_zero.mp e
    have h1 : t * t = 1 := by calc
      _ = t * t⁻¹ := congrArg (t * ·) q
      _ = 1 := mul_inv_cancel₀ ht.ne'
    apply h
    nlinarith
  apply mul_right_cancel₀ hn
  rw [qInteger_mul ht, add_mul, mul_assoc, mul_assoc (t ^ (-b)),
    qInteger_mul ht, qInteger_mul ht, neg_add, zpow_add₀ ht.ne', zpow_add₀ ht.ne']
  ring

theorem p_add (ht : 0 < t) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) :
    p t a * p t b = (p t a + p t b - (t - t⁻¹)) * p t (a+b) := by
  have na := qInteger_ne_zero ha ht
  have nb := qInteger_ne_zero hb ht
  have nc := qInteger_ne_zero hab ht
  have e : p t a + p t b - (t - t⁻¹) = qInteger t (a+b) / (qInteger t a * qInteger t b) := by
    rw [← p_sum ht nb, q_add ht, add_comm (p t b) (p t (-b)), add_sub_add_right_eq_sub]
    unfold p
    rw [qInteger_neg]
    field_simp
    ring
  rw [e, p, p, p, zpow_add₀ ht.ne']
  field_simp

theorem p_neg (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    p t (-a) = (t - t⁻¹) - p t a :=
  eq_sub_of_add_eq' (p_sum ht (qInteger_ne_zero ha ht))

theorem off_neg (t : ℝ) (a : ℤ) : offDiag t (-a) = offDiag t a := by
  simp [offDiag, qInteger_neg]

theorem off_one (ht : 0 < t) : offDiag t 1 = 0 := by
  simp [offDiag, q_one ht]

theorem off_pos (ht : 0 < t) (T : SYT s) (h : i.val+1 = j.val) (hw : CanSwap T i j) :
    0 < offDiag t (axial T i j) := by
  rcases allowed_axial T h hw with ha | ha
  · rw [← off_neg]
    exact offDiag_pos ht (by omega)
  · exact offDiag_pos ht (by omega)

theorem coeff (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    p t a ^ 2 + offDiag t a ^ 2 = (t - t⁻¹) * p t a + 1 := by
  have h : 1 ≤ qInteger t a ^ 2 := by
    rcases lt_or_gt_of_ne ha with h|h
    · have e : 1 ≤ qInteger t (-a) := by
        by_cases he : -a = 1
        · rw [he, q_one ht]
        · exact (qInteger_gt_one ht (by omega)).le
      rw [qInteger_neg] at e
      nlinarith
    · have e : 1 ≤ qInteger t a := by
        by_cases he : a = 1
        · rw [he, q_one ht]
        · exact (qInteger_gt_one ht (by omega)).le
      nlinarith
  have h₀ : 0 ≤ 1 - (qInteger t a)⁻¹ ^ 2 := by
    rw [inv_pow]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  rw [offDiag, Real.sq_sqrt h₀]
  have h₁ := p_product ht a
  rw [p_neg ht ha] at h₁
  linear_combination -h₁

def gen (t : ℝ) (s : Shape k) (i j : Fin k) : Matrix (SYT s) (SYT s) ℝ :=
  Matrix.of fun U T =>
    (if U = T then p t (axial T i j) else 0) +
    if U.val = T.val.trans (Equiv.swap i j) then offDiag t (axial T i j) else 0

theorem gen_at_one (s : Shape k) (i j : Fin k) : gen 1 s i j = generator s i j := by
  ext U T
  simp [gen, generator, p, qInteger, offDiag]

theorem gen_cont (T U : SYT s) (h : i.val+1 = j.val) :
    ContinuousOn (fun t => gen t s i j U T) (Set.Ioi 0) := by
  obtain ⟨h₁,h₂⟩ := seminormal_cont (axial_ne_zero T h)
  simp only [gen, Matrix.of_apply]
  apply ContinuousOn.add
  · by_cases he : U = T
    · simp only [if_pos he]; exact h₁
    · simp only [if_neg he]; exact continuousOn_const
  · by_cases he : U.val = T.val.trans (Equiv.swap i j)
    · simp only [if_pos he]; exact h₂
    · simp only [if_neg he]; exact continuousOn_const

theorem symmetric (t : ℝ) (s : Shape k) (i j : Fin k) (U T : SYT s) :
    gen t s i j U T = gen t s i j T U := by
  by_cases he : U = T
  · rw [he]
  by_cases hs : U.val = T.val.trans (Equiv.swap i j)
  · simp only [gen, Matrix.of_apply, if_neg he, if_neg (Ne.symm he), if_pos hs,
      if_pos (swap_back U T i j hs), axial_swap U T i j hs, off_neg]
  · have hs' := mt (swap_back T U i j) hs
    simp [gen, he, Ne.symm he, hs, hs']

def action (t : ℝ) (i j : Fin k) (f : Filling s → ℝ) (T : Filling s) : ℝ :=
  p t (gap T i j) * f T + offDiag t (gap T i j) * f (swap T i j)

theorem restrict_action (ht : 0 < t) (h : i.val+1 = j.val) (f : Filling s → ℝ) :
    gen t s i j *ᵥ restrict f = restrict (action t i j f) := by
  funext T
  change ∑ U, gen t s i j T U * f U.val =
    p t (axial T i j) * f T.val + offDiag t (axial T i j) * f (swap T.val i j)
  have symm : ∀ U : SYT s, gen t s i j T U * f U.val =
      f U.val * gen t s i j U T :=
    fun U => by rw [symmetric t s i j T U, mul_comm]
  simp_rw [symm]
  by_cases hw : CanSwap T i j
  · let V : SYT s := ⟨_,hw⟩
    have hiff : ∀ U : SYT s, U.val = T.val.trans (Equiv.swap i j) ↔ U = V :=
      fun U => show U.val = V.val ↔ U = V from Subtype.val_inj
    simp [gen, hiff, mul_add, Finset.sum_add_distrib, mul_comm, V, swap]
  · have he : ∀ U : SYT s, U.val ≠ T.val.trans (Equiv.swap i j) := by
      intro U e
      apply hw
      rw [CanSwap, ← e]
      exact U.property
    rcases blocked_axial T h hw with ⟨_,hh⟩ | ⟨_,hh⟩ <;>
      simp [gen, he, hh, off_neg, off_one ht, mul_comm]

theorem quadratic (ht : 0 < t) (s : Shape k) (h : i.val+1 = j.val) :
    gen t s i j * gen t s i j = (t - t⁻¹) • gen t s i j + 1 := by
  apply ext_restrict
  intro f
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, restrict_action ht h, restrict_action ht h]
  funext T
  have ha : gap T.val i j ≠ 0 := axial_ne_zero T h
  simp only [restrict, action, swap_gap, p_neg ht ha, off_neg, double_swap, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination f T.val * coeff ht ha

theorem far (ht : 0 < t) (s : Shape k) (hi : i.val+1 = j.val) (hl : l.val+1 = r.val)
    (hf : j < l) :
    gen t s l r * gen t s i j = gen t s i j * gen t s l r := by
  apply ext_restrict
  intro f
  simp only [← mulVec_mulVec, restrict_action ht hi, restrict_action ht hl]
  apply congrArg restrict
  funext T
  simp only [action, far_swap T hi hl hf,
    far_gap T (i := i) (j := j) (l := l) (p := r) (by omega) (by omega) (by omega) (by omega),
    far_gap T (i := l) (j := r) (l := i) (p := j) (by omega) (by omega) (by omega) (by omega)]
  ring

theorem six (d x y z A B C f u v w t m : ℝ) (h : x * y = (x + y - d) * z)
    (hA : x ^ 2 + A ^ 2 = d * x + 1) (hB : y ^ 2 + B ^ 2 = d * y + 1) :
    x * (y * (x * f + A * u) + B * (z * v + C * w)) +
      A * (z * ((d-x) * u + A * f) + C * (y * t + B * m)) =
    y * (x * (y * f + B * v) + A * (z * u + C * t)) +
      B * (z * ((d-y) * v + B * f) + C * (x * w + A * m)) := by
  linear_combination ((x-y)*f + A*u - B*v) * h + z*f*hA - z*f*hB

theorem braid (ht : 0 < t) (s : Shape k) (h : i.val + 1 = j.val)
    (h' : j.val + 1 = l.val) :
    gen t s i j * gen t s j l * gen t s i j =
    gen t s j l * gen t s i j * gen t s j l := by
  apply ext_restrict
  intro f
  simp only [← mulVec_mulVec, restrict_action ht h, restrict_action ht h']
  funext T
  have ha : gap T.val i j ≠ 0 := axial_ne_zero T h
  have hb : gap T.val j l ≠ 0 := axial_ne_zero T h'
  have he : gap T.val i j + gap T.val j l = gap T.val i l := by unfold gap; omega
  have hadd := p_add ht ha hb (he.symm ▸ braid_gap T h h')
  rw [he] at hadd
  simp only [restrict, action, triple_swap T.val h h', double_swap, swap_gap,
    swap_left _ h h', swap_right _ h h', swap_left_left _ h h',
    swap_right_right _ h h', p_neg ht ha, p_neg ht hb, off_neg]
  exact six _ _ _ _ _ _ _ _ _ _ _ _ _ hadd (coeff ht ha) (coeff ht hb)

end Local

abbrev Blocks (k : ℕ) := ∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ

def family (t : ℝ) (k : ℕ) (u : ℕ) : Blocks k :=
  if h : u + 1 < k then
    fun (S : Shape k) => Complex.ofRealHom.mapMatrix (gen t S ⟨u,by omega⟩ ⟨u+1,h⟩)
  else 1

variable {k : ℕ} {s : Shape k} {i j : Fin k} {t : ℝ}

theorem family_adj (t : ℝ) (s : Shape k) (h : i.val + 1 = j.val) :
    family t k i.val s = Complex.ofRealHom.mapMatrix (gen t s i j) := by
  rw [family, dif_pos (show i.val + 1 < k by omega)]
  have he : (⟨i.val+1,by omega⟩ : Fin k) = j := Fin.ext h
  rw [he]

theorem family_entry (t : ℝ) (U T : SYT s) (h : i.val + 1 = j.val) :
    family t k i.val s U T = (gen t s i j U T : ℂ) := by
  rw [family_adj _ _ h]
  rfl

theorem family_cont (u : ℕ) (U T : SYT s) :
    ContinuousOn (fun t => family t k u s U T) (Set.Ioi 0) := by
  by_cases hu : u+1 < k
  · simp only [family, dif_pos hu]
    exact Complex.continuous_ofReal.comp_continuousOn (gen_cont T U
      (i := ⟨u,by omega⟩) (j := ⟨u+1,hu⟩) rfl)
  · simp only [family,dif_neg hu]
    exact continuousOn_const

theorem family_star (t : ℝ) (u : ℕ) (s : Shape k) :
    (family t k u s)ᴴ = family t k u s := by
  by_cases hu : u+1 < k
  · let x : Fin k := ⟨u,by omega⟩
    let y : Fin k := ⟨u+1,hu⟩
    ext U T
    change star (family t k x.val s T U) = family t k x.val s U T
    rw [family_entry t _ _ (show x.val + 1 = y.val from rfl), family_entry t _ _ (show x.val + 1 = y.val from rfl)]
    rw [symmetric]
    simp
  · simp [family,hu]

theorem relations (ht : 0 < t) (k : ℕ) :
    HeckeReduction.Relations k ((t-t⁻¹ : ℝ) : ℂ) (family t k) := by
  constructor
  · intro u hu
    funext s
    simp only [family, dif_pos hu, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      ← map_mul, quadratic ht s (i := ⟨u,by omega⟩) (j := ⟨u+1,hu⟩) rfl, map_add, map_one]
    congr 1
    ext
    simp [RingHom.mapMatrix_apply]
  · intro u v h hv
    have hu : u + 1 < k := by omega
    funext s
    simp only [family, dif_pos hu, dif_pos hv, Pi.mul_apply, ← map_mul]
    exact congrArg _ (far ht s (i := ⟨u,by omega⟩) (j := ⟨u+1,hu⟩)
      (l := ⟨v,by omega⟩) (r := ⟨v+1,hv⟩) rfl rfl h)
  · intro u hu
    have h : u + 1 < k := by omega
    funext s
    simp only [family, dif_pos hu, dif_pos h, Pi.mul_apply, ← map_mul]
    exact congrArg _ (braid ht s (i := ⟨u,by omega⟩) (j := ⟨u+1,h⟩)
      (l := ⟨u+1+1,hu⟩) rfl rfl)
  · intro u hu
    exact dif_neg (not_lt.mpr hu)

end FourierSchur.HeckeForm

end
end

-- Hecke Units
section

/-! # Simultaneous matrix units in seminormal Hecke coordinates

The additive Jucys–Murphy generator has eigenvalue t^c [c] on content c.
Unlike the usual multiplicative generator it still separates contents at t=1.
This gives one expression, with continuous scalar coefficients on (0,∞),
for every matrix unit across the whole deformation.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeUnits
open Tableaux Matrix HeckeForm Hecke
open YoungIrrep (colVal)
variable {k : ℕ} {s : Shape k} {i j : Fin k} {t : ℝ}

def eigen (t : ℝ) (a : ℤ) : ℝ := t ^ a * qInteger t a

theorem eigen_cont (a : ℤ) : ContinuousOn (fun t => eigen t a) (Set.Ioi 0) := by
  exact (continuousOn_id.zpow₀ a (fun _ ht => Or.inl (ne_of_gt ht))).mul (qInteger_cont a)

theorem eigen_add (ht : 0 < t) (a b : ℤ) :
    eigen t (a+b) = eigen t a + (t^a) ^ 2 * eigen t b := by
  unfold eigen
  rw [q_add ht, zpow_add₀ ht.ne', zpow_neg]
  have h := zpow_ne_zero b ht.ne'
  field_simp
  ring

theorem eigen_injective (ht : 0 < t) : Function.Injective (eigen t) := by
  intro a b h
  by_contra hn
  have hw := eigen_add ht a (b-a)
  rw [add_sub_cancel, h] at hw
  have hz : eigen t (b-a) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ ht.ne') (qInteger_ne_zero (sub_ne_zero.mpr (Ne.symm hn)) ht)
  exact (mul_ne_zero (pow_ne_zero 2 (zpow_ne_zero a ht.ne')) hz)
    (by linarith)

theorem eigen_gap (ht : 0 < t) {a b : ℤ} (h : b - a ≠ 0) :
    (eigen t b - eigen t a) * p t (b-a) = (t-t⁻¹) * eigen t b + 1 := by
  have hw := eigen_add ht a (b-a)
  rw [add_sub_cancel] at hw
  have hc : (t-t⁻¹) * eigen t b + 1 = (t ^ b)^2 := by
    unfold eigen
    rw [mul_left_comm, mul_comm (t-t⁻¹), qInteger_mul ht, zpow_neg]
    linear_combination -(mul_inv_cancel₀ (zpow_ne_zero b ht.ne'))
  have hn := qInteger_ne_zero h ht
  have hd : eigen t b - eigen t a = (t ^ a)^2 * eigen t (b-a) := by linarith
  rw [hc, hd, eigen, p]
  have he : t ^ a * t ^ (b-a) = t ^ b := by rw [← zpow_add₀ ht.ne', add_sub_cancel]
  rw [← he]
  field_simp

def diagFamily (f : (Σ s : Shape k, SYT s) → ℂ) : Blocks k :=
  fun S => Matrix.diagonal (fun U => f ⟨S,U⟩)

def D (i : Fin k) (t : ℝ) : Blocks k :=
  diagFamily fun m => (eigen t (colVal m.2 i) : ℂ)

theorem d_zero (hi : i.val = 0) (t : ℝ) : D i t = 0 := by
  funext S
  simp [D, diagFamily, YoungIrrep.first_color _ hi, eigen, qInteger_zero]

theorem jucys_entry (ht : 0 < t) (h : i.val + 1 = j.val) (U T : SYT s) :
    ((eigen t (colVal U j) : ℂ) - (eigen t (colVal T i) : ℂ)) *
      family t k i.val s U T =
    if U = T then ((t-t⁻¹:ℝ) : ℂ) * (eigen t (colVal U j) : ℂ) + 1 else 0 := by
  rw [family_entry t _ _ h]
  by_cases he : U = T
  · subst U
    have hne : T.val ≠ T.val.trans (Equiv.swap i j) := by
      intro h'
      have hh := axial_swap T T i j h'
      have hz := axial_ne_zero T h
      omega
    have hc : colVal T j - colVal T i ≠ 0 := axial_ne_zero T h
    simp only [gen, Matrix.of_apply, if_neg hne, if_true, add_zero]
    exact_mod_cast eigen_gap ht hc
  · by_cases hw : U.val = T.val.trans (Equiv.swap i j)
    · have hu : colVal U j = colVal T i := by simp [colVal, hw]
      simp [hu, he]
    · simp [gen, he, hw]

theorem jucys_comm (ht : 0 < t) (h : i.val + 1 = j.val) :
    D j t * family t k i.val = family t k i.val * D i t +
      ((t-t⁻¹:ℝ) : ℂ) • D j t + 1 := by
  funext S
  ext U T
  have he := jucys_entry ht h U T
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, D, diagFamily,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hUT : U = T
  · simp only [if_pos hUT] at he ⊢
    linear_combination he
  · simp only [if_neg hUT, mul_zero, add_zero] at he ⊢
    linear_combination he

theorem jucys_step (ht : 0 < t) (h : i.val + 1 = j.val) :
    D j t = family t k i.val * D i t * family t k i.val + family t k i.val := by
  have he := congrArg (· * family t k i.val) (jucys_comm ht h)
  rw [mul_assoc, (relations ht k).quad i.val (by omega), mul_add, mul_one,
    mul_smul_comm, add_mul, add_mul, one_mul, smul_mul_assoc] at he
  rw [add_comm _ (D j t), add_right_comm] at he
  exact add_right_cancel he

/-- Finite expressions in the generators with continuous scalar coefficients. -/
inductive Built : (ℝ → Blocks k) → Prop
  | one : Built (fun _ => 1)
  | atom (u : ℕ) : Built (fun t => family t k u)
  | add {A B} : Built A → Built B → Built (fun t => A t + B t)
  | sub {A B} : Built A → Built B → Built (fun t => A t - B t)
  | mul {A B} : Built A → Built B → Built (fun t => A t * B t)
  | scale {A} (f : ℝ → ℂ) : ContinuousOn f (Set.Ioi 0) → Built A → Built (fun t => f t • A t)
  | congr {A B} : Built A → (∀ t : ℝ, 0 < t → A t = B t) → Built B

theorem d_built (i : Fin k) : Built (D i) := by
  refine YoungIrrep.D_induction (fun i => Built (D i)) ?_ ?_ i
  · intro n hn
    exact Built.congr (.sub .one .one) (fun t _ => by simp [d_zero hn])
  · intro i j h hi
    exact Built.congr (.add (.mul (.mul (.atom i.val) hi) (.atom i.val)) (.atom i.val))
      (fun _ ht => (jucys_step ht h).symm)

abbrev Path (k : ℕ) := Σ s : Shape k, SYT s

theorem separate {u v : Path k} (hne : u ≠ v) :
    ∃ i, colVal u.2 i ≠ colVal v.2 i := by
  by_contra! he
  obtain ⟨s,T⟩ := u
  obtain ⟨r,U⟩ := v
  have eq : s = r := YoungIrrep.shape_unique T U he
  subst r
  exact hne (congrArg (Sigma.mk s) (YoungIrrep.tableau_unique T U he))

def value (i : Fin k) (u : Path k) (t : ℝ) : ℂ := eigen t (colVal u.2 i)

theorem value_cont (i : Fin k) (u : Path k) :
    ContinuousOn (value i u) (Set.Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn (eigen_cont (colVal u.2 i))

theorem linear_filter (u v : Path k) (hne : v ≠ u) :
    ∃ F : ℝ → Path k → ℂ, Built (fun t => diagFamily (F t)) ∧
      (∀ t : ℝ, 0 < t → F t u = 1) ∧ (∀ t : ℝ, 0 < t → F t v = 0) := by
  obtain ⟨i, hi⟩ := separate (Ne.symm hne)
  have hd (t : ℝ) (ht : 0 < t) : value i u t - value i v t ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne ((eigen_injective ht).ne hi))
  let z := fun t => (value i u t - value i v t)⁻¹
  have hz : ContinuousOn z (Set.Ioi 0) :=
    ((value_cont i u).sub (value_cont i v)).inv₀ hd
  refine ⟨fun t w => z t * (value i w t - value i v t), ?_, ?_, ?_⟩
  · refine Built.congr (.scale z hz (.sub (d_built i)
      (.scale _ (value_cont i v) .one))) ?_
    intro t ht
    funext S
    ext X Y
    simp only [diagFamily, D, value, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : X = Y <;> simp [h]
  · exact fun t ht => inv_mul_cancel₀ (hd t ht)
  · exact fun t _ => by simp

theorem filter_set (u : Path k) (S : Finset (Path k)) :
    ∃ F : ℝ → Path k → ℂ, Built (fun t => diagFamily (F t)) ∧
      (∀ t : ℝ, 0 < t → F t u = 1) ∧ (∀ t : ℝ, 0 < t → ∀ v ∈ S, v ≠ u → F t v = 0) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 1, Built.congr .one ?_, fun _ _ => rfl, by simp⟩
    intro t ht
    funext s
    simp [diagFamily]
  | @insert v S _ ih =>
    obtain ⟨F,hF,h1,h0⟩ := ih
    by_cases he : v = u
    · refine ⟨F,hF,h1,?_⟩
      intro t ht w hw hw'
      exact h0 t ht w ((Finset.mem_insert.mp hw).resolve_left (he.symm ▸ hw')) hw'
    obtain ⟨G,hG,h1',h0'⟩ := linear_filter u v he
    refine ⟨fun t w => F t w * G t w, Built.congr (.mul hF hG) ?_, ?_, ?_⟩
    · intro t ht
      funext s
      simp only [Pi.mul_apply, diagFamily, Matrix.diagonal_mul_diagonal]
    · intro t ht
      simp only [h1 t ht, h1' t ht, one_mul]
    · intro t ht w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | h
      · simp only [h0' t ht, mul_zero]
      · simp only [h0 t ht w h hw', zero_mul]

/-- A matrix unit extended by zero in every other shape. -/
def unitBlock (T U : SYT s) : Blocks k :=
  Pi.single s (Matrix.single T U (1 : ℂ))

theorem block_same (T U : SYT s) : unitBlock T U s = Matrix.single T U 1 :=
  Pi.single_eq_same _ _

theorem block_other {s' : Shape k} (T U : SYT s) (h : s' ≠ s) : unitBlock T U s' = 0 :=
  Pi.single_eq_of_ne h _

theorem diagonal_built (T : SYT s) : Built (fun _ => unitBlock T T) := by
  obtain ⟨F,hF,h1,h0⟩ := filter_set (k := k) ⟨s,T⟩ Finset.univ
  refine Built.congr hF ?_
  intro t ht
  funext r
  by_cases he : r = s
  · subst r
    rw [block_same]
    ext X Y
    by_cases hx : X = T
    · subst X; simp [diagFamily, Matrix.diagonal_apply, h1 t ht, Matrix.single_apply]
    · have hw : (⟨s,X⟩ : Path k) ≠ ⟨s,T⟩ := by simpa using hx
      simp [diagFamily, Matrix.diagonal_apply, h0 t ht _ (Finset.mem_univ _) hw, Ne.symm hx]
  · rw [block_other T T he]
    ext X Y
    have hw : (⟨r,X⟩ : Path k) ≠ ⟨s,T⟩ := fun e => he (congrArg Sigma.fst e)
    simp [diagFamily, Matrix.diagonal_apply, h0 t ht _ (Finset.mem_univ _) hw]

theorem family_swap (T U : SYT s) (h : i.val + 1 = j.val)
    (he : U.val = T.val.trans (Equiv.swap i j)) (t : ℝ) :
    family t k i.val s U T = (offDiag t (axial T i j) : ℂ) := by
  have hn : U ≠ T := by
    intro e
    have hz := axial_ne_zero T h
    have he' := axial_swap U T i j he
    rw [e] at he'
    omega
  rw [family_entry _ _ _ h]
  simp [gen, he, hn]

theorem unit_built (U V : SYT s) : Built (fun _ => unitBlock U V) := by
  refine YoungIrrep.connected (fun T => Built (fun _ => unitBlock T V))
    ⟨V,diagonal_built V⟩ ?_ U
  intro T W i j h he hT
  let z := fun t => family t k i.val s W T
  have hz (t : ℝ) (ht : 0 < t) : z t ≠ 0 := by
    have hw : CanSwap T i j := by rw [CanSwap, ← he]; exact W.property
    unfold z
    rw [family_swap T W h he t]
    exact Complex.ofReal_ne_zero.mpr (off_pos ht T h hw).ne'
  have hc : ContinuousOn (fun t => (z t)⁻¹) (Set.Ioi 0) :=
    (family_cont i.val W T).inv₀ hz
  refine Built.congr (.scale _ hc (.mul (.mul (diagonal_built W) (.atom i.val)) hT)) ?_
  intro t ht
  funext r
  by_cases hr : r = s
  · subst r
    simp only [Pi.smul_apply, Pi.mul_apply, block_same, Matrix.single_mul_mul_single,
      one_mul, mul_one, Matrix.smul_single, smul_eq_mul]
    change Matrix.single W V ((z t)⁻¹ * (z t)) = _
    rw [inv_mul_cancel₀ (hz t ht)]
  · simp [block_other W W hr, block_other W V hr]

theorem expansion (A : Blocks k) :
    (∑ v : FourierLabel k, A v.1 v.2.1 v.2.2 • unitBlock v.2.1 v.2.2) = A := by
  funext s
  rw [Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply, Pi.smul_apply, block_same, Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single _).symm
  · intro r _ h
    simp [Finset.sum_apply, block_other _ _ (Ne.symm h)]
  · simp

theorem built_sum {ι : Type} (S : Finset ι) (A : ι → Blocks k)
    (h : ∀ i, Built (fun _ => A i)) : Built (fun _ => ∑ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => exact Built.congr (.sub .one .one) (fun t _ => by simp)
  | @insert i s hi ih =>
    exact Built.congr (.add (h i) ih) (fun t _ => (Finset.sum_insert hi).symm)

theorem all_built (A : Blocks k) : Built (fun _ => A) := by
  rw [← expansion A]
  apply built_sum
  intro v
  exact .scale (fun _ => A v.1 v.2.1 v.2.2) continuousOn_const (unit_built _ _)

theorem Built.mem {A : ℝ → Blocks k} (h : Built A) (ht : 0 < t) :
    A t ∈ Algebra.adjoin ℂ (Set.range (family t k)) := by
  induction h with
  | one => exact one_mem _
  | atom u => exact Algebra.subset_adjoin ⟨u, rfl⟩
  | add _ _ a b => exact add_mem a b
  | sub _ _ a b => exact sub_mem a b
  | mul _ _ a b => exact mul_mem a b
  | scale f _ _ a => exact Subalgebra.smul_mem _ a (f t)
  | congr _ e a => exact e t ht ▸ a

theorem generated (ht : 0 < t) (k : ℕ) : Algebra.adjoin ℂ (Set.range (family t k)) = ⊤ := by
  exact top_unique fun A _ => (all_built A).mem ht

theorem dimension (k : ℕ) : Module.finrank ℂ (Blocks k) = k.factorial := by
  have hc := YoungComplete.label_count k
  simp only [FourierLabel, Fintype.card_sigma, Fintype.card_prod, Perm,
    Fintype.card_perm, Fintype.card_fin] at hc
  simpa only [Blocks, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, mul_one] using hc

theorem universal {B : Type} [Ring B] [Algebra ℂ B] {u : ℕ → B} (ht : 0 < t)
    (hu : HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) u) :
    ∃! f : Blocks k →ₐ[ℂ] B, ∀ i, f (family t k i) = u i :=
  HeckeReduction.lift_existsUnique (relations ht k) (generated ht k) (dimension k) hu

open Orthogonality.TypeA in
theorem reduced_basis (ht : 0 < t) (k : ℕ) :
    ∃ b : Module.Basis (Perm k) ℂ (Blocks k), ∀ w : List ℕ, HeckeReduction.Reduced k 0 w →
      eval (family t k) w = b (eval (adjacent k) w) := by
  exact ⟨HeckeReduction.reducedBasis (relations ht k) (generated ht k) (dimension k),
    fun _ hw => HeckeReduction.eval_reduced (relations ht k) (generated ht k) (dimension k) hw⟩

section MatrixRepresentations
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (k : ℕ) (ρ : ℝ → ℕ → Matrix ι ι ℂ)
  (hρ : ∀ t : ℝ, 0 < t → HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) (ρ t))

/-- The extension on nonpositive parameters is fixed at 1. -/
def lift (t : ℝ) : Blocks k →ₐ[ℂ] Matrix ι ι ℂ :=
  if ht : 0 < t then (universal ht (hρ t ht)).exists.choose
  else (universal zero_lt_one (hρ 1 zero_lt_one)).exists.choose

theorem lift_generator {t : ℝ} (ht : 0 < t) (i : ℕ) :
    lift k ρ hρ t (family t k i) = ρ t i := by
  rw [lift, dif_pos ht]
  exact (universal ht (hρ t ht)).exists.choose_spec i

theorem lift_built_cont (hc : ∀ i x y, ContinuousOn (fun t => ρ t i x y) (Set.Ioi 0))
    {A : ℝ → Blocks k} (hA : Built A) :
    ∀ x y, ContinuousOn (fun t => lift k ρ hρ t (A t) x y) (Set.Ioi 0) := by
  induction hA with
  | one => intro x y; simp only [map_one]; exact continuousOn_const
  | atom i =>
    intro x y
    apply (hc i x y).congr
    intro t ht
    exact congrArg (fun M : Matrix ι ι ℂ => M x y) (lift_generator k ρ hρ ht i)
  | add _ _ a b =>
    intro x y
    simp only [map_add, Matrix.add_apply]
    exact (a x y).add (b x y)
  | sub _ _ a b =>
    intro x y
    simp only [map_sub, Matrix.sub_apply]
    exact (a x y).sub (b x y)
  | mul _ _ a b =>
    intro x y
    simp only [map_mul, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun z _ => (a x z).mul (b z y)
  | scale f hf _ a =>
    intro x y
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    exact hf.mul (a x y)
  | congr _ e a =>
    intro x y
    exact (a x y).congr (fun t ht => congrArg (fun Z => lift k ρ hρ t Z x y) (e t ht).symm)

theorem lift_cont (hc : ∀ i x y, ContinuousOn (fun t => ρ t i x y) (Set.Ioi 0))
    (A : Blocks k) (x y : ι) :
    ContinuousOn (fun t => lift k ρ hρ t A x y) (Set.Ioi 0) :=
  lift_built_cont k ρ hρ hc (all_built A) x y

end MatrixRepresentations
end FourierSchur.HeckeUnits

end
end
