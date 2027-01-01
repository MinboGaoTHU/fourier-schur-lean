import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Interactions.TwistSites
import FourierSchur.Synthesis.EffectiveLibrary
import Mathlib.Topology.Algebra.InfiniteSum.Real
import FourierSchur.Arithmetic.ModularOperations
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- Query Capacity Balance
section

/-! # Lemma 6.1. A comb balancing path with a fixed mask budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem balance (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (ls : List (List (Op (Space S α)))),
      Move d I h (stem b xs .empty) s ls.flatten.reverse.prod ∧ height s ≤ u+n+1 ∧
      ls.length ≤ n ∧ ∀ l ∈ ls, Layer d I h l ∧ Steps d I h b E ∅ l ∧ l.length ≤ 2^n := by
  induction n generalizing xs u with
  | zero =>
    refine ⟨_,[],.refl _,?_,le_rfl,by simp⟩
    rw [pow_zero] at hl
    match xs with
    | [] => exact Nat.zero_le _
    | [x] =>
      change height (joinSide b .empty x) ≤ _
      rw [join_height,height]
      have := hx x (by simp)
      omega
    | _ :: _ :: _ => simp at hl
  | succ n ih =>
    obtain ⟨fs,hf,hm,hc,hg,_⟩ := step_round d I h b xs .empty hv he
    have hp : (pairSites b xs).length ≤ 2^n := by
      rw [pow_succ] at hl
      rw [pair_count]
      omega
    obtain ⟨s,ls,hs,hh,hn,hr⟩ := ih hp (pair_height b hx) (hm.valid hv)
      (hm.support.symm.subset.trans he)
    refine ⟨s,fs::ls,?_,by omega,by simpa using hn,?_⟩
    · rw [List.flatten_cons,List.reverse_append,List.prod_append]
      exact hm.trans hs
    · intro l hg'
      rcases List.mem_cons.mp hg' with rfl|ht
      · exact ⟨hc,hg,by omega⟩
      · obtain ⟨h₁,h₂,h₃⟩ := hr l ht
        exact ⟨h₁,h₂,h₃.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

def zone (k : ℕ) (b : Bool) := (univ : Finset (Sites k)).filter (fun z => z.1 = b)

theorem arm_path (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (half b (word k b)) s ls.flatten.reverse.prod ∧
      height s ≤ Nat.clog 2 k + 1 ∧ ls.length ≤ Nat.clog 2 k ∧
      ∀ l ∈ ls, Layer Prod.fst I h l ∧ Steps Prod.fst I h b (zone k b) ∅ l ∧
        l.length ≤ 2^Nat.clog 2 k := by
  have he : (half b (word k b)).support ⊆ zone k b := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Site.support,List.mem_toFinset,half_leaves] at hz
    have hj : z ∈ word k b := by split at hz <;> simpa using hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rfl
  have hs := stem_leaves b (word k b) .empty
  change stem b ((word k b).map Site.leaf) .empty = half b (word k b) at hs
  have hl : ((word k b).map Site.leaf).length ≤ 2^Nat.clog 2 k := by
    simpa [word] using Nat.le_pow_clog (by decide : 1 < 2) k
  have hx : ∀ x ∈ (word k b).map Site.leaf, height x ≤ 0 := by
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact le_rfl
  have hr := balance Prod.fst I h b _ (zone k b) hl hx (hs.symm ▸ half_valid b (word_nodup k b))
    (hs.symm ▸ he)
  rw [hs,zero_add] at hr
  exact hr

def Round (I : Finset α) (h : ℝ) {k : ℕ} (l : List (Op (Space (Sites k) α))) : Prop :=
  Layer Prod.fst I h l ∧ l.length ≤ 2^Nat.clog 2 k ∧
    ∃ b, Steps Prod.fst I h b (zone k b) ∅ l

theorem comb_path (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (comb k) s ls.flatten.reverse.prod ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2*Nat.clog 2 k ∧
      ∀ l ∈ ls, Round I h l := by
  obtain ⟨s,ls,hs,hh,hn,hg⟩ := arm_path I h false k
  obtain ⟨s',ls',hs',hh',hn',hg'⟩ := arm_path I h true k
  refine ⟨s.node s',ls ++ ls',?_,?_,?_,?_⟩
  · rw [List.flatten_append,List.reverse_append,List.prod_append]
    exact (hs.left _).trans (hs'.right _)
  · rw [height]
    exact Nat.succ_le_succ (max_le hh hh')
  · rw [List.length_append]; omega
  · intro l hl
    rcases List.mem_append.mp hl with h|h
    · exact ⟨(hg l h).1,(hg l h).2.2,false,(hg l h).2.1⟩
    · exact ⟨(hg' l h).1,(hg' l h).2.2,true,(hg' l h).2.1⟩

end FourierSchur.QueryCapacity

end
end

-- Query Rotation
section

/-! # Lemmas 6.1 and F.6. Dyadic masks for an actual reassociation level

Tag each occupied site by its unique pair. Inactive sites carry a zero
amplitude. Any additional labels introduced by dyadic padding have empty
fresh blocks, so their two Hamiltonians vanish.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset TransportBracket DyadicPrefix QueryCapacity

variable {S : Type} [DecidableEq S] {m n : ℕ} {E : Finset S} {A B C : Fin m → Finset S}

def flag (E : Finset S) (s : S) : ℂ := if s ∈ E then 1 else 0

def active (A : Fin m → Finset S) (s : S) : ℂ := if ∃ i, s ∈ A i then 1 else 0

theorem active_signed (A : Fin m → Finset S) : Signed (active A) := by
  intro s
  unfold active
  split <;> simp

theorem active_support (he : ∀ i, A i ⊆ E) (s : S) (hs : active A s ≠ 0) : s ∈ E := by
  by_cases h : ∃ i, s ∈ A i
  · exact he h.choose h.choose_spec
  · exact (hs (if_neg h)).elim

def label (hl : m ≤ 2^n) (C : Fin m → Finset S) (s : S) : Fin (2^n) :=
  if h : ∃ i, s ∈ C i then Fin.castLE hl h.choose else ⟨0,by positivity⟩

theorem label_of_mem (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (i : Fin m) (s : S) (hs : s ∈ C i) : label hl C s = Fin.castLE hl i := by
  have h : ∃ j, s ∈ C j := ⟨i,hs⟩
  rw [label,dif_pos h]
  apply congrArg (Fin.castLE hl)
  by_contra hn
  exact disjoint_left.mp (hp hn) h.choose_spec hs

theorem block_eq (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ha : ∀ i, A i ⊆ C i) (i : Fin m) (s : S) :
    oneBlock (label hl C) (active A) (Fin.castLE hl i) s = flag (A i) s := by
  by_cases h : s ∈ A i
  · have h' : ∃ j, s ∈ A j := ⟨i,h⟩
    rw [oneBlock,if_pos (label_of_mem hl hp i s (ha i h)),active,if_pos h',flag,if_pos h]
  rw [flag,if_neg h,oneBlock]
  split
  · rename_i he
    unfold active
    apply if_neg
    rintro ⟨j,hj⟩
    have hi := Fin.castLE_injective hl ((label_of_mem hl hp j s (ha j hj)).symm.trans he)
    exact h (hi ▸ hj)
  · rfl

theorem block_empty (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ha : ∀ i, A i ⊆ C i) (j : Fin (2^n)) (hj : m ≤ j.val) :
    oneBlock (label hl C) (active A) j = 0 := by
  funext s
  by_cases h : ∃ i, s ∈ A i
  · obtain ⟨i,hi⟩ := h
    have hne : Fin.castLE hl i ≠ j := fun e =>
      (not_lt_of_ge hj) (e ▸ show (Fin.castLE hl i).val < m from i.isLt)
    rw [oneBlock,label_of_mem hl hp i s (ha i hi),if_neg hne]
    rfl
  · simp [oneBlock,active,h]

variable [Fintype S]

theorem preceding_eq (hl : m ≤ 2^n)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)))
    (i : Fin m) (s : S) :
    preceding (label hl (fun j => A j ∪ B j)) (active (fun j => A j ∪ B j)) (Fin.castLE hl i) s =
      flag (before ∅ A B i) s := by
  let C := fun j => A j ∪ B j
  have hb : s ∈ before ∅ A B i ↔ ∃ j, j < i ∧ s ∈ C j := by simp [before,C]
  by_cases h : s ∈ before ∅ A B i
  · obtain ⟨j,hj,hs⟩ := hb.mp h
    rw [flag,if_pos h,preceding,label_of_mem hl hp j s hs,
      if_pos (show Fin.castLE hl j < Fin.castLE hl i from hj),active,if_pos (show ∃ j, s ∈ C j from ⟨j,hs⟩)]
  rw [flag,if_neg h,preceding]
  split
  · rename_i he
    unfold active
    apply if_neg
    rintro ⟨j,hj⟩
    rw [label_of_mem hl hp j s hj] at he
    exact h (hb.mpr ⟨j,he,hj⟩)
  · rfl

theorem masks (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ (f : S → Fin (2^n)) (u x y : S → ℂ),
      Signed u ∧ Signed x ∧ Signed y ∧ (∀ i, x i * y i = 0) ∧
      (∀ i, u i ≠ 0 → i ∈ E) ∧ (∀ i, x i ≠ 0 → i ∈ E) ∧ (∀ i, y i ≠ 0 → i ∈ E) ∧
      (∀ i : Fin m, ∀ s, oneBlock f x (Fin.castLE hl i) s = (if s ∈ A i then 1 else 0) ∧
        oneBlock f y (Fin.castLE hl i) s = (if s ∈ B i then 1 else 0) ∧
        preceding f u (Fin.castLE hl i) s = (if s ∈ before ∅ A B i then 1 else 0)) ∧
      (∀ j : Fin (2^n), m ≤ j.val → oneBlock f x j = 0 ∧ oneBlock f y j = 0) := by
  let C := fun i => A i ∪ B i
  have ha : ∀ i, A i ⊆ C i := fun _ => subset_union_left
  have hb : ∀ i, B i ⊆ C i := fun _ => subset_union_right
  refine ⟨label hl C,active C,active A,active B,active_signed _,active_signed _,active_signed _,
    ?_,active_support he,active_support (fun i => (ha i).trans (he i)),
    active_support (fun i => (hb i).trans (he i)),
    fun i s => ⟨block_eq hl hp ha i s,block_eq hl hp hb i s,preceding_eq hl hp i s⟩,
    fun j hj => ⟨block_empty hl hp ha j hj,block_empty hl hp hb j hj⟩⟩
  intro s
  by_cases h : ∃ i, s ∈ A i
  · obtain ⟨i,hi⟩ := h
    have h' : ¬ ∃ j, s ∈ B j := by
      rintro ⟨j,hj⟩
      by_cases e : i = j
      · subst j
        exact disjoint_left.mp (hd i) hi hj
      · exact disjoint_left.mp (hp e) (ha _ hi) (hb _ hj)
    simp [active,h']
  · simp [active,h]

end FourierSchur.QueryRotation

namespace FourierSchur.QueryRotation
open Finset TransportBracket DyadicPrefix QueryCapacity
open TransportLevel WordCasimir TransportWords TransportNorm
variable {k m n : ℕ} {s : Finset (Fin k)} {b : Fin k → Bool} {δ : ℂ}
  {A B : Fin m → Finset (Fin k)}

theorem rotations (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ s)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), (∀ j, Fixed s b δ (H j)) ∧
      (∑ i, ham (letters b) δ (flag (before ∅ A B i)) (flag (A i)) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters b) δ (flag (A i)) (flag (B i)) 1 1) = H 0 := by
  obtain ⟨f,u,x,y,hu,hx,hy,hxy,hu',hx',hy',hg,hz⟩ := masks hl hd he hp
  obtain ⟨H,hH,h₁,h₂⟩ := TransportLevel.rotations hδ hb d f hu hx hy hxy hu' hx' hy'
  have hj (j : Fin (2^n)) (h : j ∉ Set.range (Fin.castLE hl)) : m ≤ j.val :=
    le_of_not_gt (fun ht => h ⟨⟨j.val,ht⟩,rfl⟩)
  have hlive (i : Fin m) : oneBlock f x (Fin.castLE hl i) = flag (A i) ∧
      oneBlock f y (Fin.castLE hl i) = flag (B i) ∧
      preceding f u (Fin.castLE hl i) = flag (before ∅ A B i) :=
    ⟨funext fun a => (hg i a).1,funext fun a => (hg i a).2.1,funext fun a => (hg i a).2.2⟩
  refine ⟨H,hH,?_,?_⟩
  · rw [← h₁]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [(hz j (hj j h)).1]
      simp [ham,Collective.coupled,Collective.mask]
    · intro i
      rw [(hlive i).1,(hlive i).2.2]
  · rw [← h₂]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [(hz j (hj j h)).1]
      simp [ham,Collective.coupled,Collective.mask]
    · intro i
      rw [(hlive i).1,(hlive i).2.1]

end FourierSchur.QueryRotation

end
end

-- Query Flow
section

/-! # Lemma 6.1 and F.6. Physical generators for the linear short-evolution theorem -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint TransportNorm TransportBlocks
  TransportBracket TransportReference TransportG2 Duhamel DuhamelComparison
open scoped InnerProductSpace

theorem of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E)
    (h : ∀ v u, ⟪v,A u⟫_ℂ = ⟪-(A v),u⟫_ℂ) : star A = -A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact h v u

def fromInner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type} (X : ι → End E)
    (h : ∀ i v u, ⟪v,X i u⟫_ℂ = ⟪-(X i v),u⟫_ℂ) : Flow X := by
  letI := FiniteDimensional.complete ℂ E
  exact flow (E := E) (fun i => LinearMap.toContinuousLinearMap (X i))
    (fun i => of_inner (E := E) _ (h i))

variable {k d w L : ℕ} {C D : ℝ} {ι : Type} {S : Submodule ℂ (V k d)}
  (H : ι → Op (V k d))

def pulses (hi : ∀ i, Preserves S (H i)) (ha : ∀ i, Adj (H i) (H i)) :
    Flow (Y H hi) := by
  refine fromInner (E := Sector S) (Y H hi) ?_
  intro i v u
  exact skew_inner (S:=S) (H i) (hi i) (ha i) v u

theorem pulses_apply (hi : ∀ i, Preserves S (H i)) (ha : ∀ i, Adj (H i) (H i))
    (i : ι) (t : ℝ) :
    (pulses H hi ha).P i t  = pulse (E := Sector S) (skewOp (H i) (hi i)) t := rfl

theorem uniform_rotations {b : Fin k → Bool} {s : Finset (Fin k)}
    (hi : ∀ i, Preserves (localSpace s d w ⊓ localSpace sᶜ d w) (H i))
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L))
    (hH : ∀ i, Generator (letters b) (D : ℂ)⁻¹ (H i)) :
    Uniform (Y H hi) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by
  apply uniform_of_g2
  intro v hv hn j l hl
  refine lemma_F_6_rotations (s:=s) hL hD hd hw hC (hH j) _ ?_ (by simpa using hl) (hasSum_fintype _).summable
    ((singleton_length v).trans hn) (fun _ => hv.1) (fun _ => hv.2)
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact hH i

variable {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
  {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)}

theorem alphabet_invariant (hT : Separate T)
    (hH : ∀ i, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X (H i)) :
    ∀ i, Preserves (familySpace T d w) (H i) :=
  fun i _ hv => TransportAlphabet.level_invariant hT (hH i) hv

theorem uniform_alphabet (hT : Separate T)
    (hp : TransportRectangles.partitioned P X) (hP : ∀ z, (P z).card ≤ 4)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty)
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    (hH : ∀ i, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X (H i)) :
    Uniform (Y H (alphabet_invariant (w:=w) H hT hH)) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by
  apply uniform_of_g2
  intro v hv hn j l hl
  refine (lemma_F_6_alphabet hT hp hP hne hL hD hd hw hC hk (hH j) _ ?_
    (by simpa using hl) (hasSum_fintype _).summable ((singleton_length v).trans hn) (fun _ => hv)).1
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact hH i

end FourierSchur.QueryFlow

end
end

-- Query Flow Coordinates Base
section

/-! # Lemma 6.1. Reindexing a transport sector by physical site names -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint Collective
variable {k d : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)

def reorder (d : ℕ) :
    EuclideanSpace ℂ (Tableaux.Word k d) →ₗᵢ[ℂ] MixedConnection.Space S (Fin d) where
  toFun v := WithLp.toLp 2 (fun x => v (x ∘ e))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt ((e.arrowCongr (Equiv.refl (Fin d))).symm.sum_comp
      (fun x => ‖v x‖^2))

def physical : V k d →ₗ[ℂ] MixedConnection.Space S (Fin d) :=
  (reorder e d).toLinearMap.comp (wordMap k d)

theorem physical_apply (v : V k d) (x : S → Fin d) :
    physical e v x = vec k d v (x ∘ e) := rfl

def embed (T : Submodule ℂ (V k d)) : Sector T →ₗᵢ[ℂ] MixedConnection.Space S (Fin d) where
  toLinearMap := (physical e).comp (coord T)
  norm_map' v := ((reorder e d).norm_map _).trans (coord_norm v)

theorem embed_eq (T : Submodule ℂ (V k d)) (v : Sector T) :
    embed e T v = physical e (coord T v) := rfl

theorem site_apply (a : Fin k) (i j : Fin d) (v : V k d) (x : Tableaux.Word k d) :
    vec k d (site a i j v) x = if x a = i then vec k d v (Function.update x a j) else 0 := by
  rw [← form_ket_left,← site_adj a j i,site_ket]
  by_cases h : x a = i
  · rw [if_pos h,if_pos h.symm,form_ket_left]
  · rw [if_neg h,if_neg (Ne.symm h)]
    simp [form,Coset.ip]

theorem letter_action (a : Fin k) (i j : Fin d) (v : V k d) :
    MixedConnection.letter (e a) i j (physical e v) = physical e (site a i j v) := by
  apply PiLp.ext
  intro x
  have he : Function.update x (e a) j ∘ e = Function.update (x ∘ e) a j := by
    funext b
    by_cases h : b = a
    · simp [h]
    · simp [Function.update_of_ne h,Function.update_of_ne (e.injective.ne h)]
  rw [MixedConnection.letter_apply,physical_apply,physical_apply,site_apply,he]
  rfl

theorem oriented_action (b : S → Bool) (a : Fin k) (i j : Fin d) (v : V k d) :
    MixedConnection.oriented b (e a) i j (physical e v) =
      physical e (letters (b ∘ e) a i j v) := by
  simp only [MixedConnection.oriented,letters,Function.comp_apply]
  split
  · rw [dual,neg_apply,LinearMap.neg_apply,map_neg,letter_action]
  · exact letter_action e a i j v

end FourierSchur.QueryFlow

end
end

-- Query Pulse Amplify
section

/-! # Lemma 6.1. Uniform error for inverse words and retained controls -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

variable {W : R}

theorem homogeneous (X T : E →ₗ[ℂ] U) {b : ℝ}
    (hu : ∀ v, ‖v‖ = 1 → ‖X v - T v‖ ≤ b)
    (v : E) : ‖X v - T v‖ ≤ b * ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hz : ‖((‖v‖:ℂ)⁻¹) • v‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hp.ne']
  have hh := hu _ hz
  rw [map_smul,map_smul,←smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,inv_mul_le_iff₀ hp, mul_comm ‖v‖] at hh
  exact hh

theorem forward_inverse
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hw : W ∈ unitary R) (w : Pulse.Word (Fin q))
    {b : ℝ} (hu : ∀ v : E, ‖v‖ = 1 → ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ b) (v : E) :
    ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ b * ‖v‖ ∧
    ‖e (evolve F (reverseWord w) 1 v) - ρ (star W) (e v)‖ ≤ b * ‖v‖ := by

  have h (u : E) : ‖e (evolve F w 1 u) - ρ W (e u)‖ ≤ b * ‖u‖ :=
    homogeneous (e.toLinearMap.comp (evolve F w 1)) ((ρ W).toLinearMap.comp e.toLinearMap) hu u
  refine ⟨h v,?_⟩
  have hb : ρ W (ρ (star W) (e v)) = e v := by
    rw [← mul_apply_eq_comp, ← map_mul,Unitary.mul_star_self_of_mem hw, map_one, one_apply_eq_self]
  rw [inverse_evolve, ← hn _ hw, map_sub,hb,norm_sub_rev]
  have hh := h (pull F w 1 v)
  rw [← Module.End.mul_apply,evolve_pull,Module.End.one_apply,pull_norm] at hh
  exact hh

def square {J : Type*} (u : J → U) : ℝ := ∑' i, ‖u i‖^2

omit [NormedSpace ℂ E] [NormedSpace ℂ U] in
theorem amplify {J : Type*} {v : J → E} (hv : Summable fun i => ‖v i‖^2)
    {b : ℝ} (hb : 0 ≤ b) {u : J → U} (h : ∀ i, ‖u i‖ ≤ b * ‖v i‖) :
    (Summable fun i => ‖u i‖^2) ∧
      Real.sqrt (square u) ≤ b * Real.sqrt (square v) := by
  have h₂ (i : J) : ‖u i‖^2 ≤ b^2 * ‖v i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
  have hu := hv.mul_left (b^2)
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖u i‖) h₂ hu
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum h₂ hs hu)
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb] at ht
  exact ⟨hs,ht⟩

theorem segment_tolerance {n d : ℕ} (hL : 4 ≤ L) (hn : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + n * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hl' : 2 * (Nat.factorial (d+1):ℝ) ≤ L := by exact_mod_cast ht
  have hn' : (n:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast hn
  have hh : 1 + (n:ℝ) ≤ Real.exp L := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (L:ℝ) (by positivity) (d+1))
    rw [le_div_iff₀ (by positivity),pow_succ]
    calc
      _ ≤ (2*(L:ℝ)^d) * Nat.factorial (d+1) :=
        mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n:=d) hl]) (by positivity)
      _ = (L:ℝ)^d * (2 * Nat.factorial (d+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (by positivity)
  calc
    _ = (1 + (n:ℝ)) * Real.exp (-(A+1)*L) := by ring
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FourierSchur.QueryPulse

end
end

-- Query Pulse Segments
section

/-! # Lemma 6.1. Generating the pulse list for an entire product of segments -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

open QuerySegments

def pattern (L p q n : ℕ) : List (Fin q) :=
  (List.replicate n ((word L p (fun _ : Fin q => .constant) (fun _ => 0) 0 0).map Prod.fst)).flatten

theorem pattern_add (L p q n m : ℕ) :
    pattern L p q (n+m) = pattern L p q m ++ pattern L p q n := by
  simp only [pattern,Nat.add_comm n m,List.replicate_add,List.flatten_append]

variable [CompleteSpace U] [CompleteSpace E] {n : ℕ} {W : R}

theorem segments (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hu : Uses (ok ρ e Y L p m A Z) n W) :
    ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q n ∧
      w.length ≤ n * L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      ∀ v : E, ‖v‖ = 1 →
        ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ (n:ℝ) * Real.exp (-A*L) := by
  induction hu with
  | empty => exact ⟨[], rfl, by simp, by simp, by simp [evolve]⟩
  | one H V hk h0 hV hd =>
    obtain ⟨g,α,ν,s,hg,ha,hν,hs,hi⟩ := hk
    obtain ⟨hl,hw⟩ := word_bounds hL hq g hg α ha hν hs
    refine ⟨word L p g α ν s, ?_, by simpa using hl, hw, fun v hv => ?_⟩
    · simp only [pattern,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact schedule L p g _ α _ ν _ s _
    let y := fun t => pin e (ρ (V t) (e v))
    let B := fun t => (s:ℂ) • velocity Y g α ν t
    have hi' : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ρ (H t) (e v) = e (B t v) := by
      simpa only [B, LinearMap.smul_apply, Complex.coe_smul] using hi
    obtain ⟨hy₀,he,hy⟩ := restricted_orbit ρ e hρ hn h0 hV hd hi' v
    have cy : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
    have hy' : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • velocity Y g α ν t (y t)) t := by
      intro t ht
      simpa only [B, LinearMap.smul_apply, Complex.coe_smul] using hy t ⟨ht.1,ht.2.le⟩
    have he' := (piece F hL hq g hg α ha hν hs y cy hy' (by rw [show y 0 = _ from hy₀,hv]) h).2.2
    change y 0 = v at hy₀
    rw [hy₀] at he'
    rw [← he 1 ⟨zero_le_one,le_rfl⟩, ← map_sub, e.norm_map,Nat.cast_one,one_mul]
    exact he'
  | @join n m X V hx hV ih ik =>
    obtain ⟨u,hu,lu,au,eu⟩ := ih
    obtain ⟨w,hw,lw,aw,ew⟩ := ik
    refine ⟨w++u, by rw [List.map_append,hw,hu,pattern_add], ?_, ?_, ?_⟩
    · rw [List.length_append,add_mul,add_comm w.length]
      exact Nat.add_le_add lu lw
    · intro a ha
      exact (List.mem_append.mp ha).elim (aw a) (au a)
    · intro v hv
      rw [evolve_append,Module.End.mul_apply,map_mul,mul_apply_eq_comp,
        Nat.cast_add,add_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ X (e (evolve F w 1 v))) _).trans
        (add_le_add (eu _ ((evolve_norm ..).trans hv)) ?_)
      rw [← map_sub,hn _ hx.unit]
      exact ew v hv

end FourierSchur.QueryPulse

end
end

-- Query Segments Bridge
section

/-! # Passing the real symbol through a Hilbert space embedding

One intertwining identity per fixed generator suffices. The identity outside
the promised sector is never used.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open QueryCoefficients Duhamel QueryPulse Connection ConnectionCommute

variable {R : Type*} [CStarAlgebra R]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q L p m n : ℕ} {ρ : R →ₐ[ℂ] (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U}
  {A C T δ b : ℝ} {W X Y B P Q : R}

def Realizes (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)
    (Z : Fin q → R) (F : Fin q → End E) : Prop :=
  ∀ i v, ρ (Z i) (e v) = e (F i v)

def allowance (L p m : ℕ) (A C : ℝ) := ((L:ℝ)^small p m A C)⁻¹

theorem Signal.ok {Z : Fin q → R} {F : Fin q → End E} {H : ℝ → R}
    (hr : Realizes ρ e Z F) (h : Signal Z (allowance L p m A C) H) :
    QueryPulse.ok ρ e F L p m A C H := by
  obtain ⟨g,α,ν,s,hg,ha,hν,hs,hh⟩ := h
  refine ⟨g,α,ν,s,hg,ha,hν,hs,fun t _ v => ?_⟩
  rw [hh,← Complex.coe_smul s,← Complex.coe_smul s,map_smul,
    smul_apply,map_smul,velocity]
  congr 1
  simp only [← Complex.coe_smul (α _ * _),map_sum,sum_apply,
    LinearMap.sum_apply,map_smul,smul_apply,LinearMap.smul_apply,hr _ _]

theorem finite_pieces {Z : Fin (q+1) → R} {F : Fin (q+1) → End E}
    (hr : Realizes ρ e Z F) (h : Mesh T δ n) (hs : δ*|b| ≤ allowance L p m A C)
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    ∃ V, Uses (QueryPulse.ok ρ e F L p m A C) (3*n) V ∧
      ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by
  obtain ⟨V,hV,he⟩ := finite h hw
  exact ⟨V,hV.mono fun _ hk => Signal.ok hr (hk.signal hX hY h.short hs),he⟩

theorem split_pieces {Z : Fin 3 → R} {F : Fin 3 → End E}
    (hr : Realizes ρ e Z F) (h : Mesh T δ n) (hs : δ*|b| ≤ allowance L p m A C)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    ∃ V, Uses (QueryPulse.ok ρ e F L p m A C) (4*n) V ∧
      ‖V-W‖ ≤ twistCost B P Q * cutoff T := by
  obtain ⟨V,hV,he⟩ := split h hw
  exact ⟨V,hV.mono fun _ hk => Signal.ok hr (hk.signal hZ h.short hs),he⟩

end FourierSchur.QuerySegments

end
end

-- Query Capacity Phi
section

/-! # Lemma 6.1. Combining one rotation layer into a single two-pole problem

Reflection reverses the normalized transport and swaps its residues.
The earlier pair and all of its prefix are contained in the later
prefix, so total invariance gives all four cross-commutators.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacity
open Filter Finset TwistTree TwistSites HilbertConnection MixedConnection SiteConnection
open Connection ConnectionCommute
open scoped Topology

section
variable {R : Type*} [CStarAlgebra R] {X Y F : R}

theorem flip_phi (h : Phi X Y F) : Phi Y X (star F) := by
  obtain ⟨hx,hy,hf,U,hu,hd,ht⟩ := h
  refine ⟨hy,hx,Unitary.star_mem hf,(fun t => U (1-t)),?_,reflected_phi X Y U hd,?_⟩
  · change U (1-1/2) = 1
    rw [show (1:ℝ)-1/2=1/2 by norm_num,hu]
  · apply ht.star.congr'
    exact Eventually.of_forall (fun t => by simp [transport,stripped,star_mul])

theorem zero_phi (R : Type*) [CStarAlgebra R] : Phi (0:R) 0 1 := by
  refine ⟨by simp,by simp,(unitary R).one_mem,fun _ => 1,rfl,?_,?_⟩
  · intro t _
    simpa [Connection.phi] using hasDerivAt_const t (1:R)
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
    let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ _
    simp [transport,stripped]

theorem fold_phi (fs : List R) (X Y : Fin fs.length → R)
    (hf : ∀ i, Phi (X i) (Y i) (fs.get i))
    (hc : ∀ i j, i < j → Commute (X i) (X j) ∧ Commute (X i) (Y j) ∧
      Commute (Y i) (X j) ∧ Commute (Y i) (Y j)) :
    Phi (∑ i, X i) (∑ i, Y i) fs.reverse.prod := by
  induction fs with
  | nil => simpa using zero_phi R
  | cons z fs ih =>
    have hh := ih (fun i => X i.succ) (fun i => Y i.succ) (fun i => hf i.succ)
      (fun i j hij => hc i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    have e (Z : Fin (z::fs).length → R) :
        ∑ i, Z i = Z 0 + ∑ i : Fin fs.length, Z i.succ := Fin.sum_univ_succ (n:=fs.length) Z
    rw [e X,e Y,List.reverse_cons,List.prod_append,
      List.prod_singleton,add_comm (X 0),add_comm (Y 0)]
    have h (i : Fin fs.length) := hc 0 i.succ (Fin.succ_pos i)
    exact phi_product (Commute.sum_left _ _ _ fun i _ => (h i).1.symm)
      (Commute.sum_left _ _ _ fun i _ => (h i).2.2.1.symm)
      (Commute.sum_left _ _ _ fun i _ => (h i).2.1.symm)
      (Commute.sum_left _ _ _ fun i _ => (h i).2.2.2.symm) hh (hf 0)

end

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {n : ℕ} {P : Finset S}

theorem prior_away {A B : Fin n → Finset S}
    (hP : ∀ i, Disjoint P (A i ∪ B i))
    (hp : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) (i : Fin n) :
    Disjoint (before P A B i) (A i ∪ B i) := by
  refine disjoint_left.mpr ?_
  intro s hs ht
  rcases (mem_filter.mp hs).2 with h|⟨j,hj,h⟩
  · exact disjoint_left.mp (hP i) h ht
  · exact disjoint_left.mp (hp hj.ne) h ht

theorem prior_contains (P : Finset S) (A B : Fin n → Finset S) {i j : Fin n} (hij : i < j) :
    before P A B i ∪ (A i ∪ B i) ⊆ before P A B j := by
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hs with h|h
  · rcases (mem_filter.mp h).2 with h|⟨l,hl,h⟩
    · exact .inl h
    · exact .inr ⟨l,hl.trans hij,h⟩
  · exact .inr ⟨i,hij,h⟩

theorem pole_later (d : S → Bool) (I : Finset α) (h : ℝ)
    {U V W X Y : Finset S} (hu : Disjoint U V)
    (hs : U ∪ V ⊆ W) (hd : Disjoint W (X ∪ Y)) :
    Commute (pole d U V I h) (pole d W X I h) ∧
    Commute (pole d U V I h) (pole d X Y I h) := by
  have he {T : Finset S} (ht : T ⊆ X ∪ Y) (i j : α) :
      Commute (pole d U V I h) (block d T i j) := by
    have ht' := disjoint_union_left.mp (hd.mono hs ht)
    unfold pole residue coupling
    refine Commute.smul_left (Commute.smul_left ?_ _) _
    exact omega_other (block_commute d ht'.1) (block_commute d ht'.2) I i j
  have hf {T G : Finset S} (ht : ∀ i ∈ I, ∀ j ∈ I, Commute (pole d U V I h) (block d T i j))
      (hg : G ⊆ X ∪ Y) : Commute (pole d U V I h) (pole d T G I h) := by
    unfold pole residue coupling omega
    refine Commute.smul_right (Commute.smul_right (Commute.sum_right _ _ _ fun i hi =>
      Commute.sum_right _ _ _ fun j hj => ?_) _) _
    exact (ht i hi j hj).mul_right (he hg j i)
  exact ⟨hf (fun _ hi _ hj => pole_total d hu hs h hi hj) subset_union_left,
    hf (fun i _ j _ => he subset_union_left i j) subset_union_right⟩

theorem Steps.phi {fs : List (Op (Space S α))} {A B : Fin fs.length → Finset S}
    (hd : ∀ i, Disjoint (A i) (B i)) (hP : ∀ i, Disjoint P (A i ∪ B i))
    (hp : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))
    (hr : ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)) :
    Phi (∑ i, pole d (before P A B i) (A i) I h)
      (∑ i, pole d (A i) (B i) I h) fs.reverse.prod := by
  have ha (i) := prior_away hP hp i
  have hx (i) := (disjoint_union_right.mp (ha i)).1
  apply fold_phi
  · intro i
    specialize hr i
    cases b
    · exact hr
    · change Phi (pole d (B i) (A i) I h) (pole d (A i) (before P A B i) I h)
        (star (fs.get i)) at hr
      have hφ := flip_phi hr
      rw [star_star,pole_symm d (hx i).symm,pole_symm d (hd i).symm] at hφ
      exact hφ
  · intro i j hij
    have hs := prior_contains P A B hij
    have hc := pole_later d I h (hx i) ((union_subset subset_union_left
      (subset_union_left.trans subset_union_right)).trans hs) (ha j)
    exact ⟨hc.1,hc.2,pole_later d I h (hd i) (subset_union_right.trans hs) (ha j)⟩

end FourierSchur.QueryCapacity
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates TwistTree TwistSites HilbertConnection MixedConnection
open ConnectionCommute DyadicPrefix
open TransportBracket (Signed)

variable {α : Type} [Fintype α] [DecidableEq α] {I : Finset α} {h : ℝ} {k : ℕ}

theorem Round.full {fs : List (Op (Space (Sites k) α))} (hr : Round I h fs) :
    ∃ (b : Bool) (A B : Fin fs.length → Finset (Sites k))
      (f : Sites k → Fin (2^Nat.clog 2 k)) (u x y : Sites k → ℂ),
      Phi (∑ i, pole Prod.fst (before ∅ A B i) (A i) I h)
        (∑ i, pole Prod.fst (A i) (B i) I h) fs.reverse.prod ∧
      Signed u ∧ Signed x ∧ Signed y ∧ (∀ s, x s * y s = 0) ∧
      (∀ s, u s ≠ 0 → s ∈ zone k b) ∧ (∀ s, x s ≠ 0 → s ∈ zone k b) ∧
      (∀ s, y s ≠ 0 → s ∈ zone k b) ∧
      (∀ i : Fin fs.length, ∀ s,
        oneBlock f x (Fin.castLE hr.2.1 i) s = (if s ∈ A i then 1 else 0) ∧
        oneBlock f y (Fin.castLE hr.2.1 i) s = (if s ∈ B i then 1 else 0) ∧
        preceding f u (Fin.castLE hr.2.1 i) s = (if s ∈ before ∅ A B i then 1 else 0)) ∧
      (∀ j : Fin (2^Nat.clog 2 k), fs.length ≤ j.val → oneBlock f x j = 0 ∧ oneBlock f y j = 0) ∧
      Pulse (mask I (oneBlock f x) (oneBlock f y)) ∧
      ∀ l, Pulse (mask I (leftHalf f u l) (rightHalf f x l)) := by
  obtain ⟨b,A,B,hd,hP,he,hp,hg⟩ := hr.2.2
  obtain ⟨f,u,x,y,hu,hx,hy,hxy,hu',hx',hy',h₁,h₂⟩ :=
    QueryRotation.masks hr.2.1 hd he hp
  exact ⟨b,A,B,f,u,x,y,Steps.phi hd hP hp hg,hu,hx,hy,hxy,hu',hx',hy',h₁,h₂,
    siblings I f x y hxy,dyadic I f u x⟩

end FourierSchur.QueryCapacity

end
end

-- Query Flow Global
section

/-! # Lemma 6.1. The global operator corresponding to a word endomorphism -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir
variable {k d : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)

def physicalEquiv (d : ℕ) : V k d ≃ₗ[ℂ] MixedConnection.Space S (Fin d) where
  toLinearMap := physical e
  invFun u := (vec k d).symm (fun x => u (x ∘ e.symm))
  left_inv v := by
    apply (vec k d).injective
    rw [LinearEquiv.apply_symm_apply]
    funext x
    change vec k d v ((x ∘ e.symm) ∘ e) = _
    simp [Function.comp_def]
  right_inv u := by
    apply PiLp.ext
    intro x
    change vec k d ((vec k d).symm (fun y => u (y ∘ e.symm))) (x ∘ e) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Function.comp_def]

theorem physical_surjective (d : ℕ) : Function.Surjective (physical (d:=d) e) :=
  (physicalEquiv e d).surjective

def global : Module.End ℂ (V k d) →ₗ[ℂ]
    HilbertConnection.Op (MixedConnection.Space S (Fin d)) where
  toFun H := LinearMap.toContinuousLinearMap
    ((physical e).comp (H.comp (physicalEquiv e d).symm.toLinearMap))
  map_add' H K := by
    apply ContinuousLinearMap.ext
    intro u
    exact map_add (physical e) (H ((physicalEquiv e d).symm u)) (K ((physicalEquiv e d).symm u))
  map_smul' c H := by
    apply ContinuousLinearMap.ext
    intro u
    exact map_smul (physical e) c (H ((physicalEquiv e d).symm u))

theorem global_apply (H : Module.End ℂ (V k d)) (v : V k d) :
    global e H (physical e v) = physical e (H v) := by
  change physical e (H ((physicalEquiv e d).symm ((physicalEquiv e d) v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem global_unique (H : Module.End ℂ (V k d))
    (U : HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (h : ∀ v, U (physical e v) = physical e (H v)) : U = global e H := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := physical_surjective e d u
  exact (h v).trans (global_apply e H v).symm

theorem global_mul (H K : Module.End ℂ (V k d)) :
    global e (H*K) = global e H * global e K := by
  symm
  apply global_unique
  intro v
  change global e H (global e K (physical e v)) = _
  rw [global_apply,global_apply]
  rfl

theorem global_oriented (b : S → Bool) (a : Fin k) (i j : Fin d) :
    global e (TransportWords.letters (b ∘ e) a i j) = MixedConnection.oriented b (e a) i j :=
  (global_unique e _ _ (oriented_action e b a i j)).symm

end FourierSchur.QueryFlow

end
end

-- Query Pulse Control
section

/-!
# Lemma 6.1. Common digital pulse schedule with arbitrary reference

The count n is the number of regularized pieces before compiling their
pulses. Their accuracy budget includes one unit of exponential slack.
The lower threshold in L may depend on the polynomial degree of the
number of pieces, which can itself depend on the desired accuracy.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

open QuerySegments

variable [CompleteSpace U] [CompleteSpace E] {n d : ℕ} {W : R}

theorem compile_segments (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hu : Uses (ok ρ e Y L p m (A+1) Z) n W) (hd : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) :
    ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q n ∧
      w.length ≤ L^(d + expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      let z := quantize (angleBits L (d + expn p) m (A+1) Z) w
      (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
      ∀ v : E, ‖e (evolve F z 1 v) - ρ W (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
        ‖e (evolve F (reverseWord z) 1 v) - ρ (star W) (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ := by
  obtain ⟨w,hw,hl,ha,he⟩ := segments ρ e hρ hn F hL hq h hu
  have hw' : w.length ≤ L^(d + expn p) := by
    rw [pow_add]
    exact hl.trans (Nat.mul_le_mul_right _ hd)
  let z := quantize (angleBits L (d + expn p) m (A+1) Z) w
  have hz : ∀ a ∈ z, |a.2| ≤ 1 := quantize_angles _ _ ha
  refine ⟨w,hw,hw',ha,hz,inverse_angles z hz,?_⟩
  apply forward_inverse ρ e hn F hu.unit z
  intro v hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e (evolve F w 1 v)) _).trans ?_
  rw [← map_sub, e.norm_map]
  exact (add_le_add (digital_error F h w ha _ hw' (A+1) v hv)
    (he v hv)).trans (segment_tolerance hL hd ht A)

/-- Either orientation, including the reversed order of the pulses. -/
def orient (backward : Bool) (w : Pulse.Word (Fin q)) :=
  if backward then reverseWord w else w

def target (backward : Bool) (W : R) :=
  if backward then star W else W

def orientedPattern (backward : Bool) (L p q n : ℕ) :=
  if backward then (pattern L p q n).reverse else pattern L p q n

theorem shared (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q))
    (hw : w.map Prod.fst = pattern L p q n) :
    (orient b (quantize k w)).map Prod.fst = orientedPattern b L p q n := by
  cases b <;> simp [orient,orientedPattern,reverseWord,quantize,Function.comp_def,hw]

theorem controlled {κ : Type*} (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (W : κ → R) (hu : ∀ i, Uses (ok ρ e Y L p m (A+1) Z) n (W i)) (hd : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) :
    ∃ w : κ → Pulse.Word (Fin q), ∀ b : Bool,
      let z := fun i => orient b (quantize (angleBits L (d + expn p) m (A+1) Z) (w i))
      (∀ i, (z i).map Prod.fst = orientedPattern b L p q n ∧
        (z i).length ≤ L^(d + expn p) ∧ (∀ a ∈ z i, |a.2| ≤ 1)) ∧
      ∀ {J : Type*} (c : J → κ) (v : J → E), Summable (fun j => ‖v j‖^2) →
        let err := fun j => e (evolve F (z (c j)) 1 (v j)) -
          ρ (target b (W (c j))) (e (v j))
        (Summable fun j => ‖err j‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v) := by

  choose w hw using fun i => compile_segments ρ e hρ hn F hL hq h (hu i) hd ht
  refine ⟨w,fun b => ⟨fun i => ⟨shared b _ _ (hw i).1,?_,?_⟩,?_⟩⟩
  · cases b <;> simpa [orient,reverseWord,quantize] using (hw i).2.1
  · cases b
    · exact (hw i).2.2.2.1
    · exact (hw i).2.2.2.2.1
  · intro J c v hv
    apply amplify hv (Real.exp_pos _).le
    intro j
    cases b
    · exact ((hw (c j)).2.2.2.2.2 (v j)).1
    · exact ((hw (c j)).2.2.2.2.2 (v j)).2

end FourierSchur.QueryPulse

end
end

-- Query Flow Coordinates
section

/-! # Lemma 6.1. The operator realization on named physical sites -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir
variable {k d q : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)
  {T : Submodule ℂ (V k d)}

theorem realizes (H : Fin q → Module.End ℂ (V k d)) (hi : ∀ i, Preserves T (H i))
    (Z : Fin q → HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (hz : ∀ i v, Z i (physical e v) = physical e (Complex.I • H i v)) :
    QuerySegments.Realizes (E := Sector T) (U := MixedConnection.Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (MixedConnection.Space S (Fin d))))
      (embed e T) Z (Y H hi) := by
  intro i v
  change Z i (embed e T v) = embed e T (skewOp (H i) (hi i) v)
  rw [embed_eq,embed_eq,hz,coord_skew]

end FourierSchur.QueryFlow

end
end

-- Query Rotation Global
section

/-! # Lemma 6.1. Exact physical poles for a rotation layer

The word convention transposes the matrix indices in each mask. The
exchange of the two indices of the double sum compensates for both
transposes without reversing the order of the operator product.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection Collective TransportNorm TransportLevel
open TwistSites (pole)

variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} (e : Fin k ≃ S)
  {b : S → Bool} {D : ℝ} {E : Finset S} {A B : Fin m → Finset S}

theorem block_global (b : S → Bool) (P : Finset S) (i j : Fin d) :
    MixedConnection.block b P i j = QueryFlow.global e
      (mask (letters (b ∘ e)) univ (flag (P.map e.symm.toEmbedding)) j i) := by
  rw [MixedConnection.block,Collective.mask]
  simp only [flag,ite_smul,one_smul,zero_smul]
  rw [← sum_filter,show univ.filter (fun x => x ∈ P.map e.symm.toEmbedding) =
    P.map e.symm.toEmbedding by ext; simp,sum_map]
  simp only [map_sum,global_oriented,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]

theorem coupling_global (b : S → Bool) (P Q : Finset S) :
    coupling b P Q (univ : Finset (Fin d)) =
      QueryFlow.global e (coupled (fun _ _ : Fin d => 1)
        (mask (letters (b ∘ e)) univ (flag (P.map e.symm.toEmbedding)))
        (mask (letters (b ∘ e)) univ (flag (Q.map e.symm.toEmbedding)))) := by
  simp only [coupling,SiteConnection.omega,coupled,one_smul,map_sum,global_mul,← block_global]
  rw [sum_comm]

theorem pole_global (hD : 0 < D) (b : S → Bool) (P Q : Finset S) (h : ℝ) :
    pole b P Q (univ : Finset (Fin d)) h =
      (-D*h) • (Complex.I • QueryFlow.global e (ham (letters (b ∘ e)) (D:ℂ)⁻¹
        (flag (P.map e.symm.toEmbedding)) (flag (Q.map e.symm.toEmbedding)) 1 1)) := by
  rw [pole,Connection.residue,coupling_global e,ham,map_smul,← Complex.coe_smul h,
    ← Complex.coe_smul (-D*h)]
  simp only [Pi.one_apply,one_mul,smul_smul]
  congr 1
  have hD' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast
  field_simp

theorem before_map (A B : Fin m → Finset S) (i : Fin m) :
    (before ∅ A B i).map e.symm.toEmbedding =
      before ∅ (fun j => (A j).map e.symm.toEmbedding) (fun j => (B j).map e.symm.toEmbedding) i := by
  ext s
  simp [before,mem_map_equiv]

theorem global_rotations (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) := by
  let U := fun i => (A i).map e.symm.toEmbedding
  let W := fun i => (B i).map e.symm.toEmbedding
  let T := E.map e.symm.toEmbedding
  have hb' : ∀ i ∈ T, ∀ j ∈ T, (b ∘ e) i = (b ∘ e) j :=
    fun _ hi _ hj => hb _ (mem_map_equiv.mp hi) _ (mem_map_equiv.mp hj)
  have hd' : ∀ i, Disjoint (U i) (W i) := fun i => (disjoint_map _).mpr (hd i)
  have he' : ∀ i, U i ∪ W i ⊆ T := by
    intro i
    dsimp only [U,W]
    rw [← map_union]
    exact map_subset_map.mpr (he i)
  have hp' : Pairwise (fun i j => Disjoint (U i ∪ W i) (U j ∪ W j)) := by
    intro i j hij
    dsimp only [U,W]
    rw [← map_union,← map_union]
    exact (disjoint_map _).mpr (hp hij)
  have hδ : star (D:ℂ)⁻¹ = (D:ℂ)⁻¹ := by simp
  obtain ⟨H,hH,h₁,h₂⟩ := rotations hδ hb' d hl hd' he' hp'
  refine ⟨H,hH,?_,?_⟩
  · simp only [pole_global e hD,before_map,← Finset.smul_sum,← map_sum]
    rw [← h₁]
  · simp only [pole_global e hD,← Finset.smul_sum,← map_sum]
    rw [← h₂]

end FourierSchur.QueryRotation

end
end

-- Query Segments Approx
section

/-! # A polynomial pulse schedule for each regularized connection

The generator-index pattern, length, mesh, and global error apply uniformly
to the whole range of the scale b. Only the pulse angles depend on b.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegments
open QueryPulse Duhamel Connection ConnectionCommute Pulse

structure Parameters (L p m r : ℕ) (A C K : ℝ) : Prop where
  long : 4 ≤ L
  accuracy : 0 ≤ A
  tail : 0 ≤ K
  horizon : 2*(A + 1 + K) ≤ L
  tolerance : 2 * Nat.factorial (depth p m r A C + 4) ≤ L

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {q L p m n r : ℕ} {A C K b : ℝ} {W X Y B P Q : U →L[ℂ] U}
  {e : E →ₗᵢ[ℂ] U}

def lengthExponent (p m r : ℕ) (A C : ℝ) := depth p m r A C + 3 + expn p

def Compiled (e : E →ₗᵢ[ℂ] U) {G : Fin q → End E} (F : Flow G) (L p m r j : ℕ)
    (A C : ℝ) (W : U →L[ℂ] U) : Prop :=
  ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q (j * meshSize L p m r A C) ∧
    w.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    let z := quantize (angleBits L (lengthExponent p m r A C) m (A+1) C) w
    (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F z 1 v) - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord z) 1 v) - star W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖

omit [CompleteSpace U] [CompleteSpace E] in
theorem residual {V : U →L[ℂ] U} (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L))
    (v : E) {x : U} (hx : ‖x - V (e v)‖ ≤ Real.exp (-A*L) * ‖v‖) :
    ‖x - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ := by
  have h1 := (V-W).le_opNorm (e v)
  rw [e.norm_map,sub_apply] at h1
  have h2 : ‖V-W‖ ≤ Real.exp (-A*L) := he.trans (Real.exp_le_exp.mpr (by linarith))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (e v)) _).trans ?_
  rw [two_mul,add_mul]
  exact add_le_add hx (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))

theorem compile {G : Fin q → End E} (F : Flow G) {j : ℕ} (hj : j ≤ 4)
    (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    {V : U →L[ℂ] U}
    (hv : Uses (QueryPulse.ok (AlgHom.id ℂ (U →L[ℂ] U)) e G L p m (A+1) C)
      (j * meshSize L p m r A C) V)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) : Compiled e F L p m r j A C W := by
  have hc := count p m r A C hl.long hj
  obtain ⟨w,hw,hw',ha,hz,hz',hy⟩ := compile_segments (AlgHom.id ℂ (U →L[ℂ] U)) e continuous_id
    (fun _ ht x => ContinuousLinearMap.norm_map_of_mem_unitary ht x) F hl.long hq hg hv hc hl.tolerance
  refine ⟨w,hw,hw',ha,hz,hz',fun v => ?_⟩
  have hs : ‖star V - star W‖ ≤ Real.exp (-(A+1)*L) := by rw [← star_sub,norm_star]; exact he
  exact ⟨residual he v (hy v).1,residual hs v (hy v).2⟩

theorem compile_finite {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    Compiled e F L p m r 3 A C W := by
  obtain ⟨V,hv,he⟩ := finite_pieces hr (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hX hY hw
  exact compile F (by decide) hl hq hg hv (he.trans (tail_error ht A))

theorem compile_split {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    Compiled e F L p m r 4 A C W := by
  obtain ⟨V,hv,he⟩ := split_pieces hr (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hZ hw
  exact compile F (by decide) hl (by simpa using hq) hg hv (he.trans (tail_error ht A))

end FourierSchur.QuerySegments

end
end

-- Query Flow Realizes
section

/-! # Lemma 6.1. Global skew generators and their restriction to a sector -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportAdjoint
open scoped InnerProductSpace
variable {k d q : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)
  {T : Submodule ℂ (V k d)}

theorem realizes_global (H : Fin q → Module.End ℂ (V k d)) (hi : ∀ i, Preserves T (H i)) :
    QuerySegments.Realizes (E := Sector T) (U := MixedConnection.Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (MixedConnection.Space S (Fin d))))
      (embed e T) (fun i => Complex.I • global e (H i)) (Y H hi) := by
  apply realizes
  intro i v
  rw [smul_apply,global_apply,map_smul]

theorem physical_inner (v u : V k d) :
    ⟪physical e v,physical e u⟫_ℂ = form v u := by
  change ⟪reorder e d (TransportWords.wordMap k d v),
    reorder e d (TransportWords.wordMap k d u)⟫_ℂ = _
  rw [LinearIsometry.inner_map_map]
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  rfl

theorem global_star {H K : Module.End ℂ (V k d)} (h : Adj H K) :
    star (global e H) = global e K := by
  apply global_unique
  intro v
  apply ext_inner_right ℂ
  intro w
  obtain ⟨u,rfl⟩ := physical_surjective e d w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    global_apply,physical_inner,physical_inner]
  have he := h u v
  rw [← physical_inner e,← physical_inner e] at he
  have hf := congrArg (star : ℂ → ℂ) he
  rw [Complex.star_def,inner_conj_symm,inner_conj_symm,
    physical_inner,physical_inner] at hf
  exact hf

end FourierSchur.QueryFlow

end
end

-- Query Rotation Route
section

/-! # Lemma 6.1. Pair supports of each of the actual fixed Hamiltonians -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection TransportNorm TransportLevel DyadicPrefix

variable {S : Type} [DecidableEq S] {k d m n : ℕ} {E : Finset S} {p : S → ℂ}

def BitsOn (E : Finset S) (p : S → ℂ) := ∀ i, p i = 0 ∨ p i = 1 ∧ i ∈ E

theorem active_bits {A : Fin m → Finset S} (he : ∀ i, A i ⊆ E) :
    BitsOn E (active A) := by
  intro i
  by_cases h : ∃ j, i ∈ A j
  · exact .inr ⟨if_pos h,he h.choose h.choose_spec⟩
  · exact .inl (if_neg h)

theorem BitsOn.pick (hp : BitsOn E p) (f : S → Fin (2^n)) (j : Fin (2^n)) :
    BitsOn E (oneBlock f p j) := by
  intro s
  by_cases h : f s = j
  · simpa only [oneBlock,if_pos h] using hp s
  · exact .inl (if_neg h)

theorem BitsOn.mul (hp : BitsOn E p) {q : S → ℂ} (hq : ∀ i, q i = 0 ∨ q i = 1) :
    BitsOn E (fun i => q i * p i) := by
  intro i
  rcases hq i with h|h
  · exact .inl (by simp [h])
  · simpa only [h,one_mul] using hp i

theorem BitsOn.signed (hp : BitsOn E p) (e : Fin k ≃ S) : Signed (p ∘ e) :=
  fun i => (hp (e i)).imp_right (fun h => Or.inl h.1)

theorem BitsOn.mem (hp : BitsOn E p) (e : Fin k ≃ S) {i : Fin k} (hi : (p ∘ e) i ≠ 0) :
    i ∈ E.map e.symm.toEmbedding :=
  mem_map_equiv.mpr ((hp (e i)).resolve_left hi).2

variable [Fintype S]

theorem BitsOn.eq (hp : BitsOn E p) (e : Fin k ≃ S) :
    flag ((univ.filter fun s => p s ≠ 0).map e.symm.toEmbedding) = p ∘ e := by
  funext i
  rcases hp (e i) with h|⟨h,_⟩ <;> simp [flag,mem_map_equiv,h]

def Routed (e : Fin k ≃ S) (n : ℕ) (E : Finset S) (b : S → Bool) (δ : ℂ) (H : Op (V k d)) : Prop :=
  ∃ P Q : Fin (2^n) → Finset S,
    QueryCapacity.Pulse (fun j => ⟨P j,Q j,(univ : Finset (Fin d))⟩) ∧
    (∀ j, P j ∪ Q j ⊆ E) ∧
    QueryFlow.global e H = δ • ∑ j, coupling b (P j) (Q j) univ

variable (e : Fin k ≃ S) {b : S → Bool} {δ : ℂ}

theorem route_sum (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (P Q : Fin (2^n) → S → ℂ) (hp : ∀ j, BitsOn E (P j)) (hq : ∀ j, BitsOn E (Q j))
    (hc : QueryCapacity.Pulse (QueryCapacity.mask (univ : Finset (Fin d)) P Q))
    (hg : Generator (letters (d:=d) (b ∘ e)) δ
      (∑ j, ham (letters (b ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1)) :
    let H := ∑ j, ham (letters (d:=d) (b ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1
    Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ H ∧ Routed e n E b δ H := by
  let U := fun j => univ.filter fun s => P j s ≠ 0
  let W := fun j => univ.filter fun s => Q j s ≠ 0
  constructor
  · refine fixed_sum hδ (fun _ hi _ hj => hb _ (mem_map_equiv.mp hi) _ (mem_map_equiv.mp hj))
      (fun j => P j ∘ e) (fun j => Q j ∘ e) (fun j => (hp j).signed e)
      (fun j => (hq j).signed e) ?_ (fun j _ hi => (hp j).mem e hi)
      (fun j _ hi => (hq j).mem e hi) hg
    intro j i
    by_contra hn
    exact disjoint_left.mp (hc.1 j)
      (mem_filter.mpr ⟨mem_univ (e i),left_ne_zero_of_mul hn⟩)
      (mem_filter.mpr ⟨mem_univ (e i),right_ne_zero_of_mul hn⟩)
  · refine ⟨U,W,hc,?_,?_⟩
    · intro j
      exact union_subset (fun _ hs => ((hp j _).resolve_left (mem_filter.mp hs).2).2)
        (fun _ hs => ((hq j _).resolve_left (mem_filter.mp hs).2).2)
    rw [map_sum,Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [ham,map_smul,Pi.one_apply,one_mul,coupling_global e,U,W,(hp j).eq e,(hq j).eq e]

theorem route_all (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (f : S → Fin (2^n)) {u x y : S → ℂ}
    (hu : BitsOn E u) (hx : BitsOn E x) (hy : BitsOn E y) (hd : ∀ s, x s * y s = 0) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ j, ham (letters (b ∘ e)) δ (preceding f u j ∘ e) (oneBlock f x j ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters (b ∘ e)) δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1) = H 0 := by
  let L := letters (d:=d) (b ∘ e)
  let W := ∑ j, ham L δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1
  refine ⟨Fin.cases W (layer L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e)),?_,?_,rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      exact route_sum e hδ hb d _ _ (hx.pick f) (hy.pick f) (siblings _ f x y hd)
        (sibling_generator L δ (one_small d) (one_small d) (f ∘ e)
          (hx.signed e) (hy.signed e) (fun i => hd (e i)))
    | succ l =>
      exact route_sum e hδ hb d (leftHalf f u l) (rightHalf f x l)
        (fun j => hu.mul (q := fun s => Dyadic.p n l j (f s)) fun s => Dyadic.p_binary n l j (f s))
        (fun j => hx.mul (q := fun s => Dyadic.q n l j (f s)) fun s => Dyadic.q_binary n l j (f s))
        (dyadic _ f u x l)
        (layer_generator L δ (one_small d) (one_small d) (f ∘ e) (hu.signed e) (hx.signed e) l)
  · exact regroup L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e)

variable {A B : Fin m → Finset S}

theorem finite_routed (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (before ∅ A B i) ∘ e) (flag (A i) ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (A i) ∘ e) (flag (B i) ∘ e) 1 1) = H 0 := by
  let C := fun i => A i ∪ B i
  have ha : ∀ i, A i ⊆ C i := fun _ => subset_union_left
  have hb' : ∀ i, B i ⊆ C i := fun _ => subset_union_right
  have hxy : ∀ s, active A s * active B s = 0 := by
    intro s
    by_cases h : ∃ i, s ∈ A i
    · obtain ⟨i,hi⟩ := h
      have h' : ¬ ∃ j, s ∈ B j := by
        rintro ⟨j,hj⟩
        by_cases e : i = j
        · subst j
          exact disjoint_left.mp (hd i) hi hj
        · exact disjoint_left.mp (hp e) (ha _ hi) (hb' _ hj)
      simp [active,h']
    · simp [active,h]
  obtain ⟨H,hH,h₁,h₂⟩ := route_all e hδ hb d (label hl C) (active_bits he)
    (active_bits (fun i => (ha i).trans (he i))) (active_bits (fun i => (hb' i).trans (he i))) hxy
  have hj (j : Fin (2^n)) (h : j ∉ Set.range (Fin.castLE hl)) : m ≤ j.val :=
    le_of_not_gt (fun ht => h ⟨⟨j.val,ht⟩,rfl⟩)
  refine ⟨H,hH,?_,?_⟩
  · rw [← h₁]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [block_empty hl hp ha j (hj j h)]
      simp [ham,Collective.coupled,Collective.mask,Function.comp_def]
    · intro i
      rw [funext (block_eq hl hp ha i),funext (preceding_eq hl hp i)]
  · rw [← h₂]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [block_empty hl hp ha j (hj j h)]
      simp [ham,Collective.coupled,Collective.mask,Function.comp_def]
    · intro i
      rw [funext (block_eq hl hp ha i),funext (block_eq hl hp hb' i)]

end FourierSchur.QueryRotation

namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportNorm TransportLevel
open TwistSites (pole)
variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} {E : Finset S}
  (e : Fin k ≃ S) {b : S → Bool} {D : ℝ} {A B : Fin m → Finset S}

theorem flag_map (P : Finset S) :
    flag (P.map e.symm.toEmbedding) = flag P ∘ e := by
  funext i
  simp [flag,mem_map_equiv]

theorem global_routed (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) ∧
      ∀ j, Routed e n E b (D:ℂ)⁻¹ (H j) := by
  have hδ : star (D:ℂ)⁻¹ = (D:ℂ)⁻¹ := by simp
  obtain ⟨H,hH,h₁,h₂⟩ := finite_routed e hδ hb d hl hd he hp
  refine ⟨H,fun i => (hH i).1,?_,?_,fun i => (hH i).2⟩
  · simp only [pole_global e hD,flag_map,← Finset.smul_sum,← map_sum]
    rw [h₁]
  · simp only [pole_global e hD,flag_map,← Finset.smul_sum,← map_sum]
    rw [h₂]

end FourierSchur.QueryRotation

end
end

-- Query Segments Lift
section

/-! # Applying G.1 to the actual generators controlled by Lemma F.6 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

def Built (T : Submodule ℂ (V k d)) (H : Fin q → Module.End ℂ (V k d))
    (L p r j : ℕ) (A C : ℝ) (W : HilbertConnection.Op (Space S (Fin d))) : Prop :=
  ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
    Compiled (E := Sector T) (U := Space S (Fin d)) (embed e T)
      (pulses H hi ha) L p 9 r j A (5*C+1) W

theorem fixed_invariant {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Module.End ℂ (V k d)} {z : ℂ}
    (hh : Fixed s b z H) : Preserves (pairSpace s d w) H := by
  intro v hv
  have hu := (pairSpace s d w).smul_mem (-Complex.I) (hh.2.2.2 w v hv)
  simpa only [LinearMap.smul_apply,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using hu

theorem fixed_generator {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Module.End ℂ (V k d)} {z : ℂ}
    (hh : Fixed s b z H) : TransportBracket.Generator (TransportWords.letters b) z H := by
  have hg := TransportRectangles.scale hh.2.2.1 (show ‖-Complex.I‖ ≤ 1 by simp)
  simpa only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using hg

structure Data (k d w L p r : ℕ) (C D A h : ℝ) : Prop where
  params : Parameters L p 9 r A (5*C+1) (1 + 12*C)
  nonnegative : 0 ≤ C
  positive : 1 ≤ D
  letters : (d : ℝ) ≤ D
  width : (w : ℝ) ≤ D
  capacity : (k : ℝ) ≤ 2 * D^2
  bound : D ≤ Real.exp (C*L)
  sites : (k : ℝ) ≤ Real.exp (C*L)
  parameter : |h| ≤ 1
  scale : |-D*h| ≤ (L:ℝ)^r

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Balance
section

/-! # Regular singular sector lifting -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem raw_finite {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Z i.succ)
    (hy : Y = (-D*h) • Z 0)
    (hw : Phi X Y W) :
    Compiled (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r 3 A (5*C+1) W := by
  let _ := QueryFlow.complete T
  have hc := compile_finite (L := L) (A := A) (C := 5*C+1) (K := 1+12*C) (p := p)
    (m := 9) (q := q) (r := r) (W := W) (X := X) (Y := Y) (E := Sector T) (U := Space S (Fin d)) (G := G)
    (e := τ) (Z := Z) (b := -D*h)
    F hd.params hq hg hr hd.scale ht hx hy hw
  exact hc

theorem finite_sector {T : Submodule ℂ (V k d)}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : Built e T H L p r 3 A C W := by
  refine ⟨hi,ha,?_⟩
  exact raw_finite (T := T) (embed e T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun i => Complex.I • global e (H i)) hd hq hg (realizes_global e H hi) ht hx hy hw

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Basis
section

/-! # Three-frequency sector lifting -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem raw_split {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • Z i)
    (hw : Split B P Q W) :
    Compiled (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r 4 A (5*C+1) W := by
  let _ := QueryFlow.complete T
  have hc := compile_split (L := L) (A := A) (C := 5*C+1) (K := 1+12*C) (p := p)
    (m := 9) (r := r) (W := W) (B := B) (P := P) (Q := Q) (E := Sector T) (U := Space S (Fin d))
    (G := G) (e := τ)
    (Z := Z) (b := -D*h)
    F hd.params hq hg hr hd.scale ht hz hw
  exact hc

theorem alphabet_sector {T : Submodule ℂ (V k d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : Built e T H L p r 4 A C W := by
  refine ⟨hi,ha,?_⟩
  exact raw_split (T := T) (embed e T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun i => Complex.I • global e (H i)) hd hq hg (realizes_global e H hi) ht hz hw

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Flow
section

/-! # F.6 uniform bounds transferred to the physical word subspaces -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem rotation {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed s b (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : Built e (pairSpace s d w) H L p r 3 A C W := by
  let T := pairSpace s d w
  have hi : ∀ j, Preserves T (H j) := fun j => fixed_invariant (hf j)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_rotations (L := L) (C := C) (D := D) (s := s) (w := w) (b := b) H hi hd.params.long hd.positive hd.letters hd.width hd.bound
    (fun j => fixed_generator (hf j))
  exact finite_sector (T := T) (H := H) e hd hq hi ha hg ht hx hy hw

theorem alphabet {ι J : Type} [Fintype ι] [Fintype J]
    {T : ι → Finset (Fin k)} {o : ι → Bool} {U : J → Finset ι} {I : J → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U I) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (I j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U I (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : Built e (familySpace T d w) H L p r 4 A C W := by
  have hi := alphabet_invariant (D := D) (b := o) (w := w) H hst (fun j => (hf j).2)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_alphabet (L := L) (C := C) (D := D) (w := w) (b := o) H hst hpart hsize hne hd.params.long hd.positive hd.letters hd.width
    hd.bound hd.capacity (fun j => (hf j).2)
  exact alphabet_sector (T := familySpace T d w) (H := H) e hd hq hi ha hg ht hz hw

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Rotation
section

/-! # Digital pulse schedules for the actual balancing moves of both arms -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.QuerySegmentsRotation
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem power (hk : 0 < k) : 2^Nat.clog 2 k ≤ 2*k := by
  by_cases hc : Nat.clog 2 k = 0
  · rw [hc,pow_zero]; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [hn,pow_succ']
  apply Nat.mul_le_mul_left
  by_contra! hm
  have he := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm.le
  omega

def source (k : ℕ) : Fin (2*k) ≃ Sites k :=
  (finCongr (show 2*k = Fintype.card (Sites k) by simp [Sites])).trans (Fintype.equivFin _).symm

theorem rescale {n : ℕ} (U V : Fin n → Finset (Sites k))
    (Z : HilbertConnection.Op (Space (Sites k) (Fin d)))
    (hz : (∑ i, pole Prod.fst (U i) (V i) univ 1) = (-D*(1:ℝ)) • Z) (h : ℝ) :
    (∑ i, pole Prod.fst (U i) (V i) univ h) = (-D*h) • Z := by
  have hh := congrArg (h • ·) hz
  rw [smul_smul,mul_comm h,mul_one,Finset.smul_sum] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun i _ => by rw [pole,pole,Connection.residue,
    Connection.residue,one_smul,smul_comm h]

theorem arm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        Built (source k) (TransportLevel.pairSpace s d w) H L p r 3 A C W := by
  have hzone : ∀ i ∈ zone k b, ∀ j ∈ zone k b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hH,hX,hY,hR⟩ := QueryRotation.global_routed (source k) (b := Prod.fst)
    hD hzone d 1 hl hu he hp
  refine ⟨H,hH,hR,?_⟩
  intro h w L p r C A W hd hq hw
  refine rotation (source k) hd hq hH ?_ (rescale _ _ _ hX h) (rescale _ _ _ hY h) hw
  have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr (source k),Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp',hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  have hv : (Fintype.card (Fin n):ℝ) ≤ volume (Sites k) (Fin d) := by
    unfold volume
    rw [← Fintype.card_congr (source k),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast (hl.trans (power hk)).trans (Nat.le_mul_of_pos_left _ hd')
  have hn := QuerySegmentsTail.nonnegative (Sites k) (Fin d)
  have h1 := pole_bound Prod.fst (before ∅ U V) U (univ : Finset (Fin d)) hd.parameter hv
  have h2 := pole_bound Prod.fst U V (univ : Finset (Fin d)) hd.parameter hv
  have h3 := pow_le_pow_left₀ hn hp' 3
  have h4 := pow_le_pow_right₀ hp1 (by decide : (3:ℕ) ≤ 6)
  exact le_trans (by linarith [one_le_pow₀ (n := 3) hp1]) hp2

end FourierSchur.QuerySegmentsRotation

end
end

-- Interaction Layer Ledger Axis
section

/-! Deterministic Hamiltonians at every balancing row. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection TransportNorm TransportLevel DyadicPrefix QueryRotation
open TwistSites (pole)
section
variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} {E : Finset S}
  (e : Fin k ≃ S) {b : S → Bool} {δ : ℂ} {D : ℝ}

def axis (b : S → Bool) (δ : ℂ) (d : ℕ) (f : S → Fin (2^n)) (u x y : S → ℂ) :
    Fin (n+1) → Op (V k d) :=
  let L := letters (d:=d) (b ∘ e)
  let W := ∑ j, ham L δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1
  Fin.cases W (layer L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e))

def axisFor (b : S → Bool) (δ : ℂ) (d : ℕ) (hl : m ≤ 2^n)
    (A B : Fin m → Finset S) :=
  axis e b δ d (label hl (fun i => A i ∪ B i))
    (active (fun i => A i ∪ B i)) (active A) (active B)

theorem route_all (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (f : S → Fin (2^n)) {u x y : S → ℂ}
    (hu : BitsOn E u) (hx : BitsOn E x) (hy : BitsOn E y) (hd : ∀ s, x s * y s = 0) :
    ∃ H : Fin (n+1) → Op (V k d), H = axis e b δ d f u x y ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ j, ham (letters (b ∘ e)) δ (preceding f u j ∘ e) (oneBlock f x j ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters (b ∘ e)) δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1) = H 0 := by
  let L := letters (d:=d) (b ∘ e)
  let W := ∑ j, ham L δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1
  refine ⟨Fin.cases W (layer L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e)),rfl,?_,?_,rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      exact route_sum e hδ hb d _ _ (hx.pick f) (hy.pick f) (siblings _ f x y hd)
        (sibling_generator L δ (one_small d) (one_small d) (f ∘ e)
          (hx.signed e) (hy.signed e) (fun i => hd (e i)))
    | succ l =>
      exact route_sum e hδ hb d (leftHalf f u l) (rightHalf f x l)
        (fun j => hu.mul (q := fun s => Dyadic.p n l j (f s)) fun s => Dyadic.p_binary n l j (f s))
        (fun j => hx.mul (q := fun s => Dyadic.q n l j (f s)) fun s => Dyadic.q_binary n l j (f s))
        (dyadic _ f u x l)
        (layer_generator L δ (one_small d) (one_small d) (f ∘ e) (hu.signed e) (hx.signed e) l)
  · exact regroup L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e)

variable {A B : Fin m → Finset S}

theorem finite_routed (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), H = axisFor e b δ d hl A B ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (before ∅ A B i) ∘ e) (flag (A i) ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (A i) ∘ e) (flag (B i) ∘ e) 1 1) = H 0 := by
  let C := fun i => A i ∪ B i
  have ha : ∀ i, A i ⊆ C i := fun _ => subset_union_left
  have hb' : ∀ i, B i ⊆ C i := fun _ => subset_union_right
  have hxy : ∀ s, active A s * active B s = 0 := by
    intro s
    by_cases h : ∃ i, s ∈ A i
    · obtain ⟨i,hi⟩ := h
      have h' : ¬ ∃ j, s ∈ B j := by
        rintro ⟨j,hj⟩
        by_cases e : i = j
        · subst j
          exact disjoint_left.mp (hd i) hi hj
        · exact disjoint_left.mp (hp e) (ha _ hi) (hb' _ hj)
      simp [active,h']
    · simp [active,h]
  obtain ⟨H,hEq,hH,h₁,h₂⟩ := Comb.route_all e hδ hb d (label hl C) (active_bits he)
    (active_bits (fun i => (ha i).trans (he i))) (active_bits (fun i => (hb' i).trans (he i))) hxy
  have hj (j : Fin (2^n)) (h : j ∉ Set.range (Fin.castLE hl)) : m ≤ j.val :=
    le_of_not_gt (fun ht => h ⟨⟨j.val,ht⟩,rfl⟩)
  refine ⟨H,hEq,hH,?_,?_⟩
  · rw [← h₁]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [block_empty hl hp ha j (hj j h)]
      simp [ham,Collective.coupled,Collective.mask,Function.comp_def]
    · intro i
      rw [funext (block_eq hl hp ha i),funext (preceding_eq hl hp i)]
  · rw [← h₂]
    apply Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl)
    · intro j h
      rw [block_empty hl hp ha j (hj j h)]
      simp [ham,Collective.coupled,Collective.mask,Function.comp_def]
    · intro i
      rw [funext (block_eq hl hp ha i),funext (block_eq hl hp hb' i)]

theorem global_routed (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), H = axisFor e b (D:ℂ)⁻¹ d hl A B ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) ∧
      ∀ j, Routed e n E b (D:ℂ)⁻¹ (H j) := by
  have hδ : star (D:ℂ)⁻¹ = (D:ℂ)⁻¹ := by simp
  obtain ⟨H,hEq,hH,h₁,h₂⟩ := Comb.finite_routed e hδ hb d hl hd he hp
  refine ⟨H,hEq,fun i => (hH i).1,?_,?_,fun i => (hH i).2⟩
  · simp only [pole_global e hD,flag_map,← Finset.smul_sum,← map_sum]
    rw [h₁]
  · simp only [pole_global e hD,flag_map,← Finset.smul_sum,← map_sum]
    rw [h₂]

end

open QuerySegmentsRotation (source rescale)
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem rotateArm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      H = axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl U V ∧
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        Built (source k) (TransportLevel.pairSpace s d w) H L p r 3 A C W := by
  have hzone : ∀ i ∈ zone k b, ∀ j ∈ zone k b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hEq,hH,hX,hY,hR⟩ := Comb.global_routed (source k) (b := Prod.fst)
    hD hzone d 1 hl hu he hp
  refine ⟨H,hEq,hH,hR,?_⟩
  intro h w L p r C A W hd hq hw
  refine rotation (source k) hd hq hH ?_ (rescale _ _ _ hX h) (rescale _ _ _ hY h) hw
  have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr (source k),Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp',hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  have hv : (Fintype.card (Fin n):ℝ) ≤ volume (Sites k) (Fin d) := by
    unfold volume
    rw [← Fintype.card_congr (source k),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast (hl.trans (QuerySegmentsRotation.power hk)).trans (Nat.le_mul_of_pos_left _ hd')
  have hn := QuerySegmentsTail.nonnegative (Sites k) (Fin d)
  have h1 := pole_bound Prod.fst (before ∅ U V) U (univ : Finset (Fin d)) hd.parameter hv
  have h2 := pole_bound Prod.fst U V (univ : Finset (Fin d)) hd.parameter hv
  have h3 := pow_le_pow_left₀ hn hp' 3
  have h4 := pow_le_pow_right₀ hp1 (by decide : (3:ℕ) ≤ 6)
  exact le_trans (by linarith [one_le_pow₀ (n := 3) hp1]) hp2

end FourierSchur.InteractionLayerLedger.Comb

end
end
