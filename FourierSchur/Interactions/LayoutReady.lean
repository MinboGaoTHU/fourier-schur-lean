import FourierSchur.RowOperations.RowCutBound
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.RowOperations.LastRow
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.TwistFlatChart
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Interactions.PhaseLogCalls

-- Interaction Layer Layout Ready
section

/-! Assemble a physical pulse and both routing maps into the actual bank
layout. The allocated spare register is reused for the entire request list.
In particular, no early return omits an inactive query. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model QueryPhysical QueryCapacity BitCircuit ElementaryFixed RoutingCircuit
variable {p K j D n t a M r b f B : ℕ} {X J : Type} [Fintype J]
  {x y : X → Space n} {q : List (ℕ × ℕ)} {sizes : Finset ℕ}

theorem spare (u : X → Space a) (m : ℕ) :
    Reach u (fun i => clean a m (u i)) m := by
  refine ⟨a+m,Nat.le_add_right ..,le_rfl,le_rfl,Nat.le_add_right ..,[],Nat.zero_le _,?_⟩
  intro i
  rw [ReachPad_self,ReachPad_add]
  rfl

def charge (p M r b f : ℕ) := f + wiresCount p M r + width (Raw (2*M) b)

theorem active_layout {u v : X → Space a} (hM : 0 < M) (hs : sizes.card ≤ 2)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) (hx : Reach x u f) (hy : Reach y v f)
    (hz : Schedule p D q u v) (hq : q.Sublist (requests M sizes)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b f) x y :=
  of_schedule hs hj (hx.trans (spare u _)) (hy.trans (spare v _))
    (active_slots hz hq hM hj)

theorem one_layout {u v : X → Space a} (hM : 0 < M) (hk : K ∈ buckets M)
    (hj : 0 < j) (hr : j ≤ r) (hx : Reach x u f) (hy : Reach y v f)
    (hz : Step p K j D u v) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b f) x y := by
  have hh : ∀ z ∈ ({j} : Finset ℕ), 0 < z ∧ z ≤ r := by
    intro z h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨hj,hr⟩
  exact of_schedule (by simp : ({j}:Finset ℕ).card ≤ 2) hh
    (hx.trans (spare u _)) (hy.trans (spare v _))
    (single_slot hz hk (Finset.mem_singleton_self _) hM hh)

theorem pulse_layout {τ : J → Bits t} (hτ : Function.Injective τ)
    (hM : 0 < M) (hk : K ∈ buckets M) (hj : 0 < j) (hr : j ≤ r)
    {c : J → Controls p K} (hc : From (fun a => FisherParallel.Raw.mk (τ a)) c B)
    (s : J → ℝ) (v : X → J → Words K j) (hs : ∀ a, |s a| ≤ 1)
    (hq : ∀ a, quant p (s a) = (c a).1)
    (hv : ∀ i a, fits D (left (c a)) (v i a) ∧ fits D (right (c a)) (v i a)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b (writeCost t p K j B))
      (fun i => loaded τ (v i))
      (fun i => loaded τ (fun a => act D (c a) (s a) (v i a))) :=
  one_layout hM hk hj hr (prepare hc _) (prepare hc _) (prepared_step hτ c s v hs hq hv)

/-- The physical control word is constant across reference labels here.
The labels and the coefficients need not be constant or separable. -/
theorem constant_layout {τ : J → Bits t} (hτ : Function.Injective τ)
    (hM : 0 < M) (hk : K ∈ buckets M) (hj : 0 < j) (hr : j ≤ r)
    (s : ℝ) (hs : |s| ≤ 1) (neg : Bool) (l u : Bits K) (v : X → J → Words K j)
    (p b : ℕ) (hv : ∀ i a, fits D (left (quant p s,neg,l,u)) (v i a) ∧
      fits D (right (quant p s,neg,l,u)) (v i a)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b (writeCost t p K j 2))
      (fun i => loaded τ (v i))
      (fun i => loaded τ (fun a => act D (quant p s,neg,l,u) s (v i a))) :=
  pulse_layout hτ hM hk hj hr (LabelRankBits.const _ (quant p s,neg,l,u))
    (fun _ => s) v (fun _ => hs) (fun _ => rfl) hv

/-- The site basis used by the ambient rotation. The two masked sets may
have different sizes. The last equality is the Hamiltonian intertwining
statement on ordered words, with all wiring handled here. -/
theorem embed_layout {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin (K+K) ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (hM : 0 < M) (hk : K ∈ buckets M) (hj : 0 < j) (hr : j ≤ r)
    (s : ℝ) (hs : |s| ≤ 1) (neg : Bool) (A B : Finset S)
    (hA : ∀ i ∈ A, (e.symm i).val < K) (hB : ∀ i ∈ B, K ≤ (e.symm i).val)
    (v w : X → J → QueryCapacityPack.Sector S j) (p b : ℕ)
    (hv : ∀ i a, fits D (A.map e.symm.toEmbedding) (read e (v i a)) ∧
      fits D (B.map e.symm.toEmbedding) (read e (v i a)))
    (he : ∀ i a, read e (w i a) = QueryPrecision.evolution
      (QueryPrecision.interaction j (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) neg)
        D s (read e (v i a))) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b (writeCost t p K j 2))
      (fun i => QueryCapacityPack.embed j e hτ (WithLp.toLp 2 (v i)))
      (fun i => QueryCapacityPack.embed j e hτ (WithLp.toLp 2 (w i))) := by
  have h := constant_layout hτ hM hk hj hr s hs neg (maskL e A) (maskR e B)
    (fun i a => read e (v i a)) p b (D:=D) (by
      intro i a
      rw [maskL_eq e A hA,maskR_eq e B hB]
      exact hv i a)
  simp only [loaded_embed,he]
  simpa only [act,maskL_eq e A hA,maskR_eq e B hB] using h

end FourierSchur.InteractionLayerLayout

end
end

-- Append Insert Flow
section

/-! # Lemma 5.5. Source and target coordinates for coherent insertion

The source of Insert is a direct sum of copies of the actual upper
alphabet split, one per lower path record. Its columns are restricted
to the upper tableaux and lower records that come from full tableaux.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open AlphabetMask (low)
open AlphabetRestriction (lengths lengths_mono)
open CutWidthProjection
open CutWidth (cutoff)
open HeckeFactor (U)
open Tableaux (width)
open CutLaw (act)
open Finset
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

abbrev Source (M r d h w : ℕ) := Inputs M (r+(d+h)) w
abbrev Key (M : ℕ) := Σ k : Fin (M+1), Marks k.val
abbrev Stage (M r d : ℕ) := Σ _ : Key M, Outputs M r d

def key (u : ℕ) (p : Inputs M c w) : Key M := ⟨p.1,marked u p.2.val⟩

theorem restrict_exists (r d h : ℕ) (p : Source M r d h w) :
    ∃ a : Inputs M (r+d) w, ∃ e, Upper p.2.val a.2.val e := by
  obtain ⟨m,a,e,ha,_⟩ := append_restriction (by norm_num : (1:ℝ) < 2) r d h p.2.val
  have hm : m < M+1 := (upper_le ha).trans_lt p.1.isLt
  have hw : width a.1.val ≤ w := by
    by_cases hu : 0 < r+d
    · exact (upper_width hu ha).trans_le p.2.property
    · rw [width_first,AlphabetRestriction.lengths_zero _ _ (a.1.property.trans (by omega))]
      exact Nat.zero_le _
  exact ⟨⟨⟨m,hm⟩,⟨a,hw⟩⟩,e,ha⟩

def restrict (r d h : ℕ) (p : Source M r d h w) : Inputs M (r+d) w :=
  (restrict_exists r d h p).choose

theorem restrict_spec (p : Source M r d h w) :
    ∃ e, Upper p.2.val (restrict r d h p).2.val e :=
  (restrict_exists r d h p).choose_spec

theorem restrict_eq {k : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m (r+d)} {e} (ha : Upper p.val a e) :
    ∃ hm hw, restrict r d h (w:=w) (M:=M) ⟨k,p⟩ = ⟨⟨m,hm⟩,⟨a,hw⟩⟩ := by
  have hm := (upper_le ha).trans_lt k.isLt
  obtain ⟨f,hf⟩ := restrict_spec (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) ⟨k,p⟩
  revert f hf
  generalize restrict r d h (M:=M) (w:=w) ⟨k,p⟩ = z
  rcases z with ⟨⟨n,hn⟩,b,hb⟩
  intro f hf
  have hmn : m = n := (ha.card false).trans (hf.card false).symm
  subst n
  obtain rfl := (ha.unique hf).1
  exact ⟨hm,hb,rfl⟩

def split (r d h : ℕ) (p : Source M r d h w) : Σ _ : Key M, Inputs M (r+d) w :=
  ⟨key (r+d) p,restrict r d h p⟩

theorem split_injective (M r d h w : ℕ) :
    Function.Injective (split (M:=M) (w:=w) r d h) := by
  rintro ⟨k,p⟩ ⟨l,q⟩ he
  have hs : key (r+d) (M:=M) ⟨k,p⟩ = key (r+d) (M:=M) ⟨l,q⟩ := congrArg Sigma.fst he
  have hk : k = l := congrArg Sigma.fst hs
  subst l
  have hm : marked (r+d) p.val = marked (r+d) q.val := eq_of_heq (Sigma.mk.inj hs).2
  have hr : restrict r d h (M:=M) ⟨k,p⟩ = restrict r d h (M:=M) ⟨k,q⟩ :=
    congrArg (fun a : Σ _ : Key M, Inputs M (r+d) w => a.2) he
  obtain ⟨f,hf⟩ := restrict_spec (M:=M) (w:=w) (r:=r) (d:=d) (h:=h) ⟨k,p⟩
  obtain ⟨g,hg⟩ := restrict_spec (M:=M) (w:=w) (r:=r) (d:=d) (h:=h) ⟨k,q⟩
  revert f hf
  rw [hr]
  intro f hf
  have hp : p = q := Subtype.ext (restore hm hf hg)
  rw [hp]

def copies (h : ℕ) (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ) :
    Matrix (Stage M r d) (Source M r d h w) ℂ :=
  (Matrix.blockDiagonal' (fun _ : Key M => A)).submatrix id (split r d h)

theorem copies_entry (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ)
    (i : Stage M r d) (p : Source M r d h w) :
    copies h A i p = if i.1 = key (r+d) p then A i.2 (restrict r d h p) else 0 := by
  obtain ⟨j,z⟩ := i
  by_cases he : j = key (r+d) p
  · subst j
    simp [copies,split]
  · simp [copies,split,he,Matrix.blockDiagonal'_apply_ne _ _ _ he]

theorem copies_norm (h : ℕ) (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ) :
    ‖act (copies h A)‖ ≤ ‖act A‖ :=
  (CutLaw.restriction_bound _ _ (split_injective M r d h w)).trans
    (CutLaw.blocks_bound _ (norm_nonneg _) (fun _ => le_rfl))

def before (M w r d h : ℕ) (t : ℝ) : Matrix (Stage M r d) (Source M r d h w) ℂ :=
  copies h (CutLaw.boundedInput M w (r:=r) (d:=d) (fun k => U (low r d) k t))

def after (M w r d h : ℕ) (t : ℝ) : Matrix (Outputs M r (d+h)) (Source M r d h w) ℂ :=
  CutLaw.boundedInput M w (CutLaw.append t r d h)

def join (r d h : ℕ) (y : Outputs M r (d+h)) (i : Stage M r d) : Prop :=
  ∃ (p : Labels y.1.val (r+(d+h))) (a : Labels i.2.1.val (r+d)),
    i.1 = ⟨y.1,marked (r+d) p⟩ ∧ Recorded p y.2 a i.2.2

variable {i i' : Stage M r d} {x y : Outputs M r (d+h)}

theorem join_left (hi : join r d h y i) (hi' : join r d h y i') : i = i' := by
  obtain ⟨s,⟨m,z⟩⟩ := i
  obtain ⟨s',⟨m',z'⟩⟩ := i'
  obtain ⟨p,a,rfl,hr⟩ := hi
  obtain ⟨q,b,rfl,hr'⟩ := hi'
  have he := recover_unique hr hr'
  have hm : m = m' := Fin.ext (upper_size he hr.choose_spec.1 hr'.choose_spec.1)
  subst m'
  have hz : z = z' := ((mutually_unique hr hr').mp rfl).2
  subst z'
  simp only [he]

theorem join_right (hi : join r d h x i) (hi' : join r d h y i) : x = y := by
  obtain ⟨k,x⟩ := x
  obtain ⟨l,y⟩ := y
  obtain ⟨p,a,he,hr⟩ := hi
  obtain ⟨q,b,he',hr'⟩ := hi'
  have hh := he.symm.trans he'
  have hk : k = l := congrArg Sigma.fst hh
  subst l
  have hm : marked (r+d) p = marked (r+d) q := eq_of_heq (Sigma.mk.inj hh).2
  have hx : x = y := (mutually_unique hr hr').mpr ⟨hm,rfl⟩
  subst y
  rfl

theorem join_width (hd : 0 < d) (hi : join r d h y i) :
    width y.2.2.1.val = width i.2.2.2.1.val := by
  obtain ⟨p,a,_,hr⟩ := hi
  exact inserted_width hd hr

theorem before_of_upper {k m : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m.val (r+d)} {e} (ha : Upper p.val a e) (z : Residual m.val r d) :
    before M w r d h t ⟨⟨k,marked (r+d) p.val⟩,⟨m,z⟩⟩ ⟨k,p⟩ = U (low r d) m.val t z a := by
  obtain ⟨_,_,he⟩ := restrict_eq (M:=M) (r:=r) (d:=d) (h:=h) (p:=p) ha
  rw [before,copies_entry,he]
  simp [key,CutLaw.boundedInput]

theorem after_apply {k : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m (r+d)} {z : Residual m r d} {y : Residual k.val r (d+h)}
    (ht : 1 < t) (hr : Recorded p.val y a z) :
    after M w r d h t ⟨k,y⟩ ⟨k,p⟩ = U (low r d) m t z a := by
  simp [after,CutLaw.boundedInput,append_apply ht hr]

theorem after_witness (p : Source M r d h w) (hn : after M w r d h t y p ≠ 0) :
    ∃ i, join r d h y i ∧ after M w r d h t y p = before M w r d h t i p := by
  obtain ⟨k,x⟩ := y
  obtain ⟨l,p⟩ := p
  by_cases hk : k = l
  · subst l
    have hx : CutLaw.append t r d h k.val x p.val ≠ 0 := by
      simpa [after,CutLaw.boundedInput] using hn
    obtain ⟨m,a,z,hr,he⟩ := append_witness h hx
    have hm := (upper_le hr.choose_spec.1).trans_lt k.isLt
    refine ⟨⟨⟨k,marked (r+d) p.val⟩,⟨⟨m,hm⟩,z⟩⟩,⟨p.val,a,rfl,hr⟩,?_⟩
    rw [before_of_upper (p:=p) (a:=a) hr.choose_spec.1]
    simpa [after,CutLaw.boundedInput] using he
  · simp [after,CutLaw.boundedInput, Matrix.blockDiagonal'_apply_ne _ _ _ hk] at hn

theorem before_witness (ht : 1 < t) (p : Source M r d h w) (hn : before M w r d h t i p ≠ 0) :
    ∃ y, join r d h y i ∧ after M w r d h t y p = before M w r d h t i p := by
  obtain ⟨k,p⟩ := p
  obtain ⟨l,⟨m,z⟩⟩ := i
  obtain ⟨n,a,e,ha,hz⟩ := append_restriction ht r d h p.val
  obtain ⟨hn',hw,he⟩ := restrict_eq (M:=M) (r:=r) (d:=d) (h:=h) (p:=p) ha
  have hl : l = key (r+d) (M:=M) (w:=w) ⟨k,p⟩ := by
    by_contra hl
    rw [before,copies_entry] at hn
    simp [hl] at hn
  subst l
  have hm : m = ⟨n,hn'⟩ := by
    by_contra hm
    rw [before,copies_entry,he] at hn
    simp [CutLaw.boundedInput, Matrix.blockDiagonal'_apply_ne _ _ _ hm] at hn
  subst m
  change before M w r d h t ⟨⟨k,marked (r+d) p.val⟩,⟨⟨n,hn'⟩,z⟩⟩ ⟨k,p⟩ ≠ 0 at hn
  rw [before_of_upper (p:=p) (a:=a) ha] at hn
  obtain ⟨x,⟨hr,_⟩,_⟩ := hz z hn
  refine ⟨⟨k,x⟩,⟨p.val,a,rfl,hr⟩,?_⟩
  exact (after_apply (p:=p) (M:=M) (r:=r) (d:=d) (h:=h) (k:=k) ht hr).trans
    (before_of_upper (p:=p) (a:=a) (r:=r) (d:=d) (h:=h) (m:=⟨n,hn'⟩) ha z).symm

theorem join_apply (ht : 1 < t) (hi : join r d h y i) (p : Source M r d h w) :
    after M w r d h t y p = before M w r d h t i p := by
  by_cases hn : after M w r d h t y p = 0
  · by_cases hn' : before M w r d h t i p = 0
    · exact hn.trans hn'.symm
    · obtain ⟨x,hx,he⟩ := before_witness ht p hn'
      rwa [join_right hi hx]
  · obtain ⟨i',hi',he⟩ := after_witness p hn
    rwa [join_left hi hi']

end FourierSchur.AppendInsert
end

/-! # Lemma 5.5. Bad-width projection on the source of Insert

We compare both length and width projectors on an arbitrary input,
including coherent sums over all lengths, shapes and lower records.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open AlphabetMask (low)
open AlphabetRestriction (lengths lengths_mono)
open CutWidthProjection
open CutWidth (cutoff)
open HeckeFactor (U)
open Tableaux (width)
open CutLaw (act)
open Finset
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

open RowCut (Words)
open CutLaw (act_apply act_sub)
section Filter
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]

def project (P : Y → Prop) (A : Matrix Y X ℂ) : Matrix Y X ℂ :=
  Matrix.of fun y x => if P y then A y x else 0

theorem project_at (P : Y → Prop) (A : Matrix Y X ℂ) (ψ : Words X) (y : Y) :
    act (project P A) ψ y = if P y then act A ψ y else 0 := by
  rw [act_apply,act_apply]
  by_cases h : P y <;> simp [project,h]

theorem project_mono (P Q : Y → Prop) (h : ∀ y, P y → Q y) (A : Matrix Y X ℂ) (ψ : Words X) :
    ‖act (project P A) ψ‖ ≤ ‖act (project Q A) ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum (fun y _ => ?_)
  rw [project_at,project_at]
  by_cases hy : P y
  · rw [if_pos hy,if_pos (h y hy)]
  · rw [if_neg hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem project_compl (P : Y → Prop) (A : Matrix Y X ℂ) :
    act A - act (project P A) = act (project (fun y => ¬ P y) A) := by
  rw [← act_sub]
  congr 1
  ext y x
  by_cases h : P y <;> simp [project,h]

theorem witness_of_ne {A : Matrix Y X ℂ} {ψ : Words X} {y : Y} (h : act A ψ y ≠ 0) :
    ∃ x, A y x ≠ 0 := by
  by_contra! he
  exact h (by rw [act_apply]; simp [he])

theorem partial_le (f : Y → Z → Prop)
    (hf : ∀ i z w, f i z → f i w → z = w) (hg : ∀ i j z, f i z → f j z → i = j)
    (x : Words Y) (y : Words Z) (he : ∀ i j, f i j → x i = y j)
    (hn : ∀ j, y j ≠ 0 → ∃ i, f i j) : ‖y‖ ≤ ‖x‖ := by
  have h : y.ofLp = PartialBlock.push f x.ofLp := by
    funext j
    by_cases hj : ∃ i, f i j
    · obtain ⟨i,hi⟩ := hj
      rw [PartialBlock.push_at f _ hg hi]
      exact (he i j hi).symm
    · have hz := not_ne_iff.mp (mt (hn j) hj)
      push Not at hj
      simp [PartialBlock.push,hz,hj]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,h]
  exact PartialBlock.push_energy f _ hf hg

end Filter

variable {i : Stage M r d} {y : Outputs M r (d+h)}
variable {ψ : Words (Source M r d h w)}

theorem before_support (ht : 1 < t) (hn : act (before M w r d h t) ψ i ≠ 0) :
    ∃! y, join r d h y i := by
  obtain ⟨p,hp⟩ := witness_of_ne hn
  obtain ⟨x,hx,_⟩ := before_witness ht p hp
  exact ⟨x,hx,fun _ hy => join_right hy hx⟩

theorem after_support (hn : act (after M w r d h t) ψ y ≠ 0) :
    ∃! i, join r d h y i := by
  obtain ⟨p,hp⟩ := witness_of_ne hn
  obtain ⟨i,hi,_⟩ := after_witness p hp
  exact ⟨i,hi,fun _ hj => join_left hj hi⟩

theorem match_source (ht : 1 < t) (hi : join r d h y i) (ψ : Words (Source M r d h w)) :
    act (after M w r d h t) ψ y = act (before M w r d h t) ψ i := by
  simp only [act_apply,join_apply ht hi]

def preWidth (i : Stage M r d) := width i.2.2.2.1.val
def postWidth (y : Outputs M r c) := width y.2.2.1.val

theorem matched_norm (ht : 1 < t) (hd : 0 < d) (P : ℕ → Prop) (ψ : Words (Source M r d h w)) :
    ‖act (project (fun y => P (postWidth y)) (after M w r d h t)) ψ‖ =
      ‖act (project (fun i => P (preWidth i)) (before M w r d h t)) ψ‖ := by
  have he (y : Outputs M r (d+h)) (i : Stage M r d) (hi : join r d h y i) :
      act (project (fun y => P (postWidth y)) (after M w r d h t)) ψ y =
        act (project (fun i => P (preWidth i)) (before M w r d h t)) ψ i := by
    have hw : postWidth y = preWidth i := join_width hd hi
    rw [project_at,project_at,hw,match_source ht hi]
  apply le_antisymm
  · refine partial_le (fun i y => join r d h y i)
      (fun _ _ _ => join_right) (fun _ _ _ => join_left)
      _ _ (fun i y hi => (he y i hi).symm) ?_
    intro y hy
    rw [project_at] at hy
    split at hy
    · exact (after_support hy).exists
    · contradiction
  · refine partial_le (join r d h) (fun _ _ _ => join_left) (fun _ _ _ => join_right) _ _ he ?_
    intro i hi
    rw [project_at] at hi
    split at hi
    · exact (before_support ht hi).exists
    · contradiction

theorem direct_apply (z : Outputs M r d) (a : Inputs M (r+d) w) (v : ℕ) :
    direct (low r d) M w v t z a =
      if v < postWidth z then
        CutLaw.boundedInput M w (r:=r) (d:=d) (fun k => U (low r d) k t) z a else 0 := by
  obtain ⟨m,z⟩ := z
  obtain ⟨n,a⟩ := a
  by_cases e : m = n
  · subst n
    simp [direct,bad,Q,postWidth,CutLaw.boundedInput,Matrix.diagonal_mul]
  · simp [direct,CutLaw.boundedInput,Matrix.blockDiagonal'_apply_ne _ _ _ e]

theorem pre_bad_eq (M w r d h v : ℕ) (t : ℝ) :
    project (fun i => v < preWidth i) (before M w r d h t) =
      copies h (direct (low r d) M w v t) := by
  ext i p
  rw [project,Matrix.of_apply,before,copies_entry,copies_entry,direct_apply]
  rw [show preWidth i = postWidth i.2 from rfl]
  by_cases hi : v < postWidth i.2 <;> simp [hi]

theorem pre_bad_le (M w r d h : ℕ) (t : ℝ) :
    ‖act (project (fun i => cutoff M (r+d) w < preWidth i) (before M w r d h t))‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by
  rw [pre_bad_eq]
  exact copies_norm h _

theorem length_le_width (v : ℕ) (t : ℝ) (ψ : Words (Source M r d h w)) :
    ‖act (project (fun i => d*v < i.2.2.1.1.val) (before M w r d h t)) ψ‖ ≤
      ‖act (project (fun i => v < preWidth i) (before M w r d h t)) ψ‖ := by
  refine project_mono _ _ ?_ _ _
  exact fun i hi => lt_of_not_ge fun he => hi.not_ge (length_le i.2.2.2 he)

def preGood (M w r d h v : ℕ) (t : ℝ) :=
  act (project (fun i => preWidth i ≤ v) (before M w r d h t))

def postGood (M w r d h v : ℕ) (t : ℝ) :=
  act (project (fun y => postWidth y ≤ v) (after M w r d h t))

theorem pre_difference (M w r d h v : ℕ) (t : ℝ) :
    act (before M w r d h t) - preGood M w r d h v t =
      act (project (fun i => v < preWidth i) (before M w r d h t)) := by
  simp only [preGood,project_compl,not_le]

theorem post_difference (M w r d h v : ℕ) (t : ℝ) :
    CutLaw.inserted M w r d h t - postGood M w r d h v t =
      act (project (fun y => v < postWidth y) (after M w r d h t)) := by
  change act (after M w r d h t) - _ = _
  simp only [postGood,project_compl,not_le]

theorem pre_error (M w r d h : ℕ) (t : ℝ) :
    ‖act (before M w r d h t) - preGood M w r d h (cutoff M (r+d) w) t‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by
  rw [pre_difference]
  exact pre_bad_le M w r d h t

theorem post_error (ht : 1 < t) (hd : 0 < d) (M w r h : ℕ) :
    ‖CutLaw.inserted M w r d h t - postGood M w r d h (cutoff M (r+d) w) t‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by
  rw [post_difference]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ψ
  rw [matched_norm ht hd (fun v => cutoff M (r+d) w < v)]
  exact ContinuousLinearMap.le_of_opNorm_le _ (pre_bad_le M w r d h t) _

variable {Δ : ℕ}

/-- The two distances needed when a circuit acts exactly on the good
source. Their sum pays for the discarded component on both sides. -/
theorem two_errors (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hh : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    ‖act (before M w r (2*Δ) h t) -
        preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t‖ +
      ‖CutLaw.full M w r (2*Δ) h t -
        postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) := by
  have he := CutLaw.combine ht (CutLaw.uniform_steps ht hΔ r M) hΔ hu h hh w
  rw [two_mul ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2))]
  refine add_le_add ((pre_error M w r (2*Δ) h t).trans ?_) ?_
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans he
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (CutLaw.inserted M w r (2*Δ) h t) _).trans
    exact (add_le_add le_rfl (post_error ht (by omega) M w r h)).trans he

theorem source_error (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hh : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖act (before M w r (2*Δ) h t) ψ -
        preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ‖ +
      ‖CutLaw.full M w r (2*Δ) h t ψ -
        postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by
  rw [← _root_.sub_apply,← _root_.sub_apply]
  refine (add_le_add (ContinuousLinearMap.le_opNorm _ ψ)
    (ContinuousLinearMap.le_opNorm _ ψ)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (two_errors ht hΔ hu hh w) (norm_nonneg _)

end FourierSchur.AppendInsert
end

/-! # Lemma 5.5. Meaning of the flat registers used by Insert

The two streams contain the retained letters and both residual masks.
Counting large values before a clock position recovers its residual
step index. Counting equal values recovers its actual tableau column.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open AlphabetMask (low)
open AlphabetRestriction (lengths lengths_mono)
open CutWidthProjection
open CutWidth (cutoff)
open HeckeFactor (U)
open Tableaux (width)
open CutLaw (act)
open Finset
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

open AppendRoute
open ThresholdProject (chosenMask)
open PathMarginals (turn)
variable {y : Residual k r c} {b : Bool} {i : Fin k}

theorem value_left {a : Fin r} (hi : (chosenMask b y.1).val i = Sum.inl a) :
    value y b i = a.val := by
  simp [value,flat,hi]

theorem value_right {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    value y b i = r + row y.2 b j := by
  simp [value,flat,hi]

theorem mask_of_value (hi : value y b i < r) :
    (chosenMask b y.1).val i = Sum.inl ⟨value y b i,hi⟩ := by
  cases h : (chosenMask b y.1).val i with
  | inl a => exact congrArg Sum.inl (Fin.ext (value_left h).symm)
  | inr j =>
    rw [value_right h] at hi
    omega

theorem right_of_value (hi : r ≤ value y b i) :
    ∃ j, (chosenMask b y.1).val i = Sum.inr j := by
  cases h : (chosenMask b y.1).val i with
  | inl a =>
    rw [value_left h] at hi
    exact False.elim (hi.not_gt a.isLt)
  | inr j => exact ⟨j,rfl⟩

theorem index_of_value {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    j.val = (univ.filter fun a => a < i ∧ r ≤ value y b a).card := by
  let u := chosenMask b y.1
  have hi' : slot u j = i := u.property.slot_eq (slot_spec u j) hi
  rw [← Fin.card_Iio j]
  refine card_bij (fun l _ => slot u l) ?_
    (fun _ _ _ _ h => (slot_order u).injective h) ?_
  · intro l hl
    refine mem_filter.mpr ⟨mem_univ _,((slot_order u) (mem_Iio.mp hl)).trans_eq hi',?_⟩
    rw [value_right (y:=y) (b:=b) (slot_spec u l)]
    omega
  · intro a ha
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    obtain ⟨l,hl⟩ := right_of_value h₂
    exact ⟨l,mem_Iio.mpr (u.property.ordered h₁ hl hi),u.property.slot_eq (slot_spec u l) hl⟩

theorem column_of_value {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    (Tableaux.col ((turn b y.2).2.1.val.symm j)).val =
      (univ.filter fun a => a < i ∧ value y b a = value y b i).card := by
  let u := chosenMask b y.1
  have hi' : slot u j = i := u.property.slot_eq (slot_spec u j) hi
  rw [CutRatioUnique.column_number,value_right hi]
  refine card_bij (fun l _ => slot u l) ?_
    (fun _ _ _ _ h => (slot_order u).injective h) ?_
  · intro l hl
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hl).2
    refine mem_filter.mpr ⟨mem_univ _,((slot_order u) h₁).trans_eq hi',?_⟩
    rw [value_right (y:=y) (b:=b) (slot_spec u l)]
    exact congrArg (r+·) h₂
  · intro a ha
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    obtain ⟨l,hl⟩ := right_of_value (y:=y) (b:=b) (i:=a) (by omega)
    rw [value_right hl] at h₂
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,u.property.ordered h₁ hl hi,Nat.add_left_cancel h₂⟩,
      u.property.slot_eq (slot_spec u l) hl⟩

theorem value_inj {y' : Residual k r c} (h : ∀ b i, value y b i = value y' b i) :
    y = y' := by
  apply flat_ext
  intro b i
  have hh := h b i
  unfold value at hh
  cases h₁ : flat y b i <;> cases h₂ : flat y' b i <;>
    simp only [h₁,h₂,Sum.elim_inl,Sum.elim_inr] at hh
  · exact congrArg Sum.inl (Fin.ext hh)
  · omega
  · omega
  · exact congrArg Sum.inr (Nat.add_left_cancel hh)

theorem residual_injective (hk : k ≤ M) (hc : r+c ≤ 2*M) :
    Function.Injective (fun y : Residual k r c => residual M y) := by
  intro y y' he
  have hs (b : Bool) : stream M y b = stream M y' b := by
    cases b
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  apply value_inj
  intro b i
  exact Nat.succ.inj ((stream_at y b hk hc i).symm.trans
    ((congrArg (fun f : Reg M => (f (Fin.castLE hk i)).val) (hs b)).trans
      (stream_at y' b hk hc i)))

theorem lower_iff {p q : Labels k c} (hk : k ≤ M) (hc : c ≤ 2*M) :
    lower M u p = lower M u q ↔ marked u p = marked u q := by
  constructor
  · intro he
    have hs (b : Bool) : sparse M u p b = sparse M u q b := by
      cases b
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    funext b i
    apply Fin.ext
    rw [marked_val,marked_val,← sparse_at p u b hk hc,← sparse_at q u b hk hc,hs]
  · intro he
    have hs (b : Bool) : sparse M u p b = sparse M u q b := by
      funext i
      by_cases hi : i.val < k
      · let j : Fin k := ⟨i.val,hi⟩
        change sparse M u p b (Fin.castLE hk j) = sparse M u q b (Fin.castLE hk j)
        apply Fin.ext
        rw [sparse_at p u b hk hc,sparse_at q u b hk hc,← marked_val,← marked_val,he]
      · simp [sparse,hi]
    exact Prod.ext (hs false) (hs true)

theorem lower_injective {p q : Labels k c} {a : Labels m u} {e e'}
    (hk : k ≤ M) (hc : c ≤ 2*M) (he : lower M u p = lower M u q)
    (ha : Upper p a e) (ha' : Upper q a e') : p = q :=
  restore ((lower_iff hk hc).mp he) ha ha'

theorem stream_positive (y : Residual k r c) (hk : k ≤ M) (hc : r+c ≤ 2*M)
    (b : Bool) (i : Fin M) : 0 < (stream M y b i).val ↔ i.val < k := by
  by_cases hi : i.val < k
  · have h := stream_at y b hk hc ⟨i.val,hi⟩
    change (stream M y b i).val = _ at h
    rw [h]
    exact iff_of_true (by omega) hi
  · simp [stream,hi]

theorem outputs_injective (hc : r+c ≤ 2*M) :
    Function.Injective (fun p : Outputs M r c => residual M p.2) := by
  rintro ⟨k,y⟩ ⟨l,z⟩ he
  change residual M y = residual M z at he
  have hs := congrArg Prod.fst he
  change stream M y false = stream M z false at hs
  have hh (i : Fin M) : i.val < k.val ↔ i.val < l.val := by
    rw [← stream_positive y (by omega) hc false i,hs,stream_positive z (by omega) hc]
  have h : k = l := by
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact lt_irrefl _ ((hh ⟨k.val,by omega⟩).mpr h)
    · exact lt_irrefl _ ((hh ⟨l.val,by omega⟩).mp h)
  subst l
  obtain rfl := residual_injective (by omega : k.val ≤ M) hc he
  rfl

end FourierSchur.AppendInsert
end

/-! # Lemma 5.5. Re-encoding the residuals in the two alphabet splits -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open AlphabetMask (low)
open AlphabetRestriction (lengths lengths_mono)
open CutWidthProjection
open CutWidth (cutoff)
open HeckeFactor (U)
open Tableaux (width)
open CutLaw (act)
open Finset
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

open AlphabetMask (Paired)
open RowCut (Words)
open Matrix

abbrev Slots (M r d : ℕ) := Σ k : Fin (M+1), Paired k.val r d

def encoder (M r d : ℕ) (t : ℝ) : Matrix (Slots M r d) (Outputs M r d) ℂ :=
  blockDiagonal' fun k : Fin (M+1) => HeckeFactor.residual k.val r d t

def upperEncoder (M r d : ℕ) (t : ℝ) :
    Matrix (Σ _ : Key M, Slots M r d) (Stage M r d) ℂ :=
  blockDiagonal' fun _ : Key M => encoder M r d t

def splitWords (M w r d : ℕ) (t : ℝ) : Matrix (Slots M r d) (Inputs M (r+d) w) ℂ :=
  blockDiagonal' fun k : Fin (M+1) =>
    (HeckeFactor.split (low r d) k.val t).submatrix id (fun p : Input k.val (r+d) w => p.val)

def upperWords (M w r d h : ℕ) (t : ℝ) :
    Matrix (Σ _ : Key M, Slots M r d) (Source M r d h w) ℂ :=
  (blockDiagonal' (fun _ : Key M => splitWords M w r d t)).submatrix id (split r d h)

theorem block_iso {I : Type} [Fintype I] [DecidableEq I] {X Y : I → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    (A : ∀ i, Matrix (Y i) (X i) ℂ) (hA : ∀ i, (A i)ᴴ * A i = 1) :
    (blockDiagonal' A)ᴴ * blockDiagonal' A = 1 := by
  rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simp [hA,one_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ h,one_apply,if_neg]
    exact fun he => h (congrArg Sigma.fst he)

theorem encoder_iso (ht : 0 < t) (M r d : ℕ) :
    (encoder M r d t)ᴴ * encoder M r d t = 1 := by
    refine block_iso (fun k : Fin (M+1) => HeckeFactor.residual k.val r d t) ?_
    intro k
    rw [HeckeFactor.residual_iso k.val r d ht]
    ext i j
    by_cases hij : i = j <;> simp [one_apply,hij]

theorem upperEncoder_iso (ht : 0 < t) (M r d : ℕ) :
    (upperEncoder M r d t)ᴴ * upperEncoder M r d t = 1 :=
  block_iso _ (fun _ => encoder_iso ht M r d)

theorem split_eq (ht : 0 < t) (M w r d : ℕ) :
    encoder M r d t * CutLaw.boundedInput M w
      (r:=r) (d:=d) (fun k => U (low r d) k t) = splitWords M w r d t := by
  rw [encoder,CutLaw.boundedInput,← blockDiagonal'_mul,splitWords]
  congr 1
  funext k
  ext x p
  exact congrArg (fun A : Matrix (Paired k.val r d) (Labels k.val (r+d)) ℂ =>
    A x p.val) (HeckeFactor.U_spec (low r d) k.val ht).1

theorem upperWords_eq (ht : 0 < t) (M w r d h : ℕ) :
    upperEncoder M r d t * before M w r d h t = upperWords M w r d h t := by
  unfold upperEncoder before copies upperWords
  rw [← split_eq ht]
  rw [blockDiagonal'_mul]
  rfl

theorem action_mul {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] (A : Matrix Z Y ℂ) (B : Matrix Y X ℂ) (ψ : Words X) :
    act (A * B) ψ = act A (act B ψ) := by
  change WithLp.toLp 2 ((A*B) *ᵥ ψ.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ ψ.ofLp))
  rw [mulVec_mulVec]

theorem iso_norm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (ha : Aᴴ * A = 1) (ψ : Words X) :
    ‖act A ψ‖ = ‖ψ‖ := by
  have h : ‖act A ψ‖ ^ 2 = ∑ i, (1:ℝ) * ‖ψ i‖ ^ 2 :=
    norm_diagonal A (fun _ => 1) (by simpa using ha) ψ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),h,PiLp.norm_sq_eq_of_L2]
  simp only [one_mul]

theorem pre_words (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    act (upperEncoder M r d t) (act (before M w r d h t) ψ) = act (upperWords M w r d h t) ψ := by
  rw [← action_mul,upperWords_eq ht]

theorem post_words (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ) =
      act (splitWords M w r (d+h) t) ψ := by
  rw [← split_eq ht]
  apply PiLp.ext
  intro x
  exact congrFun (Matrix.mulVec_mulVec ψ.ofLp (encoder M r (d+h) t)
    (CutLaw.boundedInput M w (r:=r) (d:=d+h) (fun k => U (low r (d+h)) k t))) x

variable {Δ : ℕ}

theorem word_error (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖act (upperWords M w r (2*Δ) h t) ψ -
        act (upperEncoder M r (2*Δ) t) (preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ +
      ‖act (splitWords M w r (2*Δ+h) t) ψ -
        act (encoder M r (2*Δ+h) t) (postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by
  have ht' := zero_lt_one.trans ht
  rw [← pre_words ht',← post_words ht' ψ,← map_sub,← map_sub,
    iso_norm _ (upperEncoder_iso ht' ..),iso_norm _ (encoder_iso ht' ..)]
  exact source_error ht hΔ hu hc ψ

end FourierSchur.AppendInsert
end

/-! # Lemma 5.5. Physical implementation of the coherent insertion

The sparse lower records and the decoded residuals are packed into
padded row registers. A single reversible circuit acts on every
superposition with the prescribed support, leaving no position masks.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open CutWidthProjection
open CutWidth (cutoff)
open CutLaw (act)
open RowCut (Words)
open Model BitCircuit NandCompiler
open AppendRoute (Reg digit residual lower fee)

abbrev Bus (M : ℕ) := Reg M × Reg M
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

def record (s : Key M) (b : Bool) : Reg M :=
  fun i => if hi : i.val < s.1.val then digit M (s.2 b ⟨i.val,hi⟩).val else 0

def lowerReg (s : Key M) : Bus M := (record s false,record s true)

theorem lowerReg_eq {k : Fin (M+1)} (p : Labels k.val c) (u : ℕ) :
    lowerReg (M:=M) ⟨k,marked u p⟩ = lower M u p := by
  have h (b : Bool) : record (M:=M) ⟨k,marked u p⟩ b = AppendRoute.sparse M u p b := by
    funext i
    by_cases hi : i.val < k.val
    · simp only [record,AppendRoute.sparse,dif_pos hi,marked_val]
      split
      · rfl
      · exact Fin.ext (AppendRoute.digit_val (Nat.zero_le _))
    · simp [record,AppendRoute.sparse,hi]
  exact Prod.ext (h false) (h true)

def inputBits (i : Stage M r d) : Bits (width (Bus M × Bus M)) :=
  code (residual M i.2.2,lowerReg i.1)

def outputBits (y : Outputs M r c) : Bits (width (Bus M)) :=
  code (residual M y.2)

theorem outputBits_inj (hc : r+c ≤ 2*M) : Function.Injective (outputBits (M:=M) (r:=r) (c:=c)) := by
  intro x y h
  exact outputs_injective hc (BitCircuit.Encoding.inj h)

def loadInput (x : Words (Stage M r d)) : Space (width (Bus M × Bus M)) :=
  ∑ i, x i • ket (inputBits i)

def loadOutput (y : Words (Outputs M r c)) : Space (width (Bus M)) :=
  ∑ j, y j • ket (outputBits j)

theorem output_dist (hc : r+c ≤ 2*M) (x y : Words (Outputs M r c)) :
    ‖loadOutput x - loadOutput y‖ = ‖x-y‖ := by
  let e : Outputs M r c ↪ Bits (width (Bus M)) := ⟨outputBits,outputBits_inj hc⟩
  have he : loadOutput x - loadOutput y = GateBounds.load e (x-y).ofLp := by
    rw [loadOutput,loadOutput,← Finset.sum_sub_distrib,GateBounds.load]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    ext z
    by_cases hz : z = outputBits i <;> simp [ket,e,hz]
  rw [he,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),SchurCode.load_norm_sq,
    PiLp.norm_sq_eq_of_L2]

theorem join_run (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) :
    ∃ N, ∃ hx : width (Bus M × Bus M) ≤ N, ∃ hy : width (Bus M) ≤ N,
      N ≤ width (Bus M × Bus M) + fee M ∧ N ≤ width (Bus M) + fee M ∧
      ∃ g : Circuit N, g.length ≤ fee M ∧
        ∀ (i : Stage M r d) (y : Outputs M r (d+h)), join r d h y i →
          run g (ReachPad hx (ket (inputBits i))) = ReachPad hy (ket (outputBits y)) := by
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ :=
    AppendRoute.reach hM (Nat.le_add_right d h) hc
  refine ⟨N,hx,hy,h₁,h₂,g,hg,?_⟩
  rintro i y ⟨p,a,hi,hr⟩
  rw [inputBits,hi,lowerReg_eq]
  exact he ⟨_,_,Nat.le_of_lt_succ y.1.isLt,p,a,y.2,i.2.2,hr⟩

theorem join_superposition {N : ℕ} {hx : width (Bus M × Bus M) ≤ N}
    {hy : width (Bus M) ≤ N} {g : Circuit N}
    (he : ∀ (i : Stage M r d) (y : Outputs M r (d+h)), join r d h y i →
      run g (ReachPad hx (ket (inputBits i))) = ReachPad hy (ket (outputBits y)))
    (x : Words (Stage M r d)) (y : Words (Outputs M r (d+h)))
    (hf : ∀ i, x i ≠ 0 → ∃ j, join r d h j i)
    (hg : ∀ j, y j ≠ 0 → ∃ i, join r d h j i)
    (ha : ∀ i j, join r d h j i → x i = y j) :
    run g (ReachPad hx (loadInput x)) = ReachPad hy (loadOutput y) := by
  rw [loadInput,loadOutput,map_sum,map_sum,map_sum]
  apply PiLp.ext
  intro z
  let E := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Bits N => ℂ) z
  change E (∑ i, run g (ReachPad hx (x i • ket (inputBits i)))) =
    E (∑ j, ReachPad hy (y j • ket (outputBits j)))
  rw [map_sum,map_sum]
  refine sum_match _ _ (fun i j => join r d h j i) ?_ ?_
    (fun _ _ _ => join_right) (fun _ _ _ => join_left) ?_
  · intro i hi
    exact hf i (by intro h; simp [h] at hi)
  · intro j hj
    exact hg j (by intro h; simp [h] at hj)
  · intro i j hij
    simp only [map_smul,he _ _ hij,ha _ _ hij]

theorem projected_reach (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (w : ℕ) :
    Reach (fun x : (ℕ → Prop) × Words (Source M r d h w) =>
      loadInput (act (project (fun i => x.1 (preWidth i)) (before M w r d h t)) x.2))
      (fun x => loadOutput (act (project (fun y => x.1 (postWidth y)) (after M w r d h t)) x.2))
      (fee M) := by
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ := join_run (r:=r) (d:=d) (h:=h) hM hc
  refine ⟨N,hx,hy,h₁,h₂,g,hg,?_⟩
  rintro ⟨P,ψ⟩
  refine join_superposition he _ _ ?_ ?_ ?_
  · intro i hi
    rw [project_at] at hi
    split at hi
    · exact (before_support ht hi).exists
    · contradiction
  · intro j hj
    rw [project_at] at hj
    split at hj
    · exact (after_support hj).exists
    · contradiction
  · intro i j hij
    have hw : postWidth j = preWidth i := join_width hd hij
    rw [project_at,project_at,hw,match_source ht hij]

theorem reach (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (w v : ℕ) :
    Reach (fun ψ : Words (Source M r d h w) => loadInput (preGood M w r d h v t ψ))
      (fun ψ => loadOutput (postGood M w r d h v t ψ)) (fee M) :=
  (projected_reach hM hc hd ht w).reindex (fun ψ => ((· ≤ v),ψ))

theorem physical_pre_error (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖loadInput (act (before M w r d h t) ψ) - loadInput (preGood M w r d h v t ψ)‖ =
      ‖act (before M w r d h t) ψ - preGood M w r d h v t ψ‖ := by
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ := projected_reach hM hc hd ht w
  have ha := he ((fun _ => True),ψ)
  have hb := he ((· ≤ v),ψ)
  have ht' {X Y : Type} (A : Matrix Y X ℂ) : project (fun _ => True) A = A := by
    ext y x
    simp [project]
  simp only [ht'] at ha
  unfold preGood
  rw [← (ReachPad hx).norm_map,← (run g).norm_map,map_sub,map_sub,ha,hb,
    ← map_sub,(ReachPad hy).norm_map,output_dist hc]
  rw [← _root_.sub_apply,← _root_.sub_apply,
    project_compl,project_compl,matched_norm ht hd (fun i => ¬ i ≤ v)]

variable {Δ : ℕ}

theorem physical_errors (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖loadInput (act (before M w r (2*Δ) h t) ψ) -
        loadInput (preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ +
      ‖loadOutput (CutLaw.full M w r (2*Δ) h t ψ) -
        loadOutput (postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by
  rw [physical_pre_error (by omega) hc (by omega) ht,output_dist hc]
  exact source_error ht hΔ hu hc ψ

open AppendRoute (paths)

theorem split_rows (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (w : ℕ) :
    Reach (fun p : Source M r d h w => ket (code (paths M p.2.val)))
      (fun p => ket (code (paths M (restrict r d h p).2.val,lowerReg (key (r+d) p)))) (fee M) := by
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ :=
    AppendRoute.split_rows hM (by omega : r+d ≤ r+(d+h)) hc
  refine ⟨N,hx,hy,h₁,h₂,g,hg,?_⟩
  intro p
  obtain ⟨e,ha⟩ := restrict_spec p
  have hreg : lowerReg (key (r+d) p) = AppendRoute.lower M (r+d) p.2.val :=
    lowerReg_eq (k:=p.1) p.2.val (r+d)
  simp only [hreg]
  exact he ⟨_,_,Nat.le_of_lt_succ p.1.isLt,p.2.val,(restrict r d h p).2.val,e,ha⟩

theorem close (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    Close (fun x : {ψ : Words (Source M r (2*Δ) h w) // ‖ψ‖ ≤ 1} =>
        loadInput (act (before M w r (2*Δ) h t) x.val))
      (fun x => loadOutput (CutLaw.full M w r (2*Δ) h t x.val)) (fee M)
      (2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2))) := by
  let v := cutoff M (r+2*Δ) w
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ := reach (by omega) hc (by omega) ht w v
  refine ⟨N,hx,hy,h₁,h₂,g,hg,?_⟩
  rintro ⟨ψ,hψ⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run g (ReachPad hx (loadInput (preGood M w r (2*Δ) h v t ψ)))) _).trans ?_
  rw [← map_sub, (run g).norm_map,← map_sub, (ReachPad hx).norm_map,he,
    ← map_sub, (ReachPad hy).norm_map]
  rw [norm_sub_rev (loadOutput (postGood M w r (2*Δ) h v t ψ))]
  have ht' := zero_lt_one.trans ht
  exact (physical_errors ht hΔ hu hc ψ).trans (mul_le_of_le_one_right (by positivity) hψ)

end FourierSchur.AppendInsert
end

end

-- Init Flat Physical
section

/-! # Lemma 5.3. Compiling lines 1–4 at the least scheduled alphabet

The data words use their own alphabet and have zeroes outside the live
prefix. The flag and permutation witness are retained on collisions.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Matrix
open scoped Classical
namespace FourierSchur.InitFlatPhysical
open Model GateBounds InitLayout InitWires InitSchedule

variable {M d b r : ℕ} {L A : ℝ}

abbrev state (M d : ℕ) := Space (BitCircuit.width (InitFlatten.Output M d))

def embed (hd : 2 ≤ d) (u : InitPacking.Out M d → ℂ) : state M d :=
  load (InitFlatten.encoding M d hd) u

def signal (hd : 2 ≤ d) (x : Input M) : state M d :=
  embed hd ((InitCoherent.start M d) *ᵥ x.val)

def desired (hd : 2 ≤ d) (x : Input M) : state M d :=
  embed hd ((InitCoherent.target M d) *ᵥ x.val)

def budget (M b : ℕ) := 10^52 * M * (b+1)^20

theorem flatten (hm : 2 ≤ M) (hd : 2 ≤ d) :
    Reach (fun u => load (InitPacking.enc M d) u) (embed hd) (InitFlatten.budget M d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := InitFlatten.convert M d hm hd
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun u => ?_⟩
  simp only [embed,SignPost.load_eq,map_sum,map_smul,he]

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitPhysical.budget M b + InitFlatten.budget M d ≤ budget M b := by
  have h : InitFlatten.budget M d ≤ 1000000*M*(b+1)^20 :=
    (InitFlatten.bounded M d hm hd).trans
      (Nat.mul_le_mul_left _ ((Nat.add_le_add_right (Nat.clog_le_of_le_pow hb) 1).trans
        (Nat.le_self_pow (by decide) _)))
  unfold InitPhysical.budget budget
  rw [Nat.mul_assoc (10^51),Nat.mul_assoc (10^52)]
  rw [Nat.mul_assoc 1000000] at h
  omega

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal hd) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by
  have h := (flatten hm hd).reindex
    (fun x : Input M => (InitCoherent.start M d) *ᵥ x.val)
  exact ((InitPhysical.flagged hm hd hb).trans h.close).mono (charge hm hd hb) (by simp)

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired (hm.trans hd)) (budget M b) (3 * (M:ℝ) / Real.sqrt d) := by
  have h := (flatten hm (hm.trans hd)).reindex
    (fun x : Input M => (InitCoherent.target M d) *ᵥ x.val)
  exact ((InitPhysical.initialization hm hd hb).trans h.close).mono
    (charge hm (hm.trans hd) hb) (by simp)

/-- The least J of line 2 suffices. Half the requested accuracy is left
for the halving steps and inverse extension. Here r denotes the enlarged
height, so this result applies in particular to r₀ + ⌈r₀/B⌉. -/
theorem first_stage (hm : 2 ≤ M) (hr : 0 < r) (A : ℝ) (hL : 1 ≤ L) :
    ∃ J : ℕ, (∀ j < J, ¬ fits M (precision A L) (size r j)) ∧
      fits M (precision A L) (size r J) ∧ J ≤ cap M (precision A L) ∧
      ∃ hd : M ≤ size r J,
        Close (@src M) (desired (hm.trans hd))
          (budget M (InitSchedule.bits M r (precision A L))) (Real.exp (-A*L)/2) := by
  obtain ⟨J,hj,hf,hc,hd,hb⟩ := schedule M (precision A L) hr
  exact ⟨J,hj,hf,hc,hd,(initialization hm hd hb).mono le_rfl (accuracy hL hf)⟩

end FourierSchur.InitFlatPhysical

end
end

-- Query Narrow
section

/-! The sign-paired phase queries are diagonal in the undeformed
basis. Every zero coefficient outside the width promise stays zero. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
open scoped Matrix Classical ComplexConjugate
namespace FourierSchur.QueryNarrow
open Tableaux HeckeEncoding PhaseLogCoherent PrefixCoordinates
open QuerySegmentsConjugate QuerySegmentsFlags TwoGroupsCoherent
open Matrix
variable {k d w : ℕ}

/-- A promised physical two-word input with all Fourier coefficients
outside the width cut equal to zero. -/
def Supported (w : ℕ) (v : U k d) : Prop :=
  ∃ x : Labels k d → ℂ, (∀ p, w < width p.1.val → x p = 0) ∧
    ∀ u, v u = (Wref k d 0 *ᵥ x) (β k d u)

theorem real_column (a : ℝ) (p : Labels k d) :
    star (fun i => Wref k d a i p) = fun i => Wref k d a i p :=
  PhaseTaylorHecke.W_real _ (Real.exp_pos _) p

theorem mirror_ok {v : U k d} (hv : Supported w v) (b : Bool) :
    Supported w (mirror b v) := by
  cases b with
  | false => exact hv
  | true =>
    obtain ⟨x,hx,e⟩ := hv
    refine ⟨fun p => conj (x p),fun p h => by simp only [hx p h,map_zero],?_⟩
    intro u
    change conj (v u) = _
    rw [e]
    have h (i) (p : Labels k d) : conj (Wref k d 0 i p) = Wref k d 0 i p :=
      congrFun (real_column 0 p) i
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,h]

theorem diagonal {v : U k d} (hv : Supported w v) (T : Mat k d)
    (h : ∀ p : Labels k d, ∃ z : ℂ, T *ᵥ (fun i => Wref k d 0 i p) =
      z • (fun i => Wref k d 0 i p)) : Supported w (op k d T v) := by
  obtain ⟨x,hx,e⟩ := hv
  choose z hz using h
  refine ⟨fun p => z p*x p,fun p h => by simp only [hx p h,mul_zero],?_⟩
  have he : T * Wref k d 0 = Wref k d 0 * Matrix.diagonal z := by
    ext i p
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (hz p) i
  intro u
  rw [op_apply]
  simp only [e,Equiv.apply_symm_apply]
  rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec]
  rw [show Matrix.diagonal z *ᵥ x = (fun p => z p*x p) from funext (Matrix.mulVec_diagonal z x)]

theorem signed [Nonempty (Fin d)] {v : U k d} (hv : Supported w v) (i : ℕ)
    {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0) :
    Supported w (op k d (Transport.signedQ i (family k d a)) v) := by
  apply diagonal hv
  intro p
  obtain ⟨φ,_,_,h⟩ := (phases k d).2 p
  have hu : (family k d a)ᴴ * family k d a = 1 := (family_unitary k d a).1
  exact ⟨_,Transport.signedQ_on_line i hu (real_column 0 p) (real_column a p) (h a ha)⟩

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Width Alphabet
section

/-! Pulling a state back to a smaller alphabet preserves the width ceiling. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InteractionLayerWidth
open Tableaux SlotBlocks WordCasimir SiteWidth BlockWidth Finset
open scoped Classical
variable {k d j D : ℕ}

theorem letters (a : Fin j ↪ Fin d) {f : Word k d → ℂ}
    (hf : Width D ((vec k d).symm f)) :
    Width D ((vec k j).symm fun x => f (a ∘ x)) := by
  apply (width_iff _ _).mpr
  intro U y i hy
  rw [LinearEquiv.apply_symm_apply]
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun b z =>
    Function.extend a (fun u => Function.extend a (U.val u) (fun _ => 0) z) (fun _ => 0) b
  have row (u : Fin j) (z : Fin d) :
      M (a u) z = Function.extend a (U.val u) (fun _ => 0) z :=
    a.injective.extend_apply (fun u => Function.extend a (U.val u) (fun _ => 0) z) (fun _ => 0) u
  have hM (u v : Fin j) : M (a u) (a v) = U.val u v :=
    (row u _).trans (a.injective.extend_apply _ _ v)
  have he : tensor k U.val (fun x => f (a ∘ x)) y = tensor k M f (a ∘ y) := by
    simp only [tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
      Branching.tensorPower]
    have hi : Function.Injective (fun z : Word k j => a ∘ z) :=
      fun _ _ h => funext fun r => a.injective (congrFun h r)
    refine Fintype.sum_of_injective _ hi _ _ ?_ ?_
    · intro z hz
      have hp : ∃ p, z p ∉ Set.range a := by
        by_contra! h
        choose t ht using h
        exact hz ⟨t,funext ht⟩
      obtain ⟨p,hp⟩ := hp
      rw [prod_eq_zero (mem_univ p) (show M ((a ∘ y) p) (z p) = 0 by
        rw [Function.comp_apply,row,Function.extend_apply' _ _ _ hp]),zero_mul]
    · intro z
      simp only [Function.comp_apply,hM]
  rw [he]
  unfold Width at hf
  rw [LinearEquiv.apply_symm_apply] at hf
  exact heavy_zero _ (LetterAction.width_preserved M f D hf) (a ∘ y) (a i)
    (by simpa only [SiteWidth.count,Function.comp_apply,a.injective.eq_iff] using hy)

end FourierSchur.InteractionLayerWidth

end
end

-- Query Narrow Projection
section

/-! The algebraic width invariant is an invariant of the *exact* singular
transport, via its orthogonal projection, including the two boundary limits. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.QueryNarrow
open QuerySegmentsProduct ConnectionCommute TwistData TwistSignal Connection Set Filter Topology
open QueryFlow WordCasimir HilbertConnection MixedConnection
open scoped InnerProductSpace

theorem wave_invariant {R : Type*} [CStarAlgebra R] {X : TwistData.Signal R} {F Z : R}
    (hx : X.limit F) (hc : ∀ t, Commute (X.wave t) Z) : Commute F Z := by
  obtain ⟨_,_,_,U,hu,hd,hl⟩ := hx
  have h : Solves X U := ⟨hu,hd⟩
  apply limit_closed hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.right hc t ht).mul_left (commute_inverse (h.left hc t ht)
    (stripped_unitary _ _ (value_skew X) (h.unit t ht)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : Submodule ℂ E} [T.HasOrthogonalProjection] {W : E →L[ℂ] E}

theorem commutes_of_reduces (hf : ∀ v ∈ T, W v ∈ T) (hb : ∀ v ∈ T, star W v ∈ T) :
    Commute W T.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  change W (T.starProjection v) = T.starProjection (W v)
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hf _ (T.starProjection_apply_mem v)) ?_
  intro z hz
  rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  exact T.starProjection_inner_eq_zero v _ (hb _ hz)

theorem stable (hc : Commute W T.starProjection) {v : E} (hv : v ∈ T) : W v ∈ T := by
  apply T.starProjection_eq_self_iff.mp
  have e : W (T.starProjection v) = T.starProjection (W v) := DFunLike.congr_fun hc.eq v
  rw [← e,T.starProjection_eq_self_iff.mpr hv]

variable {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ} (e : Fin n ≃ S)
  {T₀ : Submodule ℂ (V n d)}

def image (T₀ : Submodule ℂ (V n d)) := T₀.map (physical e)

theorem image_iff {v : V n d} : physical e v ∈ image e T₀ ↔ v ∈ T₀ := by
  constructor
  · rintro ⟨w,hw,he⟩
    rwa [← (physicalEquiv e d).injective he]
  · exact fun h => ⟨v,h,rfl⟩

theorem reduces {H : Module.End ℂ (V n d)}
    (hi : Preserves T₀ H) (ha : TransportAdjoint.Adj H H) :
    Commute (QueryFlow.global e H) (image e T₀).starProjection := by
  have hm : ∀ v ∈ image e T₀, QueryFlow.global e H v ∈ image e T₀ := by
    rintro _ ⟨v,hv,rfl⟩
    rw [global_apply]
    exact ⟨_,hi _ hv,rfl⟩
  exact commutes_of_reduces hm (by rw [global_star e ha];exact hm)

end FourierSchur.QueryNarrow

end
end

-- Query Segments Family
section

/-!
# Lemma 6.1. Actual controlled transport, with the width and packing hypotheses explicit

There is one fixed circuit across all input amplitudes, all retained real
parameter branches and both directions. Its cost includes clean ancillas.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model
open TwoGroupsCoherent (family)
open QuerySegmentsControl

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

def Width : List (Layer J k d w m) → (X → J → Full k d) → Prop
  | [], _ => True
  | y::ys, v => Admits y v ∧ Width ys (step y v)

def total (ys : List (Layer J k d w m)) (j : J) := (ys.map fun y => y.T j).reverse.prod

variable [Fintype J] [Nonempty J] (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

omit [Nonempty J] in
theorem sequence (hB : Bank lib a M d D G R δ)
    (hh : accuracy a M d D δ ≤ tolerance L p r A C)
    {ys : List (Layer J k d w (bits L p r A C))}
    (hy : ∀ y ∈ ys, Valid P X L p r A C y)
    (hu : ∀ y ∈ ys, Wired P X a M D b f y) (v : X → J → Full k d)
    (hv : ∀ x, ‖pack P (v x)‖ ≤ 1) (hw : Width ys v) :
    Close (fun x => pack P (v x))
      (fun x => pack P (fun j => total ys j (v x j)))
      (ys.length * tally L p r A C M b G R f) (ys.length * Real.exp (-A*L)) := by
  induction ys generalizing v with
  | nil => simpa [total] using! (Reach.refl (fun x => pack P (v x))).close
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := (hy y (by simp)).2 hB hh (hu y (by simp)) v hv hw.1
    have h₂ := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      (fun z hz => hu z (List.mem_cons_of_mem _ hz)) (step y v)
      (fun x => (step_norm P y v x).trans_le (hv x)) hw.2
    have he (j : J) : total (y :: ys) j = total ys j * y.T j := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [Nat.add_comm,add_comm ((ys.length:ℝ)*_)]
    exact h₁.trans h₂

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C (D:ℝ) (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧
      ∀ j, total ys j = op k d (family k d (h j)) := by
  obtain ⟨ss,hn,ha,hs⟩ := family_rows hk hd (show (0:ℝ) < D by exact_mod_cast hD)
  obtain ⟨ts,ht,he⟩ := bundle ss (Works w L p r (A+1) C)
    (fun j => op k d (family k d (h j))) (fun j => hs (hh j) hc)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨ys,hy,hz,hv⟩ := assemble Layer.s Layer.T (Valid P X L p r A C)
    (realize P (hh j₀).params.long) ht
  refine ⟨ys,?_,?_,hv,?_⟩
  · rw [← List.length_map (f := Layer.s),hy]
    exact hn
  · intro y h
    apply ha
    rw [← hy]
    exact List.mem_map_of_mem h
  · intro j
    specialize he j
    rw [← hz,List.map_map] at he
    exact he

theorem controlled [Nonempty (Fin d)] (hk : 0 < k)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C (D:ℝ) (A+1) (h j))
    (hc : Capacity k L p) (hB : Bank lib a M d D G R δ)
    (herr : accuracy a M d D δ ≤ tolerance L p r A C) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, (∀ y ∈ ys, Wired P X a M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → Width ys v →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (rounds k d * tally L p r A C M b G R f) (rounds k d * Real.exp (-A*L)) := by
  obtain ⟨ys,hn,ha,hv,he⟩ := prepare (X := X) P hk hB.letters (hB.letters.trans_le hB.scale) h hh hc
  refine ⟨ys,hn,ha,hv,he,?_⟩
  intro b f hu v h₁ h₂
  have hh' := sequence P hB herr hv hu v h₁ h₂
  simp only [he] at hh'
  exact both (hh'.mono (Nat.mul_le_mul_right _ hn)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.exp_pos _).le))

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Wire
section

/-! Lemma 6.1. A pulse on the invariant transport sector acts by the
ambient exponential on the actual encoded amplitudes. The signs are
fixed here, before routing or rounding any time register. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerWire
open QueryFlow QuerySegmentsLayer QuerySegmentsRotation
open QuerySegmentsBank QueryPulse WordCasimir ModeDecomposition
open QueryPrecision (evolution)
open NormedSpace (exp)
open PrefixCoordinates (Sites)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

theorem transport {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (P : E →ₗᵢ[ℂ] F) (B : E →L[ℂ] E) (C : F →L[ℂ] F)
    (h : ∀ u, C (P u) = P (B u)) (v : E) :
    exp C (P v) = P (exp B v) := by
  let e := (ContinuousLinearMap.apply ℂ E v : (E →L[ℂ] E) →L[ℂ] E)
  let f := (ContinuousLinearMap.apply ℂ F (P v) : (F →L[ℂ] F) →L[ℂ] F)
  let g := P.toContinuousLinearMap.comp e
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) B).map g g.continuous
  have hC := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) C).map f f.continuous
  have hp (n : ℕ) : (C^n) (P v) = P ((B^n) v) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h]
  have he (n : ℕ) : f (((n.factorial:ℂ)⁻¹) • C^n) = g (((n.factorial:ℂ)⁻¹) • B^n) := by
    rw [map_smul,map_smul]
    exact congrArg ((n.factorial:ℂ)⁻¹ • ·) (hp n)
  change f (exp C) = g (exp B)
  exact hC.unique (by simpa only [Function.comp_def,he] using hB)

variable {J X : Type} {k d w m n p M D b f : ℕ}

def operator (y : Layer J k d w m) (i : Fin y.s.q) :=
  global (source k) (y.s.H i)

theorem ambient (y : Layer J k d w m) (i : Fin y.s.q) (t : ℝ) (u : Sector (y.s.T w)) :
    embed (source k) (y.s.T w) ((pulses y.s.H y.inv y.self).P i t u) =
      rotation (operator y i) t (embed (source k) (y.s.T w) u) := by
  let _ := QueryFlow.complete (y.s.T w)
  rw [pulses_apply,ModeDecomposition.rotation,mul_smul,Complex.coe_smul]
  symm
  refine transport (embed (source k) (y.s.T w)) (t • skewOp (y.s.H i) (y.inv i))
    (t • (Complex.I • operator y i)) ?_ u
  intro v
  change t • ((Complex.I • operator y i) (embed (source k) (y.s.T w) v)) =
    embed (source k) (y.s.T w) (t • (skewOp (y.s.H i) (y.inv i) v))
  rw [← Complex.coe_smul t,← Complex.coe_smul t,map_smul]
  have hv := realizes_global (source k) y.s.H y.inv i v
  unfold QueryFlow.Y at hv
  exact congrArg ((t:ℂ) • ·) hv

theorem scaled {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (a t : ℝ) :
    rotation ((a:ℂ)⁻¹ • H) t = evolution H a (-t) := by
  rw [evolution,ModeDecomposition.rotation,ModeDecomposition.rotation,neg_neg,smul_smul]
  push_cast
  rw [div_eq_mul_inv,mul_right_comm]

variable [Fintype J]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem wired_iff (y : Layer J k d w m) :
    Wired P X p M D b f y ↔
    ∀ (i : Fin y.s.q) (t : J → ElementaryFixed.W m), Tables y.z i t →
      (∀ j, |ElementaryFixed.val (t j)| ≤ 1) →
      ∀ v : X → J → Sector (y.s.T w),
        (∀ x, ‖input (embed (source k) (y.s.T w)) P (v x)‖ ≤ 1) →
        Layout p M d D b f
          (fun x => input (embed (source k) (y.s.T w)) P (v x))
          (fun x => pack P (fun j => rotation (operator y i) (ElementaryFixed.val (t j))
            (embed (source k) (y.s.T w) (v x j)))) := by
  simp only [Wired,Fits,input,ambient]

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Flags
section

/-! The physical controls for the intermediate alphabet phase. Each site
needs a fixed side bit and a reversible test of two bisection endpoints.
No table indexed by the size of the alphabet is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open QueryKey QueryCutLevel RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
variable {d k n : ℕ}

def flagAt (a : Bool) (w : ℕ) (s : Reg w) :=
  a && (s.2.1+1).ult s.2.2 && !(s.1.ult ((s.2.1+s.2.2) >>> 1))

def flag (xs : Layer (Sites k) d) (n : ℕ) (s : Sites k) (j : Fin d) :=
  flagAt (side xs s) (bits d) (registers n j)

theorem upper_test (n : ℕ) (j : Fin d) :
    ((registers n j).1.ult (((registers n j).2.1+(registers n j).2.2) >>> 1)) = false ↔
      (window n j).1 + (interval n j).card / 2 ≤ j.val := by
  have hx := capacity d
  have hw := window_bound n j
  simp only [registers,reg,BitVec.ult_eq_decide,decide_eq_false_iff_not,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,pow_one,BitVec.toNat_add,
    BitVec.toNat_ofNat,interval_card]
  rw [Nat.mod_eq_of_lt (show (window n j).1 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show (window n j).2 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show (window n j).1+(window n j).2 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show j.val < 2^bits d by omega)]
  omega

theorem flag_spec {xs : Layer (Sites k) d} (hl : Level n xs) (hs : Static xs)
    (s : Sites k) (j : Fin d) :
    flag xs n s j = true ↔ ∃ z ∈ xs, s ∈ z.1.B ∧ j ∈ z.2 := by
  simp only [flag,flagAt,Bool.and_eq_true,Bool.not_eq_true',live_test,upper_test]
  constructor
  · rintro ⟨⟨hb,hc⟩,ht⟩
    obtain ⟨z,hz,hb⟩ := of_decide_eq_true hb
    have hz' : s ∈ z.1.sites := Finset.mem_union_right _ hb
    obtain ⟨u,hu,hh,hj⟩ := hl.cover z hz s hz' j hc
    refine ⟨u,hu,?_,(hl.split u hu j hj).mpr ?_⟩
    · rw [← (hs.tied _ hz _ hu s hz' hh).2]
      exact hb
    · rwa [(hl.cells u hu).2 j hj]
  · rintro ⟨z,hz,hb,hj⟩
    have hi := (hl.masks _ hz).1 hj
    rw [← (hl.cells z hz).2 j hi]
    exact ⟨⟨side_right hz hb,(hl.cells z hz).1⟩,(hl.split z hz j hi).mp hj⟩

def phaseRate (d : ℕ) := 200 * (bits d+1)^3

theorem flag_cost (xs : Layer (Sites k) d) (hn : n ≤ Nat.clog 2 d) (s : Sites k) :
    HasCost (flag xs n s) (phaseRate d) := by
  let w := bits d
  have x := HasCost.fst (BitVec w) (BitVec w × BitVec w)
  have r := HasCost.snd (BitVec w) (BitVec w × BitVec w)
  have lo := (HasCost.fst (BitVec w) (BitVec w)).comp r
  have hi := (HasCost.snd (BitVec w) (BitVec w)).comp r
  have lo' := (BitArithmetic.add w).comp (lo.pair (HasCost.const (Reg w) (1:BitVec w)))
  have wide := (unsigned w).comp (hi.pair lo')
  have active := BitArithmetic.gate (· && ·) (HasCost.const (Reg w) (side xs s)) wide
  have mid := (half_cost w).comp ((BitArithmetic.add w).comp r)
  have ht := (unsigned w).comp (mid.pair x)
  have hc := (BitArithmetic.gate (fun u v => u && !v) active ht).comp (registers_cost d n)
  refine hc.mono ?_
  have h1 : w+1 ≤ (w+1)^2 := Nat.le_self_pow (by decide) _
  have h2 : (w+1)^2 ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : stageFee w ≤ 48*(w+1)^2 := by unfold stageFee; omega
  have hn' : n ≤ w+1 := by unfold w bits; omega
  have hb : n*stageFee w ≤ 48*(w+1)^3 :=
    (Nat.mul_le_mul hn' hr).trans_eq (by ring)
  unfold tableFee phaseRate
  unfold w at *
  omega

end FourierSchur.InteractionLayerWire

end
end

-- Tensor Budget
section

/-! Lemma 3.3. The four Fourier calls leave a cost bounded by
a fixed power of L times the matrix multiplication scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TensorBudget

variable {l a p κ m q : ℕ} {δ K S τ : ℝ}

theorem shuffle_poly (b : ℕ) : MultisetShuffle.polynomial b ≤ 2*SchurBudget.price b := by
  unfold MultisetShuffle.polynomial SchurBudget.price CosetFirst.polynomial ShuffleCost.extra
  omega

theorem quadratic (ha : 2 ≤ a) (hτ : Rank.omega < τ) : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; linarith [Rank.two_le_omega])

theorem width (h : Widths l a p κ δ K S) {n : ℕ} (hn : n ≤ 2*a^2) :
    (Nat.clog 2 n:ℝ) ≤ S := by linarith [h.fields n hn]

theorem shuffle (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) (hm : q+1 ≤ m)
    (hq : (SchurBudget.price (ShuffleCost.logBudget l δ):ℝ) ≤ S^q)
    {n : ℕ} (hn : n ≤ 2*a^2) :
    (MultisetShuffle.budget l n δ:ℝ) ≤ 2*((a:ℝ)^τ * S^m) := by
  have hS : 1 ≤ S := by linarith [h.big]
  have h₁ : (l:ℝ) ≤ (a:ℝ)^τ := (show (l:ℝ) ≤ (a:ℝ)^2 by exact_mod_cast hl).trans
    (quadratic ha hτ)
  have h₂ : (MultisetShuffle.polynomial (ShuffleCost.logBudget l δ):ℝ) ≤ 2*S^q := by
    have hg := Nat.cast_le (α:=ℝ) |>.mpr (shuffle_poly (ShuffleCost.logBudget l δ))
    push_cast at hg
    linarith
  unfold MultisetShuffle.budget CosetCode.w
  push_cast
  calc
    _ ≤ (a:ℝ)^τ*S*(2*S^q) := by
      have := width h hn
      gcongr
    _ = 2*((a:ℝ)^τ*S^(q+1)) := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr

theorem overhead (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) {s : ℕ} (hm : s+1 ≤ m) :
    TensorCall.overhead s l a δ ≤ 404*((a:ℝ)^τ*S^m) := by
  have hS : 1 ≤ S := by linarith [h.big]
  have h₁ : (l:ℝ) ≤ (a:ℝ)^τ := (show (l:ℝ) ≤ (a:ℝ)^2 by exact_mod_cast hl).trans
    (quadratic ha hτ)
  have h₂ : (GateBounds.bits a:ℝ) ≤ S := width h (by nlinarith)
  have h₃ : (GateBounds.bits (l+1):ℝ) ≤ S := width h (by nlinarith)
  have h₄ : Real.log (2*l/δ)^s ≤ S^s :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h.fourier _)
  have h₅ : 4*l*(GateBounds.bits a:ℝ)*Real.log (2*l/δ)^s ≤ 4*((a:ℝ)^τ*S^m) := by
    calc
      _ ≤ 4*l*(GateBounds.bits a:ℝ)*S^s := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ ≤ 4*(a:ℝ)^τ*S*S^s := by gcongr
      _ = 4*((a:ℝ)^τ*S^(s+1)) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  have h₆ : (TensorCall.exchange l a:ℝ) ≤ 200*((a:ℝ)^τ*S^m) := by
    unfold TensorCall.exchange
    push_cast
    calc
      _ ≤ 100*(a:ℝ)^τ*(S+S) := by gcongr
      _ = 200*((a:ℝ)^τ*S^1) := by ring
      _ ≤ _ := by gcongr; omega
  unfold TensorCall.overhead
  linarith only [h₅,h₆]

theorem shear (h : Widths l a p κ δ K S) (τ : ℝ) (hm : 23 ≤ m) :
    ShearEndBudget.bound K τ a p κ ≤ (a:ℝ)^τ*S^m := by
  have hS : 1 ≤ S := by linarith [h.big]
  unfold ShearEndBudget.bound
  calc
    _ ≤ S*(a:ℝ)^τ*(ShearGatesBudget.parameter a p κ:ℝ)^22 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.constant (by positivity))
        (by positivity)
    _ ≤ S*(a:ℝ)^τ*S^22 := by have := h.shear; gcongr
    _ = (a:ℝ)^τ*S^23 := by ring
    _ ≤ _ := by gcongr

theorem scaled (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) {s : ℕ} (hs : s+1 ≤ m) (hm : 23 ≤ m) (hm' : q+1 ≤ m)
    (hq : (SchurBudget.price (ShuffleCost.logBudget l δ):ℝ) ≤ S^q) :
    total s l a p κ K τ δ ≤ (10^22+413)*((a:ℝ)^τ*S^m) := by
  have hS : 1 ≤ S := by linarith [h.big]
  have h₁ := overhead h hl ha hτ hs
  have h₂ := shuffle h hl ha hτ hm' hq (n:=a+1) (by nlinarith)
  have h₃ := shuffle h hl ha hτ hm' hq (n:=(a+1)*a) (by nlinarith)
  have h₄ := shear h τ hm
  have h₅ : 10^22*(a:ℝ)^2*((Nat.clog 2 (a*a+1):ℝ)+1)^8 ≤ 10^22*((a:ℝ)^τ*S^m) := by
    rw [mul_assoc]
    have h₆ := h.fields (a*a+1) (by nlinarith)
    have h₇ := quadratic ha hτ
    have h₈ : 8 ≤ m := by omega
    have h₉ := (pow_le_pow_left₀ (by positivity) h₆ 8).trans (pow_le_pow_right₀ hS h₈)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₇ h₉ (by positivity) (by positivity)) (by positivity)
  unfold total
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem bound {τ : ℝ} (hτ : Rank.omega < τ) (s : ℕ) (A c K R : ℝ) :
    ∃ C : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (l a p κ : ℕ) (L : ℝ), 1 ≤ l → l ≤ a^2 →
      2 ≤ a → 1 ≤ L → (a:ℝ) ≤ Real.exp (c*L) → (p:ℝ) ≤ L^c → (κ:ℝ) ≤ R*L →
      total s l a p κ K τ (Real.exp (-A*L)) ≤ B*(a:ℝ)^τ * L^C := by
  obtain ⟨q,hq⟩ := SchurBudget.price_controlled
  let m := s+q+23
  refine ⟨degree c*m,(10^22+413)*(20*ratio A c K R)^m,by unfold ratio; positivity,?_⟩
  intro l a p κ L hl hl' ha hL he hp hk
  have h := widths hl hl' ha hL he hp hk A K
  have h₁ := hq _ _ h.big (h.precision.trans (by linarith [h.big]))
  refine (scaled h hl' ha hτ (s:=s) (m:=m) (by unfold m; omega) (by unfold m; omega)
    (by unfold m; omega) h₁).trans ?_
  exact le_of_eq (by rw [← mul_assoc 20,mul_pow,pow_mul]; ring)

end FourierSchur.TensorBudget

end
end

-- Small Capacity Control
section

/-! A coherent length test. The selected circuit is used once and all
other length sectors are fixed, even outside its promise. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model Control BitCircuit NandCompiler RoutingCircuit GridFlagAux
open SmallCycleControl SchurControl ShuffleLift
open scoped Classical
variable {n N m k B : ℕ} {X : Type}

def flag (i j : Digit k) : Bits (registers k) := code (j,decide (j = i))

def fee (k : ℕ) :=
  192*(0+(0+2+(bits k*2+2))+(0+2))+3*(registers k+registers k)

theorem tag_equality (i : Digit k) :
    Reach (fun j => ket (off j)) (fun j => ket (flag i j)) (fee k) := by
  let a := fun j : Digit k => (j,false)
  let b := fun j : Digit k => (j,decide (j = i))
  have f := From.self a
  have g := From.self b
  have h := (f.fst.pair (SchurFront.from_const a i)).map (SmallGrowth.same_cost (Digit k))
  have he : (fun x => SmallGrowth.same ((a x).1,i)) = fun x => decide (x = i) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [SmallGrowth.same,a]
  rw [he] at h
  exact Reach.of_from (f.fst.pair h) (g.fst.pair (SchurFront.from_const b false))

theorem mark (i : Digit k) (x : X → Digit k → Space m) :
    Reach (fun j => store off (x j)) (fun j => store (flag i) (x j)) (fee k) := by
  have h := (tag_equality i).reindex (fun b : Σ _ : X, Digit k => b.2)
  have e := change_tag h (fun b => x b.1 b.2)
  have p := e.sum (fun _ _ => 1)
  simp only [one_smul] at p
  exact p

theorem choose_one (i : Digit k) (c : Circuit N) :
    ∃ d : Circuit (registers k+N), d.length ≤ 22*c.length ∧
    ∀ (j : Digit k) (x : Space N),
      run d (tagged (flag i j) x) = tagged (flag i j) (if j = i then run c x else x) := by
  let s : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
  let e := turn (flat (registers k) N)
  obtain ⟨d,hd,ed⟩ := controlled_circuit c true
  refine ⟨place (promote e s) d,by rw [place_length]; exact hd,?_⟩
  intro j x
  have h : flag i j (s (.inl 0)) = decide (j = i) := by
    unfold flag
    rw [GridFlagAux.code_pair]
    exact pack_right (flat (bits k) 1) (code (decide (j = i))) (code j) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro v
  rw [promote_control e s _ _ d ed]
  simp only [e,tagged,slot_block]
  by_cases hv : v = flag i j
  · subst v
    simp only [h,if_true,decide_eq_true_eq]
  · simp [hv]

theorem choose_error (i : Digit k) (h : m ≤ N) (c : Circuit N)
    (x y : X → Digit k → Space m) (err : X → ℝ)
    (other : ∀ b j, j ≠ i → x b j = y b j)
    (active : ∀ b, ‖run c (ReachPad h (x b i))-ReachPad h (y b i)‖ ≤ err b) :
    ∃ d : Circuit (registers k+N), d.length ≤ 22*c.length ∧
      ∀ b, ‖run d (ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (x b)))-
        ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (y b))‖ ≤ err b := by
  obtain ⟨d,hd,ed⟩ := choose_one i c
  refine ⟨d,hd,fun b => ?_⟩
  unfold store
  simp only [map_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Reach.pad_front h,Reach.pad_front h]
    unfold tagged at ed
    rw [ed,if_pos rfl,← map_sub,LinearIsometry.norm_map]
    exact active b
  · intro j _ hj
    rw [Reach.pad_front h,Reach.pad_front h]
    unfold tagged at ed
    rw [ed,if_neg hj,other b j hj,sub_self]

end FourierSchur.SmallCapacity

end
end

-- Small Growth Read
section

/-! Read a corner by address and recover its address from the final cell.
Invalid padding slots never count as a match. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit SmallCornersBits SmallFourier
open Tableaux (Shape)
open scoped Classical
variable {k : ℕ} {s : Shape k}

abbrev Slot (k : ℕ) := Fin (cap k)
def slots (k : ℕ) : List (Slot k) := Finset.univ.toList
def fetch (x : Data k × Slot k) : CellPos k :=
  find (fun i => same (x.2,i)) (fun i => cell (x.1.1 i)) (0,0) (slots k)
def locate (x : Data k × CellPos k) : Slot k :=
  find (fun i => same (x.1.1 i,(true,x.2.2,x.2.1))) (fun i => i) 0 (slots k)

theorem read_slot (a : Data k) (i : Slot k) : fetch (a,i) = cell (a.1 i) := by
  exact found _ _ i (by simp [slots]) (by intro j; simp [same,eq_comm])

theorem find_slot (u : Up s) : locate (book s,cell ((book s).1 (up s u))) = up s u := by
  apply found _ _ (up s u) (by simp [slots])
  intro j
  simp only [same,decide_eq_true_eq]
  constructor
  · intro h
    have hv : ((book s).1 j).1 = true := congrArg Prod.fst h
    obtain ⟨v,rfl⟩ := (up_valid s j).mp hv
    exact congrArg _ (cell_injective v u (by rw [h];rfl))
  · intro h
    subst j
    exact Prod.ext ((up_valid _ _).mpr ⟨u,rfl⟩) rfl

def fetchPrice (k : ℕ) := cap k * ((2+(width (Slot k)*2+2))+0+width (CellPos k)*3)+2
def locatePrice (k : ℕ) := cap k * ((2+(width (Item k)*2+2))+2+width (Slot k)*3)+2

theorem fetch_cost (k : ℕ) : HasCost (@fetch k) (fetchPrice k) := by
  have hc (i : Slot k) : HasCost (fun x : Data k × Slot k => cell (x.1.1 i)) 0 := by
    have ht := ((HasCost.fst (Data k) (Slot k)).comp (HasCost.id _))
    have hn := (HasCost.snd Bool (CellPos k)).comp
      (((HasCost.fst (Line k) (Line k)).comp ht).get i)
    exact ((HasCost.snd _ _).comp hn).pair ((HasCost.fst _ _).comp hn)
  have hp (i : Slot k) := (same_cost (Slot k)).comp
    ((HasCost.snd (Data k) (Slot k)).pair (HasCost.const _ i))
  have hs := find_cost hp hc (0,0) (slots k)
  unfold fetch fetchPrice
  simpa only [Nat.zero_add,Nat.add_zero,slots,Finset.length_toList,Finset.card_univ,Fintype.card_fin] using hs

theorem locate_cost (k : ℕ) : HasCost (@locate k) (locatePrice k) := by
  let X := Data k × CellPos k
  have ht := HasCost.snd (Data k) (CellPos k)
  have hu := (HasCost.const X true).pair
    (((HasCost.snd _ _).comp ht).pair ((HasCost.fst _ _).comp ht))
  have hp (i : Slot k) := (same_cost (Item k)).comp
    ((((HasCost.fst (Line k) (Line k)).comp (HasCost.fst (Data k) (CellPos k))).get i).pair hu)
  have hs := find_cost hp (fun i => HasCost.const X i) 0 (slots k)
  unfold locate locatePrice
  simpa only [Nat.zero_add,Nat.add_zero,slots,Finset.length_toList,Finset.card_univ,Fintype.card_fin] using hs

end FourierSchur.SmallGrowth

end
end

-- Small Convert Cell
section

/-! A.7 and Appendix J. One coordinate of the image-list to coset-digit
conversion. Retain the ordering on the complement of the deleted symbol. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion
open LabelRankBits (widen widen_cost)
variable {n : ℕ}

def jump (z : Fin (n+1) × Fin n) : Fin (n+1) :=
  let y := expand z.2
  SmallRows.narrow (if y < widen z.1 then y else plus (y,idx n 1))

def lower (hn : 0 < n) (z : Fin (n+1) × Fin (n+1)) : Fin n :=
  let y := widen z.2
  trim hn (if y < widen z.1 then y else
    (BitVec.ofFin y - BitVec.ofFin (idx n 1)).toFin)

theorem up_cast (i : Fin n) : widen i.castSucc = expand i :=
  Fin.ext (idx_val i.isLt.le).symm

theorem up_succ (i : Fin n) : widen i.succ = plus (expand i,idx n 1) := by
  rw [expand,plus_idx i.isLt]
  exact Fin.ext (idx_val i.isLt).symm

theorem jump_ok (d : Fin (n+1)) (i : Fin n) : jump (d,i) = d.succAbove i := by
  have e : expand i < widen d ↔ i.castSucc < d := by rw [← up_cast]; rfl
  by_cases hi : i.castSucc < d
  · rw [Fin.succAbove_of_castSucc_lt d i hi]
    simp only [jump,if_pos (e.mpr hi)]
    exact Fin.ext (SmallRows.narrow_idx i.val i.isLt.le)
  · rw [Fin.succAbove_of_le_castSucc d i (le_of_not_gt hi)]
    simp only [jump,if_neg (mt e.mp hi)]
    rw [expand,plus_idx (show i.val+1 ≤ n from i.isLt)]
    exact Fin.ext (SmallRows.narrow_idx (i.val+1) i.isLt)

theorem lower_ok (hn : 0 < n) (d : Fin (n+1)) (i : Fin n) :
    lower hn (d,d.succAbove i) = i := by
  by_cases hi : i.castSucc < d
  · rw [Fin.succAbove_of_castSucc_lt d i hi]
    have he : widen i.castSucc < widen d := hi
    simp only [lower,if_pos he]
    simp only [up_cast,trim_expand]
  · rw [Fin.succAbove_of_le_castSucc d i (le_of_not_gt hi)]
    have he : ¬ widen i.succ < widen d := by
      change ¬ i.val+1 < d.val
      change ¬ i.val < d.val at hi
      omega
    simp only [lower,if_neg he]
    simp only [up_succ,plus,BitVec.ofFin_toFin,add_sub_cancel_right,
      BitVec.toFin_ofFin,trim_expand]

def item (n : ℕ) := 200*(digits n+1)^3

theorem jump_cost (n : ℕ) : HasCost (@jump n) (item n) := by
  have h := (expand_cost n).comp (HasCost.snd (Fin (n+1)) (Fin n))
  have d := (widen_cost _).comp (HasCost.fst (Fin (n+1)) (Fin n))
  have e := Fisher.word_lt (digits n)
  unfold Compare at e
  have j := (plus_cost _).comp (h.pair (HasCost.const _ (idx n 1)))
  have z := (RoutingCircuit.select _).comp ((e.comp (d.pair h)).pair (h.pair j))
  have a := (SmallRows.narrow_cost _).comp z
  rw [SortedJoin.width_word] at a
  simp only [decide_eq_true_eq] at a
  refine a.mono ?_
  unfold item
  nlinarith [Nat.zero_le (digits n^3)]

theorem lower_cost (hn : 0 < n) : HasCost (lower hn) (item n) := by
  have h := (widen_cost _).comp (HasCost.snd (Fin (n+1)) (Fin (n+1)))
  have d := (widen_cost _).comp (HasCost.fst (Fin (n+1)) (Fin (n+1)))
  have e := Fisher.word_lt (digits n)
  unfold Compare at e
  have j := (Fisher.word_cost _).comp ((ElementaryBits.subtract _).comp
    (((Fisher.bits_cost _).comp h).pair (HasCost.const _ (BitVec.ofFin (idx n 1)))))
  have z := (RoutingCircuit.select _).comp ((e.comp (d.pair h)).pair (h.pair j))
  have a := (trim_cost hn).comp z
  rw [SortedJoin.width_word] at a
  simp only [decide_eq_true_eq] at a
  refine a.mono ?_
  unfold item
  nlinarith [Nat.zero_le (digits n^3)]

end FourierSchur.SmallConvert

end
end

-- Small Growth Paths
section

/-! Label growth and truncation on binary row/column addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit SmallValid LabelConversion
variable {k : ℕ}

def contract (hk : 0 < k) (p : Path (k+1)) : Path k :=
  ⟨fun i => (crop hk (p.data i.castSucc).1,crop hk (p.data i.castSucc).2)⟩

def both (hk : 0 < k) (x : Label (k+1)) : Label k :=
  (contract hk x.1,contract hk x.2)

def last (x : Label (k+1)) : CellPos k := x.1.data (Fin.last k)

theorem contract_extend (hk : 0 < k) (p : Path k) (a : CellPos k) :
    contract hk (extend p a) = p := by
  rcases p with ⟨f⟩
  unfold contract extend
  congr 1
  funext i
  simp only [Fin.lastCases_castSucc,YoungPrefix.liftPos]
  exact Prod.ext (crop_old hk _) (crop_old hk _)

theorem both_attach (hk : 0 < k) (x : Label k) (a : CellPos k) :
    both hk (attach x a) = x :=
  Prod.ext (contract_extend _ _ _) (contract_extend _ _ _)

theorem last_attach (x : Label k) (a : CellPos k) : last (attach x a) = a := by
  simp only [last,attach,extend,Fin.lastCases_last]

def attachPrice (k : ℕ) := (k+1)*(digits k * 2 + digits k * 2)
def cutPrice (k : ℕ) := k*((7*Nat.clog 2 k+9)+(7*Nat.clog 2 k+9))

theorem extend_cost (k : ℕ) : HasCost (fun x : Path k × CellPos k => extend x.1 x.2)
    (attachPrice k) := by
  have hx := (unpack_cost_zero _ _).comp (HasCost.fst (Path k) (CellPos k))
  have hl (i : Fin (k+1)) : HasCost
      (fun x : Path k × CellPos k => (extend x.1 x.2).data i)
      (digits k * 2 + digits k * 2) := by
    cases i using Fin.lastCases with
    | last =>
      simp only [extend,Fin.lastCases_last]
      exact (HasCost.snd _ _).mono (Nat.zero_le _)
    | cast i =>
      simp only [extend,Fin.lastCases_castSucc]
      have h := ((enlarge k).comp ((HasCost.fst _ _).comp (hx.get i))).pair
        ((enlarge k).comp ((HasCost.snd _ _).comp (hx.get i)))
      simp only [Nat.zero_add] at h
      exact h
  have h := (pack_cost_zero _ _).comp (HasCost.tabulate hl)
  simp only [Fintype.card_fin,Nat.add_zero] at h
  exact h

theorem contract_cost (hk : 0 < k) : HasCost (contract hk) (cutPrice k) := by
  have hx := unpack_cost_zero (k+1) (CellPos k)
  have hl (i : Fin k) : HasCost
      (fun x : Path (k+1) => (contract hk x).data i)
      ((7*Nat.clog 2 k+9)+(7*Nat.clog 2 k+9)) := by
    have h := ((crop_cost hk).comp ((HasCost.fst _ _).comp (hx.get i.castSucc))).pair
      ((crop_cost hk).comp ((HasCost.snd _ _).comp (hx.get i.castSucc)))
    simp only [Nat.zero_add] at h
    exact h
  have h := (pack_cost_zero _ _).comp (HasCost.tabulate hl)
  simp only [Fintype.card_fin,Nat.add_zero] at h
  exact h

theorem attach_cost (k : ℕ) :
    HasCost (fun p : Label k × CellPos k => attach p.1 p.2) (attachPrice k+attachPrice k) := by
  have hx := HasCost.fst (Label k) (CellPos k)
  have hy := HasCost.snd (Label k) (CellPos k)
  have h := ((extend_cost k).comp (((HasCost.fst _ _).comp hx).pair hy)).pair
    ((extend_cost k).comp (((HasCost.snd _ _).comp hx).pair hy))
  simp only [Nat.zero_add] at h
  exact h

theorem both_cost (hk : 0 < k) : HasCost (both hk) (cutPrice k+cutPrice k) := by
  have h := ((contract_cost hk).comp (HasCost.fst _ (Path (k+1)))).pair
    ((contract_cost hk).comp (HasCost.snd (Path (k+1)) _))
  simp only [Nat.zero_add] at h
  exact h

theorem last_cost (k : ℕ) : HasCost (@last k) 0 :=
  ((unpack_cost_zero _ _).comp (HasCost.fst _ (Path (k+1)))).get (Fin.last k)

end FourierSchur.SmallGrowth

end
end

-- Small Rows Total
section

/-! Combined cost of extracting the sorted lists of all corners. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallRows
open SmallValid (bits blocks spanSize)
open SmallCornersBits (cap)
open LabelConversion (digits Index)
open SparseLookup BitCircuit RoutingRecord

theorem narrow_bound (k : ℕ) :
    unpackPrice k ≤ 50*blocks k := by
  have h₁ : digits k ≤ bits k + 1 := digits_le k
  have h₂ := Nat.pow_le_pow_left h₁ 2
  have h₃ : (bits k+1)^2 ≤ blocks k :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have h₄ : bits k+1 ≤ blocks k := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _
  unfold unpackPrice clipPrice
  linarith only [h₁,h₂,h₃,h₄,SmallValid.blocks_pos k]

theorem render_bound (k : ℕ) :
    renderPrice k ≤ 100*storeSize k := by
  have h := Nat.mul_le_mul_left (cap k) (narrow_bound k)
  unfold renderPrice
  linarith only [h,cap_scale k,room_scale k]

theorem bundle_size (k : ℕ) : width (Bundle k) ≤ 4*storeSize k := by
  simp only [Bundle,Arr,width_function,Fintype.card_fin,SortedJoin.width_word]
  exact Nat.mul_le_mul_left _ (linear_count (small_count (cap_scale k)))

theorem data_size (k : ℕ) : width (SmallCornersBits.Data k) ≤ 6*storeSize k := by
  have e : width Bool = 1 := rfl
  have e' : width (Fin (k+1)) = digits k := rfl
  simp only [SmallCornersBits.Data,SmallCornersBits.Line,SmallCornersBits.Item,
    width_product,width_function,Fintype.card_fin,e,e']
  have h := small_count (cap_scale k)
  linarith only [h.trans (room_scale k),linear_count h]

theorem bounds (k : ℕ) :
    diagramRoom k ≤ 11000000000*storeSize k ∧
    diagramPrice k ≤ 4000000000000*opSize k := by
  obtain ⟨a,b⟩ := work k
  obtain ⟨u,v⟩ := op_bounds k
  have he : width (Arr (digits k) (cap k)) ≤ storeSize k := by
    simp only [Arr,width_function,Fintype.card_fin,SortedJoin.width_word]
    exact linear_count (small_count (cap_scale k))
  have f := profile_size k
  have g := bundle_size k
  have r := render_bound k
  have d := data_size k
  have hs := (op_ge k).1.trans (op_ge k).2
  unfold diagramRoom diagramPrice
  constructor <;> omega

end FourierSchur.SmallRows

end
end

-- Small Erase TM Fourier Tape
section

/-! # A.7. Serializing the exact wire order of the binary Fourier circuit

The auxiliary wires of a local layout are never printed. Only its
active embedding occurs in the records. The Fourier row is indexed
by the number of phases it contains, starting with the empty row.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits A2TM BinaryQFT
variable {n j p : ℕ}

structure FourierTables where
  H : Ix → Numerators 1
  S : Ix → Numerators 2
  P : Ix × Ix → Numerators 2
  fh : Fast H
  fs : Fast S
  fp : Fast P
  ah : ∀ q, Accurate hadamard (H q) q.val
  asw : ∀ q, Accurate switch (S q) q.val
  ap : ∀ z, Accurate (diag (twistAngle z.1.val)) (P z) z.2.val

theorem fourier_tables : Nonempty FourierTables := by
  have h := Small.of_fast (fast_id (α:=Ix))
  have f := fast_id (α:=Ix × Ix)
  obtain ⟨H,fh,ah⟩ := hadamard_printer h
  obtain ⟨S,fs,asw⟩ := switch_printer h
  obtain ⟨P,fp,ap⟩ := phase_printer (Small.of_fast f.fst) (Small.of_fast f.snd)
  exact ⟨H,S,P,fh,fs,fp,ah,asw,ap⟩

def recordOne (i : ℕ) (A : Numerators 1) : Tape :=
  [Γ'.bra] ++ unsigned 1 ++ unsigned i ++ code A ++ [Γ'.ket]

def recordTwo (i j : ℕ) (A : Numerators 2) : Tape :=
  [Γ'.bra] ++ unsigned 2 ++ (unsigned i ++ unsigned j) ++ code A ++ [Γ'.ket]

theorem describe_one (i : Fin n) (A : Numerators 1) (h : Accurate hadamard A p) :
    Describes p (hGate i) (recordOne i.val A) := by
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire (hGate i) 0 = i.val := by
    change (localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]
    rfl
  rw [TMMatrix.record_eq (hGate i) A,(TMParse.one_heading (hGate i) rfl).1,hw]
  rfl

theorem describe_two (a b : Fin n) (hne : a ≠ b) (U : UnitaryOn 2)
    (A : Numerators 2) (h : Accurate U A p) :
    Describes p (localGate (pair a b hne) (.inr rfl) U) (recordTwo a.val b.val A) := by
  let g := localGate (pair a b hne) (.inr rfl) U
  refine ⟨A,h,?_⟩
  have h₀ : TMParse.wire g 0 = a.val := by
    change (localLayout (pair a b hne) (.inl 0)).val = a.val
    rw [layout_active]
    rfl
  have h₁ : TMParse.wire g 1 = b.val := by
    change (localLayout (pair a b hne) (.inl 1)).val = b.val
    rw [layout_active]
    rfl
  rw [TMMatrix.record_eq g A,TMParse.two_heading g rfl,h₀,h₁]
  rfl

def Stream (p : ℕ) (C : Circuit n) (s : Tape) : Prop :=
  ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧ s = ts.flatten

theorem Stream.empty (p n : ℕ) : Stream p ([] : Circuit n) [] := ⟨[],.nil,rfl⟩

theorem Stream.single {g : Gate n} {s : Tape} (h : Describes p g s) :
    Stream p [g] s := ⟨[s],.cons h .nil,by simp⟩

theorem Stream.append {C D : Circuit n} {s t : Tape} (hc : Stream p C s) (hd : Stream p D t) :
    Stream p (C ++ D) (s ++ t) := by
  obtain ⟨l,hl,rfl⟩ := hc
  obtain ⟨r,hr,rfl⟩ := hd
  exact ⟨l++r,List.rel_append hl hr,List.flatten_append.symm⟩

theorem Stream.cons {g : Gate n} {C : Circuit n} {s t : Tape} (hg : Describes p g s)
    (hc : Stream p C t) : Stream p (g :: C) (s ++ t) :=
  (Stream.single hg).append hc

/-- The address of output bit i after d descents into the recursive call. -/
def destination (n d i : ℕ) := if i < d then n-1-i else i

def phaseTape (T : FourierTables) (n p j i : ℕ) : Tape :=
  recordTwo (n-(j+1)) (destination n (n-j) i) (T.P (⟨j-1-i⟩,⟨p⟩))

def rowTape (T : FourierTables) (n p j : ℕ) : Tape :=
  let d := n-(j+1)
  (List.range j).flatMap (phaseTape T n p j) ++ recordOne d (T.H ⟨p⟩) ++
    (if d < j then recordTwo d j (T.S ⟨p⟩) else [])

def transformTape (T : FourierTables) (n p : ℕ) :=
  (List.range n).flatMap (rowTape T n p)

theorem phase_stream (T : FourierTables) (a : Fin n)
    (w : Fin j ↪ Fin n) (ha : ∀ i, w i ≠ a) (f : ℕ → Tape)
    (hf : ∀ i : Fin j, f i.val =
      recordTwo a.val (w i).val (T.P (⟨j-1-i.val⟩,⟨p⟩))) :
    Stream p (phaseRow a w ha) ((List.range j).flatMap f) := by
  induction j generalizing f with
  | zero => exact Stream.empty p n
  | succ j ih =>
    rw [phaseRow,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    apply Stream.cons
    · have h := hf 0
      simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero] at h
      rw [h]
      exact describe_two a (w 0) (ha 0).symm (diag (twistAngle j)) _ (T.ap (⟨j⟩,⟨p⟩))
    · apply ih (tail w) (descend a w ha)
      intro i
      rw [tail_at,show j-1-i.val = j+1-1-i.succ.val by simp; omega]
      exact hf i.succ

theorem upper_destination (hn : j+1 ≤ n) (w v : Fin (j+1) ↪ Fin n)
    (hw : ∀ i, (w i).val = n-(j+1)+i.val)
    (hv : ∀ i, (v i).val = destination n (n-(j+1)) i.val) (i : Fin j) :
    (upper w v i).val = destination n (n-j) i.val := by
  rw [upper_at,Equiv.swap_apply_def]
  simp only [← Fin.val_inj,hw,hv,Fin.val_zero,Fin.val_last,Fin.val_castSucc,destination,
    apply_ite Fin.val]
  split_ifs <;> omega

theorem switch_stream (T : FourierTables) (hn : j+1 ≤ n) (a b : Fin n)
    (ha : a.val = n-(j+1)) (hb : b.val = destination n (n-(j+1)) j) :
    Stream p (switchWires a b)
      (if n-(j+1) < j then recordTwo (n-(j+1)) j (T.S ⟨p⟩) else []) := by
  unfold destination at hb
  by_cases hd : n-(j+1) < j
  · have hb' : b.val = j := by split at hb <;> omega
    have hn' : a ≠ b := by rw [Ne,← Fin.val_inj]; omega
    rw [if_pos hd,switchWires,dif_neg hn',← ha,← hb']
    exact Stream.single (describe_two a b hn' switch _ (T.asw ⟨p⟩))
  · have he : a = b := Fin.ext (by split at hb <;> omega)
    rw [if_neg hd,switchWires,dif_pos he]
    exact Stream.empty p n

theorem compile_stream (T : FourierTables) (hn : j ≤ n)
    (w v : Fin j ↪ Fin n) (hw : ∀ i, (w i).val = n-j+i.val)
    (hv : ∀ i, (v i).val = destination n (n-j) i.val) :
    Stream p (compile w v) ((List.range j).flatMap (rowTape T n p)) := by
  induction j with
  | zero => exact Stream.empty p n
  | succ j ih =>
    have ha : (w 0).val = n-(j+1) := by simpa using hw 0
    have hu := upper_destination hn w v hw hv
    have hrec := ih (by omega) (tail w) (upper w v)
      (fun i => by rw [tail_at,hw,Fin.val_succ]; omega) hu
    have hr := phase_stream (p:=p) T (w 0) (upper w v) (upper_ne w v) (phaseTape T n p j)
      (fun i => by rw [phaseTape,ha,hu])
    have hh := Stream.single (describe_one (w 0) _ (T.ah ⟨p⟩))
    rw [ha] at hh
    have hs := switch_stream (p:=p) T hn (w 0) (v (Fin.last j)) ha (hv _)
    rw [compile,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    simpa only [rowTape,List.append_assoc] using (((hrec.append hr).append hh).append hs)

theorem transform_stream (T : FourierTables) (n p : ℕ) :
    Stream p (transform n) (transformTape T n p) := by
  apply compile_stream T le_rfl
  · intro i
    simp
  · intro i
    simp [destination]

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Route
section

/-! Dynamic addresses from the capacity sort. Each paired group gets
a unique occurrence in its capped dyadic bucket, even at the last scale.
The two masks are extracted from the same payloads as the two words. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacityPack QueryCapacity
open QueryScan (Input pair len freq marks)
open Model (Bits)
variable {M K d w b t : ℕ}

def shell (z : Input (2*M) w) := layout (valid z) (fun _ => 0 : Letters (2*M) 0)

def box (z : Input (2*M) w) (i : Fin (2*M)) := cap M (len z i)

def placeAt (z : Input (2*M) w) (i : Fin (2*M)) (K : ℕ) :=
  CapacityOrder.rank (shell z) (stride K) (pair z i)

def address (z : Input (2*M) w) (i : Fin (2*M)) := (box z i,placeAt z i (box z i))

def mask (z : Input (2*M) w) (i : Fin (2*M)) (K : ℕ) (c : Bool) : Bits K :=
  fun p => decide (p.val < freq z i c)

theorem bound_shell {z : Input (2*M) w} (hz : ∀ i, len z i ≤ M) :
    ∀ i, (shell z).len i ≤ M := by
  intro i
  change extent (marks z) i ≤ M
  rw [extent,len_val]
  split
  · exact hz i
  · exact Nat.zero_le _

theorem in_box (z : Input (2*M) w) (i : Fin (2*M)) :
    pair z i ∈ bucket M (shell z).len (box z i) := by
  change pair z i ∈ bucket M (extent (marks z)) (box z i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [pair_len]
    exact ⟨Nat.zero_lt_of_lt (pos_lt z i),rfl⟩⟩

theorem allotted {z : Input (2*M) w} (hz : ∀ i, len z i ≤ M) (i : Fin (2*M)) :
    box z i ∈ buckets M ∧ len z i ≤ box z i ∧
      placeAt z i (box z i) < 4*M/box z i := by
  have hk : box z i ∈ buckets M := cap_mem (hz i)
  exact ⟨hk,(cap_bounds (Nat.zero_lt_of_lt (pos_lt z i)) (hz i)).1,
    (index_bound _ (bound_shell hz) hk _ (in_box z i)).1⟩

theorem address_iff {z : Input (2*M) w} (hz : ∀ i, len z i ≤ M) (i j : Fin (2*M)) :
    address z i = address z j ↔ (z i).1 = (z j).1 := by
  constructor
  · intro h
    have hk : box z i = box z j := congrArg Prod.fst h
    have he : placeAt z i (box z i) = placeAt z j (box z j) := congrArg Prod.snd h
    apply (QueryScan.pair_eq_iff z i j).mp
    rcases lt_trichotomy (pair z i) (pair z j) with a|a|a
    · rw [← hk] at he
      exact ((stable _ (bound_shell hz) (allotted hz i).1 (in_box z i) a).ne he).elim
    · exact a
    · rw [hk] at he
      exact ((stable _ (bound_shell hz) (allotted hz j).1 (in_box z j) a).ne he.symm).elim
  · intro he
    have hl : len z i = len z j := by simp only [QueryScan.len,freq,he]
    simp only [address,box,placeAt,hl,(QueryScan.pair_eq_iff z i j).mpr he]

def letter (z : Input (2*M) w) (x : Letters (2*M) b) (i : Fin (2*M))
    (c : Bool) (p : ℕ) := if h : p < freq z i c then x (nth z i c p h) else 0

theorem entry_eq (z : Input (2*M) w) (x : Letters (2*M) b) (i : Fin (2*M))
    (c : Bool) (p : Fin K) :
    entry z x i c p.val = (mask z i K c p,letter z x i c p.val) := by
  by_cases h : p.val < freq z i c <;> simp [entry,mask,letter,h]

def cell (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (hK : K ∈ buckets M) (q : Fin (CapacityCircuit.N (2*M))) :=
  let y := records key τ u
  (pairCode (Nat.clog 2 d)).symm (ofLex (ofLex (ofLex
    (((CapacityPayload.replace y.2.1 y.2.2).2 (bank hK)).1 q)).2).2).2

theorem sorted_cell (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (hz : ∀ i, len (key u) i ≤ M) (i : Fin (2*M)) (hk : K ∈ buckets M)
    (hi : box (key u) i = K) (p : Fin K) :
    ∃ q : Fin (CapacityCircuit.N (2*M)), q.val = placeAt (key u) i K * stride K + p.val ∧
      cell key τ u hk q =
        ((mask (key u) i K false p,letter (key u) (digits u) i false p.val),
         (mask (key u) i K true p,letter (key u) (digits u) i true p.val)) := by
  subst K
  obtain ⟨_,q,hq,he⟩ := sorted_payload key τ u i hz hk (in_box (key u) i) _ p.isLt
  refine ⟨q,hq,?_⟩
  unfold cell
  dsimp only
  rw [he,Equiv.symm_apply_apply,entry_eq _ _ _ _ p,entry_eq _ _ _ _ p]

end FourierSchur.InteractionLayerRoute

end
end

-- Append Insert Scale
section

/-! # Lemma 5.5. Exponential accuracy with the algorithmic parameter -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.AppendInsert
open scoped Classical
open Real
variable {L C A : ℝ} {M Δ h r : ℕ}

def parameter (L : ℝ) (Δ : ℕ) := Real.exp (Real.pi * L^2 / Δ)

theorem parameter_gt (hL : 1 ≤ L) (hd : 1 ≤ Δ) :
    1 < parameter L Δ := by
  have hL' : 0 < L := by linarith
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem parameter_power (L : ℝ) (hd : 1 ≤ Δ) :
    ((parameter L Δ)⁻¹)^Δ = Real.exp (-(Real.pi * L^2)) := by
  have h : (Δ:ℝ) ≠ 0 := by positivity
  rw [parameter,← Real.exp_neg,← Real.exp_nat_mul]
  congr 1
  field_simp

theorem root_le (hL : 1 ≤ L) (hd : 1 ≤ Δ) :
    1/((Δ:ℝ)+1) ≤ Real.sqrt (1 - (parameter L Δ)⁻¹^2) := by
  let t := parameter L Δ
  have hd' : (0:ℝ) < Δ := by positivity
  have ht := parameter_gt hL hd
  have ht' : 0 < t := zero_lt_one.trans ht
  have h₁ : (1:ℝ) ≤ Real.pi * L^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (one_le_pow₀ hL)
  have h₂ : (Δ:ℝ)+1 ≤ Δ*t := by
    have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.pi * L^2 / Δ)) hd'.le
    rw [mul_add,mul_div_cancel₀ _ hd'.ne',mul_one] at h₃
    exact (by linarith only [h₁] : (Δ:ℝ)+1 ≤ Real.pi * L^2 + Δ).trans h₃
  have h₄ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
  have h₅ : 1/((Δ:ℝ)+1) ≤ 1 - t⁻¹ := by
    field_simp
    nlinarith
  have h₆ : t⁻¹^2 ≤ t⁻¹ := by rw [sq]; exact mul_le_of_le_one_right (by positivity) h₄
  have h₇ := Real.sq_sqrt (show 0 ≤ 1 - t⁻¹^2 by linarith)
  have h₈ : (1/((Δ:ℝ)+1))^2 ≤ 1/((Δ:ℝ)+1) := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [h₇]
  exact h₈.trans (h₅.trans (sub_le_sub_left h₆ _))

theorem accuracy (hL : 1 ≤ L) (hd : 1 ≤ Δ) (hM : Δ ≤ M) :
    2 * ((CutLaw.polynomial M:ℝ) * ((parameter L Δ)⁻¹)^Δ /
      Real.sqrt (1-(parameter L Δ)⁻¹^2)) ≤
        840 * (M:ℝ)^5 * Real.exp (-(Real.pi * L^2)) := by
  have hp : (CutLaw.polynomial M : ℝ) ≤ 210 * M^4 := by
    exact_mod_cast CutLaw.polynomial_le (hd.trans hM)
  have hd' : (Δ:ℝ)+1 ≤ 2*M := by exact_mod_cast (by omega : Δ+1 ≤ 2*M)
  rw [parameter_power L hd]
  have h₀ : 0 < (1:ℝ)/((Δ:ℝ)+1) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) h₀ (root_le hL hd)) (by norm_num))
  rw [one_div,div_inv_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hd' (by positivity)
      (by positivity)) (by norm_num))
  exact le_of_eq (by ring)

theorem exponential (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) :
    840 * (M:ℝ)^5 * Real.exp (-(Real.pi * L^2)) ≤ Real.exp (-A * L) := by
  have h₀ : (840:ℝ) ≤ Real.exp 840 := by linarith [Real.add_one_le_exp 840]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₀ (pow_le_pow_left₀ (Nat.cast_nonneg M) hC 5)
      (by positivity) (Real.exp_pos _).le) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi) (sq_nonneg L)]

open RowCut (Words)
open CutLaw (act)

theorem insertion (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    Close (fun x : {ψ : Words (Source M r (2*Δ) h w) // ‖ψ‖ ≤ 1} =>
        loadInput (act (before M w r (2*Δ) h (parameter L Δ)) x.val))
      (fun x => loadOutput (CutLaw.full M w r (2*Δ) h (parameter L Δ) x.val))
      (AppendRoute.fee M) (Real.exp (-A * L)) :=
  (close (parameter_gt hL hΔ) hΔ hu hs w).mono le_rfl
    ((accuracy hL hΔ (by omega : Δ ≤ M)).trans (exponential hL hC hA))

/-- Algorithm 5.2, lines 1–2 and the insertion step in line 6.
The two displayed equalities account for the ambient alphabet indices.
The capacity inequality is for decoding the 2Δ-row boundary. -/
theorem algorithm {L u s : ℕ} (hL : 2 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hu : (L^5)^2 ≤ 4*u)
    (hs : u < s) (hs' : s ≤ 2*u) (hm : u ≤ M) (w : ℕ) :
    let B := L^5
    let δ := Encoding.up u B
    let R := u-2*δ
    let H := s-u
    let t := parameter L δ
    R+2*δ = u ∧ R+(2*δ+H) = s ∧
      B * (2*δ * CutWidth.cutoff M u w) ≤ 18*M ∧
      Close (fun x : {ψ : Words (Source M R (2*δ) H w) // ‖ψ‖ ≤ 1} =>
          loadInput (act (before M w R (2*δ) H t) x.val))
        (fun x => loadOutput (CutLaw.full M w R (2*δ) H t x.val)) (AppendRoute.fee M)
        (Real.exp (-A * L)) := by
  have hb : 16 ≤ L^5 := (by norm_num : 16 ≤ 2^5).trans (Nat.pow_le_pow_left hL _)
  have hbu : L^5 ≤ u := by nlinarith
  have hδ : 1 ≤ Encoding.up u (L^5) := by
    have h := (Encoding.up_bounds u (L^5) (by omega)).1
    by_contra! hn
    rw [show Encoding.up u (L^5) = 0 by omega,mul_zero] at h
    omega
  obtain ⟨hd,hv⟩ := Encoding.boundary (v:=w) hb hbu hm
  dsimp only
  refine ⟨by omega,by omega,?_,insertion (by exact_mod_cast (by omega : 1 ≤ L)) hC hA hδ
    (by omega) (by omega) w⟩
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by decide : 2 ≤ 3)))).trans hv

end FourierSchur.AppendInsert
end

/-! # Lemma 5.5. Source normalization and the controlled branch -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open CutWidthProjection
open AlphabetMask (low)
open HeckeFactor (U)
open CutLaw (act)
open RowCut (Words)
open Model BitCircuit NandCompiler
open AppendRoute (fee)
variable {M w r d h v : ℕ} {t : ℝ}

theorem restrict_iso {X Y Z : Type} [Fintype Y] [DecidableEq X] [DecidableEq Z]
    (A : Matrix Y X ℂ) (ha : Aᴴ * A = 1) (f : Z → X) (hf : Function.Injective f) :
    (A.submatrix id f)ᴴ * A.submatrix id f = 1 := by
  rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,ha]
  ext i j
  simp [Matrix.one_apply,hf.eq_iff]

theorem before_iso (ht : 0 < t) (M w r d h : ℕ) :
    (before M w r d h t)ᴴ * before M w r d h t = 1 := by
  unfold before copies CutLaw.boundedInput
  refine restrict_iso _ (block_iso _ (fun _ => block_iso _ ?_)) _ (split_injective ..)
  intro k
  refine restrict_iso _ ?_ _ Subtype.val_injective
  rw [(HeckeFactor.U_spec (low r d) k.val ht).2]

theorem before_norm (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    ‖act (before M w r d h t) ψ‖ = ‖ψ‖ :=
  iso_norm _ (before_iso ht ..) _

theorem source_norm (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (ψ : Words (Source M r d h w)) :
    ‖loadInput (act (before M w r d h t) ψ)‖ = ‖ψ‖ := by
  have htrue {X Y : Type} (A : Matrix Y X ℂ) : project (fun _ => True) A = A := by
    ext i j
    simp [project]
  obtain ⟨N,hx,hy,h₁,h₂,g,hg,he⟩ := projected_reach hM hc hd ht w
  have ha := he ((fun _ => True),ψ)
  have hb := matched_norm ht hd (fun _ => True) ψ
  simp only [htrue] at ha hb
  have ho := output_dist hc (act (after M w r d h t) ψ) 0
  have hz : loadOutput (0 : Words (Outputs M r (d+h))) = 0 := by simp [loadOutput]
  rw [hz,sub_zero,sub_zero] at ho
  rw [← (ReachPad hx).norm_map,← (run g).norm_map,ha,(ReachPad hy).norm_map,
    ho,hb,before_norm (zero_lt_one.trans ht)]

theorem length_test (ψ : Words (Source M r d h w)) (i : Stage M r d)
    (hi : preGood M w r d h v t ψ i ≠ 0) :
    preWidth i ≤ v ∧ i.2.2.1.1.val ≤ d*v := by
  unfold preGood at hi
  rw [project_at] at hi
  split at hi
  · rename_i hw
    exact ⟨hw,length_le i.2.2.2 hw⟩
  · contradiction

theorem controlled (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (w v : ℕ) :
    ∃ N, ∃ hx : width (Bus M × Bus M) ≤ N, ∃ hy : width (Bus M) ≤ N,
      N ≤ width (Bus M × Bus M) + fee M ∧ N ≤ width (Bus M) + fee M ∧
      ∃ g : Circuit (N+1), g.length ≤ 22*fee M ∧
        (∀ (φ : Space (N+1)) (b : Bits 1), b 0 = true →
          Model.split (Control.flat N 1) (run g φ) b =
            Model.split (Control.flat N 1) φ b) ∧
        ∀ (φ : Space (N+1)) (b : Bits 1), b 0 = false →
        ∀ ψ : Words (Source M r d h w),
          Model.split (Control.flat N 1) φ b =
            ReachPad hx (loadInput (preGood M w r d h v t ψ)) →
          Model.split (Control.flat N 1) (run g φ) b =
            ReachPad hy (loadOutput (postGood M w r d h v t ψ)) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc',he⟩ := reach hM hc hd ht w v
  obtain ⟨g,hg,eg⟩ := Control.controlled_circuit c false
  refine ⟨N,hx,hy,h₁,h₂,g,hg.trans (Nat.mul_le_mul_left _ hc'),?_,?_⟩
  · intro φ b hb
    rw [eg,if_neg (by simp [hb])]
  · intro φ b hb ψ hf
    rw [eg,if_pos hb,hf]
    exact he ψ

end FourierSchur.AppendInsert

end
end

-- Row Recursion Merge Digits
section

/-! Algorithm 5.2. Move the retained alphabet to the end of the one-based
digit range, so the compact decoded paths and the two masks use precisely
the same stable routing as the upper word split. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionMerge
open AppendRoute BitCircuit RoutingCircuit LabelRankBits
open RowRecursionSplit (marks whole spin unitPrice moveDigit read_length readPrice)
open CutWidthProjection (Outputs)
open CutRatioDelete (row row_lt)
open ThresholdProject (chosenMask)
variable {M r d : ℕ}

def rows (b : Bool) (y : Outputs M r d) : AlphabetMask.Word y.2.1.1.val d :=
  fun i => ⟨row y.2.2 b i,row_lt y.2.2 b i⟩

def shifted (b : Bool) (y : Outputs M r d) : Reg M :=
  whole M (chosenMask b y.2.1) (rows b y)

def raw (b : Bool) (y : Outputs M r d) : Reg M :=
  stream M y.2 b

def mask (b : Bool) (y : Outputs M r d) : Reg M :=
  marks M d (chosenMask b y.2.1)

def short (b : Bool) (y : Outputs M r d) : Reg M :=
  path M y.2.2 b

theorem aligned (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    Aligned (digit M d) (short b y) (mask b y) (shifted b y) :=
  RowRecursionSplit.aligned (chosenMask b y.2.1) (rows b y) (Nat.le_of_lt_succ y.1.isLt) hn

theorem live (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) (i : Fin M)
    (hi : i.val < y.1.val) :
    let x := (raw b y i).val
    let z := (shifted b y i).val
    (x ≤ r ∧ d < z ∧ z = x+d) ∨ (r < x ∧ z ≤ d ∧ z+r = x) := by
  let j : Fin y.1.val := ⟨i.val,hi⟩
  let W (l : Fin y.1.val) := spin r d (Sum.elim (Fin.castAdd d)
    (Fin.natAdd r ∘ rows b y) ((chosenMask b y.2.1).val l))
  have hk := Nat.le_of_lt_succ y.1.isLt
  have hx : (raw b y i).val = value y.2 b j + 1 := stream_at y.2 b hk hn j
  have hz : (shifted b y i).val = W j + 1 :=
    encoded_at W (fun _ => (RowRecursionSplit.spin_lt _).trans_le hn) hk j
  dsimp only
  rw [hx,hz]
  simp only [W,value,CutInsert.flat]
  cases he : (chosenMask b y.2.1).val j with
  | inl u =>
    have hs : spin r d (Fin.castAdd d u) = d+u.val := if_pos u.isLt
    simp only [Sum.map_inl,id_eq,Sum.elim_inl,hs]
    omega
  | inr u =>
    have hl := row_lt y.2.2 b u
    have hs : spin r d (Fin.natAdd r (rows b y u)) = row y.2.2 b u := by
      rw [spin,Fin.val_natAdd,if_neg (by omega),Nat.add_sub_cancel_left]
      rfl
    simp only [Sum.map_inr,Sum.elim_inr,Function.comp_apply,hs]
    omega

theorem length_of_raw (hn : r+d ≤ 2*M) (b : Bool) :
    From (raw (M:=M) (r:=r) (d:=d) b) (fun y => y.1) (readPrice M) := by
  apply read_length
  intro y i
  by_cases hi : i.val < y.1.val
  · have hx : (raw b y i).val = value y.2 b ⟨i.val,hi⟩ + 1 :=
      stream_at y.2 b (Nat.le_of_lt_succ y.1.isLt) hn ⟨i.val,hi⟩
    rw [Fin.lt_def,Fin.val_zero,hx]
    exact iff_of_true (Nat.succ_pos _) hi
  · simp [raw,stream,hi]

theorem rotate (hn : r+d ≤ 2*M) (b : Bool) :
    From (fun y : Outputs M r d => (y.1,raw b y)) (shifted b) (M*unitPrice M) := by
  apply From.tab
  intro i
  have s := From.self (fun y : Outputs M r d => (y.1,raw b y))
  let t : Digit M := ⟨r,by omega⟩
  have h := ((s.snd.get i).pair (const _ t)).map (show HasCost _ _ from fin_compare (2*M+1))
  refine moveDigit (x:=fun y => raw b y i) (by unfold size; omega) (by omega)
    le_rfl s.fst (s.snd.get i) h i 0 r d 0 ?_ ?_ ?_
  · intro y hi he
    have ht := live hn b y i hi
    simp only [decide_eq_true_eq,Fin.lt_def,t] at he
    omega
  · intro y hi he
    have ht := live hn b y i hi
    simp only [decide_eq_false_iff_not,Fin.lt_def,t] at he
    omega
  · intro y hi
    simp only [shifted,whole,encoded,dif_neg (not_lt.mpr hi),Fin.val_zero]

theorem unrotate (hn : r+d ≤ 2*M) (b : Bool) :
    From (fun y : Outputs M r d => (y.1,shifted b y)) (raw b) (M*unitPrice M) := by
  apply From.tab
  intro i
  have s := From.self (fun y : Outputs M r d => (y.1,shifted b y))
  let t : Digit M := ⟨d,by omega⟩
  have h := ((s.snd.get i).pair (const _ t)).map (show HasCost _ _ from fin_compare (2*M+1))
  refine moveDigit (x:=fun y => shifted b y i) (by unfold size; omega) (by omega)
    le_rfl s.fst (s.snd.get i) h i 0 d r 0 ?_ ?_ ?_
  · intro y hi he
    have ht := live hn b y i hi
    simp only [decide_eq_true_eq,Fin.lt_def,t] at he
    omega
  · intro y hi he
    have ht := live hn b y i hi
    simp only [decide_eq_false_iff_not,Fin.lt_def,t] at he
    omega
  · intro y hi
    simp only [raw,stream,dif_neg (not_lt.mpr hi),Fin.val_zero]

end FourierSchur.RowRecursionMerge

end
end

-- Init Compiled
section

/-!
# Lemma 5.3. Physical first stage, including the two occupancy masks

One circuit handles all normalized superpositions of the input length
and permutation. The error accounts for the complete collision branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Matrix
namespace FourierSchur.InitCompiled
open Model InitLayout InitWires InitSchedule InitCapacity
open GateBounds (load)

variable {M d b r B : ℕ} {A C L : ℝ}

abbrev state (M d : ℕ) := Space (BitCircuit.width (InitMasks.Layout M d))

def embed (hd : 2 ≤ d) (u : InitPacking.Out M d → ℂ) : state M d :=
  load (InitMasks.enc M d hd) u

def signal (hd : 2 ≤ d) (x : Input M) : state M d :=
  embed hd ((InitCoherent.start M d) *ᵥ x.val)

def desired (hd : 2 ≤ d) (x : Input M) : state M d :=
  embed hd ((InitCoherent.target M d) *ᵥ x.val)

def budget (M b : ℕ) := 10^53 * M * (b+1)^20

theorem masks (M : ℕ) (hd : 2 ≤ d) :
    Reach (@InitFlatPhysical.embed M d hd) (embed hd) (InitMasks.budget M d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := InitMasks.add M hd
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun u => ?_⟩
  simp only [InitFlatPhysical.embed,embed,SignPost.load_eq,map_sum,map_smul,he]

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitFlatPhysical.budget M b + InitMasks.budget M d ≤ budget M b := by
  have h : InitMasks.budget M d ≤ 100000*M*(b+1)^20 :=
    (InitMasks.charge hm hd hb).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  unfold InitFlatPhysical.budget budget
  rw [Nat.mul_assoc (10^52),Nat.mul_assoc (10^53)]
  rw [Nat.mul_assoc 100000] at h
  omega

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal hd) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by
  have h := (masks M hd).reindex (fun x : Input M => (InitCoherent.start M d) *ᵥ x.val)
  exact ((InitFlatPhysical.flagged hm hd hb).trans h.close).mono
    (charge hm hd hb) (by simp)

theorem error (hm : 2 ≤ M) (hd : M ≤ d) (x : Input M) :
    ‖signal (hm.trans hd) x - desired (hm.trans hd) x‖ ≤ 2 * (M:ℝ) / Real.sqrt d := by
  have e : signal (hm.trans hd) x - desired (hm.trans hd) x =
      embed (hm.trans hd) ((InitCoherent.start M d - InitCoherent.target M d) *ᵥ x.val) := by
    simp only [embed,signal,desired,Matrix.sub_mulVec,SignPost.load_eq,Pi.sub_apply,sub_smul,
      Finset.sum_sub_distrib]
  have h := InitPacking.error (by omega) hd x
  rw [InitPacking.difference,Coherent.load_norm] at h
  rw [e,embed,Coherent.load_norm]
  exact h

theorem circuit (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    ∃ N, ∃ hx : (FourierCode.code M).wires ≤ N,
      ∃ hy : BitCircuit.width (InitMasks.Layout M d) ≤ N,
      N ≤ (FourierCode.code M).wires + budget M b ∧
      N ≤ BitCircuit.width (InitMasks.Layout M d) + budget M b ∧
      ∃ c : Circuit N, c.length ≤ budget M b ∧ ∀ x : Input M,
        ‖run c (ReachPad hx (src x)) - ReachPad hy (signal (hm.trans hd) x)‖ ≤
          M * (2:ℝ)⁻¹ ^ (8*b) ∧
        ‖run c (ReachPad hx (src x)) - ReachPad hy (desired (hm.trans hd) x)‖ ≤
          3 * (M:ℝ) / Real.sqrt d := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := flagged hm (hm.trans hd) hb
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun x => ⟨he x,?_⟩⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad hy (signal (hm.trans hd) x)) _).trans
  rw [← map_sub,LinearIsometry.norm_map]
  refine (add_le_add (he x) (error hm hd x)).trans ?_
  have hs := InitPhysical.small M (hm.trans hd) (show d ≤ 2^b by omega)
  exact (add_le_add hs le_rfl).trans (le_of_eq (by ring))

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired (hm.trans hd)) (budget M b) (3*(M:ℝ)/Real.sqrt d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := circuit hm hd hb
  exact ⟨N,hx,hy,h₁,h₂,c,hc,fun x => (he x).2⟩

/-- The initial circuit uses M times a polynomial in L gates. Here r is
the original height, B is the enlargement denominator, and M ≤ exp(C L).
No Fourier call is required in this stage. -/
theorem first_stage (hm : 2 ≤ M) (hr : 0 < r) (hrm : r ≤ M) (hb : 0 < B)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : (M:ℝ) ≤ Real.exp (C*L)) :
    let d := r + Encoding.up r B
    let q := precision A L
    ∃ J : ℕ, (∀ j < J, ¬ fits M q (size d j)) ∧ fits M q (size d J) ∧
      (J:ℝ) ≤ factor A C * L ∧ ∃ hd : M ≤ size d J, ∃ c : ℕ,
      (c:ℝ) ≤ 10^53 * M * (factor A C * L)^20 ∧
      Close (@src M) (desired (hm.trans hd)) c (Real.exp (-A*L)/2) := by
  intro d q
  obtain ⟨J,hj,hf,hc,hd,hb'⟩ := schedule M q (show 0 < d by unfold d; omega)
  have hw : (bits M d q:ℝ)+1 ≤ factor A C * L := InitCapacity.width hL hA hC hu hrm hb
  have hcap : J ≤ bits M d q := by unfold bits; omega
  refine ⟨J,hj,hf,?_,hd,budget M (bits M d q),?_,
    (initialization hm hd hb').mono le_rfl (accuracy hL hf)⟩
  · linarith only [hw, Nat.cast_le (α:=ℝ) |>.mpr hcap]
  · unfold budget
    push_cast
    gcongr
    norm_num

end FourierSchur.InitCompiled

end
end

-- Query Narrow Pair
section

/-! Forward inputs of each pair in (6.5), including transpose,
adjoint and conjugated actions at retained real parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
open scoped Matrix Classical
namespace FourierSchur.QueryNarrow
open QuerySegmentsFlags PhaseLogCalls PhaseLogRetained
open PrefixCoordinates TwoGroupsCoherent
variable {X J : Type} {k d w : ℕ} [Nonempty (Fin d)]

def OnBasis (w : ℕ) (f : X → J → U k d) : Prop := ∀ x j, Supported w (f x j)

def domain (w : ℕ) (_ : Query) (f : X → J → U k d) := OnBasis w f

def evolve (h : J → ℝ) (k d : ℕ) [Nonempty (Fin d)] :
    List Query → (X → J → U k d) → X → J → U k d
  | [],f => f
  | q::l,f => evolve h k d l (QuerySegmentsFlags.next h (family k d) q f)

theorem evolve_apply (h : J → ℝ) (l : List Query) (f : X → J → U k d) (x : X) (j : J) :
    evolve h k d l f x j = op k d (run (family k d) (l.map (scale (-h j)))) (f x j) := by
  induction l generalizing f with
  | nil => rw [evolve,List.map_nil,run,map_one];rfl
  | cons q l ih =>
    rw [evolve,ih,List.map_cons,run,map_mul]
    rfl

theorem scaled_mem {a t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 0) (ha : a ∈ Set.Icc (-1:ℝ) 0) :
    -t*a ∈ Set.Icc (-1:ℝ) 0 := by
  obtain ⟨h₁,h₂⟩ := ht
  obtain ⟨h₃,h₄⟩ := ha
  exact ⟨by nlinarith,by nlinarith⟩

theorem pair_end (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (i : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0)
    {f : X → J → U k d} (hf : OnBasis w f) :
    OnBasis w (evolve h k d (pair i a) f) := by
  intro x j
  rw [evolve_apply,scale_pair,run_pair]
  exact signed (hf x j) i (scaled_mem (hh j) ha)

theorem pair_ready (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (i : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0)
    {f : X → J → U k d} (hf : OnBasis w f) :
    Ready h (family k d) (domain w) (pair i a) f := by
  have e := pair_end h hh i ha hf
  unfold pair at e ⊢
  split
  · rename_i hi
    rw [if_pos hi] at e
    refine ⟨hf,?_,trivial⟩
    exact fun x j => mirror_ok (e x j) true
  · rename_i hi
    rw [if_neg hi] at e
    refine ⟨?_,?_,trivial⟩
    · exact fun x j => mirror_ok (hf x j) true
    · exact e

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Zone
section

/-! Section 6. The width of a whole arm after arbitrary reindexing
of the physical word. The order used by subword is increasing in the new
indices and need not agree with the original tableau slots. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset PrefixCoordinates QueryCapacity QuerySegmentsWidth QueryFlow
open Tableaux SiteWidth WordCasimir BlockWidth
variable {k d w : ℕ} (e : Fin (2*k) ≃ Sites k) (b : Bool)

def arm := (zone k b).map e.symm.toEmbedding

@[simp] theorem mem_arm (a : Fin (2*k)) : a ∈ arm e b ↔ (e a).1 = b := by
  rw [arm,mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using (show i.1 = b from (mem_filter.mp hi).2)
  · intro ha
    exact ⟨e a, mem_filter.mpr ⟨mem_univ _,ha⟩,e.symm_apply_apply _⟩

def armOrder : Fin k ≃ ↥(arm e b) where
  toFun i := ⟨e.symm (b,i),by simp⟩
  invFun a := (e a.val).2
  left_inv i := by simp
  right_inv a := by
    apply Subtype.ext
    change e.symm (b,(e a.val).2) = a.val
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext ((mem_arm e b a.val).mp a.property).symm rfl

def inside := (armOrder e b).trans ((arm e b).orderIsoOfFin rfl).symm.toEquiv

def other (x : Outside (arm e b) d) : Word k d :=
  fun i => x ⟨e.symm (!b,i),mem_compl.mpr (by simp)⟩

theorem read_inside (x : Outside (arm e b) d) (z : Word (arm e b).card d) (i : Fin k) :
    (wordEquiv (arm e b)).symm (x,z) (e.symm (b,i)) = z (inside e b i) := by
  simp only [wordEquiv,Equiv.coe_fn_symm_mk]
  rw [dif_pos (by simp : e.symm (b,i) ∈ arm e b)]
  rfl

theorem read_outside (x : Outside (arm e b) d) (z : Word (arm e b).card d) (i : Fin k) :
    (wordEquiv (arm e b)).symm (x,z) (e.symm (!b,i)) = other e b x i := by
  simp only [wordEquiv,Equiv.coe_fn_symm_mk]
  rw [dif_neg (by simp : e.symm (!b,i) ∉ arm e b)]
  rfl

theorem read_pair (x : Outside (arm e b) d) (z : Word (arm e b).card d) :
    β k d (((wordEquiv (arm e b)).symm (x,z)) ∘ e.symm) =
      paired b (other e b x) (z ∘ inside e b) := by
  cases b
  · exact Prod.ext (funext (read_inside e false x z)) (funext (read_outside e false x z))
  · exact Prod.ext (funext (read_outside e true x z)) (funext (read_inside e true x z))

theorem arm_bound {v : V (2*k) d} (hv : Supported w (physical e v)) :
    Bound (arm e b) w v := by
  obtain ⟨x,hx,h⟩ := hv
  intro y
  have r := change_order (superposed_arm x hx b (other e b y)) (inside e b)
  unfold subword
  convert r using 2
  funext z
  have hh := h (((wordEquiv (arm e b)).symm (y,z)) ∘ e.symm)
  rw [physical_apply,read_pair] at hh
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hh

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Width Sites
section

/-! Read precisely the positions in an injection, in its own order. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.InteractionLayerWidth
open Tableaux SlotBlocks WordCasimir SiteWidth BlockWidth Finset
open scoped Classical
variable {m r d j D : ℕ} (u : Fin r ↪ Fin m)

def sites : Finset (Fin m) := univ.map u

def enumerate : Fin r ≃ ↥(sites u) := Equiv.ofBijective
    (fun i => ⟨u i, mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩) (by
  constructor
  · exact fun _ _ h => u.injective (congrArg Subtype.val h)
  · rintro ⟨b,hb⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp hb
    exact ⟨i,Subtype.ext hi⟩)

def pos : Fin r ≃ Fin (sites u).card :=
  (enumerate u).trans ((sites u).orderIsoOfFin rfl).symm.toEquiv

theorem pos_eq (i : Fin r) :
    ((sites u).orderIsoOfFin rfl (pos u i)).val = u i := by
  change ((sites u).orderIsoOfFin rfl (((sites u).orderIsoOfFin rfl).symm
    (enumerate u i))).val = u i
  rw [OrderIso.apply_symm_apply]
  rfl

theorem read_sites {v : V m d} {F : Word r j → Word m d} (hb : Bound (sites u) D v)
    (a : Fin j ↪ Fin d) (h : ∀ z i, F z (u i) = a (z i))
    (hrest : ∀ z z' b, b ∉ sites u → F z b = F z' b) (z₀ : Word r j) :
    Width D ((vec r j).symm fun z => vec m d v (F z)) := by
  let x : Outside (sites u) d := fun b => F z₀ b.val
  have he (z : Word r j) :
      F z = (wordEquiv (sites u)).symm (x, (a ∘ z) ∘ (pos u).symm) := by
    apply (wordEquiv (d := d) (sites u)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext b
      exact hrest z z₀ b.val (mem_compl.mp b.property)
    · funext i
      obtain ⟨i,rfl⟩ := (pos u).surjective i
      change F z ((sites u).orderIsoOfFin rfl (pos u i)).val = a (z ((pos u).symm (pos u i)))
      rw [pos_eq,h,Equiv.symm_apply_apply]
  have hF : F = fun z => (wordEquiv (sites u)).symm (x, (a ∘ z) ∘ (pos u).symm) := funext he
  rw [hF]
  have hw := hb x
  unfold subword at hw
  have hw2 := QuerySegmentsWidth.change_order hw (pos u).symm
  have hw3 := letters a hw2
  exact hw3

end FourierSchur.InteractionLayerWidth

end
end

-- Query Narrow Block
section

/-! A collective operation acts within the local width ceiling on its own
solid block, and also preserves every bound on a disjoint spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset QuerySegmentsParents TransportBlocks QueryFlow WordCasimir BlockWidth
open QueryCut MixedConnection QuerySegmentsWire QuerySegmentsStatic Connection
variable {S : Type} [Fintype S] [DecidableEq S] {n d w : ℕ} (e : Fin n ≃ S)
  {o : S → Bool} {A B : Finset S}

def localWord (A : Finset S) (d w : ℕ) := image e (localSpace (A.map e.symm.toEmbedding) d w)

theorem block_fixes (ha : Solid o A) (hb : B = A ∨ Disjoint B A) (i j : Fin d)
    {v : Space S (Fin d)} (hv : v ∈ localWord e B d w) :
    MixedConnection.block o A i j v ∈ localWord e B d w := by
  let X := fun _ : Unit => A
  let a := QuerySegmentsParents.left X X ()
  have he := part_action X X e o (fun _ => ha) (fun _ => ha) a i j
  change QueryFlow.global e (unit (A.map e.symm.toEmbedding) (tone X X o a) i j) =
    MixedConnection.block o A i j at he
  obtain ⟨u,hu,rfl⟩ := hv
  rw [← he,global_apply]
  apply (image_iff e).mpr
  have h (x y : Fin d) : Collective.units (A.map e.symm.toEmbedding) x y u ∈
      localSpace (B.map e.symm.toEmbedding) d w := by
    rcases hb with rfl|hb
    · exact block_collective_width hu x y
    · exact disjoint_collective_width hu ((disjoint_map _).mpr hb) x y
  rw [unit]
  split
  · rw [LinearMap.neg_apply]
    exact (localSpace _ d w).neg_mem (h _ _)
  · exact h _ _

theorem block_reduces (ha : Solid o A) (hb : B = A ∨ Disjoint B A) (i j : Fin d) (w : ℕ) :
    Commute (MixedConnection.block o A i j) (localWord e B d w).starProjection := by
  apply commutes_of_reduces
  · exact fun _ h => block_fixes e ha hb i j h
  · rw [block_star o A i j]
    exact fun _ h => block_fixes e ha hb j i h

open QueryCutLevel

def Safe (o : S → Bool) (B : Finset S) (z : Entry S d) : Prop :=
  ∀ A, (A = z.1.A ∨ A = z.1.B) → Solid o A ∧ (B = A ∨ Disjoint B A)

theorem safe_drive {z : Entry S d} (hz : Safe o B z) (h t : ℝ) (w : ℕ) :
    Commute (drive o h t z) (localWord e B d w).starProjection := by
  unfold drive residue weighted
  apply Commute.smul_left
  apply Commute.smul_left
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  obtain ⟨ha,ha'⟩ := hz _ (.inl rfl)
  obtain ⟨hb,hb'⟩ := hz _ (.inr rfl)
  exact ((block_reduces e ha ha' i j w).mul_left (block_reduces e hb hb' j i w)).smul_left _

theorem safe_row {rs : Row S d} (hz : ∀ z ∈ rs, Safe o B z) (h t : ℝ) (w : ℕ) :
    Commute (rs.map (drive o h t)).sum (localWord e B d w).starProjection := by
  induction rs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons]
    exact (safe_drive e (hz _ (by simp)) h t w).add_left
      (ih (fun z h => hz _ (List.mem_cons_of_mem _ h)))

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Decorate
section

/-! Synchronize the controlled layers without losing their site information.
Each layer retains the predicate proved for its ideal time evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ} (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
  (stage : I → Stage k d) (extra : I → O k d → Prop)

def BuiltOn (i : I) (y : Layer J k d w m) := y.s = stage i ∧ ∀ j, extra i (y.T j)

theorem decorate (hL : 4 ≤ L) {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Valid P X L p r A C y := by
  induction ht with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | @cons i T xs ts h _ ih =>
    obtain ⟨y,hs,he,hv⟩ := realize (X:=X) P hL (stage i) T (fun j => (h j).1)
    obtain ⟨ys,hu,hw,hg⟩ := ih
    exact ⟨y::ys,.cons ⟨hs,by rw [he];exact fun j => (h j).2⟩ hu,by simp [he,hw],
      by simpa using And.intro hv hg⟩

theorem controlled_rows (hL : 4 ≤ L) (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧ ∀ j, total ys j = T j := by
  obtain ⟨ts,hr,he⟩ := bundle xs _ T ht
  obtain ⟨ys,hy,hz,hv⟩ := decorate (X:=X) P stage extra hL hr
  refine ⟨ys,hy,hv,?_⟩
  intro j
  specialize he j
  rw [← hz,List.map_map] at he
  exact he

theorem allowed_rows {xs : List I} {ys : List (Layer J k d w m)} {D : ℝ}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Allowed D (stage i)) :
    ∀ y ∈ ys, Allowed D y.s := by
  induction hy with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [h.1];exact ha _ (by simp)
    · exact ih (fun i hi => ha i (List.mem_cons_of_mem _ hi)) y hy

end FourierSchur.QueryNarrow

end
end

-- Query Segments Width
section

/-!
# Discharging the sector condition when the width ceiling covers a full side

This statement works for arbitrary retained controls and arbitrary superpositions,
including controls correlated with an external reference.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open QuerySegmentsRows QuerySegmentsLayer QuerySegmentsRotation
open QuerySegmentsTemplate TransportBlocks TransportLevel WordCasimir
open QueryCapacity (zone)
open PrefixCoordinates

variable {J X : Type} {k d w m : ℕ} {D : ℝ}

theorem allowed_free (hw : k ≤ w) {s : Stage k d} (hs : Allowed D s) (v : V (2*k) d) :
    v ∈ s.T w := by
  rcases hs with ⟨b,H,rfl,_⟩|⟨xs,rfl,hx⟩
  · let A := (zone k b).map (source k).symm.toEmbedding
    have hc : A.card = k := by unfold A; rw [Finset.card_map,zone_card]
    have ht : (Aᶜ : Finset _).card = k := by rw [Finset.card_compl,Fintype.card_fin,hc]; omega
    exact ⟨free_bound v A (hc.le.trans hw),free_bound v Aᶜ (ht.le.trans hw)⟩
  · refine (mem_family (T := QuerySegmentsParents.blocks (lhs xs) (rhs xs) (source k))).mpr ?_
    intro a
    exact free_bound v _ ((parent_card _ _ (source k) hx.1.solid a).trans hw)

theorem allowed_width (hw : k ≤ w) {ys : List (Layer J k d w m)}
    (ha : ∀ y ∈ ys, Allowed D y.s) (v : X → J → Full k d) :
    Width ys v := by
  induction ys generalizing v with
  | nil => trivial
  | cons y ys ih =>
    rw [Width]
    refine ⟨fun x j => sector_all (source k) _ (allowed_free hw (ha y (by simp))) _,?_⟩
    exact ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) _

end FourierSchur.QuerySegmentsWidth

end
end
