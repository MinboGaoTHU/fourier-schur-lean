import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Gaussian.Sign
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Interactions.SharedLayers
import FourierSchur.Interactions.LedgerNarrow

-- Interaction Layer Next Print Grid
section

/-! The contiguous physical schedule for a fixed alphabet. Each
capacity occupies 4 M G wires, and each occurrence uses K G of them.
The address decoder clamps indices outside the schedule. The last wire
supplies two cancelling gates per printed row, including when the
installed gate list itself happens to be empty. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)

def tick (w : ℕ) : Circuit (w+1) :=
  [bitNot (Fin.last w)] ++ dagger [bitNot (Fin.last w)]

theorem tick_length (w : ℕ) : (tick w).length = 2 := by
  rw [tick,Model.append_cost,Model.dagger_cost]
  rfl

theorem tick_run (w : ℕ) (x : Space (w+1)) : run (tick w) x = x := by
  rw [tick,Model.run_append,Model.run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem tick_uniform {w : ℕ → ℕ} (hw : Fast w) :
    Uniform parameters (fun q => w q+1) (fun q => tick (w q)) := by
  have hu := uniform_not (i:=fun q => Fin.last (w q)) (nplus hw (fast_const 1)) hw
  exact TMAdjoint.uniform_append hu (TMAdjoint.uniform_dagger hu)

def gridWidth (B M G : ℕ) := B + bandCount M * (4*M*G)
def gridCopies (M i : ℕ) := 4*M / bandK M i
def gridStart (B M G i : ℕ) := B + min i (Nat.clog 2 M) * (4*M*G)
def gridAddr (B M G i r : ℕ) :=
  gridStart B M G i + min r (gridCopies M i - 1) * (bandK M i * G)

theorem gridCopies_pos {M : ℕ} (h : 0 < M) (i : ℕ) : 0 < gridCopies M i :=
  Nat.div_pos ((bandK_le M i).trans (by omega)) (bandK_pos h i)

theorem grid_segment (M i r : ℕ) :
    (min r (gridCopies M i - 1)+1)*bandK M i ≤ 4*M := by
  by_cases hm : 0 < M
  · have hc := gridCopies_pos hm i
    have ht : min r (gridCopies M i-1)+1 ≤ gridCopies M i := by omega
    exact (Nat.mul_le_mul_right _ ht).trans (Nat.div_mul_le_self _ _)
  · have he : bandK M i = 0 := by have := bandK_le M i; omega
    simp [he]

theorem grid_band_end (B M G i r : ℕ) :
    gridAddr B M G i r + bandK M i*G ≤ gridStart B M G i + 4*M*G := by
  rw [gridAddr,Nat.add_assoc]
  exact Nat.add_le_add_left
    (show min r (gridCopies M i-1) * (bandK M i*G) + bandK M i*G ≤ 4*M*G by
      rw [← Nat.succ_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right G (grid_segment M i r)) _

theorem grid_fits (B M G i r : ℕ) :
    gridAddr B M G i r + bandK M i*G ≤ gridWidth B M G + 1 := by
  refine (grid_band_end B M G i r).trans (Nat.le_succ_of_le ?_)
  rw [gridStart,gridWidth,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_right _ _))) _

theorem gridAddr_eq (B M G : ℕ) {i r : ℕ} (hi : i < bandCount M) (hr : r < gridCopies M i) :
    gridAddr B M G i r = B + i*(4*M*G) + r*(bandK M i*G) := by
  rw [gridAddr,gridStart,min_eq_left (by omega : r ≤ gridCopies M i-1),
    min_eq_left (Nat.le_of_lt_succ hi)]

def gridSlot (V : ℕ → Σ n, Circuit n) (N D B M G j i r : ℕ) : Circuit (gridWidth B M G+1) :=
  block (gridAddr B M G i r) (grid_fits B M G i r) (station V N D G (bandK M i) j) ++
    tick (gridWidth B M G)

def gridBand (V : ℕ → Σ n, Circuit n) (N D B M G j i : ℕ) : Circuit (gridWidth B M G+1) :=
  (List.range (gridCopies M i)).flatMap (gridSlot V N D B M G j i) ++ tick (gridWidth B M G)

def grid (V : ℕ → Σ n, Circuit n) (N D B M G j : ℕ) : Circuit (gridWidth B M G+1) :=
  (List.range (bandCount M)).flatMap (gridBand V N D B M G j)

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Dock
section

/-! The address printer for the very same gate list as Slot.single.
Only the active addresses are evaluated. Wires outside the logical
payload are mapped to the common trailing scratch interval. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
open Control
open TMPlaceCore (fast_unsigned)
namespace Slot

def accepts (b A m : ℕ) := !decide (m < b) && !decide (A < m-b)
def envelope (n b A m : ℕ) := if accepts b A m then n+(m-b) else 0
def idleWidth (t b A m : ℕ) := if accepts b A m then t else 0
def activeAt (n b : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < b then f i else n+(i-b)

theorem accepts_iff (b A m : ℕ) : accepts b A m = true ↔ b ≤ m ∧ m-b ≤ A := by
  simp [accepts]

theorem envelope_le (n b A m : ℕ) : envelope n b A m ≤ n+A := by
  unfold envelope
  split
  · rename_i h
    exact Nat.add_le_add_left ((accepts_iff b A m).mp h).2 _
  · exact Nat.zero_le _

theorem activeAt_correct {n b t : ℕ} (e : Layout n b t) (A : ℕ)
    (v : Σ m, Circuit m) (f : ℕ → ℕ)
    (he : ∀ i : Fin b, (e (.inl i)).val = f i.val) (h : envelope n b A v.1 ≤ n+A) :
    ∃ E : Layout (envelope n b A v.1) (keepSlot (accepts b A v.1) v).1 (idleWidth t b A v.1),
      (∀ i, (E (.inl i)).val = activeAt n b f i.val) ∧
      SmallUniform.widen h
        (place E (keepSlot (accepts b A v.1) v).2) = single e A v := by
  revert h
  unfold keepSlot envelope idleWidth
  by_cases ht : accepts b A v.1 = true
  · have hv := (accepts_iff b A v.1).mp ht
    rw [ht,single,dif_pos hv]
    intro h
    refine ⟨dock e hv.1,?_,rfl⟩
    intro i
    rw [dock_active,activeAt]
    split
    · exact he _
    · rfl
  · have hv := mt (accepts_iff b A v.1).mpr ht
    rw [Bool.eq_false_iff.mpr ht,single,dif_neg hv]
    intro h
    exact ⟨flat 0 0,fun i => Fin.elim0 i,rfl⟩

section
variable {n b t A m p K j N D : ℕ → ℕ} {V : ℕ → Σ t, Circuit t}
variable {F : ℕ → ℕ → ℕ}

theorem accepts_fast (hb : Fast b) (ha : Fast A) (hm : Fast m) :
    Fast (fun q => accepts (b q) (A q) (m q)) :=
  (EffectiveLibraryBinary.nat_lt.comp (hm.pair hb)).not.and
    (EffectiveLibraryBinary.nat_lt.comp (ha.pair (nat_sub.comp (hm.pair hb)))).not

theorem envelope_fast (hn : Fast n) (hb : Fast b) (ha : Fast A) (hm : Fast m) :
    Fast (fun q => envelope (n q) (b q) (A q) (m q)) :=
  (accepts_fast hb ha hm).branch (nplus hn (nat_sub.comp (hm.pair hb))) (fast_const 0)

theorem activeAt_fast (hn : Fast n) (hb : Fast b)
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2)) :
    Fast (fun q : ℕ × ℕ => activeAt (n q.1) (b q.1) (F q.1) q.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (p:=fun q : ℕ × ℕ => q.2 < b q.1)
    (EffectiveLibraryBinary.nat_lt.comp (h.snd.pair (hb.comp h.fst))) hf
    (nplus (hn.comp h.fst) (nat_sub.comp (h.snd.pair (hb.comp h.fst))))

theorem single_uniform (hv : Printed V) (hn : Fast n) (hb : Fast b) (ha : Fast A)
    (e : ∀ q, Layout (n q) (b q) (t q))
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2))
    (he : ∀ q (i : Fin (b q)), (e q (.inl i)).val = F q i.val) :
    Uniform parameters (fun q => n q+A q) (fun q => single (e q) (A q) (V q)) := by
  let U := fun q => keepSlot (accepts (b q) (A q) (V q).1) (V q)
  let W := fun q => envelope (n q) (b q) (A q) (V q).1
  have hp (q : ℕ) : W q ≤ n q+A q := envelope_le _ _ _ _
  choose E hE hEq using fun q => activeAt_correct (e q) (A q) (V q) (F q) (he q) (hp q)
  have hu : Printed U := hv.keep (accepts_fast hb ha hv.1)
  have hw : Fast W := envelope_fast hn hb ha hv.1
  have hx := binary_k (fun q => (U q).2)
  have hy := (fast_unsigned.comp hw).apply (u:=Prod.fst) hx
  have h := uniform_place (u:=W) (a:=fun q => idleWidth (t q) (b q) (A q) (V q).1)
    hu.2.1 E id (fun q => activeAt (n q) (b q) (F q))
    (activeAt_fast hn hb hf) hE hy hx
  have hh := widen_uniform h (nplus hn ha) hp
  exact (congrArg (Uniform parameters (fun q => n q+A q)) (funext hEq)).mp hh

theorem width_fast {α : Type} [Data α] {p K j : α → ℕ} (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => width (p q) (K q) (j q)) := by
  have h := nplus hk hk
  exact nplus (nplus (nplus (nprod (fast_const 2) hp) (fast_const 4))
    (nplus (fast_const 1) (nprod h (fast_const 1)))) (nprod h (bandLog_small hj).binary)

theorem Job.code_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D) (hn : Fast n)
    (hp : Fast p) (ha : Fast A)
    (u : ∀ q, Job (n q) (p q)) (hk : Fast (fun q => (u q).K)) (hj : Fast (fun q => (u q).j))
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2))
    (he : ∀ q i, ((u q).e (.inl i)).val = F q i.val) :
    Uniform parameters (fun q => n q+A q) (fun q => Job.code V (N q) (D q) (A q) (u q)) :=
  single_uniform (hv.slot hN hD hk hj) hn (width_fast hp hk hj) ha
    (fun q => (u q).e) hf he

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Program
section

/-! The gate stream records each occurrence separately, including
empty calls. The two gates on the first wire cancel on every input. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
variable {n p A : ℕ}

def stamp {s : ℕ} (h : 0 < s) : Circuit s :=
  [bitNot ⟨0,h⟩] ++ dagger [bitNot ⟨0,h⟩]

theorem stamp_run {s : ℕ} (h : 0 < s) (x : Space s) : run (stamp h) x = x := by
  rw [stamp,Model.run_append,Model.run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem stamp_length {s : ℕ} (h : 0 < s) : (stamp h).length = 2 := by
  rw [stamp,Model.append_cost,Model.dagger_cost]
  rfl

theorem stamp_uniform {s : ℕ → ℕ} (hs : Fast s) (h : ∀ q, 0 < s q) :
    Uniform parameters s (fun q => stamp (h q)) := by
  have hu := uniform_not (i:=fun q => ⟨0,h q⟩) hs (fast_const 0)
  exact TMAdjoint.uniform_append hu (TMAdjoint.uniform_dagger hu)

def paddedProgram (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) : Circuit (n+A) :=
  l.flatMap (fun u => Job.code V N D A u ++ stamp h)

theorem paddedProgram_run (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) (x : Space (n+A)) :
    run (paddedProgram V N D A h l) x = run (program V N D A l) x := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    rw [program_cons,paddedProgram,List.flatMap_cons,Model.run_append,Model.run_append,
      stamp_run, Model.run_append (Job.code V N D A u)]
    exact ih _

theorem paddedProgram_length (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) :
    (paddedProgram V N D A h l).length = (program V N D A l).length + 2*l.length := by
  induction l with
  | nil => simp [paddedProgram,program]
  | cons u l ih =>
    unfold paddedProgram at ih ⊢
    rw [program_cons,List.flatMap_cons,List.length_cons,Model.append_cost,
      Model.append_cost,stamp_length,Model.append_cost,ih]
    omega

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Pulse
section

/-! The *same* installed slot acts on both sides of arbitrary entangled inputs.
    Rounding is charged once for each call. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

variable {A M d : ℕ} {v : Σ n, Circuit n} {X : Type}

theorem digital_error (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (x : Sections p K j) (hx : Supported D x) :
    ‖run v.2 (ReachPad hw (state₀ x)) - ReachPad hw (state₀ (pulse D digital x))‖ ≤
      δ * ‖state₀ x‖ ∧
    ‖run (dagger v.2) (ReachPad hw (state₀ (pulse D digital x))) - ReachPad hw (state₀ x)‖ ≤
      δ * ‖state₀ (pulse D digital x)‖ :=
  h.2.2.choose_spec x hx

theorem real_error (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (hD : 0 < D) {x y : Space (wiresCount p K j)} (hs : idealStep p K j D x y) :
    ‖run v.2 (ReachPad hw (roll (order p K j) x)) - ReachPad hw (roll (order p K j) y)‖ ≤
      (δ + roundoff p K j D) * ‖roll (order p K j) x‖ := by
  obtain ⟨u,τ,hu,ht,rfl,rfl⟩ := hs
  rw [← state₀_eq,← state₀_eq,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad hw (state₀ (pulse D digital u))) _).trans
    (add_le_add (digital_error h hw u hu).1 ?_)
  rw [← map_sub,LinearIsometry.norm_map]
  exact state₀_rounding hD τ u ht

theorem reverse_error (c : Circuit n) (x y : Space n) :
    ‖run (dagger c) y - x‖ = ‖run c x - y‖ := by
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem real_inverse (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (hD : 0 < D) {x y : Space (wiresCount p K j)} (hs : idealStep p K j D x y) :
    ‖run (dagger v.2) (ReachPad hw (roll (order p K j) y)) - ReachPad hw (roll (order p K j) x)‖ ≤
      (δ + roundoff p K j D) * ‖roll (order p K j) y‖ := by
  have hn : ‖y‖ = ‖x‖ := by
    obtain ⟨u,τ,_,_,rfl,rfl⟩ := hs
    exact state_pulse D τ u
  rw [reverse_error]
  simpa only [LinearIsometryEquiv.norm_map,hn] using real_error h hw hD hs

def Job.acts (u : Job n p) (D : ℕ) (x y : X → Space n) : Prop :=
  ∀ i z, idealStep p u.K u.j D
    (split (view u.e (order p u.K u.j)) (x i) z)
    (split (view u.e (order p u.K u.j)) (y i) z)

theorem Job.step {u : Job n p} {x y : X → Space n} (h : u.acts D x y) :
    Step p u.K u.j D x y := ⟨u.t,view u.e (order p u.K u.j),h⟩

theorem step_iff {x y : X → Space n} :
    Step p K j D x y ↔ ∃ u : Job n p, u.tag = (K,j) ∧ u.acts D x y := by
  constructor
  · rintro ⟨t,e,he⟩
    refine ⟨⟨K,j,t,view e (order p K j).symm⟩,rfl,?_⟩
    dsimp only [Job.acts]
    rw [view_recover]
    exact he
  · rintro ⟨u,eq,hu⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Job.step hu

theorem Job.error {u : Job n p} {x y : X → Space n} (hu : u.acts D x y)
    (h : Slot v lib p u.K u.j D G δ) (hA : M*G ≤ A)
    (hk : u.K ≤ M) (hj : u.j ≤ d) (hδ : 0 ≤ δ) (hD : 0 < D) (i : X) :
    ‖run (single u.e A v) (clean n A (x i)) - clean n A (y i)‖ ≤
      (δ + roundoff p M d D) * ‖x i‖ := by
  have hb := fits h hk
  refine le_trans (b := (δ + roundoff p u.K u.j D) * ‖x i‖) ?_
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (roundoff_mono p D hk hj)) (norm_nonneg _))
  apply single_bound u.e ⟨hb.1,hb.2.trans hA⟩ _ _ (by unfold roundoff; positivity)
  intro z
  rw [split_view u.e (order p u.K u.j),split_view u.e (order p u.K u.j) (y i)]
  exact real_error h hb.1 hD (hu i z)

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Table
section

/-! A physically consecutive block for every table entry. Only the sum
    of the widths of preceding entries is needed to print its addresses. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open GridFlagAux (turn pack_turn)
abbrev Item := InteractionLayerRoute.Slot
variable {l : List Item} {g : Item}

def span (p n : ℕ) : List Item → ℕ
  | [] => n
  | g::l => width p g.K g.j + span p n l

theorem span_sum (p n : ℕ) (l : List Item) :
    span p n l = (l.map (fun g => width p g.K g.j)).sum + n := by
  induction l with
  | nil => simp [span]
  | cons g l ih => rw [span,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem span_append (p n : ℕ) (l r : List Item) :
    span p n (l++r) = span p 0 l + span p n r := by
  simp only [span_sum,List.map_append,List.sum_append,add_zero,add_assoc]

abbrev Payload (p : ℕ) := ∀ g : Item, Bits (width p g.K g.j)

def rows₀ (p : ℕ) (u : Payload p) (z : Bits n) : (l : List Item) → Bits (span p n l)
  | [] => z
  | g::l => pack (flat (width p g.K g.j) (span p n l)) (rows₀ p u z l) (u g)

theorem rows₀_eq {u v : Payload p} (z : Bits n) (he : ∀ g ∈ l, u g = v g) :
    rows₀ p u z l = rows₀ p v z l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [rows₀,rows₀,he g List.mem_cons_self,ih (fun k h => he k (List.mem_cons_of_mem _ h))]

theorem lens₀ (p n : ℕ) (hd : l.Nodup) (hg : g ∈ l) :
    ∃ a, ∃ e : Layout (span p n l) (width p g.K g.j) a,
      (∀ i, (e (.inl i)).val = span p 0 (l.takeWhile (· != g)) + i.val) ∧
      ∃ rest : Payload p → Bits n → Bits a,
        (∀ u z, rows₀ p u z l = pack e (rest u z) (u g)) ∧
        (∀ u v z, (∀ h ∈ l, h ≠ g → u h = v h) → rest u z = rest v z) := by
  induction l with
  | nil => simp at hg
  | cons h l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hg with eq|hg
    · subst h
      refine ⟨span p n l,flat (width p g.K g.j) (span p n l),?_,
        fun u z => rows₀ p u z l,fun _ _ => rfl,?_⟩
      · intro i
        change i.val = _
        simp [List.takeWhile,span]
      · intro u v z he
        exact rows₀_eq z (fun h hh => he h (List.mem_cons_of_mem _ hh)
          (fun heq => hn (heq ▸ hh)))
    · have hne : h ≠ g := fun eq => hn (eq ▸ hg)
      obtain ⟨a,e,hi,rest,hm,hr⟩ := ih hd hg
      refine ⟨a + width p h.K h.j,nest (turn (flat (width p h.K h.j) (span p n l))) e,
        ?_,fun u z => pack (flat a (width p h.K h.j)) (u h) (rest u z),?_,?_⟩
      · intro i
        change width p h.K h.j + (e (.inl i)).val = _
        rw [hi]
        have htest : (h != g) = true := bne_iff_ne.mpr hne
        rw [List.takeWhile_cons_of_pos (p:=fun x : Item => x != g) (a:=h) htest,span,Nat.add_assoc]
      · intro u z
        rw [rows₀,hm,pack_nest]
        exact (pack_turn (flat (width p h.K h.j) (span p n l)) (u h)
          (pack e (rest u z) (u g))).symm
      · intro u v z he
        exact congrArg₂ (pack (flat a (width p h.K h.j)))
          (he h List.mem_cons_self hne)
          (hr u v z (fun k hk => he k (List.mem_cons_of_mem _ hk)))

def entry (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l}) : Job (span p n l) p :=
  ⟨g.val.K,g.val.j,(lens₀ p n hd g.property).choose,
    (lens₀ p n hd g.property).choose_spec.choose⟩

theorem entry_active (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l})
    (i : Fin (width p g.val.K g.val.j)) :
    ((entry p n hd g).e (.inl i)).val = span p 0 (l.takeWhile (· != g.val)) + i.val :=
  (lens₀ p n hd g.property).choose_spec.choose_spec.1 i

theorem entry_rest (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l}) :
    ∃ rest : Payload p → Bits n → Bits (entry p n hd g).t,
      (∀ u z, rows₀ p u z l = pack (entry p n hd g).e (rest u z) (u g.val)) ∧
      (∀ u v z, (∀ h ∈ l, h ≠ g.val → u h = v h) → rest u z = rest v z) :=
  (lens₀ p n hd g.property).choose_spec.choose_spec.2

def tableJobs (p n : ℕ) (hd : l.Nodup) := l.attach.map (entry p n hd)

theorem tableJobs_tag (p n : ℕ) (hd : l.Nodup) :
    (tableJobs p n hd).map Job.tag = l.map InteractionLayerRoute.Slot.key := by
  rw [tableJobs,List.map_map]
  change l.attach.map (InteractionLayerRoute.Slot.key ∘ Subtype.val) = _
  rw [← List.map_map,List.attach_map_subtype_val]

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Dock
section

/-! The actual routed schedule on a shared scratch bank. Each slot
is docked in its assigned physical positions and padded to A. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (Job program)
open QueryCapacity (requests)
open QueryPulseThreshold (callBits)
variable {A : ℕ}

abbrev slotBits (N : ℕ) := callBits N ((1:ℝ)+4+6) 1 10

namespace Installed

theorem job_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d) :
    ∃ g ≤ u.K*G, ∃ l : List ℕ, squares l ≤ u.K*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (u.code V N D A) 0 g [u.K] l := by
  obtain ⟨_,_,g,hg,l,hl,hb⟩ := h.slot_receipt hk hm hj hd hD
  have hs := (h.2.2.2 _ _ hk hm hj (hd.trans hD)).fits hm
  have he : Slot.width (slotBits N) u.K u.j ≤ (V (printSlotKey N D u.K u.j)).1 ∧
      (V (printSlotKey N D u.K u.j)).1 - Slot.width (slotBits N) u.K u.j ≤ A :=
    ⟨hs.1,hs.2.trans hA⟩
  rw [Job.code,Slot.single,dif_pos he]
  refine ⟨g,hg,l,hl,((hb.place (Slot.dock u.e he.1)).pad (Nat.add_le_add_left he.2 n)).mono ?_⟩
  gcongr

theorem program_outer (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (s : List (Job n (slotBits N))) (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (program V N D A s) 0 (s.map Job.K) := by
  induction s with
  | nil => exact .gates []
  | cons u s ih =>
    rw [List.map_cons] at hq
    obtain ⟨hk,hm,hj,hd⟩ := hq u.K u.j List.mem_cons_self
    obtain ⟨_,_,_,_,hc⟩ := h.job_receipt hA hD u hk hm hj hd
    rw [Slot.program_cons,List.map_cons]
    exact hc.outer.seq (ih (fun k j h' => hq k j (List.mem_cons_of_mem _ h')))

theorem program_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (s : List (Job n (slotBits N))) (hq : Suitable M d (s.map Job.tag)) :
    ∃ g ≤ work (s.map Job.tag)*G, ∃ l : List ℕ, squares l ≤ work (s.map Job.tag)*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (program V N D A s) 0 g (s.map Job.K) l := by
  have he : work (s.map Job.tag) = (s.map Job.K).sum := by rw [work,List.map_map]; rfl
  rw [he]
  simpa only [zero_add] using h.outer_receipt hD (h.program_outer hA hD s hq)

theorem program_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    let budget := max (n+A) (work (s.map Job.tag)*G)
    (∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,program V N D A s⟩ l) ∧
    (program V N D A s).length ≤ work (s.map Job.tag)*G*(1+R) := by
  obtain ⟨g,hg,l,hl,hb⟩ := h.program_receipt hA hD s hq
  have bk := h.2.2.1 d hd hD
  have hp := h.charge_positive hd hD
  have hs : (s.map Job.K).sum ≤ work (s.map Job.tag)*G := by
    rw [work,List.map_map]
    exact Nat.le_mul_of_pos_right _ hp
  constructor
  · exact ⟨l,hb.trace (le_max_left _ _) (Nat.zero_le _) (hg.trans (le_max_right _ _))
      (hs.trans (le_max_right _ _)) (hl.trans (le_max_right _ _))⟩
  · rw [mul_add,mul_one]
    exact (priced (extended_priced bk.prices) hb.inner).trans
      (Nat.add_le_add hg (Nat.mul_le_mul_right R hl))

theorem requests_suitable (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    {sizes : Finset ℕ} (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) :
    Suitable M d (requests M sizes) := by
  intro K j hu
  obtain ⟨hk,hj'⟩ := QueryCapacity.requests_mem hu
  exact ⟨QueryCapacity.bucket_pos (h.2.2.1 d hd hD).sites hk,
    (QueryCapacity.bucket_spec hk).1,hj j hj'⟩

theorem requests_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {sizes : Finset ℕ} (hsz : sizes.card ≤ 2)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (s : List (Job n (slotBits N)))
    (he : s.map Job.tag = requests M sizes) :
    (∃ l, Trace V lib N M d D (max (n+A) (capBill M*G)) (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,program V N D A s⟩ l) ∧
    (program V N D A s).length ≤ capBill M*G*(1+R) := by
  have hq := h.requests_suitable hd hD hj
  have hw : work (s.map Job.tag) ≤ capBill M := by rw [he]; exact QueryCapacity.requests_bill M hsz
  obtain ⟨⟨l,ht⟩,hl⟩ := h.program_trace hA hd hD s (by rw [he]; exact hq)
  have hp := Nat.mul_le_mul_right G hw
  exact ⟨⟨l,ht.mono (max_le_max le_rfl hp) le_rfl⟩,hl.trans (Nat.mul_le_mul_right _ hp)⟩

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace List
section

/-! The executable trace follows ordinary concatenation of the printed
gate lists. No permutation or deduplication of the capacity list occurs. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

theorem Receipt.block (h : Receipt V lib N M d D H c k g ks l) (a : ℕ) (ha : a+n ≤ m) :
    Receipt V lib N M d D H (SmallUniform.block a ha c) k g ks l :=
  (h.place (GridFlagAux.turn (flat a n))).pad ha

theorem Trace.block {v : Σ n, Circuit n} (h : Trace V lib N M d D B H v l)
    (a : ℕ) (ha : a+v.1 ≤ m) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,SmallUniform.block a ha v.2⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact (hc.block a ha).trace hm hk hg hs h.2.2.2.1

namespace Outer
variable {ι : Type}

theorem many (s : List ι) (f : ι → Circuit n) (price : ι → ℕ) (bill : ι → List ℕ)
    (hc : ∀ i ∈ s, Billed lib (f i) (price i) (bill i)) :
    Billed lib (s.flatMap f) (s.map price).sum (s.flatMap bill) := by
  induction s with
  | nil => exact .gates []
  | cons i s ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.flatMap_cons]
    exact (hc i (by simp)).seq (ih fun j hj => hc j (List.mem_cons_of_mem _ hj))

theorem fixed (s : List ι) (f : ι → Circuit n)
    (hc : ∀ i ∈ s, Billed lib (f i) k [K]) :
    Billed lib (s.flatMap f) (s.length*k) (List.replicate s.length K) := by
  induction s with
  | nil => simpa using (Billed.gates (lib:=lib) ([] : Circuit n))
  | cons i s ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,List.replicate_succ]
    exact (hc i (by simp)).seq (ih fun j hj => hc j (List.mem_cons_of_mem _ hj))

theorem total (s : List ι) (price : ι → ℕ) (bill : ι → List ℕ) :
    (s.map price).sum + (s.flatMap bill).sum*G =
      (s.map fun i => price i + (bill i).sum*G).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.flatMap_cons,
      List.sum_append,add_mul,← ih]
    omega

theorem count (s : List ι) (f : ι → Circuit n)
    (hc : ∀ i ∈ s, Billed lib (f i) k ks) :
    Billed lib (s.flatMap f) (s.length*k) (s.flatMap fun _ => ks) := by
  induction s with
  | nil => simpa using (Billed.gates (lib:=lib) ([] : Circuit n))
  | cons i s ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons]
    exact (hc i (by simp)).seq (ih fun j hj => hc j (List.mem_cons_of_mem _ hj))

theorem repeated (s : List ι) (ks : List ℕ) :
    (s.flatMap fun _ => ks).sum = s.length*ks.sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Outer

/-- A finite printed schedule. The slot list is used, including
repetitions, in the same order as the circuit concatenations. -/
theorem Installed.schedule {ι : Type} (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (s : List ι) (f : ι → Circuit n)
    (price : ι → ℕ) (bill : ι → List ℕ)
    (hc : ∀ i ∈ s, Billed (Extended (slotLibrary V N M d D)) (f i) (price i) (bill i))
    (hn : n ≤ B) (hg : (s.map fun i => price i + (bill i).sum*G).sum ≤ B)
    (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    (∃ l, Trace V lib N M d D B J ⟨n,s.flatMap f⟩ l) ∧
      (s.flatMap f).length ≤ B*(1+R) :=
  h.outer_trace hd hD (Outer.many s f price bill hc) hn
    ((Outer.total s price bill).trans_le hg) hj

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher
section

/-! Recover the actual ordered capacities from the square-root
denominations of a routed circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext

def book (V : ℕ → Σ n, Circuit n) (N M d D G : ℕ) : Library :=
  fun n b c => ∃ K, slotLibrary V N M d D n K c ∧ b = Nat.sqrt (K*G)

variable {V : ℕ → Σ n, Circuit n} {N M d D G n k b : ℕ}
  {c : Circuit n} {l : List ℕ}

theorem sqrt_cost (x : ℕ) : x ≤ 4 * (Nat.sqrt x)^2 := by
  have hu := Nat.sqrt_le_add x
  have hv := Nat.le_mul_self (Nat.sqrt x)
  rw [Nat.pow_two]
  omega

theorem recover (hc : Extended (book V N M d D G) n b c) :
    ∃ K, Extended (slotLibrary V N M d D) n K c ∧ b = Nat.sqrt (K*G) := by
  induction hc with
  | seed h =>
    obtain ⟨K,hk,hb⟩ := h
    exact ⟨K,.seed hk,hb⟩
  | inverse _ ih =>
    obtain ⟨K,hk,hb⟩ := ih
    exact ⟨K,.inverse hk,hb⟩
  | conjugate _ ih =>
    obtain ⟨K,hk,hb⟩ := ih
    exact ⟨K,.conjugate hk,hb⟩
  | layout e _ ih =>
    obtain ⟨K,hk,hb⟩ := ih
    exact ⟨K,.layout e hk,hb⟩

theorem pay (hc : Billed (Extended (book V N M d D G)) c k l) :
    ∃ ks, Billed (Extended (slotLibrary V N M d D)) c k ks ∧ ks.sum * G ≤ 4 * squares l := by
  induction hc with
  | gates u => exact ⟨[],.gates u,by simp⟩
  | call h =>
    obtain ⟨K,hk,hb⟩ := recover h
    refine ⟨[K],.call hk,?_⟩
    rw [hb]
    simpa only [squares,List.map_singleton,List.sum_singleton] using sqrt_cost (K*G)
  | seq _ _ ih ih' =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ih'
    refine ⟨a++b,ha.seq hb,?_⟩
    rw [List.sum_append,add_mul,squares_append,mul_add]
    exact Nat.add_le_add ea eb

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Order Address
section

/-! All arrays use the same total address convention. A wire beyond
the specified block is left untouched. The only non-arithmetic operation
in the resulting formula is the original choice of function coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open PulseRoutePlace
open BitCircuit (loc width)
open RectRegisters (A)
variable {n m p r M d P : ℕ}

def lookup (f : Fin n ≃ Fin m) (j : ℕ) : ℕ := if h : j < n then (f ⟨j,h⟩).val else j

def stitch (n : ℕ) (f g : ℕ → ℕ) (j : ℕ) :=
  if j < n then f j else n + g (j-n)

theorem lookup_at (f : Fin n ≃ Fin m) (i : Fin n) : lookup f i.val = (f i).val :=
  dif_pos i.isLt

theorem lookup_refl (n : ℕ) : lookup (Equiv.refl (Fin n)) = id := by
  funext j
  unfold lookup
  split <;> rfl

theorem stack_left (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) (i : Fin n) :
    Slot.stack f g (Fin.castAdd p i) = Fin.castAdd r (f i) := by
  simp [Slot.stack,Control.flat]

theorem stack_right (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) (i : Fin p) :
    Slot.stack f g (Fin.natAdd n i) = Fin.natAdd m (g i) := by
  simp [Slot.stack,Control.flat]

theorem lookup_stack (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) :
    lookup (Slot.stack f g) = stitch n (lookup f) (lookup g) := by
  have he : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  funext j
  by_cases h : j < n+p
  · let i : Fin (n+p) := ⟨j,h⟩
    change lookup _ i.val = stitch _ _ _ i.val
    obtain ⟨u,hu⟩ := (finSumFinEquiv : Fin n ⊕ Fin p ≃ Fin (n+p)).surjective i
    rw [← hu,lookup_at]
    cases u with
    | inl k =>
      change (Slot.stack f g (Fin.castAdd p k)).val = stitch _ _ _ k.val
      rw [stack_left,stitch,if_pos k.isLt,lookup_at]
      rfl
    | inr k =>
      change (Slot.stack f g (Fin.natAdd n k)).val = stitch _ _ _ (n+k.val)
      rw [stack_right,stitch,if_neg (by omega),Nat.add_sub_cancel_left,lookup_at]
      exact congrArg (· + (g k).val) he.symm
  · have hg : lookup g (j-n) = j-n := dif_neg (show ¬j-n < p by omega)
    rw [lookup,dif_neg h,stitch,if_neg (by omega),hg]
    omega

def letterAddress (M d : ℕ) := lookup (Slot.rowOrder (Fin d) M)

theorem letterAddress_eq (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    letterAddress M d (b.val + Nat.clog 2 d * i.val) =
      (loc (Fin M) (width (Fin d)) (i,b)).val := by
  let j := OriginalAlphabet.Hot.rows M (Nat.clog 2 d) ⟨i,b⟩
  change lookup (Slot.rowOrder (Fin d) M) j.val = _
  rw [lookup_at]
  have h := (OriginalAlphabet.Hot.rows M (Nat.clog 2 d)).symm_apply_apply ⟨i,b⟩
  change (loc (Fin M) (width (Fin d))
    ((Equiv.sigmaEquivProd _ _) ((OriginalAlphabet.Hot.rows M (Nat.clog 2 d)).symm j))).val = _
  unfold j
  rw [h]
  rfl

theorem wordAddress_eq (M d : ℕ) :
    lookup (wordOrder M d) =
      stitch (Nat.clog 2 (M+1)) id (letterAddress M d) := by
  have ho := lookup_stack (Equiv.refl (Fin (Nat.clog 2 (M+1)))) (Slot.rowOrder (Fin d) M)
  rw [lookup_refl] at ho
  exact ho

theorem pairAddress_eq (M d : ℕ) :
    lookup (order M d) = stitch (wordSize M d) (lookup (wordOrder M d))
      (lookup (wordOrder M d)) :=
  lookup_stack _ _

theorem address_eq (h : pairSize M d ≤ P) (i : Fin P) :
    (address h i).val = lookup (order M d) i.val := by
  let a := P-pairSize M d
  have j : pairSize M d+a = P := Nat.add_sub_of_le h
  have k : A M d+A M d+a = P := by rw [← pairSize_eq]; exact j
  obtain ⟨x,rfl⟩ := (finCongr j).surjective i
  obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin (pairSize M d) ⊕ Fin a ≃ _).surjective x
  cases u with
  | inl y =>
    change (padWires (order M d) a j k (finCongr j (Fin.castAdd a y))).val = lookup _ y.val
    rw [lookup_at]
    simp [padWires,liftWires]
  | inr y =>
    change (padWires (order M d) a j k (finCongr j (Fin.natAdd _ y))).val =
      lookup _ (pairSize M d+y.val)
    rw [lookup,dif_neg (by omega)]
    simp [padWires,liftWires,pairSize_eq]

theorem letter_recover (M d j : ℕ) :
    letterAddress M d j =
      if j < M*Nat.clog 2 d then
        lookup (order M d) (Nat.clog 2 (M+1)+j) - Nat.clog 2 (M+1)
      else j := by
  split
  · rename_i hj
    have hs : Nat.clog 2 (M+1)+j < wordSize M d := Nat.add_lt_add_left hj _
    rw [pairAddress_eq,stitch,if_pos hs,wordAddress_eq,
      stitch,if_neg (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  · rename_i hj
    exact dif_neg hj

end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Flat
section

/-! # Contiguous physical registers and complete NAND address formulas in a general data bank -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

def scratchSize (m t : ℕ) := m+1+t+1
abbrev flatWidth (n m t : ℕ) := n+(1+scratchSize m t)
def flatOut (n m t : ℕ) (i : Fin (m+1)) : Fin (flatWidth n m t) :=
  ⟨n+1+i.val,by unfold flatWidth scratchSize;omega⟩
def flatTemp (n m t : ℕ) (i : Fin t) : Fin (flatWidth n m t) :=
  ⟨n+1+(m+1)+i.val,by unfold flatWidth scratchSize;omega⟩

def straightBank (n m t : ℕ) : BankMap n m t (flatWidth n m t) :=
  bankWith (n:=0) (H:=scratchSize m t) 0 (flatOut n m t) (flatTemp n m t)
    (fun i => by change n+1+i.val = n+1+(i.val*(0+1)+0);omega)
    (fun i => by change n+1+(m+1)+i.val = n+1+(m+1)*(0+1)+i.val;omega)

theorem flat_minimum (n m t : ℕ) : 3 ≤ flatWidth n m t := by
  unfold flatWidth scratchSize
  omega

def directView (n m t i : ℕ) (r : Step) :=
  if i < t then locate n (n+1) (n+1+(m+1)+i) (pointer n (m+1)) r
  else (0,1,2,true,false)

theorem flat_program {r : ℕ → Step} {o : ℕ → ℕ} {p : Program n (m+1) t}
    (hp : Layout id r o p) :
    Issued (flat_minimum n m t) (straightBank n m t) p
      (fun i => directView n m t i (r i)) (fun i => pointer n (m+1) (o i)) := by
  have hinput (i : Fin n) : ((straightBank n m t).input (id i)).val = pointer n (m+1) i.val :=
    (input_number i).trans (if_pos i.isLt).symm
  have htemp (i : Fin t) : ((straightBank n m t).temp i).val = pointer n (m+1) (n+i.val) := by
    rw [pointer,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    rfl
  have h := hp _ (straightBank n m t) (pointer n (m+1)) hinput htemp (idleTap (flat_minimum n m t))
  refine ⟨?_,h.2⟩
  intro i
  dsimp only [directView]
  split
  · rename_i hi
    have he := h.1 ⟨i,hi⟩
    rw [show pointer n (m+1) (n+(⟨i,hi⟩ : Fin t).val) = n+1+(m+1)+i from (htemp ⟨i,hi⟩).symm] at he
    exact he
  · rename_i hi
    have hl := traceOf_count p (straightBank n m t)
    rw [tapAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl

variable {l e h i : ℕ → ℕ} {r : ℕ → Step}
theorem flatWidth_fast (hl : Fast l) (he : Fast e) (hh : Fast h) :
    Fast (fun q => flatWidth (l q) (e q) (h q)) :=
  nplus hl (nplus (fast_const 1) (nplus (nplus (nplus he (fast_const 1)) hh) (fast_const 1)))

theorem directView_fast (hl : Fast l) (he : Fast e) (hh : Fast h) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => directView (l q) (e q) (h q) (i q) (r q)) := by
  have hx := pointer_fast hl (succ_fast.comp he) hr.snd.snd.fst
  have hy := pointer_fast hl (succ_fast.comp he) hr.snd.snd.snd
  have hg := nplus hl (fast_const 1)
  have hd := nplus (nplus hg (succ_fast.comp he)) hi
  have hf := hl.pair (hg.pair (hd.pair ((fast_const true).pair hr.snd.fst)))
  have hz := hx.pair (hg.pair (hd.pair (fast_const (false,true))))
  have hn := hx.pair (hy.pair (hd.pair (fast_const (false,false))))
  exact A2TM.choose (p:=fun q => i q < h q) (nat_lt.comp (hi.pair hh))
    (hr.fst.branch hf (A2TM.choose (nat_eq.comp (hx.pair hy)) hz hn))
    (fast_const (0,1,2,true,false))

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Dispatch
section

/-! The three idle cases are selected by the binary request before
constructing any live slot. They have no gate or device cost. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model EffectiveLibraryBits QueryPhysical QueryPulseThreshold
open EffectiveLibraryBinary (nat_eq)
open scoped Classical
variable {V T : ℕ → Σ n, Circuit n} {lib : Library} {δ : ℝ} {N M d w D G R a b e : ℕ}

def idleKey (q : ℕ) : Bool :=
  if decide (reqM q = 0) then true else if decide (reqd q = 1) then true else decide (reqa q = 0)

theorem compare_const {m : ℕ → ℕ} (hm : Fast m) (k : ℕ) :
    Fast (fun q => decide (m q = k)) :=
  nat_eq.comp (hm.pair (fast_const k))

theorem idle_decisions {m d a : ℕ → ℕ} (hm : Fast m) (hd : Fast d) (ha : Fast a) :
    Fast (fun q => if decide (m q = 0) then true else
      if decide (d q = 1) then true else decide (a q = 0)) :=
  (compare_const hm 0).branch (fast_const true)
    ((compare_const hd 1).branch (fast_const true) (compare_const ha 0))

theorem idleKey_fast : Fast idleKey := by
  unfold idleKey
  exact idle_decisions reqM_fast reqd_fast reqa_fast

theorem idleKey_spec :
    idleKey (request N M d w D a b) = true ↔ M = 0 ∨ d = 1 ∨ a = 0 := by
  simp [idleKey]

def dispatch (T : ℕ → Σ n, Circuit n) := pick idleKey idlePrinter T

theorem dispatch_printed (ht : Printed T) : Printed (dispatch T) :=
  pick_printed idleKey_fast idle_printed ht

theorem dispatch_live (T : ℕ → Σ n, Circuit n) (hm : 0 < M) (hd : 2 ≤ d) (ha : 0 < a) :
    dispatch T (request N M d w D a b) = T (request N M d w D a b) :=
  if_neg (mt idleKey_spec.mp (by omega))

theorem dispatch_idle (T : ℕ → Σ n, Circuit n) (h : M = 0 ∨ d = 1 ∨ a = 0) :
    dispatch T (request N M d w D a b) = idlePrinter (request N M d w D a b) :=
  if_pos (idleKey_spec.mpr h)

/-- Exact statement of the idle cases in the installed parameter regime;
the device rate remains independent of all polynomial bounds. -/
theorem dispatch_bill (T : ℕ → Σ n, Circuit n) (h : M = 0 ∨ d = 1 ∨ a = 0)
    (he : 3 ≤ e) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (hi : Installed V lib N M D G R δ) :
    let z := -((a:ℝ)/b)
    let v := dispatch T (request N M d w D a b)
    let B := M*N^e
    let ε := Real.exp (-(N:ℝ))
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hp : 1 ≤ d, Acts v M d w hp (Real.exp (-Real.pi*z)) ε ∧
      AppendPort.Change M d w hp (Real.exp (-Real.pi*z)) (B*(1+R):ℕ) ε := by
  rw [dispatch_idle T h,idle_request]
  have ht : (d:ℝ) ≤ Real.exp (1*N) := by
    rw [one_mul]
    exact (Nat.cast_le.mpr hd).trans hD
  have hw := (digits hi.1 ht).1
  have r := idle_layer V lib N M d w D a b R e he (base hi.1).1 (by omega) h
  exact ⟨⟨[],r.1⟩,r.2⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Table
section

/-! A binary indexed generator for both loops of the physical schedule.
The machine obtains the bucket, repeat count, first active wire, device
width and installed request from the input rather than a list of jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)

theorem tabulate_length {w : ℕ} (f : ℕ → Circuit w) (h : ∀ i, 1 ≤ (f i).length) (m : ℕ) :
    m ≤ ((List.range m).flatMap f).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    exact Nat.add_le_add ih (h m)

section
variable {N D B M G j i r : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem gridWidth_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) :
    Fast (fun q => gridWidth (B q) (M q) (G q)) :=
  nplus hb (nprod (bandCount_fast hm) (nprod (nprod (fast_const 4) hm) hg))

theorem gridCopies_fast {α : Type} [Data α] {M i : α → ℕ} (hm : Fast M) (hi : Fast i) :
    Fast (fun q => gridCopies (M q) (i q)) :=
  TMDiv.nat_div.comp ((nprod (fast_const 4) hm).pair (bandK_fast hm hi))

theorem gridStart_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) (hi : Fast i) :
    Fast (fun q => gridStart (B q) (M q) (G q) (i q)) :=
  nplus hb (nprod (bandShift_small hm hi).binary (nprod (nprod (fast_const 4) hm) hg))

theorem gridAddr_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => gridAddr (B q) (M q) (G q) (i q) (r q)) :=
  nplus (gridStart_fast hb hm hg hi) (nprod
    (bandMin_fast hr (nat_sub.comp ((gridCopies_fast hm hi).pair (fast_const 1))))
    (nprod (bandK_fast hm hi) hg))

theorem gridSlot_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) (hi : Fast i) (hr : Fast r) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => gridSlot V (N q) (D q) (B q) (M q) (G q) (j q) (i q) (r q)) := by
  have hw := gridWidth_fast hb hm hg
  have hs := station_uniform hv hn hD hg (bandK_fast hm hi) hj
  exact TMAdjoint.uniform_append (uniform_block hs (gridAddr_fast hb hm hg hi hr)
    (nplus hw (fast_const 1)) (fun q => grid_fits _ _ _ _ _)) (tick_uniform hw)

theorem gridBand_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) (hi : Fast i) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => gridBand V (N q) (D q) (B q) (M q) (G q) (j q) (i q)) := by
  have hw := gridWidth_fast hb hm hg
  let f := fun q => gridSlot V (N q) (D q) (B q) (M q) (G q) (j q) (i q)
  have h (q t : ℕ) : 1 ≤ (f q t).length := by
    rw [show f q t = gridSlot V (N q) (D q) (B q) (M q) (G q) (j q) (i q) t from rfl,
      gridSlot,Model.append_cost,tick_length]
    omega
  have hp := TMPair.unpair.fst
  have hu := uniform_range f (nplus hw (fast_const 1)) (gridCopies_fast hm hi)
    (fun q => tabulate_length (f q) (h q) _) (gridSlot_uniform hv (hn.comp hp) (hD.comp hp)
      (hb.comp hp) (hm.comp hp) (hg.comp hp) (hj.comp hp) (hi.comp hp) TMPair.unpair.snd)
  exact TMAdjoint.uniform_append hu (tick_uniform hw)

theorem grid_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => grid V (N q) (D q) (B q) (M q) (G q) (j q)) := by
  let f := fun q => gridBand V (N q) (D q) (B q) (M q) (G q) (j q)
  have h (q t : ℕ) : 1 ≤ (f q t).length := by
    rw [show f q t = gridBand V (N q) (D q) (B q) (M q) (G q) (j q) t from rfl,
      gridBand,Model.append_cost,tick_length]
    omega
  have hp := TMPair.unpair.fst
  exact uniform_range f (nplus (gridWidth_fast hb hm hg) (fast_const 1)) (bandCount_fast hm)
    (fun q => tabulate_length (f q) (h q) _) (gridBand_uniform hv (hn.comp hp) (hD.comp hp)
      (hb.comp hp) (hm.comp hp) (hg.comp hp) (hj.comp hp) TMPair.unpair.snd)

theorem grid_printed (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) :
    Printed (fun q => ⟨gridWidth (B q) (M q) (G q)+1,
      grid V (N q) (D q) (B q) (M q) (G q) (j q)⟩) := by
  have hu := grid_uniform hv hn hD hb hm hg hj
  exact ⟨nplus (gridWidth_fast hb hm hg) (fast_const 1),hu,TMAdjoint.uniform_dagger hu⟩

end

def requestedGrid (V : ℕ → Σ n, Circuit n) (t : ℕ) (q : ℕ) : Σ n, Circuit n :=
  ⟨gridWidth 0 (reqM q) (reqN q^t)+1,grid V (reqN q) (reqD q) 0 (reqM q) (reqN q^t) (reqd q)⟩

theorem requestedGrid_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (requestedGrid V t) :=
  grid_printed hv reqN_fast reqD_fast (fast_const 0) reqM_fast (npow reqN_fast t) reqd_fast

theorem requestedGrid_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b : ℕ) :
    requestedGrid V t (request N M d w D a b) =
      ⟨gridWidth 0 M (N^t)+1,grid V N D 0 M (N^t) d⟩ := by
  unfold requestedGrid
  rw [reqN_request,reqD_request,reqM_request,reqd_request]

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Job
section

/-! Print the precise map of scheduled jobs. The right half of the
binary index selects a job, the second argument of the address function
selects an active wire. Arbitrary spectator enumerations are harmless. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

variable {n p N D A count : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

def jobs (count : ℕ → ℕ) (u : ∀ q, ℕ → Job (n q) (p q)) (q : ℕ) :=
  (List.range (count q)).map (u q)

def numbered (u : ∀ q, ℕ → Job (n q) (p q)) (q : ℕ) :=
  u q.unpair.1 q.unpair.2

structure Addressed (u : ∀ q, ℕ → Job (n q) (p q)) where
  addr : ℕ → ℕ → ℕ
  capacity : Fast (fun q => (numbered u q).K)
  alphabet : Fast (fun q => (numbered u q).j)
  fast : Fast (fun z : ℕ × ℕ => addr z.1 z.2)
  valid : ∀ q i, ((numbered u q).e (.inl i)).val = addr q i.val

theorem Addressed.uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hn : Fast n) (hp : Fast p) (ha : Fast A) (h : ∀ q, 0 < n q + A q)
    (hc : Fast count) {u : ∀ q, ℕ → Job (n q) (p q)} (hu : Addressed u) :
    Uniform parameters (fun q => n q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q) (jobs count u q)) := by
  let f := fun q i => Job.code V (N q) (D q) (A q) (u q i) ++ stamp (h q)
  have he (q : ℕ) : paddedProgram V (N q) (D q) (A q) (h q) (jobs count u q) =
      rows f count q := by
    simp only [jobs,paddedProgram,List.flatMap_map,rows,f]
  have hl (q : ℕ) : count q ≤ (rows f count q).length := by
    rw [← he,paddedProgram_length,jobs,List.length_map,List.length_range]
    omega
  have hw := nplus hn ha
  have hq := TMPair.unpair.fst
  have hj := Job.code_uniform (F:=hu.addr) hv (hN.comp hq) (hD.comp hq)
    (hn.comp hq) (hp.comp hq) (ha.comp hq) (numbered u)
    hu.capacity hu.alphabet hu.fast hu.valid
  have hs := stamp_uniform (hw.comp hq) (fun q => h q.unpair.1)
  have ht := uniform_range f hw hc hl (TMAdjoint.uniform_append hj hs)
  exact (congrArg (Uniform parameters (fun q => n q+A q)) (funext he)).mpr ht

theorem Addressed.printed (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hn : Fast n) (hp : Fast p) (ha : Fast A) (h : ∀ q, 0 < n q + A q)
    (hc : Fast count) {u : ∀ q, ℕ → Job (n q) (p q)} (hu : Addressed u) :
    Printed (fun q => ⟨n q+A q,paddedProgram V (N q) (D q) (A q) (h q) (jobs count u q)⟩) := by
  have ht := hu.uniform hv hN hD hn hp ha h hc
  exact ⟨nplus hn ha,ht,TMAdjoint.uniform_dagger ht⟩

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Schedule
section

/-! Exact job lists and the accumulated relative error, with a reusable bank
    of A wires. A may be chosen from the public parameters alone. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryPulseThreshold QueryCapacity
variable {A M N R d : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {x y : X → Space n} {q : List (ℕ × ℕ)}

def Runs (D : ℕ) : List (Job n p) → (X → Space n) → (X → Space n) → Prop
  | [], x, y => x = y
  | u::l, x, y => ∃ z, u.acts D x z ∧ Runs D l z y

theorem Runs.schedule {l : List (Job n p)} (h : Runs D l x y) :
    Schedule p D (l.map Job.tag) x y := by
  induction l generalizing x with
  | nil => exact h
  | cons u l ih =>
    obtain ⟨z,hu,hz⟩ := h
    exact ⟨z,Job.step hu,ih hz⟩

theorem jobs_iff :
    Schedule p D q x y ↔ ∃ l : List (Job n p), l.map Job.tag = q ∧ Runs D l x y := by
  constructor
  · intro h
    induction q generalizing x with
    | nil => exact ⟨[],rfl,h⟩
    | cons s q ih =>
      obtain ⟨K,j⟩ := s
      obtain ⟨z,hs,hz⟩ := h
      obtain ⟨u,hu,he⟩ := step_iff.mp hs
      obtain ⟨l,hl,hr⟩ := ih hz
      exact ⟨u::l,by rw [List.map_cons,hu,hl],z,he,hr⟩
  · rintro ⟨l,rfl,h⟩
    exact h.schedule

def correct (A : ℕ) (c : Circuit (n+A)) (x y : X → Space n) (ε : ℝ) : Prop :=
  ∀ i, ‖x i‖ = ‖y i‖ ∧
    ‖run c (clean n A (x i)) - clean n A (y i)‖ ≤ ε * ‖x i‖ ∧
    ‖run (dagger c) (clean n A (y i)) - clean n A (x i)‖ ≤ ε * ‖y i‖

theorem correct_mono {c : Circuit (n+A)} {ε ξ : ℝ} (h : correct A c x y ε) (he : ε ≤ ξ) :
    correct A c x y ξ :=
  fun i => ⟨(h i).1,(h i).2.1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    (h i).2.2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem correct_of_forward {c : Circuit (n+A)} {ε : ℝ}
    (h : ∀ i, ‖x i‖ = ‖y i‖ ∧
      ‖run c (clean n A (x i)) - clean n A (y i)‖ ≤ ε * ‖x i‖) :
    correct A c x y ε := by
  intro i
  refine ⟨(h i).1,(h i).2,?_⟩
  rw [reverse_error,← (h i).1]
  exact (h i).2

theorem correct_append {c c' : Circuit (n+A)} {ε ξ : ℝ} {z : X → Space n}
    (h : correct A c x z ε) (h' : correct A c' z y ξ) :
    correct A (c++c') x y (ε+ξ) := by
  apply correct_of_forward
  intro i
  refine ⟨(h i).1.trans (h' i).1,?_⟩
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run c' (clean n A (z i))) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (h i).2.1
  · rw [(h i).1]
    exact (h' i).2.1

theorem program_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {l : List (Job n (bits N))}
    (hq : Suitable M d (l.map Job.tag)) (hs : Runs D l x y) :
    correct A (program V N D A l) x y (l.length * (δ + roundoff (bits N) M d D)) := by
  induction l generalizing x with
  | nil =>
    change x = y at hs
    subst y
    apply correct_of_forward
    intro i
    change ‖x i‖ = ‖x i‖ ∧ ‖clean n A (x i) - clean n A (x i)‖ ≤ _
    simp
  | cons u l ih =>
    obtain ⟨z,hu,hz⟩ := hs
    obtain ⟨hk,hK,hj,hJ⟩ := hq u.K u.j List.mem_cons_self
    have hv := h.2.2.2 u.K u.j hk hK hj (hJ.trans hD)
    have hδ := (h.2.2.1 d hd hD).tolerance
    have hc : correct A (u.code V N D A) x z (δ + roundoff (bits N) M d D) :=
      correct_of_forward (fun i => ⟨((Job.step hu).norm i).symm,
        Job.error hu hv hA hK hJ hδ (hd.trans_le hD) i⟩)
    rw [program_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
    exact correct_append hc (ih (fun K j h' => hq K j (List.mem_cons_of_mem _ h')) hz)

theorem assemble (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (hq : Suitable M d q)
    (hs : Schedule (bits N) D q x y) :
    ∃ l : List (Job n (bits N)), l.map Job.tag = q ∧
    correct A (program V N D A l) x y (q.length * (δ + roundoff (bits N) M d D)) := by
  obtain ⟨l,rfl,hl⟩ := jobs_iff.mp hs
  refine ⟨l,rfl,?_⟩
  rw [List.length_map]
  exact program_error h hA hd hD hq hl

theorem requests_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {sizes : Finset ℕ}
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (bits N) D (requests M sizes) x y) :
    ∃ l : List (Job n (bits N)), l.map Job.tag = requests M sizes ∧
    l.length ≤ work (requests M sizes) ∧ work (requests M sizes) ≤ capBill M ∧
    correct A (program V N D A l) x y (accuracy (bits N) M d D δ) := by
  have hb := h.2.2.1 d hd hD
  have hq : Suitable M d (requests M sizes) := by
    intro K j hj'
    obtain ⟨hk,hj'⟩ := requests_mem hj'
    exact ⟨bucket_pos hb.sites hk,(bucket_spec hk).1,hj j hj'⟩
  obtain ⟨l,hl,he⟩ := assemble h hA hd hD hq hs
  have hw : work (requests M sizes) ≤ capBill M := requests_bill M hsz
  have hc := count_le _ hq
  have hδ := hb.tolerance
  exact ⟨l,hl,by rw [← hl,List.length_map] at hc; rwa [← hl],hw,
    correct_mono he (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hw))
      (by unfold roundoff; positivity))⟩

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Chart
section

/-! An isometric representation of a logical table on any ordered list
    containing exactly its slots. The tag register is retained verbatim. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open InteractionLayerRoute (SlotBits rows)
variable {l r : List Item}

def payload (u : SlotBits p) : Payload p := fun g => u g ∘ order p g.K g.j

theorem payload_eq (u v : SlotBits p) (g : Item) : payload u g = payload v g ↔ u g = v g := by
  constructor
  · intro he
    funext i
    obtain ⟨i,rfl⟩ := (order p g.K g.j).surjective i
    exact congrFun he i
  · intro he
    simp only [payload,he]

theorem logical_eq (u v : SlotBits p) (z w : Bits n) (l : List Item) :
    rows p u z l = rows p v w l ↔ z = w ∧ ∀ g ∈ l, u g = v g := by
  induction l with
  | nil =>
    change z = w ↔ z = w ∧ ∀ g ∈ ([] : List Item), u g = v g
    simp
  | cons g l ih =>
    change pack (flat (g.width p) (InteractionLayerRoute.span p n l)) (rows p u z l) (u g) =
      pack (flat (g.width p) (InteractionLayerRoute.span p n l)) (rows p v w l) (v g) ↔ _
    rw [GridFlagAux.pack_eq,ih,List.forall_mem_cons]
    tauto

theorem physical_eq (u v : SlotBits p) (z w : Bits n) (l : List Item) :
    rows₀ p (payload u) z l = rows₀ p (payload v) w l ↔ z = w ∧ ∀ g ∈ l, u g = v g := by
  induction l with
  | nil =>
    change z = w ↔ z = w ∧ ∀ g ∈ ([] : List Item), u g = v g
    simp
  | cons g l ih =>
    change pack (flat (width p g.K g.j) (span p n l)) (rows₀ p (payload u) z l) (payload u g) =
      pack (flat (width p g.K g.j) (span p n l)) (rows₀ p (payload v) w l) (payload v g) ↔ _
    rw [GridFlagAux.pack_eq,ih,payload_eq,List.forall_mem_cons]
    tauto

theorem logical_full (p n : ℕ) (hd : l.Nodup) (x : Bits (InteractionLayerRoute.span p n l)) :
    ∃ (u : SlotBits p) (z : Bits n), rows p u z l = x := by
  induction l with
  | nil => exact ⟨fun _ _ => false,x,rfl⟩
  | cons g l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    obtain ⟨y,w,rfl⟩ := GridFlagAux.pack_surj (flat (g.width p) (InteractionLayerRoute.span p n l)) x
    obtain ⟨u,z,rfl⟩ := ih hl y
    refine ⟨Function.update u g w,z,?_⟩
    change pack (flat (g.width p) (InteractionLayerRoute.span p n l))
        (rows p (Function.update u g w) z l) (Function.update u g w g) =
      pack (flat (g.width p) (InteractionLayerRoute.span p n l)) (rows p u z l) w
    rw [Function.update_self,GridFlagAux.pack_eq,logical_eq]
    exact ⟨⟨rfl,fun h hh => Function.update_of_ne (by rintro rfl; exact hn hh) _ _⟩,rfl⟩

theorem physical_full (p n : ℕ) (hd : l.Nodup) (x : Bits (span p n l)) :
    ∃ (u : SlotBits p) (z : Bits n), rows₀ p (payload u) z l = x := by
  induction l with
  | nil => exact ⟨fun _ _ => false,x,rfl⟩
  | cons g l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    obtain ⟨y,w,rfl⟩ := GridFlagAux.pack_surj (flat (width p g.K g.j) (span p n l)) x
    obtain ⟨u,z,rfl⟩ := ih hl y
    refine ⟨Function.update u g (w ∘ (order p g.K g.j).symm),z,?_⟩
    let v : SlotBits p := Function.update u g (w ∘ (order p g.K g.j).symm)
    change pack (flat (width p g.K g.j) (span p n l)) (rows₀ p (payload v) z l) (payload v g) =
      pack (flat (width p g.K g.j) (span p n l)) (rows₀ p (payload u) z l) w
    rw [GridFlagAux.pack_eq,physical_eq]
    refine ⟨⟨rfl,fun h hh => Function.update_of_ne (by rintro rfl; exact hn hh) _ _⟩,?_⟩
    funext i
    simp [payload,v]

theorem chart_exists (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :
    ∃ f : Bits (InteractionLayerRoute.span p n r) ≃ Bits (span p n l),
      ∀ u z, f (rows p u z r) = rows₀ p (payload u) z l := by
  choose U Z hz using logical_full p n (hr.nodup_iff.mp hd)
  let F := fun x => rows₀ p (payload (U x)) (Z x) l
  have he : ∀ u z, F (rows p u z r) = rows₀ p (payload u) z l := by
    intro u z
    obtain ⟨he,hu⟩ := (logical_eq _ _ _ _ _).mp (hz (rows p u z r))
    exact (physical_eq _ _ _ _ _).mpr ⟨he,fun g hg => hu g (hr.mem_iff.mp hg)⟩
  have hf : Function.Injective F := by
    intro x y h
    obtain ⟨he,hu⟩ := (physical_eq (U x) (U y) (Z x) (Z y) l).mp h
    exact (hz x).symm.trans (((logical_eq _ _ _ _ _).mpr
      ⟨he,fun g hg => hu g (hr.mem_iff.mpr hg)⟩).trans (hz y))
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨u,z,rfl⟩ := physical_full p n hd x
    exact ⟨_,he u z⟩
  exact ⟨Equiv.ofBijective F ⟨hf,hs⟩,he⟩

def chart (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :=
  (chart_exists p n hd hr).choose

theorem chart_rows (hd : l.Nodup) (hr : l.Perm r) (u : SlotBits p) (z : Bits n) :
    chart p n hd hr (rows p u z r) = rows₀ p (payload u) z l :=
  (chart_exists p n hd hr).choose_spec u z

def realize (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :
    Space (InteractionLayerRoute.span p n r) ≃ₗᵢ[ℂ] Space (span p n l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chart p n hd hr)

theorem realize_apply (hd : l.Nodup) (hr : l.Perm r)
    (x : Space (InteractionLayerRoute.span p n r)) (b : Bits (InteractionLayerRoute.span p n r)) :
    realize p n hd hr x (chart p n hd hr b) = x b := by
  change x ((chart p n hd hr).symm (chart p n hd hr b)) = x b
  rw [Equiv.symm_apply_apply]

theorem realize_rows (hd : l.Nodup) (hr : l.Perm r) (u : SlotBits p) (z : Bits n) :
    realize p n hd hr (ket (rows p u z r)) = ket (rows₀ p (payload u) z l) := by
  rw [← chart_rows hd hr]
  exact EuclideanSpace.piLpCongrLeft_single (chart p n hd hr) _ 1

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Stamp
section

/-! Ordered bills for the exact code stream of the binary printer,
including the two marker gates following every scheduled job. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (Job paddedProgram)
open QueryCapacity (requests)
variable {A t : ℕ}

namespace Installed

theorem padded_outer (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (paddedProgram V N D A hp s)
      (2*s.length) (s.map Job.K) := by
  induction s with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact .gates []
  | cons u s ih =>
    rw [List.map_cons] at hq
    obtain ⟨hk,hm,hj,hd⟩ := hq u.K u.j List.mem_cons_self
    obtain ⟨_,_,_,_,hc⟩ := h.job_receipt hA hD u hk hm hj hd
    have hm' : Billed (Extended (slotLibrary V N M d D)) (Slot.stamp hp) 2 [] := by
      simpa only [Slot.stamp_length] using
        (Billed.gates (lib:=Extended (slotLibrary V N M d D)) (Slot.stamp hp))
    rw [paddedProgram,List.flatMap_cons,List.map_cons,List.length_cons,Nat.mul_succ,
      Nat.add_comm (2*s.length)]
    exact (hc.outer.seq hm').seq (ih (fun k j h' => hq k j (List.mem_cons_of_mem _ h')))

theorem padded_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    ∃ g ≤ 2*s.length + work (s.map Job.tag)*G, ∃ l : List ℕ,
      squares l ≤ work (s.map Job.tag)*G ∧ Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (paddedProgram V N D A hp s) (2*s.length) g (s.map Job.K) l := by
  rw [work,List.map_map]
  exact h.outer_receipt hD (h.padded_outer hA hD hp s hq)

theorem padded_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    let budget := max (n+A) (work (s.map Job.tag)*(2+G))
    (∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,paddedProgram V N D A hp s⟩ l) ∧
    (paddedProgram V N D A hp s).length ≤ work (s.map Job.tag)*(2+G*(1+R)) := by
  have hn := count_le _ hq
  rw [List.length_map] at hn
  obtain ⟨_,hl⟩ := h.program_trace hA hd hD s hq
  have hr := h.padded_outer hA hD hp s hq
  constructor
  · refine (h.outer_trace hd hD hr (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      le_rfl).1
    rw [mul_add (work _),mul_comm _ 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hn) (by rw [work,List.map_map]; exact le_rfl)
  · rw [Slot.paddedProgram_length,mul_add (work _),mul_comm _ 2,
      ← mul_assoc (work _) G,add_comm _ (2*s.length)]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hn) hl

end Installed

theorem padded_budget {t : ℕ} (hN : 4 ≤ N) (hc : Nat.clog 2 M + 1 ≤ N^2)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    max (n+M*N^t) (capBill M*(2+G)) ≤ M*N^(t+5) := by
  have hp : 0 < N^t := by
    have : 0 < N := by omega
    positivity
  have h₁ : 2+G ≤ 3*N^t := by omega
  have h₂ : 2 ≤ N^5 := (by decide : 2 ≤ 4^5).trans (Nat.pow_le_pow_left hN 5)
  have h₃ : 24 ≤ N^3 := (by decide : 24 ≤ 4^3).trans (Nat.pow_le_pow_left hN 3)
  apply max_le
  · calc
      _ ≤ M*N^t*2 := by omega
      _ ≤ M*N^t*N^5 := Nat.mul_le_mul_left _ h₂
      _ = _ := by rw [pow_add,mul_assoc]
  · calc
      capBill M*(2+G) ≤ 2*(N^2*(4*M))*(3*N^t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)) h₁
      _ = (M*N^t*N^2)*24 := by ring
      _ ≤ (M*N^t*N^2)*N^3 := Nat.mul_le_mul_left _ h₃
      _ = M*N^(t+5) := by rw [pow_add]; ring

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Reserve
section

/-! Use the actual reserved and printable implementation. The physical
charge G can be smaller than the statically chosen reservation F. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

namespace Installed

theorem station_receipt (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (station V N D F K j) 0 g [K] l := by
  obtain ⟨hv,_,g,hg,l,hl,hb⟩ := h.slot_receipt hk hM hj hd hD
  have hfit : (V (printSlotKey N D K j)).1 ≤ K*F := hv.trans (Nat.mul_le_mul_left K hf)
  rw [station,reserve_eq _ hfit]
  refine ⟨g,hg,l,hl,(hb.pad hfit).mono ?_⟩
  gcongr

theorem station_outer (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D)
    (a : ℕ) (ha : a + K*F ≤ n) :
    Billed (Extended (slotLibrary V N M d D))
      (SmallUniform.block a ha (station V N D F K j)) 0 [K] := by
  obtain ⟨_,_,_,_,hb⟩ := h.station_receipt hf hk hM hj hd hD
  exact (hb.block a ha).outer

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher End
section

/-! The physical list from a sector is kept unchanged while converting
the denomination ledger and upgrading its action to all linear combinations. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open RectRegisters (A)

theorem close {V : ℕ → Σ n, Circuit n} {N M d D G R w B F : ℕ}
    {h δ ε H : ℝ} {lib : Library} (hV : Installed V lib N M D G R δ)
    (hd : 2 ≤ d) (hj : d ≤ D) (ht : 0 < h)
    (hs : RowHalvingScale.Sector (book V N M d D G) M d w (by omega) h B F H ε) :
    ∃ v : Σ n, Circuit n, ∃ l,
      Trace V lib N M d D (A M d+A M d+B+4*F) (max 1 ((M:ℝ)/D)*G) v l ∧
      v.2.length ≤ (A M d+A M d+B+4*F)*(1+R) ∧ Acts v M d w (by omega) h ε := by
  obtain ⟨n,hx,hy,hn,_,c,g,hg,u,hu,_,hc,ha⟩ := hs
  obtain ⟨ks,hb,hk⟩ := pay hc
  have hw : n ≤ A M d+A M d+B+4*F := hn.trans (Nat.le_add_right _ _)
  have hg' : g + ks.sum * G ≤ A M d+A M d+B+4*F :=
    Nat.add_le_add (hg.trans (Nat.le_add_left _ _)) (hk.trans (Nat.mul_le_mul_left _ hu))
  obtain ⟨⟨l,hl⟩,hp⟩ := hV.outer_trace (by omega : 0 < d) hj hb hw hg' le_rfl
  exact ⟨⟨n,c⟩,l,hl,hp,Acts.normalized (v:=⟨n,c⟩) hd ht hx ha⟩

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Order Print
section

/-! Address computation for the length tags, copies and spectators.
For fixed capacity and alphabet the remaining permutation is a finite
lookup. With varying dimensions the two-register address problem is
equivalent to computing the original single-letter coordinate map. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq nat_add nat_mul)
open SmallEraseTM (parameters)
open SmallUniform (uniform_place binary_k width_writes)

section
variable {α : Type} [Data α] {n : α → ℕ} {f g : α → ℕ → ℕ}

theorem stitch_fast (hn : Fast n)
    (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (hg : Fast (fun z : α × ℕ => g z.1 z.2)) :
    Fast (fun z : α × ℕ => stitch (n z.1) (f z.1) (g z.1) z.2) := by
  have h := fast_id (α:=α × ℕ)
  have hw := hn.comp h.fst
  have hi := nat_sub.comp (h.snd.pair hw)
  exact A2TM.choose (nat_lt.comp (h.snd.pair hw)) hf
    (nat_add.comp (hw.pair (hg.comp (h.fst.pair hi))))

theorem fixed_lookup_fast {n m : ℕ} (e : Fin n ≃ Fin m) : Fast (lookup e) := by
  let f (k j : ℕ) := if j < k then lookup e j else j
  have hf (k : ℕ) : Fast (f k) := by
    induction k with
    | zero =>
      have he : f 0 = id := by funext j; simp [f]
      rw [he]
      exact fast_id
    | succ k ih =>
      have he : f (k+1) = fun j => if j = k then lookup e k else f k j := by
        funext j
        by_cases h : j = k
        · subst j; simp [f]
        · simp only [f,if_neg h,show (j < k+1) = (j < k) from propext (by omega)]
      rw [he]
      exact A2TM.choose (nat_eq.comp (fast_id.pair (fast_const k)))
        (fast_const (lookup e k)) ih
  have he : f n = lookup e := by
    funext j
    by_cases h : j < n
    · exact if_pos h
    · simp [f,lookup,h]
  rw [← he]
  exact hf n

def recover (a b : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  if j < b then f (a+j) - a else j

theorem recover_fast {a b : α → ℕ} (ha : Fast a) (hb : Fast b)
    (hf : Fast (fun z : α × ℕ => f z.1 z.2)) :
    Fast (fun z : α × ℕ => recover (a z.1) (b z.1) (f z.1) z.2) := by
  have h := fast_id (α:=α × ℕ)
  have hs := ha.comp h.fst
  have hj := nat_add.comp (hs.pair h.snd)
  have ht := hf.comp (h.fst.pair hj)
  have hr := nat_sub.comp (ht.pair hs)
  have hc := nat_lt.comp (h.snd.pair (hb.comp h.fst))
  exact A2TM.choose hc hr h.snd

theorem pair_fast_iff {a b : α → ℕ} (ha : Fast a) (hb : Fast b)
    (F G : α → ℕ → ℕ)
    (hF : ∀ q j, F q j = recover (a q) (b q) (G q) j)
    (hG : ∀ q, G q = stitch (a q+b q) (stitch (a q) id (F q)) (stitch (a q) id (F q))) :
    Fast (fun z : α × ℕ => G z.1 z.2) ↔ Fast (fun z : α × ℕ => F z.1 z.2) := by
  constructor
  · intro hp
    simp only [hF]
    exact recover_fast (f:=G) ha hb hp
  · intro hr
    let W := fun q => stitch (a q) id (F q)
    have hw : Fast (fun z : α × ℕ => W z.1 z.2) :=
      stitch_fast (f:=fun _ => id) (g:=F) ha (fast_id (α:=α × ℕ)).snd hr
    have hn : Fast (fun q => a q + b q) := nat_add.comp (ha.pair hb)
    simp only [hG]
    exact stitch_fast (f:=W) (g:=W) hn hw hw

theorem address_fast_iff {M d : α → ℕ} (hM : Fast M) (hd : Fast d) :
    Fast (fun z : α × ℕ => lookup (order (M z.1) (d z.1)) z.2) ↔
      Fast (fun z : α × ℕ => letterAddress (M z.1) (d z.1) z.2) := by
  have hm : Fast (fun q => M q + 1) := nat_add.comp (hM.pair (fast_const 1))
  have hl : Fast (fun q => Nat.clog 2 (M q+1)) := (bandLog_small hm).binary
  have hb : Fast (fun q => M q*Nat.clog 2 (d q)) :=
    nat_mul.comp (hM.pair (bandLog_small hd).binary)
  apply pair_fast_iff hl hb (fun q => letterAddress (M q) (d q))
    (fun q => lookup (order (M q) (d q)))
  · exact fun q j => letter_recover (M q) (d q) j
  · intro q
    rw [pairAddress_eq,wordAddress_eq]
    rfl

end

section
variable {M d : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

def adapt (V : ℕ → Σ n, Circuit n) (h : ∀ q, pairSize (M q) (d q) ≤ (V q).1) :
    ℕ → Σ n, Circuit n :=
  fun q => ⟨(V q).1,circuit (h q) (V q).2⟩

theorem adapt_printed (hV : Printed V) (h : ∀ q, pairSize (M q) (d q) ≤ (V q).1)
    (hp : Fast (fun z : ℕ × ℕ => lookup (order (M z.1) (d z.1)) z.2)) :
    Printed (adapt V h) := by
  have hu := TMPlaceCore.fast_unsigned.apply
    (u:=fun q : ℕ × ℕ => (V q.1).1) (width_writes hV.2.1)
  have ht := uniform_place (u:=fun q => (V q).1) (a:=fun _ => 0) hV.2.1
    (fun q => layout (address (h q))) id (fun q => lookup (order (M q) (d q))) hp
    (fun q i => address_eq (h q) i) hu (binary_k (fun q => (V q).2))
  simp only [placed] at ht
  exact ⟨hV.1,ht,TMAdjoint.uniform_dagger ht⟩

/-- Capacity and alphabet are fixed here. The request still ranges over
all parameters, widths, gate lists and precision arguments. -/
theorem adapt_fixed {m j : ℕ} (hV : Printed V) (h : ∀ q, pairSize m j ≤ (V q).1) :
    Printed (adapt (M:=fun _ => m) (d:=fun _ => j) V h) :=
  adapt_printed hV h ((fixed_lookup_fast (order m j)).comp (fast_id (α:=ℕ × ℕ)).snd)

end
end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Printer
section

/-! # A physical forward and reverse gate machine for binary-addressed chronological programs -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {r : ℕ → Step} {o : ℕ → ℕ}

def lowerFlat (h : Live n t r) (g : Results n m t o) :=
  (lower_chronology h g id).choose
def emitFlat (h : Live n t r) (g : Results n m t o) :=
  emitPlan (traceOf (lowerFlat h g) (straightBank n m t))

theorem flat_cost (h : Live n t r) (g : Results n m t o) :
    m+1 ≤ (emitFlat h g).length ∧ (emitFlat h g).length ≤ 12*t+(m+1) :=
  programFee (lowerFlat h g) (straightBank n m t)

theorem flat_run (h : Live n t r) (g : Results n m t o)
    (x : Bits (flatWidth n m t)) (v : ℕ → Bool)
    (hx : ∀ i : Fin n, x ((straightBank n m t).input i) = v i.val)
    (hz : ZeroOn (flatTemp n m t) x) (hr : Runs n t r v) :
    ∃ y, run (emitFlat h g) (NandCompiler.ket x) = NandCompiler.ket y ∧
      (∀ i, y (flatOut n m t i) = (x (flatOut n m t i) ^^ v (o i.val))) ∧
      Frame (flatOut n m t) x y := by
  obtain ⟨y,hy,he,hf⟩ := traceOf_run (lowerFlat h g) (straightBank n m t) x hz
  refine ⟨y,hy,fun i => ?_,hf⟩
  have hc := (lower_chronology h g id).choose_spec.1 v (x ∘ (straightBank n m t).input) hx hr i
  exact (he i).trans (congrArg (fun b => x (flatOut n m t i) ^^ b) hc)

variable {l e h : ℕ → ℕ} {R : ℕ → ℕ → Step} {O : ℕ → ℕ → ℕ}

theorem flat_print (hl : Fast l) (he : Fast e) (hh : Fast h)
    (hr : Fast (fun z : ℕ => R z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => O z.unpair.1 (min z.unpair.2 (e z.unpair.1)))) (hs : ∀ q, Live (l q) (h q) (R q))
    (hg : ∀ q, Results (l q) (e q) (h q) (O q)) :
    Uniform parameters (fun q => flatWidth (l q) (e q) (h q))
      (fun q => emitFlat (hs q) (hg q)) := by
  let b := fun q => straightBank (l q) (e q) (h q)
  let P := fun q => lowerFlat (hs q) (hg q)
  let width := fun q => flatWidth (l q) (e q) (h q)
  let big : ∀ q, 3 ≤ width q := fun q => flat_minimum _ _ _
  have hb : writePositions (r:=e) (w:=width) (fun q => flatOut (l q) (e q) (h q)) :=
    nplus ((succ_fast.comp hl).comp TMPair.unpair.fst) (selected_cell he)
  have hi := directView_fast (hl.comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst)
    (hh.comp TMPair.unpair.fst) TMPair.unpair.snd hr
  have hj := pointer_fast (hl.comp TMPair.unpair.fst) ((succ_fast.comp he).comp TMPair.unpair.fst) ho
  have hf := read_binary big b P
    (fun q i => directView (l q) (e q) (h q) i (R q i))
    (fun q i => pointer (l q) (e q+1) (O q i))
    (fun q => flat_program (lower_chronology (hs q) (hg q) id).choose_spec.2) hi hj
  have hp := printer_fields (e:=b) (p:=P) hh hb (fun _ => rfl) hf
  exact uniform_emitPlan (r:=fun q => traceOf (P q) (b q)) (flatWidth_fast hl he hh) he big hp

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Voucher Choice
section

/-! A common nonuniform family for all installed libraries. The selection
predicate mentions only the published slot printer and the seven binary
fields. The device ledger is reconstructed for each installation. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open scoped Classical

def ExistsAt (V : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ →
    ∃ v : Σ n, Circuit n, ∃ l, Trace V lib N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l ∧
      ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

def Portable (V : ℕ → Σ n, Circuit n) (e N M d w D a b : ℕ)
    (v : Σ n, Circuit n) : Prop :=
  v.1 ≤ M*N^e ∧
  (∃ k ≤ M*N^e, ∃ ks : List ℕ, ks.sum ≤ M*N^e ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ)))

def select (V : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  if h : ∃ v, Portable V e (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q) v
  then Classical.choose h else ⟨0,[]⟩

variable {V : ℕ → Σ n, Circuit n} {N₀ N M d w D a b e t k G : ℕ}

theorem select_spec (h : ∃ v, Portable V e N M d w D a b v) :
    Portable V e N M d w D a b (select V e (request N M d w D a b)) := by
  unfold select
  simp only [reqN_request,reqM_request,reqd_request,reqw_request,reqD_request,reqa_request,
    reqb_request,dif_pos h]
  exact Classical.choose_spec h

theorem reprice {ks : List ℕ} (he : 3 ≤ e) (ht : 2 ≤ t) (hn : 4 ≤ N)
    (hg : G ≤ N^t) (hk : k ≤ M*N^e) (hs : ks.sum ≤ M*N^e) :
    M*N^e ≤ M*N^(e+t+1) ∧ k + ks.sum*G ≤ M*N^(e+t+1) ∧
    max 1 ((M:ℝ)/D)*G ≤ max 1 ((M:ℝ)/D)*(N:ℝ)^(e+t+1) := by
  have hp : 1 ≤ N := by omega
  have h₁ : 1 ≤ N^e :=
    (show 1 ≤ N^3 from Nat.one_le_pow 3 N hp).trans (Nat.pow_le_pow_right hp he)
  have h₂ : 1 ≤ N^t :=
    (show 1 ≤ N^2 from Nat.one_le_pow 2 N hp).trans (Nat.pow_le_pow_right hp ht)
  have hz : G ≤ N^(e+t+1) := by
    rw [pow_succ,pow_add]
    exact hg.trans ((Nat.le_mul_of_pos_left _ h₁).trans (Nat.le_mul_of_pos_right _ hp))
  have hq : M*N^e ≤ M*N^(e+t+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
  refine ⟨hq,?_,mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (by positivity)⟩
  calc
    k + ks.sum*G ≤ M*N^e + M*N^e*N^t := Nat.add_le_add hk (Nat.mul_le_mul hs hg)
    _ ≤ M*N^e*N^t + M*N^e*N^t := Nat.add_le_add (Nat.le_mul_of_pos_right _ h₂) le_rfl
    _ = M*N^e*N^t*2 := (Nat.mul_two _).symm
    _ ≤ M*N^e*N^t*N := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by simp only [pow_succ,pow_add,mul_assoc]

theorem select_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    Layer61 V (select V e) t N₀ (e+t+1) := by
  intro N hn M d w D a b lib G R δ h c hv hb hB hg hi
  have exist : ∃ v, Portable V e N M d w D a b v := by
    obtain ⟨v,_,tr,ha⟩ := hs N hn M d w D a b lib G R δ hv hb hB hg hi
    exact ⟨v,tr.1,tr.2.1,ha⟩
  let v := select V e (request N M d w D a b)
  obtain ⟨hw,⟨k,hk,ks,hks,hc⟩,ha⟩ := select_spec exist
  have hd : 0 < d := hv.2.2.2.2.2.2.2.1
  have hD : d ≤ D := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨hw',hk',hp⟩ := reprice (D:=D) he ht (QueryPulseThreshold.base hi.1).1 hg hk hks
  obtain ⟨⟨l,hl⟩,hcost⟩ := hi.outer_trace hd hD hc (hw.trans hw') hk' hp
  have tr : Trace V lib N M d D (M*N^(e+t+1))
      (max 1 ((M:ℝ)/D)*(N:ℝ)^(e+t+1)) v l := hl
  exact ⟨⟨l,tr⟩,hcost,fun hd' => ⟨ha hd',(billed_change tr hi hD (ha hd')).2⟩⟩

theorem choose_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    ∃ T, Layer61 V T t N₀ (e+t+1) ∧ Rows52 V T t N₀ (e+t+1) := by
  have h := select_layer he ht hs
  exact ⟨select V e,h,h.rows52⟩

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Print Offset
section

/-! Exact offsets in the compact register. Compute a sum with at most
clog M + 1 terms, never the entire list of slots. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

abbrev Site := InteractionLayerRoute.Slot

def footprint (p : ℕ) (l : List Site) := (l.map (fun g => width p g.K g.j)).sum
def slab (p M j i : ℕ) := gridCopies M i * width p (bandK M i) j
def subtotal (p M j k : ℕ) := ((List.range k).map (slab p M j)).sum
def used (p M j : ℕ) := subtotal p M j (bandCount M)
def ixBand (M i : ℕ) := min i (Nat.clog 2 M)
def ixCopy (M i r : ℕ) := min r (gridCopies M i - 1)
def beforeBand (p M j i : ℕ) := subtotal p M j (ixBand M i)
def beforeCopy (p M j i r : ℕ) :=
  beforeBand p M j i + ixCopy M i r * width p (bandK M i) j

theorem footprint_append (p : ℕ) (x y : List Site) :
    footprint p (x++y) = footprint p x + footprint p y := by
  simp [footprint]

theorem footprint_map (p K j : ℕ) (l : List ℕ) :
    footprint p (l.map (fun i => (⟨K,j,i⟩ : Site))) = l.length * width p K j := by
  induction l with
  | nil => simp [footprint]
  | cons a l ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul,← ih]
    simp [footprint,add_comm]

theorem footprint_bands (p M j k : ℕ) :
    footprint p ((List.range k).flatMap (fun i => copies M j (bandK M i))) = subtotal p M j k := by
  induction k with
  | zero => simp [footprint,subtotal]
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,footprint_append,
      ih,copies,footprint_map,List.length_range]
    simp only [subtotal,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,slab,gridCopies]

theorem footprint_perAlphabet (p M j : ℕ) : footprint p (perAlphabet M j) = used p M j := by
  rw [perAlphabet_eq,footprint_bands,used]

section
variable {α : Type} [Data α] {p M j i r : α → ℕ}

theorem slab_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Fast i) :
    Fast (fun q => slab (p q) (M q) (j q) (i q)) :=
  nprod (gridCopies_fast hm hi) (width_fast hp (bandK_fast hm hi) hj)

theorem subtotal_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Small i) :
    Fast (fun q => subtotal (p q) (M q) (j q) (i q)) := by
  have h := fast_id (α:=α × Ix)
  exact fast_sum (f:=fun q => slab (p q) (M q) (j q)) hi
    (slab_fast (hp.comp h.fst) (hm.comp h.fst) (hj.comp h.fst) (Small.of_fast h.snd).binary)

theorem used_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) :
    Fast (fun q => used (p q) (M q) (j q)) :=
  subtotal_fast hp hm hj (bandCount_small hm)

theorem beforeCopy_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => beforeCopy (p q) (M q) (j q) (i q) (r q)) :=
  nplus (subtotal_fast hp hm hj (bandShift_small hm hi))
    (nprod (bandMin_fast hr (nat_sub.comp ((gridCopies_fast hm hi).pair (fast_const 1))))
      (width_fast hp (bandK_fast hm hi) hj))

end

def spot (M j i r : ℕ) : Site := ⟨bandK M i,j,ixCopy M i r⟩

theorem range_split {a n : ℕ} (h : a < n) :
    ∃ y, List.range n = List.range a ++ a :: y := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,List.range_add (n:=a+1) (m:=k),List.range_succ,List.append_assoc]
  exact ⟨_,rfl⟩

theorem split_alphabet (p : ℕ) {M : ℕ} (hM : 0 < M) (j i r : ℕ) :
    ∃ x y, perAlphabet M j = x ++ spot M j i r :: y ∧
      footprint p x = beforeCopy p M j i r := by
  have hi : ixBand M i < bandCount M := Nat.lt_succ_of_le (min_le_right _ _)
  have hr : ixCopy M i r < gridCopies M i := by
    have := gridCopies_pos hM i
    unfold ixCopy
    omega
  have he : bandK M (ixBand M i) = bandK M i := by simp [bandK,ixBand]
  obtain ⟨y,hy⟩ := range_split hi
  obtain ⟨z,hz⟩ := range_split hr
  rw [perAlphabet_eq,hy,List.flatMap_append,List.flatMap_cons,he]
  have hg : copies M j (bandK M i) =
      (List.range (ixCopy M i r)).map (fun t => (⟨bandK M i,j,t⟩ : Site)) ++
      spot M j i r :: z.map (fun t => (⟨bandK M i,j,t⟩ : Site)) := by
    change (List.range (gridCopies M i)).map _ = _
    rw [hz,List.map_append,List.map_cons]
    rfl
  rw [hg,List.append_assoc,List.cons_append,← List.append_assoc]
  refine ⟨_,_,rfl,?_⟩
  rw [footprint_append,footprint_bands,footprint_map,List.length_range]
  rfl

theorem takeWhile_spot {l x y : List Site} {g : Site} (hl : l.Nodup)
    (he : l = x ++ g :: y) : l.takeWhile (· != g) = x := by
  subst l
  have hm : ∀ a ∈ x, (a != g) = true := by
    intro a ha
    exact bne_iff_ne.mpr ((List.nodup_append.mp hl).2.2 a ha g List.mem_cons_self)
  rw [List.takeWhile_append_of_pos hm]
  simp [List.takeWhile]

theorem spot_occurs {M j : ℕ} {l a b : List Site} (hM : 0 < M)
    (he : l = a ++ perAlphabet M j ++ b) (i r : ℕ) :
    spot M j i r ∈ l := by
  obtain ⟨x,y,h,_⟩ := split_alphabet 0 hM j i r
  rw [he,h]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))

theorem spot_offset (p : ℕ) {M j : ℕ} {l a b : List Site} (hM : 0 < M)
    (hl : l.Nodup) (he : l = a ++ perAlphabet M j ++ b) (i r : ℕ) :
    footprint p (l.takeWhile (· != spot M j i r)) =
      footprint p a + beforeCopy p M j i r := by
  obtain ⟨x,y,hx,hp⟩ := split_alphabet p hM j i r
  have ht : l = (a++x) ++ spot M j i r :: (y++b) := by
    rw [he,hx]
    simp only [List.append_assoc,List.cons_append]
  rw [takeWhile_spot hl ht,footprint_append,hp]

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Shift
section

/-! Shared calls on a superposition of lengths. The length label is an
    unchanged prefix. The zero-length component enters every slot with
    empty masks and is included in the same norm estimate. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open GridFlagAux (turn)
open SchurControl (store)
open SmallCycleControl (registers off off_injective)
open InteractionLayerShare (Positive collect channel blank)
variable {u : Job n p} {l : List (Job n p)} {M : ℕ}
  {J X : Type} [Fintype J] {τ : J → Bits t}

theorem view_nest (e : Layout n b t) (f : Layout b k a) (o : Fin k ≃ Fin m) :
    view (nest e f) o = nest e (view f o) := by
  apply Equiv.ext
  intro i
  cases i with
  | inl i => rfl
  | inr i =>
    obtain ⟨s,rfl⟩ := (flat a t).surjective i
    cases s <;> simp [view,nest,flat]

theorem Job.shift_view (t : ℕ) (u : Job n p) :
    view (u.shift t).e (order p u.K u.j) =
      nest (turn (flat t n)) (view u.e (order p u.K u.j)) :=
  view_nest (turn (flat t n)) u.e (order p u.K u.j)

theorem tagged_aux (e : Layout n k a) (d : Layout (t+n) k (a+t))
    (hd : d = nest (turn (flat t n)) e)
    (P : Space k → Space k → Prop) (h₀ : P 0 0)
    {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : ∀ i : X × J, ∀ z, P (split e (x i.1 i.2) z) (split e (y i.1 i.2) z)) :
    ∀ i s, P (split d (store τ (x i)) s) (split d (store τ (y i)) s) := by
  subst d
  intro i s
  obtain ⟨z,v,rfl⟩ := GridFlagAux.pack_surj (flat a t) s
  rw [split_nest,split_nest,channel,channel]
  by_cases hz : z ∈ Set.range τ
  · obtain ⟨k,rfl⟩ := hz
    simp only [hτ.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact h (i,k) v
  · have hne (k : J) : z ≠ τ k := fun h => hz ⟨k,h.symm⟩
    simp only [hne,if_false,Finset.sum_const_zero,map_zero,PiLp.zero_apply]
    exact h₀

theorem Job.acts.tagged {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : u.acts D (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    (u.shift t).acts D (fun i => store τ (x i)) (fun i => store τ (y i)) :=
  tagged_aux (view u.e (order p u.K u.j)) (view (u.shift t).e (order p u.K u.j))
    (Job.shift_view t u) (idealStep p u.K u.j D) (InteractionLayerLayout.zero_pair _ _ _ _)
    (x:=x) (y:=y) hτ h

theorem Runs.tagged {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : Runs D l (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Runs D (l.map (Job.shift t)) (fun i => store τ (x i)) (fun i => store τ (y i)) := by
  induction l generalizing x with
  | nil =>
    have he : x = y := by
      funext i k
      exact congrFun (show (fun z : X × J => x z.1 z.2) = fun z => y z.1 z.2 from h) (i,k)
    subst x
    rfl
  | cons u l ih =>
    obtain ⟨z,hz,ht⟩ := h
    let m : X → J → Space n := fun i k => z (i,k)
    exact ⟨_,Job.acts.tagged (x:=x) (y:=m) hτ hz,ih (x:=m) ht⟩

theorem Runs.fill {x y : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ u ∈ l, 0 < u.j) (h : Runs D l x y) :
    Runs D l (InteractionLayerShare.insert a x) (InteractionLayerShare.insert a y) := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst x
    rfl
  | cons u l ih =>
    obtain ⟨z,hz,ht⟩ := h
    refine ⟨_,?_,ih (fun v hv => hj v (List.mem_cons_of_mem _ hv)) ht⟩
    intro i s
    by_cases hi : 0 < i.2.val
    · rw [InteractionLayerShare.insert,InteractionLayerShare.insert,dif_pos hi,dif_pos hi]
      exact hz _ _
    · rw [InteractionLayerShare.insert,InteractionLayerShare.insert,dif_neg hi,dif_neg hi]
      exact blank _ _ (hj u List.mem_cons_self) _ _

theorem Runs.shared {x y : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ u ∈ l, 0 < u.j) (h : Runs D l x y) :
    Runs D (l.map (Job.shift (registers M))) (collect a x) (collect a y) :=
  Runs.tagged (x:=fun i k => InteractionLayerShare.insert a x (i,k))
    (y:=fun i k => InteractionLayerShare.insert a y (i,k))
    (off_injective M) (h.fill a hj)

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Voucher Step
section

/-! Each job uses the installed gate list with its own workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job)
open InteractionLayerPrice (Paid peak)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {n N M d D G R : ℕ} {δ : ℝ} {X : Type} {x y : X → Space n}

def cap (M G : ℕ) : ℝ := peak M M (M*G)

theorem job (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d)
    (hs : u.acts D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid (book V N M d D G) x y (u.K*G) (u.K*G) (cap M G)
      (δ + roundoff (slotBits N) M d D) := by
  have hv := h.2.2.2 u.K u.j hk hm hj (hd.trans hD)
  have hδ := (h.2.2.1 d (hj.trans_le hd) hD).tolerance
  have ht : Slot.width (slotBits N) u.K u.j ≤ (V (printSlotKey N D u.K u.j)).1 ∧
      (V (printSlotKey N D u.K u.j)).1 - Slot.width (slotBits N) u.K u.j ≤ u.K*G :=
    hv.fits (le_refl u.K)
  let v := V (printSlotKey N D u.K u.j)
  have hb : Billed (Extended (book V N M d D G)) v.2 0 [Nat.sqrt (u.K*G)] :=
    .call (.seed ⟨u.K,⟨u.j,hk,hm,hj,hd,rfl⟩,rfl⟩)
  refine ⟨n+u.K*G,Nat.le_add_right ..,Nat.le_add_right ..,le_rfl,le_rfl,
    u.code V N D (u.K*G),0,Nat.zero_le _,[Nat.sqrt (u.K*G)],?_,?_,?_,?_⟩
  · simpa only [squares,List.map_singleton,List.sum_singleton,pow_two] using Nat.sqrt_le (u.K*G)
  · intro b hmem
    rw [List.mem_singleton] at hmem
    subst b
    refine (Nat.cast_le.mpr ((Nat.sqrt_le_self _).trans (Nat.mul_le_mul_right G hm))).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
  · rw [Job.code,Slot.single,dif_pos ht]
    exact (hb.place (Slot.dock u.e ht.1)).place
      (SmallUniform.widenLayout (Nat.add_le_add_left ht.2 n))
  · intro i
    rw [Job.code,ReachPad_add]
    have hf := Slot.Job.error hs hv (M:=u.K) le_rfl le_rfl hd hδ
      (hj.trans_le (hd.trans hD)) i
    have he : 0 ≤ δ + roundoff (slotBits N) u.K d D := by unfold roundoff; positivity
    exact hf.trans ((mul_le_of_le_one_right he (hx i)).trans
      (add_le_add le_rfl (roundoff_mono _ _ hm le_rfl)))

theorem schedule (h : Installed V lib N M D G R δ)
    (hD : d ≤ D) {q : List (ℕ × ℕ)} (hq : Suitable M d q)
    (hs : Schedule (slotBits N) D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid (book V N M d D G) x y (work q*G) (work q*G) (cap M G)
      (q.length * (δ + roundoff (slotBits N) M d D)) := by
  induction q generalizing x with
  | nil =>
    change x = y at hs
    subst y
    simpa [work] using Paid.ordinary (lib:=book V N M d D G) (H:=cap M G) (Reach.refl x).close
  | cons a q ih =>
    obtain ⟨K,j⟩ := a
    obtain ⟨hk,hK,hj,hd⟩ := hq K j List.mem_cons_self
    obtain ⟨z,hz,hs⟩ := hs
    have ht := ih (fun i j h => hq i j (List.mem_cons_of_mem _ h)) hs
      (fun i => (hz.norm i).trans_le (hx i))
    obtain ⟨u,he,hu⟩ := Slot.step_iff.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have ew : work ((u.K,u.j)::q) = u.K + work q := by simp [work]
    rw [ew,add_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
    exact (job h hD u hk hK hj hd hu hx).trans ht

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Slot Fiber
section

/-! Every spectator fiber of an installed table entry agrees with its
    corresponding fiber in the ideal proof, including all vacant slots. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open InteractionLayerRoute (SlotBits rows)
variable {l r : List Item} {X : Type}

theorem split_entry_at (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    (f : Layout (InteractionLayerRoute.span p n r) (g.val.width p) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u z, rows p u z r = pack f (rest u z) (u g.val))
    (hf : ∀ u v z, (∀ h ∈ r, h ≠ g.val → u h = v h) → rest u z = rest v z)
    (e : Layout (span p n l) (width p g.val.K g.val.j) t)
    (R : Payload p → Bits n → Bits t)
    (hR : ∀ u w, rows₀ p u w l = pack e (R u w) (u g.val))
    (hR' : ∀ u v w, (∀ h ∈ l, h ≠ g.val → u h = v h) → R u w = R v w)
    (z : Bits t) :
    ∃ z' : Bits a, ∀ x : Space (InteractionLayerRoute.span p n r),
      split (view e (order p g.val.K g.val.j)) (realize p n hd hr x) z =
      split f x z' := by
  obtain ⟨u,w,hw⟩ := physical_full p n hd (pack e z (fun _ => false))
  rw [hR (payload u) w,GridFlagAux.pack_eq] at hw
  refine ⟨rest u w,fun x => ?_⟩
  apply (roll (order p g.val.K g.val.j)).injective
  refine (split_view e (order p g.val.K g.val.j)
    (realize p n hd hr x) z).symm.trans ?_
  apply PiLp.ext
  intro y
  rw [split_pack,roll_apply,split_pack]
  let v : SlotBits p := Function.update u g.val (y ∘ (order p g.val.K g.val.j).symm)
  have hne : ∀ h, h ≠ g.val → v h = u h := fun _ hh => Function.update_of_ne hh _ _
  have ha : v g.val = y ∘ (order p g.val.K g.val.j).symm := Function.update_self _ _ _
  have hb : payload v g.val = y := by
    funext i
    simp only [payload,Function.comp_apply,ha,Equiv.symm_apply_apply]
  have hc : R (payload v) w = z :=
    (hR' _ (payload u) w (fun h _ hh => (payload_eq _ _ _).mpr (hne h hh))).trans hw.1
  have h : chart p n hd hr (pack f (rest u w) (y ∘ (order p g.val.K g.val.j).symm)) =
      pack e z y := by
    have he := chart_rows hd hr v w
    rw [hm v w,hf v u w (fun h _ => hne h),ha,hR (payload v) w,hc,hb] at he
    exact he
  rw [← h,realize_apply]

theorem split_entry (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    (f : Layout (InteractionLayerRoute.span p n r) (g.val.width p) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u z, rows p u z r = pack f (rest u z) (u g.val))
    (hf : ∀ u v z, (∀ h ∈ r, h ≠ g.val → u h = v h) → rest u z = rest v z)
    (z : Bits (entry p n hd g).t) :
    ∃ z' : Bits a, ∀ x : Space (InteractionLayerRoute.span p n r),
      split (view (entry p n hd g).e (order p g.val.K g.val.j)) (realize p n hd hr x) z =
      split f x z' := by
  obtain ⟨R,hR,hR'⟩ := entry_rest p n hd g
  exact split_entry_at hd hr g f rest hm hf (entry p n hd g).e R hR hR' z

def Hit (p n D : ℕ) (r : List Item) (g : Item)
    (x y : X → Space (InteractionLayerRoute.span p n r)) : Prop :=
  ∀ a (f : Layout (InteractionLayerRoute.span p n r) (g.width p) a)
    (rest : SlotBits p → Bits n → Bits a),
    (∀ u z, rows p u z r = pack f (rest u z) (u g)) →
    (∀ u v z, (∀ h ∈ r, h ≠ g → u h = v h) → rest u z = rest v z) →
    ∀ i z, idealStep p g.K g.j D (split f (x i) z) (split f (y i) z)

theorem hit_acts (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    {x y : X → Space (InteractionLayerRoute.span p n r)} (h : Hit p n D r g.val x y) :
    (entry p n hd g).acts D (fun i => realize p n hd hr (x i))
      (fun i => realize p n hd hr (y i)) := by
  intro i z
  obtain ⟨a,f,rest,hm,hf⟩ := InteractionLayerRoute.lens p n (hr.nodup_iff.mp hd) (hr.mem_iff.mp g.property)
  obtain ⟨w,hw⟩ := split_entry hd hr g f rest hm hf z
  change idealStep p g.val.K g.val.j D
    (split (view (entry p n hd g).e (order p g.val.K g.val.j)) (realize p n hd hr (x i)) z)
    (split (view (entry p n hd g).e (order p g.val.K g.val.j)) (realize p n hd hr (y i)) z)
  rw [hw,hw]
  exact h a f rest hm hf i w

theorem table_run (hd : l.Nodup) (hr : l.Perm r)
    (v : List Item → X → Space (InteractionLayerRoute.span p n r))
    (h : ∀ a g b, a ++ g :: b = l → Hit p n D r g (v a) (v (a++[g]))) :
    Runs D (tableJobs p n hd) (fun i => realize p n hd hr (v [] i))
      (fun i => realize p n hd hr (v l i)) := by
  suffices ∀ a (s : List {g // g ∈ l}), a ++ s.map Subtype.val = l →
      Runs D (s.map (entry p n hd)) (fun i => realize p n hd hr (v a i))
        (fun i => realize p n hd hr (v l i)) from this [] l.attach (by simp)
  intro a s
  induction s generalizing a with
  | nil =>
    intro he
    simp only [List.map_nil,List.append_nil] at he
    subst a
    exact Eq.refl _
  | cons g s ih =>
    intro he
    rw [List.map_cons] at he ⊢
    refine ⟨_,hit_acts hd hr g (h _ _ _ he),ih (a++[g.val]) ?_⟩
    simpa using he

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Pulse
section

/-! The full pulse block on the chosen scratch width. Error, slot costs,
device calls and the physical length refer to one and the same printed
gate list, including empty slots, clean padding and inverse gates. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (Job paddedProgram)
open QueryCapacity (requests)
variable {X : Type} {x y : X → Space n} {A t : ℕ} {ε : ℝ}

theorem padded_correct {p : ℕ} (hp : 0 < n+A) {s : List (Job n p)}
    (hr : Slot.correct A (Slot.program V N D A s) x y ε) :
    Slot.correct A (paddedProgram V N D A hp s) x y ε := by
  apply Slot.correct_of_forward
  intro i
  rw [Slot.paddedProgram_run]
  exact ⟨(hr i).1,(hr i).2.1⟩

theorem Installed.printed_requests (h : Installed V lib N M D G R δ)
    (hA : M*G ≤ A) (hd : 0 < d) (hD : d ≤ D) (hp : 0 < n+A)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (slotBits N) D (requests M sizes) x y) :
    ∃ s : List (Job n (slotBits N)), s.map Job.tag = requests M sizes ∧
      let u := paddedProgram V N D A hp s
      (∃ l, Trace V lib N M d D (max (n+A) (capBill M*(2+G))) (max 1 ((M:ℝ)/D)*G)
        ⟨n+A,u⟩ l) ∧
      u.length ≤ capBill M*(2+G*(1+R)) ∧
      Slot.correct A u x y (accuracy (slotBits N) M d D δ) := by
  obtain ⟨s,he,_,hw,hr⟩ := Slot.requests_error h hA hd hD hsz hj hs
  have hq := h.requests_suitable hd hD hj
  obtain ⟨⟨l,ht⟩,hl⟩ := h.padded_trace hA hd hD hp s (by rw [he]; exact hq)
  rw [he] at ht hl
  exact ⟨s,he,⟨l,ht.mono (max_le_max le_rfl (Nat.mul_le_mul_right _ hw)) le_rfl⟩,
    hl.trans (Nat.mul_le_mul_right _ hw),padded_correct hp hr⟩

theorem Installed.precise_requests (h : Installed V lib N M D G R δ)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (slotBits N) D (requests M sizes) x y) :
    ∃ hp : 0 < n+M*N^t, ∃ s : List (Job n (slotBits N)), s.map Job.tag = requests M sizes ∧
      let u := paddedProgram V N D (M*N^t) hp s
      let B := M*N^(t+5)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+5)) ⟨_,u⟩ l) ∧
      u.length ≤ B*(1+R) ∧
      Slot.correct (M*N^t) u x y
        (Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)) := by
  have hk := h.2.2.1 d hd hD
  have hN := (QueryPulseThreshold.base h.1).1
  have hM := hk.sites
  have hA : M*G ≤ M*N^t := Nat.mul_le_mul_left M hg
  have h₀ : 0 < N := by omega
  have hp : 0 < n+M*N^t := by positivity
  have hm' : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hm
  have he' : (d:ℝ) ≤ Real.exp (1*N) := by simpa using he
  have hc := (QueryPulseThreshold.digits h.1 hm').1
  have hb := padded_budget hN hc hg hn
  have hu : G ≤ N^(t+5) := hg.trans (Nat.pow_le_pow_right h₀ (by omega))
  have hcost : max 1 ((M:ℝ)/D)*G ≤ max 1 ((M:ℝ)/D)*(N:ℝ)^(t+5) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have hε := QueryPulseThreshold.precision h.1 hm' he' (hd.trans_le hD) h.2.1
  obtain ⟨s,hr,⟨l,ht⟩,_,hx⟩ := h.printed_requests hA hd hD hp hsz hj hs
  have hb' := ht.mono hb hcost
  exact ⟨hp,s,hr,⟨l,hb'⟩,hb'.length hk.prices,Slot.correct_mono hx hε⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Table
section

/-! Ordered table of real slots, with an independent spectator prefix.
The physical width follows by adding the width promises of the installed
circuits in their actual order. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (Job paddedProgram tableJobs orderedTable orderedNodup)
open QueryCapacity (requests)
variable {A t : ℕ} {js : List ℕ}

theorem tagged_permutation (M n p : ℕ) (hu : js.Nodup) :
    ((tableJobs p n (orderedNodup M hu)).map Job.tag).Perm
      (requests M js.toFinset) := by
  rw [Slot.tableJobs_tag,← InteractionLayerRoute.table_map]
  exact (Slot.ordered_perm M (List.toFinset_toList hu).symm).map InteractionLayerRoute.Slot.key

namespace Installed

theorem calls_width (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (s : List (ℕ × ℕ)) (hq : Suitable M d s) :
    (s.map fun u => Slot.width (slotBits N) u.1 u.2).sum ≤ work s*G := by
  induction s with
  | nil => simp [work]
  | cons u s ih =>
    obtain ⟨K,j⟩ := u
    obtain ⟨hk,hm,hj,hd⟩ := hq K j List.mem_cons_self
    have hv := h.2.2.2 K j hk hm hj (hd.trans hD)
    rw [List.map_cons,List.sum_cons,
      show work ((K,j)::s) = K + work s by simp [work],add_mul]
    exact Nat.add_le_add ((hv.fits hm).1.trans hv.1)
      (ih fun k j h' => hq k j (List.mem_cons_of_mem _ h'))

theorem table_terms (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d) (n : ℕ) :
    let m := Slot.span (slotBits N) n (orderedTable M js)
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    Suitable M d (s.map Job.tag) ∧ work (s.map Job.tag) ≤ capBill M ∧
      m ≤ capBill M*G+n := by
  have hp := tagged_permutation M n (slotBits N) hu
  have hs' : js.toFinset.card ≤ 2 := (List.toFinset_card_le js).trans hs
  have hq := h.requests_suitable hd hD (sizes:=js.toFinset)
    (fun j hj' => hj j (List.mem_toFinset.mp hj'))
  have ha : Suitable M d ((tableJobs (slotBits N) n (orderedNodup M hu)).map Job.tag) :=
    fun k j hk => hq k j (hp.mem_iff.mp hk)
  have hw : work ((tableJobs (slotBits N) n (orderedNodup M hu)).map Job.tag) ≤ capBill M :=
    (hp.map Prod.fst).sum_eq.trans_le (QueryCapacity.requests_bill M hs')
  refine ⟨ha,hw,?_⟩
  have hc := (h.calls_width hD _ ha).trans (Nat.mul_le_mul_right G hw)
  rw [Slot.tableJobs_tag,List.map_map] at hc
  rw [Slot.span_sum]
  exact Nat.add_le_add_right hc n

theorem table_trace (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d)
    (n : ℕ) (hA : M*G ≤ A)
    (hp : 0 < Slot.span (slotBits N) n (orderedTable M js)+A) :
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    let u := paddedProgram V N D A hp s
    let B := n+A+capBill M*(2+G)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*G) ⟨_,u⟩ l) ∧
      u.length ≤ capBill M*(2+G*(1+R)) := by
  obtain ⟨hq,hw,hm⟩ := h.table_terms hd hD hu hs hj n
  obtain ⟨⟨l,ht⟩,hl⟩ := h.padded_trace hA hd hD hp _ hq
  refine ⟨⟨l,ht.mono (max_le ?_ ?_) le_rfl⟩,hl.trans (Nat.mul_le_mul_right _ hw)⟩
  · rw [mul_add (capBill M)]
    omega
  · exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_add_left _ _)

theorem table_budget (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d)
    (hM : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t)
    (hp : 0 < Slot.span (slotBits N) n (orderedTable M js)+M*N^t) :
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    let u := paddedProgram V N D (M*N^t) hp s
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) ⟨_,u⟩ l) ∧
      u.length ≤ B*(1+R) := by
  have hN := (QueryPulseThreshold.base h.1).1
  have he : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hM
  have hb := padded_budget hN (QueryPulseThreshold.digits h.1 he).1 hg hn
  have hu' : G ≤ N^(t+6) := hg.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : n + M*N^t + capBill M*(2+G) ≤ M*N^(t+6) := by
    calc
      _ ≤ M*N^(t+5)*2 := by omega
      _ ≤ M*N^(t+5)*N := Nat.mul_le_mul_left _ (by omega)
      _ = M*N^(t+6) := by rw [mul_assoc,pow_succ N (t+5)]
  obtain ⟨⟨l,ht⟩,_⟩ := h.table_trace hd hD hu hs hj n (Nat.mul_le_mul_left M hg) hp
  have hh : max 1 ((M:ℝ)/D)*G ≤ max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
  have ht' := ht.mono hc hh
  exact ⟨⟨l,ht'⟩,ht'.length (h.2.2.1 d hd hD).prices⟩

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Grid
section

/-! The physical grid, including its two cancelling gates after every
slot and after every band. The sum of the capacities of all slots
in a single band is at most 4 M. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

def gridGates (M i : ℕ) := gridCopies M i*2 + 2

def gridLedger (M i : ℕ) := List.replicate (gridCopies M i) (bandK M i)

def gridCost (B M F : ℕ) := B + 1 + bandCount M * (4*M*2+2 + 4*M*F)

theorem tick_bill (w : ℕ) : Billed lib (tick w) 2 [] := by
  simpa only [tick_length] using (Billed.gates (lib:=lib) (tick w))

namespace Installed

theorem grid_slot (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B i r : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (gridSlot V N D B M F j i r) 2 [bandK M i] := by
  have hp := (h.2.2.1 d (hj.trans_le hd) hD).sites
  have ha := h.station_outer hf (bandK_pos hp i) (bandK_le M i) hj hd hD
    (gridAddr B M F i r) (grid_fits B M F i r)
  exact ha.seq (tick_bill _)

theorem grid_band (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B i : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (gridBand V N D B M F j i)
      (gridGates M i) (gridLedger M i) := by
  have hb := Outer.fixed (List.range (gridCopies M i)) (gridSlot V N D B M F j i)
    (fun r _ => h.grid_slot hf hj hd hD B i r)
  rw [List.length_range] at hb
  simpa only [List.append_nil,gridBand,gridLedger,gridGates] using hb.seq (tick_bill (gridWidth B M F))

theorem grid_outer (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (grid V N D B M F j)
      ((List.range (bandCount M)).map (gridGates M)).sum
      ((List.range (bandCount M)).flatMap (gridLedger M)) :=
  Outer.many _ _ _ _ (fun i _ => h.grid_band hf hj hd hD B i)

end Installed

theorem grid_ledger_le (M : ℕ) (s : List ℕ) :
    (s.flatMap (gridLedger M)).sum ≤ s.length*(4*M) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons,List.sum_append,List.length_cons,Nat.succ_mul,add_comm _ (4*M)]
    refine Nat.add_le_add ?_ ih
    rw [gridLedger,List.sum_replicate,smul_eq_mul]
    exact Nat.div_mul_le_self _ _

theorem grid_gates_le (M : ℕ) (s : List ℕ) :
    (s.map (gridGates M)).sum ≤ s.length*(4*M*2+2) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ (4*M*2+2)]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)) le_rfl) ih

theorem Installed.grid_trace (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B : ℕ) :
    (∃ l, Trace V lib N M d D (gridCost B M F) (max 1 ((M:ℝ)/D)*G)
      ⟨_,grid V N D B M F j⟩ l) ∧
    (grid V N D B M F j).length ≤ gridCost B M F * (1+R) := by
  refine h.outer_trace (hj.trans_le hd) hD (h.grid_outer hf hj hd hD B) ?_ ?_ le_rfl
  · rw [gridWidth,gridCost,mul_add (bandCount M)]
    omega
  · have h₁ := grid_gates_le M (List.range (bandCount M))
    have h₂ := grid_ledger_le M (List.range (bandCount M))
    rw [List.length_range] at h₁ h₂
    apply (Nat.add_le_add h₁ (Nat.mul_le_mul h₂ hf)).trans
    rw [gridCost,mul_add (bandCount M) (4*M*2+2) (4*M*F),← mul_assoc (bandCount M) (4*M)]
    omega

theorem grid_cost_bound {t : ℕ} (hN : 4 ≤ N) (hM : 0 < M)
    (hc : bandCount M ≤ N^2) : gridCost 0 M (N^t) ≤ M*N^(t+4) := by
  have hn : 0 < N := by omega
  have hF : 0 < N^t := by positivity
  have h₁ := Nat.le_mul_of_pos_right M hF
  have h₂ : 4*M*2+2 + 4*M*N^t ≤ 14*(M*N^t) := by
    rw [mul_assoc 4 M (N^t)]; omega
  have h₃ : 0 < N^2*(M*N^t) := by positivity
  have h₄ : 16 ≤ N^2 := Nat.pow_le_pow_left hN 2
  calc
    gridCost 0 M (N^t) ≤ 1 + N^2*(14*(M*N^t)) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul hc h₂)
    _ = 1 + 14*(N^2*(M*N^t)) := by ring
    _ ≤ 16*(N^2*(M*N^t)) := by omega
    _ ≤ N^2*(N^2*(M*N^t)) := Nat.mul_le_mul_right _ h₄
    _ = M*N^(t+4) := by rw [pow_add]; ring

theorem Installed.requested_grid {t : ℕ} (h : Installed V lib N M D G R δ)
    (hG : G ≤ N^t) (hM : (M:ℝ) ≤ Real.exp N) (hd : 0 < d) (hD : d ≤ D)
    (w a b : ℕ) :
    let v := requestedGrid V t (request N M d w D a b)
    (∃ l, Trace V lib N M d D (M*N^(t+4)) (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+4)) v l) ∧
      v.2.length ≤ M*N^(t+4)*(1+R) := by
  rw [requestedGrid_eq]
  have hN := (QueryPulseThreshold.base h.1).1
  have hc : bandCount M ≤ N^2 :=
    (QueryPulseThreshold.digits h.1 (show (M:ℝ) ≤ Real.exp (1*N) by simpa using hM)).1
  have hb := grid_cost_bound (t:=t) hN (h.2.2.1 d hd hD).sites hc
  have hp : G ≤ N^(t+4) := hG.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨⟨l,ht⟩,hl⟩ := h.grid_trace hG hd le_rfl hD 0
  refine ⟨⟨l,ht.mono hb (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
    hl.trans (Nat.mul_le_mul_right _ hb)⟩
  exact_mod_cast hp

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Ports
section

/-! # Flat input and output indices for the full stable sorting machine -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {a b i d w : ℕ} {X Y : DataBank}

def rowAddress (w i j : ℕ) := w*i+j
def firstPort (a b i j : ℕ) := rowAddress (a+b) i j
def secondPort (a b i j : ℕ) := rowAddress (a+b) i (a+j)
def firstFree (m a b : ℕ) := (a+b)*m

theorem rowAddress_lt {j : ℕ} (hi : i < m) (hj : j < w) : rowAddress w i j < w*m := by
  have he := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at he
  unfold rowAddress
  omega

theorem ports_ready (m a b : ℕ) :
    ReadyRows (firstFree m a b) a b m (firstPort a b) (secondPort a b) := by
  exact ⟨fun _ hi _ hj => rowAddress_lt hi (hj.trans_le (Nat.le_add_right _ _)),
    fun _ hi _ hj => rowAddress_lt hi (Nat.add_lt_add_left hj _)⟩

def outputPort (m w z : ℕ) (A : DataBank) (i : ℕ) :=
  if i < w*m then A (i/w) (i%w) else z

theorem outputPort_result {j : ℕ} (hi : i < m) (hj : j < w) (A : DataBank) (z : ℕ) :
    outputPort m w z A (rowAddress w i j) = A i j := by
  rw [outputPort,if_pos (rowAddress_lt hi hj),rowAddress,Nat.add_comm,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

theorem outputPort_safe (h : Available (n+t) m w X) (hz : 0 < t) :
    Results n (w*m) t (outputPort m w n X) := by
  intro i hi
  unfold outputPort
  split
  · rename_i hi'
    have hw : 0 < w := Nat.pos_of_ne_zero (by intro he; simp [he] at hi')
    exact h _ ((Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])) _ (Nat.mod_lt _ hw)
  · omega

def visible (m a b : ℕ) := (packedSize a b m+1)*m

def sortedRows (m a b : ℕ) :=
  stableRows (firstFree m a b) m a b (firstPort a b) (secondPort a b)
def sortedOutputs (m a b : ℕ) :=
  outputPort m (packedSize a b m+1) (firstFree m a b)
    (stableBank (firstFree m a b) m a b (firstPort a b) (secondPort a b))

theorem sortedRows_safe (m a b : ℕ) :
    Live (firstFree m a b) (stableCost m a b) (sortedRows m a b) :=
  stable_safe (ports_ready _ _ _)
theorem sortedOutputs_safe (m a b : ℕ) :
    Results (firstFree m a b) (visible m a b) (stableCost m a b) (sortedOutputs m a b) :=
  outputPort_safe (stable_before (ports_ready _ _ _)) (by unfold stableCost;omega)

def sortWidth (m a b : ℕ) := flatWidth (firstFree m a b) (visible m a b) (stableCost m a b)
def sortPhysical (m a b : ℕ) : Circuit (sortWidth m a b) :=
  emitFlat (sortedRows_safe m a b) (sortedOutputs_safe m a b)

theorem physical_sort_cost (m a b : ℕ) :
    visible m a b+1 ≤ (sortPhysical m a b).length ∧
    (sortPhysical m a b).length ≤ 12*stableCost m a b+(visible m a b+1) :=
  flat_cost _ _

theorem physical_sort_bound (hm : 1 < m) (a b : ℕ) :
    let w := packedSize a b m+1
    (sortPhysical m a b).length ≤ 25 + m * (w+24*(1+11*w)*SmallValid.bits m^2) := by
  intro w
  have h := (physical_sort_cost m a b).2
  unfold stableCost at h
  apply h.trans
  have h' := sort_limit hm w
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.add_le_add_left h' 2)) _).trans_eq ?_
  change 12*(2+m*(2*(1+11*w)*SmallValid.bits m^2))+(w*m+1) = _
  ring

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Segment
section

/-! A contiguous sublist of the actual jobs. The address function
uses only widths of smaller dyadic buckets and of earlier alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
section
variable {l x y : List Site} {M j : ℕ}

structure Segment (l : List Site) (M j : ℕ) where
  left : List Site
  right : List Site
  positive : 0 < M
  split : l = left ++ perAlphabet M j ++ right

namespace Segment

def member (S : Segment l M j) (i r : ℕ) : {g // g ∈ l} :=
  ⟨spot M j i r, spot_occurs S.positive S.split i r⟩

def sites (S : Segment l M j) :=
  (List.range (bandCount M)).flatMap (fun i => (List.range (gridCopies M i)).map (S.member i))

theorem sites_val (S : Segment l M j) :
    S.sites.map Subtype.val = perAlphabet M j := by
  rw [sites,List.map_flatMap,perAlphabet_eq]
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  have h : r < gridCopies M i := List.mem_range.mp hr
  simp only [Function.comp_apply,member,spot,ixCopy,min_eq_left (by omega : r ≤ gridCopies M i - 1)]

def get (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i r : ℕ) :=
  entry p n hl (S.member i r)

def one (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i : ℕ) :=
  (List.range (gridCopies M i)).map (S.get p n hl i)

def all (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :=
  S.sites.map (entry p n hl)

theorem all_eq (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :
    S.all p n hl = (List.range (bandCount M)).flatMap (S.one p n hl) := by
  simp only [all,sites,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

theorem one_pos (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i : ℕ) :
    0 < (S.one p n hl i).length := by
  rw [one,List.length_map,List.length_range]
  exact gridCopies_pos S.positive _

theorem all_pos (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :
    0 < (S.all p n hl).length := by
  rw [all_eq]
  cases h : bandCount M with
  | zero => have := bandCount_pos M; omega
  | succ i =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    have := S.one_pos p n hl i
    omega

theorem get_active (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i r : ℕ)
    (z : Fin (width p (bandK M i) j)) :
    ((S.get p n hl i r).e (.inl z)).val =
      footprint p S.left + beforeCopy p M j i r + z.val := by
  refine (entry_active p n hl (S.member i r) z).trans ?_
  rw [span_sum,Nat.add_zero]
  exact congrArg (· + z.val) (spot_offset p S.positive hl S.split i r)

end Segment
end

/-- A lift with an explicitly computable displacement. The spectator
coordinates are unrestricted. -/
structure JobMap (n p m : ℕ) where
  shift : ℕ
  send : Job n p → Job m p
  capacity : ∀ u, (send u).K = u.K
  alphabet : ∀ u, (send u).j = u.j
  active : ∀ u (z : Fin (width p (send u).K (send u).j)), ∃ i : Fin (width p u.K u.j), i.val = z.val ∧ ((send u).e (.inl z)).val = shift + (u.e (.inl i)).val

def JobMap.same (n p : ℕ) : JobMap n p n :=
  ⟨0,id,fun _ => rfl,fun _ => rfl,fun _ z => ⟨z,rfl,(Nat.zero_add _).symm⟩⟩

section
variable {l : ℕ → List Site} {n p N D A M j i m : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem Segment.one_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hp : Fast p) (ha : Fast A) (hm : Fast M) (hj : Fast j) (hi : Fast i)
    (S : ∀ q, Segment (l q) (M q) (j q)) (hl : ∀ q, (l q).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (l q)) (p q) (m q)) (hn : Fast m)
    (ht : Fast (fun q => (L q).shift))
    (hs : Fast (fun q => footprint (p q) (S q).left))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun q => m q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q)
        (((S q).one (p q) (n q) (hl q) (i q)).map (L q).send)) := by
  let u := fun q r => (L q).send ((S q).get (p q) (n q) (hl q) (i q) r)
  have hq := TMPair.unpair.fst
  have hz := fast_id (α:=ℕ × ℕ)
  have hf := hq.comp hz.fst
  have hf' := beforeCopy_fast (hp.comp hf) (hm.comp hf) (hj.comp hf) (hi.comp hf)
    (TMPair.unpair.snd.comp hz.fst)
  let hu : Addressed u := {
    addr := fun q z => (L q.unpair.1).shift + (footprint (p q.unpair.1) (S q.unpair.1).left +
      beforeCopy (p q.unpair.1) (M q.unpair.1) (j q.unpair.1) (i q.unpair.1) q.unpair.2 + z)
    capacity := by
      simp only [numbered,u,JobMap.capacity]
      exact (bandK_fast hm hi).comp hq
    alphabet := by
      simp only [numbered,u,JobMap.alphabet]
      exact hj.comp hq
    fast := nplus (ht.comp hf) (nplus (nplus (hs.comp hf) hf') hz.snd)
    valid := by
      intro q z
      obtain ⟨y,hy,he⟩ := (L q.unpair.1).active
        ((S q.unpair.1).get (p q.unpair.1) (n q.unpair.1) (hl q.unpair.1) (i q.unpair.1) q.unpair.2) z
      have hx := (S q.unpair.1).get_active (p q.unpair.1) (n q.unpair.1)
        (hl q.unpair.1) (i q.unpair.1) q.unpair.2 y
      exact he.trans (congrArg ((L q.unpair.1).shift + ·)
        (hx.trans (congrArg (fun a => footprint (p q.unpair.1) (S q.unpair.1).left +
          beforeCopy (p q.unpair.1) (M q.unpair.1) (j q.unpair.1)
            (i q.unpair.1) q.unpair.2 + a) hy)))
  }
  simpa only [one,List.map_map,Function.comp_def,jobs,u] using hu.uniform hv hN hD hn hp ha h (gridCopies_fast hm hi)

theorem Segment.all_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hp : Fast p) (ha : Fast A) (hm : Fast M) (hj : Fast j)
    (S : ∀ q, Segment (l q) (M q) (j q)) (hl : ∀ q, (l q).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (l q)) (p q) (m q)) (hn : Fast m)
    (ht : Fast (fun q => (L q).shift))
    (hs : Fast (fun q => footprint (p q) (S q).left))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun q => m q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q)
        (((S q).all (p q) (n q) (hl q)).map (L q).send)) := by
  let f := fun q i => paddedProgram V (N q) (D q) (A q) (h q)
    (((S q).one (p q) (n q) (hl q) i).map (L q).send)
  let count := fun q => bandCount (M q)
  have he (q : ℕ) : paddedProgram V (N q) (D q) (A q) (h q)
      (((S q).all (p q) (n q) (hl q)).map (L q).send) = rows f count q := by
    simp only [all_eq,rows,count,f,paddedProgram,List.map_flatMap,List.flatMap_assoc]
  have hf (q i : ℕ) : 1 ≤ (f q i).length := by
    have ht := (S q).one_pos (p q) (n q) (hl q) i
    unfold f
    rw [paddedProgram_length,List.length_map]
    omega

  have hq := TMPair.unpair.fst
  have hu := one_uniform (n:=fun q : ℕ => n q.unpair.1) hv (hN.comp hq) (hD.comp hq)
    (hp.comp hq) (ha.comp hq) (hm.comp hq) (hj.comp hq) TMPair.unpair.snd
    (fun q => S q.unpair.1) (fun q => hl q.unpair.1) (fun q => L q.unpair.1) (hn.comp hq) (ht.comp hq)
    (hs.comp hq) (fun q => h q.unpair.1)
  have ht := uniform_range f (nplus hn ha) (bandCount_fast hm)
    (fun q => tabulate_length (f q) (hf q) _) hu
  exact (congrArg (Uniform parameters (fun q => m q+A q))
    (funext he)).mpr ht

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Path
section

/-! Serial composition of aligned routing, addressed query batches and
truncation of the digital pulse tables. Errors in a shared query are
charged once for the entire normalized vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical QueryCapacity InteractionLayerShare
open InteractionLayerNext (Installed slotBits)
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank reach_norm)
variable {V : ℕ → Σ n, Circuit n} {n m N D M d G R g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem path (h : Path (slotBits N) D M d X u v g W ε) (hV : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid (book V N M d D G) (collect a u) (collect a v) (g + W*G) (W*G) (cap M G)
      (ε + W*(δ + roundoff (slotBits N) M d D)) := by
  induction h with
  | wire hw =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (collect_reach a hw).close
  | query hs hq =>
    rw [zero_add,zero_add]
    have ht := (hV.2.2.1 d hd hD).tolerance
    exact (schedule hV hD hs (collect_schedule a (fun q hq => (hs q.1 q.2 hq).2.2.1) hq) hx).mono le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le _ hs))
        (by unfold roundoff; positivity))
  | loss he _ hu =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (Close.of_norm fun i => (sq_le_sq₀ (norm_nonneg _) he).mp
      ((collect_dist a _ _ i).trans_le (hu a hx i)))
  | trans h₁ _ ih₁ ih₂ =>
    have ht := (ih₁ hx).trans (ih₂ (fun i => (collect_mono a h₁.contract i).trans (hx i)))
    exact ht.mono (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
      (le_of_eq (by push_cast; ring))
  | mono _ hg hw he ih =>
    have ht := (hV.2.2.1 d hd hD).tolerance
    have hf := Nat.mul_le_mul_right G hw
    exact (ih hx).mono (Nat.add_le_add hg hf) hf le_rfl
      (add_le_add he (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
        (by unfold roundoff; positivity)))

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Slot Cut
section

/-! Bisection in the actual order of the capacity blocks. The sum over
    dynamic keys and all unused entries remains inside each job's fiber. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate QueryCutLevelRows
open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup table_mem split_sum)
open InteractionLayerEvolve (sweepFrame sweep_fibers cutFrame cutWidth cut_bound cut_mixture
  sweep_start sweep_end phase_stable fiber prior clocks Mixture fiberFrame)
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d w : ℕ} {X : Type} {l : List Item}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}
  (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hr : Cuts rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

theorem cut_basis (hd : l.Nodup) (ho : l.Perm (table M sizes))
    (s : Bool → ℝ) (z : Bits n) (v : QueryCapacityPack.Sector (Sites M) d) :
    realize p (cutWidth n M d) hd ho (cutFrame p s e rs m sizes z v) =
      ∑ x, v x • ket (rows₀ p (payload (InteractionLayerEvolve.cutBits p s e Prod.fst rs m
        (encode e rs m (x ∘ e)) x)) (InteractionLayerEvolve.cutTag e (encode e rs m (x ∘ e)) x z) l) := by
  simp only [cutFrame,InteractionLayerEvolve.cutRow,map_sum,map_smul,realize_rows]

include hl hr hsize hw ht in
theorem cut_hit {a : List Item} {g : Item} (hg : g ∈ table M sizes) (hn : g ∉ a) :
    let y (P : List Item) (x : X) :=
      sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Hit p (cutWidth n M d) D (table M sizes) g (y a) (y (a ++ [g])) := by
  intro y h f rest hp hr' x k
  obtain ⟨_,_,_,hm,hb⟩ := hr.2.2
  have hs := QueryKey.of_batch hm hb
  have hj : ∀ q ∈ table M sizes, 0 < q.j := fun q hq => hsize _ (table_mem.mp hq).2.1
  dsimp only [y]
  rw [sweep_fibers,sweep_fibers,split_sum,split_sum]
  refine Mixture.ideal (s:=clocks (τ x)) (fun b => ?_) (Mixture.sum ?_)
  · cases b <;> simpa [clocks] using ht x
  intro z
  by_cases hh : ∃ v, fiber e rs m z v
  · obtain ⟨v,hv⟩ := hh
    have hz : ∀ i, QueryScan.len z i ≤ M := by
      rw [← show encode e rs m (v ∘ e) = z from hv]
      exact cut_bound e hl hs hr.1 v
    exact cut_mixture p (tag x) f rest hp hr' hj hz hl hs hr.1 (hj g hg) hn v (τ x) hw (u x) k
  · let _ : IsEmpty {v // fiber e rs m z v} := ⟨fun v => hh ⟨v.val,v.property⟩⟩
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,?_,?_⟩ <;>
      simp [fiberFrame,PiLp.zero_apply]

include hl hr hsize hj hw ht

theorem cuts (ho : l.Perm (table M sizes)) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x) (QueryFlow.embed e _ (u x))))
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by
  intro hd enc
  obtain ⟨_,_,_,hm,hb⟩ := hr.2.2
  have hs := QueryKey.of_batch hm hb
  let v (a : List Item) (x : X) :=
    sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) a
  have he : Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (v [] x)) (fun x => enc (v l x)) := by
    refine table_run hd ho v ?_
    intro a g b h
    have hg : g ∈ table M sizes := ho.mem_iff.mp (by
      rw [← h]
      exact List.mem_append_right _ List.mem_cons_self)
    have hn : g ∉ a := by
      intro ha
      have ht' : (a ++ g :: b).Nodup := h.symm ▸ hd
      exact (List.nodup_append.mp ht').2.2 g ha g List.mem_cons_self rfl
    exact cut_hit p e hl hr hsize hw τ ht tag u hg hn
  have hend (x : X) : v l x = v (table M sizes) x := by
    have hprior (z) : prior e rs m z l = prior e rs m z (table M sizes) := by
      ext i
      simp only [prior,ho.mem_iff]
    simp only [v,sweepFrame,hprior]
  simp_rw [hend] at he
  simp only [v,sweep_start,sweep_end _ _ _ e hl hs hr.1 hj] at he
  exact he

theorem middle (ho : l.Perm (table M sizes)) (i : Fin 3) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    let v (x : X) := rotation (field rs) (-QuerySegments.sample i) (QueryFlow.embed e _ (u x))
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (-τ x)) e rs m sizes (tag x) (v x)))
      (fun x => enc (cutFrame p (clocks (-τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (-τ x) (v x)))) := by
  choose v hv using fun x => phase_stable hr (-QuerySegments.sample i) (u x)
  dsimp only
  simp_rw [hv]
  exact cuts p e hl hr hsize hj hw (fun x => -τ x) (fun x => by simpa using ht x) tag v ho

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Turn
section

/-! Rotation banks in execution order. Every branch may choose its own
    partition and clock while using the same physical gate list. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (Pulse zone)
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rects chosen rotStep rota partial_run rotation_run)
open InteractionLayerRoute (table table_nodup table_mem rotating total)
open InteractionLayerShare (guarded rotation_at)
open QuerySegmentsLayer (Full)

variable {M d : ℕ} {l : List Item} {X : Type}

theorem payload_at (u : InteractionLayerRoute.SlotBits p) (g : Item)
    (z : Controls p g.K × Tableaux.Word (g.K+g.K) g.j) (h : u g = BitCircuit.code z) :
    payload u g = code₀ z := by
  rw [payload,h,order_code]

theorem turn_basis (hd : l.Nodup) (hr : l.Perm (table M {d}))
    {q : ℕ} (e : Fin (2*M) ≃ Sites M) (P Q : Fin q → Finset (Sites M))
    (τ : ℝ) (blank : Fin d) (tag : Bits n) (v : Full M d) :
    realize p n hd hr (rotating p τ e P Q blank tag v) =
      ∑ x, v x • ket (rows₀ p (payload (InteractionLayerRoute.fullBits p (fun _ => τ)
        (InteractionLayerEvolve.rotationKey e P Q) e blank (fun _ => false) x)) tag l) := by
  simp only [rotating,InteractionLayerRoute.fullFrame,map_sum,map_smul,realize_rows]

theorem turns (p : ℕ) (hr : l.Perm (table M {d})) (e : X → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1) (hD : 0 < D)
    {q w : X → ℕ} {c : X → Bool} {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X → Bits n)
    (v : X → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) :
    let hd := hr.symm.nodup (table_nodup M {d})
    let enc := realize p n hd hr
    Runs D (tableJobs p n hd)
      (fun x => enc (rotating p (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (fun x => enc (rotating p (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by
  intro hd enc
  let out (a : List Item) (x : X) :=
    rotating p (τ x) (e x) (P x) (Q x) blank (tag x) (rota (e x) (P x) (Q x) D (τ x) (v x) a)
  have hletter (g : Item) (hg : g ∈ table M {d}) : g.j = d :=
    Finset.mem_singleton.mp (table_mem.mp hg).2.1
  have hend (x : X) : rota (e x) (P x) (Q x) D (τ x) (v x) l =
      total (P x) (Q x) d D (τ x) (v x) := by
    have hchoose : chosen (e x) (P x) (Q x) l = chosen (e x) (P x) (Q x) (table M {d}) := by
      ext i
      simp only [chosen,hr.mem_iff]
    refine Eq.trans ?_ (rotation_run (h x) (he x) (e x) blank D (τ x) (v x))
    rw [partial_run (h x) (he x) _ _ _ _ hd (fun g hg => hletter g (hr.mem_iff.mp hg)),
      partial_run (h x) (he x) _ _ _ _ (table_nodup M {d}) hletter,hchoose]

  simp_rw [← hend]
  refine table_run hd hr out ?_
  intro a g b ha
  have hg : g ∈ table M {d} := hr.mem_iff.mp (by
    rw [← ha]
    exact List.mem_append_right _ List.mem_cons_self)
  have hn : a.Nodup := (List.nodup_append.mp (show (a ++ g::b).Nodup by rwa [ha])).1
  have hj (k : Item) (hk : k ∈ a) : k.j = d := hletter k (hr.mem_iff.mp (by
    rw [← ha]
    exact List.mem_append.mpr (Or.inl hk)))
  rcases g with ⟨K,j,i⟩
  have hj' : j = d := hletter _ hg
  subst j
  let g : Item := ⟨K,d,i⟩
  intro t f rest hm hf x k
  have hp : rota (e x) (P x) (Q x) D (τ x) (v x) (a++[g]) =
      rotStep (e x) (P x) (Q x) g D (τ x) (rota (e x) (P x) (Q x) D (τ x) (v x) a) := by
    rw [rota,List.foldl_append]
    rfl
  have hpartial := partial_run (h x) (he x) (e x) D (τ x) (v x) hn hj
  simp only [g] at hp
  simp only [out,hp,hpartial]
  exact rotation_at f rest hm hf (e x) blank (τ x) (ht x) hD (h x) (he x) (hw x) (tag x)
    _ (hv x (chosen (e x) (P x) (Q x) a)) k

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Table Error
section

/-! End-to-end bounds for the gate list in execution order. The padded
    program is precisely the one used by the uniform printer. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (requests)
open InteractionLayerRoute (table table_map)
open InteractionLayerShare (Positive collect)
open SmallCycleControl (registers)
variable {M N d R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {sizes : Finset ℕ} {l : List Item}

theorem table_permutation (p n : ℕ) (hl : l.Nodup) (hr : l.Perm (table M sizes)) :
    ((tableJobs p n hl).map Job.tag).Perm (requests M sizes) := by
  rw [tableJobs_tag,← table_map]
  exact hr.map InteractionLayerRoute.Slot.key

theorem permuted_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) :
    correct A (program V N D A s) x y (accuracy (bits N) M d D δ) := by
  have hq : Suitable M d (s.map Job.tag) :=
    fun K j hk => (h.requests_suitable hd hD hj) K j (hp.mem_iff.mp hk)
  have hδ := (h.2.2.1 d hd hD).tolerance
  have hc := count_le _ hq
  rw [List.length_map] at hc
  have hw : work (s.map Job.tag) ≤ capBill M :=
    (hp.map Prod.fst).sum_eq.trans_le (QueryCapacity.requests_bill M hsz)
  exact correct_mono (program_error h hA hd hD hq hs)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hw)) (by unfold roundoff; positivity))

theorem table_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y) :
    correct A (program V N D A (tableJobs (bits N) n hl)) x y (accuracy (bits N) M d D δ) :=
  permuted_error h hA hd hD hsz hj (table_permutation _ _ hl hr) hs

def delivered (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G R A : ℕ)
    (δ : ℝ) (c : Circuit (n+A)) (x y : X → Space n) : Prop :=
  (∃ b, Trace V lib N M d D (max (n+A) (capBill M*(2+G))) (max 1 ((M:ℝ)/D)*G) ⟨n+A,c⟩ b) ∧
  c.length ≤ capBill M*(2+G*(1+R)) ∧
  correct A c x y (accuracy (bits N) M d D δ)

theorem padded_permuted (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) (hw : 0 < n+A) :
    delivered V lib N M d D G R A δ (paddedProgram V N D A hw s) x y := by
  have hq : Suitable M d (s.map Job.tag) :=
    fun K j hk => (h.requests_suitable hd hD hj) K j (hp.mem_iff.mp hk)
  have hb : work (s.map Job.tag) ≤ capBill M :=
    (hp.map Prod.fst).sum_eq.trans_le (QueryCapacity.requests_bill M hsz)
  obtain ⟨⟨b,ht⟩,hc⟩ := h.padded_trace hA hd hD hw s hq
  exact ⟨⟨b,ht.mono (max_le_max le_rfl (Nat.mul_le_mul_right _ hb)) le_rfl⟩,
    hc.trans (Nat.mul_le_mul_right _ hb),padded_correct hw (permuted_error h hA hd hD hsz hj hp hs)⟩

theorem padded_table_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y) (hw : 0 < span (bits N) n l+A) :
    delivered V lib N M d D G R A δ
      (paddedProgram V N D A hw (tableJobs (bits N) n hl)) x y :=
  padded_permuted h hA hd hD hsz hj (table_permutation _ _ hl hr) hs hw

theorem padded_shared_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X × Positive M → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y)
    (hw : 0 < registers M+span (bits N) n l+A) (a : X → ℂ) :
    delivered V lib N M d D G R A δ
      (paddedProgram V N D A hw ((tableJobs (bits N) n hl).map (Job.shift (registers M))))
      (collect a x) (collect a y) := by
  have hp := table_permutation (bits N) n hl hr
  refine padded_permuted h hA hd hD hsz hj
    (s:=(tableJobs (bits N) n hl).map (Job.shift (registers M))) ?_ ?_ hw
  · rw [shift_tags]
    exact hp
  · apply hs.shared a
    intro u hu
    have hm : (u.K,u.j) ∈ requests M sizes := hp.mem_iff.mp (List.mem_map_of_mem (f:=Job.tag) hu)
    exact (hj _ (QueryCapacity.requests_mem hm).2).1

end FourierSchur.InteractionLayerNext.Slot

end
end
