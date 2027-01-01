import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.RowOperations.RowCutBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

-- Interaction Layer Ledger Chosen
section

/-! Exact row witnesses for the turn and cut portions of the narrow path. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QueryNarrow
open QueryCapacity QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites TransportLevel
open QuerySegmentsRotation (source)
open QuerySegmentsLayer QuerySegmentsRows

variable {k d w L p r : ℕ} {D C A h : ℝ}

def turnAt (D : ℝ) (d : ℕ) (z : QueryCapacity.Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k) :
    Stage k d :=
  turn z.b (axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl z.A z.B)

def Chosen (D : ℝ) (s : Stage k d) : Prop :=
  (∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k,
    z.Valid (zone k z.b) ∧ s = turnAt D d z hl ∧
    ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (zone k z.b) Prod.fst (D:ℂ)⁻¹ ((turnAt D d z hl).H j)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧
    ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, QuerySegmentsAncestry.Timed (tree k) (Nat.clog 2 d) i xs

theorem Chosen.allowed {s : Stage k d} (h : Chosen D s) : Allowed D s := by
  rcases h with ⟨z,_,hl,_,rfl,hr⟩|⟨xs,rfl,hc,_⟩
  · exact .inl ⟨_,_,rfl,hr⟩
  · exact .inr ⟨_,rfl,hc⟩

theorem rotate (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (QueryCapacity.Row (Sites k)))
    (hZ : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧
      (∀ s ∈ ss, Chosen D s ∧ IsTurn s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ} {ls : List (List (O k d))},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls →
        ∃ Ws, List.Forall₂ (fun s W => Works w L p r A C s W ∧ Keeps w W) ss Ws ∧
          Ws.reverse.prod = ls.flatten.reverse.prod := by
  induction rs with
  | nil =>
    refine ⟨[],rfl,by simp,?_⟩
    intro h w L p r A C ls _ _ hl
    cases hl
    exact ⟨[],.nil,rfl⟩
  | cons z rs ih =>
    obtain ⟨hn,h₁,h₂,h₃⟩ := hr z (by simp)
    obtain ⟨H,hEq,_,hR,hH⟩ := rotateArm hk hd hD z.b hn h₁ h₂ h₃
    obtain ⟨ss,he,ha,hb⟩ := ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine ⟨turn (k := k) (d := d) z.b H :: ss,by simp [he],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · subst H
        exact ⟨.inl ⟨z,hZ _ (by simp),hn,⟨h₁,h₂,h₃⟩,he,hR⟩,⟨_,_,he⟩⟩
      · exact ha s he
    intro h w L p r A C ls hx hc hl
    cases hl with
    | @cons _ fs _ ls hf hl =>
      obtain ⟨Ws,hw,he⟩ := hb hx hc hl
      refine ⟨fs.reverse.prod :: Ws,.cons ⟨⟨hf.2.2.2.2.1,hH hx hc.1 hf.2.2⟩,
        rotation_keeps hD hn h₁ h₂ h₃ hf.2.2⟩ hw,?_⟩
      simp [he]

end FourierSchur.InteractionLayerLedger.Comb
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_timed (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ xs ∈ rows, ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Timed (tree k) (Nat.clog 2 d) i xs) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,heqr,heqs,hv,ha,he,ht,hn,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := (schedule_timed Prod.fst (canonical d) (TwoGroupsCoherent.tree d).1
    (TwoGroupsCoherent.tree d).2.1 hv ha (Nat.clog 2 k+2) ht).rows
  rw [hu] at hx
  obtain ⟨rows,hlev,hrows⟩ := hx
  simp only [Nat.zero_add,(TwoGroupsCoherent.tree d).2.2] at hlev
  have hlen : rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d := by
    obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  refine ⟨rs,rows,heqr,hn,hr,hlen,?_,chronological (k := Nat.clog 2 d) hv (fun i hi => (hlev i hi).2),?_,?_⟩
  · intro row hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
    have hd : 0 < Nat.clog 2 d := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hlen
      omega)
    exact ⟨_,(Nat.mod_lt i hd).le,(hlev i hi).1⟩
  · intro xs hxs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hxs
    refine ⟨i,hi.trans_eq hlen,?_⟩
    rw [← heqs]
    exact hlev i hi
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Route Schedule
section

/-! Rectangular schedules with a separate physical slot per occurrence.
The coefficient function is unrestricted. A pulse can therefore act on
states entangled with all other slots, the retained registers and a
reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical QueryCapacity
open CountVacuum (tensor at_pack)
open GridFlagAux (turn pack_turn)
variable {n m p D M r b : ℕ} {X I : Type} [Fintype I]

structure Slot where
  K : ℕ
  j : ℕ
  index : ℕ
  deriving DecidableEq

def Slot.key (g : Slot) := (g.K,g.j)
abbrev Slot.Data (g : Slot) := Packet g.K g.j
abbrev Slot.width (p : ℕ) (g : Slot) := wiresCount p g.K g.j

def table (M : ℕ) (sizes : Finset ℕ) : List Slot :=
  sizes.toList.flatMap fun j => (buckets M).toList.flatMap fun K =>
    (List.range (4*M/K)).map fun i => ⟨K,j,i⟩

theorem table_map (M : ℕ) (sizes : Finset ℕ) :
    (table M sizes).map Slot.key = requests M sizes := by
  simp only [table,requests,List.map_flatMap,List.map_map,Function.comp_def,Slot.key,
    List.map_const',List.length_range]

theorem table_mem {sizes : Finset ℕ} {g : Slot} :
    g ∈ table M sizes ↔ g.K ∈ buckets M ∧ g.j ∈ sizes ∧ g.index < 4*M/g.K := by
  rcases g with ⟨K,j,i⟩
  simp [table]
  tauto

def span (p n : ℕ) : List Slot → ℕ
  | [] => n
  | g::l => g.width p + span p n l

def frame (p : ℕ) (u : ∀ g : Slot, Space (g.width p)) (z : Space n) :
    (l : List Slot) → Space (span p n l)
  | [] => z
  | g::l => tensor (u g) (frame p u z l)

abbrev BankData (I : Type) := ∀ g : Slot, I → g.Data

def start (p : ℕ) (s : Bool → ℝ) (u : BankData I) (z : I → Space n)
    (l : List Slot) (i : I) := frame p (fun g => (u g i).before p s) (z i) l
def finish (p D : ℕ) (s : Bool → ℝ) (u : BankData I) (z : I → Space n)
    (l : List Slot) (i : I) := frame p (fun g => (u g i).after p D s) (z i) l

theorem head_split (x : Space m) (y : Space n) (z : Bits n) :
    split (flat m n) (tensor x y) z = y z • x := by
  apply PiLp.ext
  intro i
  rw [split_pack,at_pack,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem tail_split (x : Space m) (y : Space n) (z : Bits m) :
    split (turn (flat m n)) (tensor x y) z = x z • y := by
  apply PiLp.ext
  intro i
  rw [split_pack,pack_turn,at_pack,PiLp.smul_apply,smul_eq_mul]

theorem restore (x : Space (m+n)) :
    SchurControl.store (id : Bits m → Bits m) (fun z => split (turn (flat m n)) x z) = x := by
  apply (split (turn (flat m n))).injective
  apply PiLp.ext
  intro z
  rw [InteractionLayerShare.channel]
  simp

theorem tail_schedule {l : List (ℕ × ℕ)} {x y : X → Space (m+n)}
    (h : Schedule p D l (fun z : X × Bits m => split (turn (flat m n)) (x z.1) z.2)
      (fun z : X × Bits m => split (turn (flat m n)) (y z.1) z.2)) :
    Schedule p D l x y := by
  have e := InteractionLayerShare.schedule (τ:=(id : Bits m → Bits m))
    (x:=fun i z => split (turn (flat m n)) (x i) z)
    (y:=fun i z => split (turn (flat m n)) (y i) z) Function.injective_id h
  simpa only [restore] using e

theorem linear_head (x : I → Space m) (y : I → Space n) (a : I → ℂ) (k : Bits n) :
    split (flat m n) (∑ i, a i • tensor (x i) (y i)) k = ∑ i, (a i * y i k) • x i := by
  rw [map_sum]
  simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,head_split,smul_smul]

theorem linear_tail (x : I → Space m) (y : I → Space n) (a : I → ℂ) (k : Bits m) :
    split (turn (flat m n)) (∑ i, a i • tensor (x i) (y i)) k = ∑ i, (a i * x i k) • y i := by
  rw [map_sum]
  simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,tail_split,smul_smul]

theorem simultaneous (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (l : List Slot) (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ l, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    Schedule p D (l.map Slot.key)
      (fun x => ∑ i, a x i • start p s u z l i)
      (fun x => ∑ i, a x i • finish p D s u z l i) := by
  induction l generalizing X with
  | nil => simp only [List.map_nil,Schedule,start,finish,frame]
  | cons g l ih =>
    let y (x : X) := ∑ i, a x i • tensor ((u g i).after p D s) (start p s u z l i)
    refine ⟨y,⟨span p n l,flat (g.width p) (span p n l),?_⟩,?_⟩
    · intro x k
      change idealStep p g.K g.j D
        (split (flat (g.width p) (span p n l))
          (∑ i, a x i • tensor ((u g i).before p s) (start p s u z l i)) k)
        (split (flat (g.width p) (span p n l))
          (∑ i, a x i • tensor ((u g i).after p D s) (start p s u z l i)) k)
      rw [linear_head,linear_head]
      exact Packet.ideal p s hs (u g) (hu g List.mem_cons_self)
        (fun i => a x i * start p s u z l i k)
    · apply tail_schedule (m:=g.width p) (n:=span p n l)
      change Schedule p D (l.map Slot.key)
        (fun h : X × Bits (g.width p) => split (turn (flat (g.width p) (span p n l)))
          (∑ i, a h.1 i • tensor ((u g i).after p D s) (start p s u z l i)) h.2)
        (fun h : X × Bits (g.width p) => split (turn (flat (g.width p) (span p n l)))
          (∑ i, a h.1 i • tensor ((u g i).after p D s) (finish p D s u z l i)) h.2)
      simp only [linear_tail]
      exact ih (fun h hh => hu h (List.mem_cons_of_mem _ hh))
        (fun x : X × Bits (g.width p) => fun i => a x.1 i * (u g i).after p D s x.2)

theorem scheduled {sizes : Finset ℕ} (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ table M sizes, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    Schedule p D (requests M sizes)
      (fun x => ∑ i, a x i • start p s u z (table M sizes) i)
      (fun x => ∑ i, a x i • finish p D s u z (table M sizes) i) := by
  rw [← table_map]
  exact simultaneous p s hs _ u z hu a

theorem bank_layout {sizes : Finset ℕ} (p b : ℕ) (s : Bool → ℝ) (hs : ∀ c, |s c| ≤ 1)
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ table M sizes, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    QuerySegmentsBank.Layout p M r D b (0+BitCircuit.width (Raw (2*M) b))
      (fun x => ∑ i, a x i • start p s u z (table M sizes) i)
      (fun x => ∑ i, a x i • finish p D s u z (table M sizes) i) :=
  InteractionLayerLayout.of_schedule hc hj (Reach.refl _) (Reach.refl _) (scheduled p s hs u z hu a)

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Arms
section

/-! Stable scan fibers are exactly the active physical arms. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset
open QueryScan (Input len)
open QueryPhysical (left right)
open QueryCapacityPack (Sector)
variable {S : Type} [DecidableEq S] {M K w p d j : ℕ}
  {z : Input (2*M) w} {i : Fin (2*M)}
  {e : Fin (2*M) ≃ S} {α : Fin j ↪ Fin d} {x : S → Fin d}
  {A B : Finset S} {I : Finset (Fin d)}

def Arms (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (x : S → Fin d)
    (A B : Finset S) (I : Finset (Fin d)) : Prop :=
  (∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = false ↔ e m ∈ A ∧ x (e m) ∈ I)) ∧
  (∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = true ↔ e m ∈ B ∧ x (e m) ∈ I))

omit [DecidableEq S] in
theorem side {L : Finset (Fin (K+K))} {b : Bool}
    (hI : univ.map α = I) (hK : len z i ≤ K)
    (ha : ∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = b ↔ e m ∈ A ∧ x (e m) ∈ I))
    (hb : ∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = !b ↔ e m ∈ B ∧ x (e m) ∈ I))
    (hd : Disjoint A B) (u : Fin j)
    (hL : ∀ a, a ∈ L ↔ a ∈ active z i K ∧ (lane K a).1 = b) :
    (chart z i e K α x u).Side A L := by
  constructor
  · exact fun _ h => ((hL _).mp h).1
  · intro a
    obtain ⟨h₁,h₂,_⟩ := address_spec z i (K:=K) a
    rw [hL,and_iff_right (show a.val ∈ active z i K from a.property)]
    constructor
    · intro h
      exact ((ha _).mp ⟨h₁,h₂.trans h⟩).1
    · intro h
      by_contra hn
      have ht : (lane K a.val).1 = !b := by cases he : (lane K a.val).1 <;> cases b <;> simp [he] at hn ⊢
      exact disjoint_left.mp hd h ((hb _).mp ⟨h₁,h₂.trans ht⟩).1
  · intro s hs hm
    obtain ⟨m,rfl⟩ := e.surjective s
    obtain ⟨l,hl⟩ := hm
    have hi : x (e m) ∈ I := by rw [← hI]; exact mem_map.mpr ⟨l,mem_univ _,hl⟩
    obtain ⟨a,he⟩ := covered z i hK m ((ha m).mpr ⟨hs,hi⟩).1
    exact ⟨a,congrArg e he⟩

omit [DecidableEq S] in
theorem Arms.sides (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (t : ElementaryFixed.W p) (neg : Bool) :
    (chart z i e K α x u).Side A (left (control z i K t neg)) ∧
    (chart z i e K α x u).Side B (right (control z i K t neg)) :=
  ⟨side hI hK h.1 h.2 hd u (left_iff z i t neg),
   side hI hK h.2 h.1 hd.symm u (right_iff z i t neg)⟩

variable [Fintype S] {o : S → Bool} {a b : Bool}

theorem Arms.pulse (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (t : ElementaryFixed.W p)
    (ha : ∀ l ∈ A, o l = a) (hb : ∀ l ∈ B, o l = b)
    (D : ℕ) (s : ℝ) (v : Sector S d) :
    let c := chart z i e K α x u
    c.slice (QueryPrecision.evolution (MixedConnection.coupling o A B I) D s v) =
      InteractionLayerLayout.act D (control z i K t (a ^^ b))
        (if a ^^ b then -s else s) (c.slice v) := by
  obtain ⟨hL,hR⟩ := h.sides hI hK hd u t (a ^^ b)
  exact Chart.read_evolution hL hR ha hb hI D s v

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Fixed
section

/-! Full-alphabet slot words in physical order. The formulas expose the
stable ranks and allow changing a selected word while every other slot
is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset
open QueryScan (Input)
open QueryCapacityPack (Sector)
open Tableaux (Word)
variable {S : Type} {M w d : ℕ}
  (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
  (blank : Fin d) (x : S → Fin d)

def full : Chart S (K+K) d d :=
  chart z i e K (Function.Embedding.refl _) x blank

def word (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) (x : S → Fin d) : Word (K+K) d := (full z i e K blank x).take x

theorem full_word (a : Fin (K+K)) :
    word z i e K blank x a =
      if h : a ∈ active z i K then x (e (address z i ⟨a,h⟩)) else blank := by
  by_cases h : a ∈ active z i K
  · rw [dif_pos h]
    exact (full z i e K blank x).take_at x ⟨a,h⟩ _ rfl
  · rw [dif_neg h]
    exact (full z i e K blank x).take_pad x a h

theorem full_ready (y : S → Fin d) : (full z i e K blank x).Ready y :=
  fun a => ⟨y ((full z i e K blank x).axis a),rfl⟩

theorem fixed_word {l : Fin (2*M)} (hn : (z l).1 ≠ (z i).1) (K' : ℕ)
    (u : Word (K+K) d) :
    word z l e K' blank ((full z i e K blank x).restore u) = word z l e K' blank x := by
  funext a
  rw [full_word,full_word]
  split
  · rename_i ha
    refine (full z i e K blank x).away u ?_
    rintro ⟨b,hb⟩
    have he : address z i b = address z l ⟨a,ha⟩ := e.injective hb
    have h₁ := (address_spec z i (K:=K) b).1
    rw [he] at h₁
    exact hn (((address_spec z l ⟨a,ha⟩).1).symm.trans h₁)
  · rfl

theorem occupied_word (u : Word (K+K) d) (hu : (full z i e K blank x).Padded u) :
    word z i e K blank ((full z i e K blank x).restore u) = u :=
  (full z i e K blank x).take_restore x hu

variable [Fintype S] [DecidableEq S] {E : Type} [AddCommMonoid E] [Module ℂ E]

def seed (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) := full z i e K blank (fun _ => blank)

abbrev Outside (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) := (seed z i e K blank).Kept (fun _ => True)

theorem fixed_expand (v : Sector S d) (f : (S → Fin d) → E) :
    (∑ x, v x • f x) =
      ∑ y : Outside z i e K blank, ∑ u : Word (K+K) d,
        (full z i e K blank y.val).slice v u • f ((full z i e K blank y.val).restore u) := by
  have h := (seed z i e K blank).expand (fun _ => True)
    (fun y _ => full_ready z i e K blank _ y) (fun _ _ _ => trivial) v f
  rw [show Classical.propDecidable True = instDecidableTrue from Subsingleton.elim _ _] at h
  refine Eq.trans ?_ h
  refine Finset.sum_bij (fun x _ => (⟨x,trivial⟩ : {x : S → Fin d // True})) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ he => congrArg Subtype.val he
  · exact fun y _ => ⟨y.val,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Chip
section

/-! One physical row, including the clock multiplexer, the masked
sign, both occupancy masks and the shifted, zero-padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open ElementaryFixed (W)
open InteractionLayerEvolve (lane)
open QueryPhysical (Controls)
variable {K b p j : ℕ}

def switch : Bool × Bool ≃ Word 2 :=
  Equiv.ofBijective RectMark.addr ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨RectMark.addr_inj,by simp [Word]⟩)

theorem switch_cost : HasCost switch 0 := RectMark.addr_cost (Bool × Bool)

theorem unswitch_cost : HasCost switch.symm 0 := by
  refine HasCost.rewire (Fin.cast (SortedJoin.width_word 2).symm) ?_
  intro x
  change RectMark.digits 2 x = _
  exact (RectMark.digits 2).eq_symm_apply.mp (switch.apply_symm_apply x).symm

abbrev Cell (b : ℕ) := Bool × Word b
abbrev Patch (K b : ℕ) := Cell 2 × (Fin K → Cell b) × (Fin K → Cell b)
abbrev ClockPair (p : ℕ) := W p × W p
abbrev Loaded (p K j : ℕ) := Controls p K × (Fin (K+K) → Fin j)

def enable (h : Cell 2) := h.1 && (switch.symm h.2).1

def sign (h : Cell 2) := enable h && (switch.symm h.2).2

def field (r : Patch K b) (i : Fin (K+K)) :=
  if (lane K i).1 then r.2.2 (lane K i).2 else r.2.1 (lane K i).2

def readDigit (hj : 0 < j) (r : Patch K b) (i : Fin (K+K)) :=
  if enable r.1 then digit hj (field r i).2 else (⟨0,hj⟩ : Fin j)

def build (hj : 0 < j) (t : ClockPair p) (r : Patch K b) : Loaded p K j :=
  (((if sign r.1 then t.2 else t.1),sign r.1,
      fun i => enable r.1 && (r.2.1 i).1,
      fun i => enable r.1 && (r.2.2 i).1),readDigit hj r)

theorem build_empty (hj : 0 < j) (t : ClockPair p) (r : Patch K b) (he : enable r.1 = false) :
    build hj t r = ((t.1,false,NandCompiler.zeros K,NandCompiler.zeros K),
      fun _ => (⟨0,hj⟩ : Fin j)) := by
  simp [build,sign,he]
  exact ⟨rfl,funext fun i => by simp [readDigit,he]⟩

theorem enable_cost : HasCost enable 1 := by
  exact BitArithmetic.gate (· && ·) (HasCost.fst Bool (Word 2))
    ((HasCost.fst _ _).comp (unswitch_cost.comp (HasCost.snd _ _)))

theorem sign_cost : HasCost sign 2 :=
  BitArithmetic.gate (· && ·) enable_cost
    ((HasCost.snd _ _).comp (unswitch_cost.comp (HasCost.snd _ _)))

theorem field_cost (i : Fin (K+K)) (b : ℕ) :
    HasCost (fun r : Patch K b => field r i) 0 := by
  let h := HasCost.snd (Cell 2) ((Fin K → Cell b) × (Fin K → Cell b))
  unfold field
  by_cases e : (lane K i).1 = true
  · simp only [if_pos e]
    exact ((HasCost.snd _ _).comp h).get _
  simp only [if_neg e]
  exact ((HasCost.fst _ _).comp h).get _

def pieceFee (j : ℕ) := 1 + (digitFee j + 2) + width (Fin j)*3

def chipFee (p K j : ℕ) := (2 + width (W p)*3) + (2+(K*2+K*2)) + (K+K)*pieceFee j

theorem build_from (hj : 0 < j) (p K b : ℕ) :
    From (fun q : ClockPair p × Patch K b => q)
      (fun q => build hj q.1 q.2) (chipFee p K j) := by
  let f := fun q : ClockPair p × Patch K b => q
  let h := From.self f
  let a := h.snd.fst.map enable_cost
  let s := h.snd.fst.map sign_cost
  unfold build chipFee
  refine From.pair (From.pair (s.select h.fst.snd h.fst.fst) (From.pair s (From.pair ?_ ?_))) ?_
  · apply From.tab
    intro i
    exact PrefixCircuit.gate (· && ·) a ((h.snd.snd.fst.get i).fst)
  · apply From.tab
    intro i
    exact PrefixCircuit.gate (· && ·) a ((h.snd.snd.snd.get i).fst)
  · apply From.tab
    intro i
    let v := (h.snd.map (field_cost i b)).snd.map (digit_cost hj b)
    exact ((a.pair (v.pair (LabelRankBits.const f (⟨0,hj⟩ : Fin j)))).map
      (RoutingCircuit.select (Fin j))).weaken (by unfold pieceFee; omega)

end FourierSchur.InteractionLayerRoute

end
end

-- Small Growth Layer
section

/-! Unconditional physical induction step with explicit finite resource
bounds. The digit is a coherent input, even in the forward direction. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model BitCircuit SmallLayer SmallCycleControl
open SmallCornersBits (cap)
open SmallValid (Label)
open scoped Classical
variable {k n : ℕ}

def bankSize (k L p : ℕ) := max (room k L) (width (Label (k+1)) + budget k p)
def widthLayer (k L p : ℕ) := registers k + bankSize k L p
def spaceLayer (k L p : ℕ) := widthLayer k L p + aux k (widthLayer k L p)
def costLayer (k L p : ℕ) := walkCost k (widthLayer k L p) p (cost k L)
def errorLayer (k L p : ℕ) := 8 * (calls k : ℝ) * (loss k L + err k p)

theorem walk_mono {g G : ℕ} (p : ℕ) (h : g ≤ G) :
    walkCost k n p g ≤ walkCost k n p G := by
  unfold walkCost
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right h _) _)) _

def Implements (k N G : ℕ) (δ : ℝ) : Prop :=
  ∃ hx : before k ≤ N, ∃ hy : wires k ≤ N,
    ∃ c : Circuit N, c.length ≤ G ∧
    (∀ x : Vec (k+1), ‖run c (ReachPad hx (first k x)) - ReachPad hy (goal k x)‖ ≤ δ * ‖x‖) ∧
    (∀ x : Vec (k+1), ‖run (dagger c) (ReachPad hy (goal k x)) - ReachPad hx (first k x)‖ ≤ δ * ‖x‖)

theorem pad_out {m a : ℕ} {h : m ≤ n} (x : Space m) :
    clean n a (ReachPad h x) = ReachPad (h.trans (Nat.le_add_right _ a)) x := by
  rw [← ReachPad_add,ReachPad_comp]

theorem finish {a G : ℕ} {δ : ℝ}
    {hx : before k ≤ n} {hy : wires k ≤ n} (c : Circuit (n+a)) (hc : c.length ≤ G)
    (ec : ∀ x, ‖run c (clean n a (src hx x)) - clean n a (dst hy x)‖ ≤ δ * ‖x‖)
    (ed : ∀ x, ‖run (dagger c) (clean n a (dst hy x)) - clean n a (src hx x)‖ ≤ δ * ‖x‖) :
    Implements k (n+a) G δ := by
  have hw := Nat.le_add_right n a
  have ei (x : Vec (k+1)) : clean n a (src hx x) = ReachPad (hx.trans hw) (first k x) :=
    pad_out (h:=hx) (first k x)
  have eo (x : Vec (k+1)) : clean n a (dst hy x) = ReachPad (hy.trans hw) (goal k x) :=
    pad_out (h:=hy) (goal k x)
  refine ⟨hx.trans hw,hy.trans hw,c,hc,?_,?_⟩
  · intro x
    rw [← ei,← eo]
    exact ec x
  · intro x
    rw [← ei,← eo]
    exact ed x

theorem stage_at (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L)
    (hn : room k L ≤ n) (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n)
    (ht : wires k+budget k p ≤ registers k+n) :
    Implements k (registers k+n+aux k (registers k+n))
      (walkCost k (registers k+n) p (cost k L)) (errorLayer k L p) := by
  obtain ⟨b,hb,eb⟩ := SmallGrowth.controlled hk L h hn hx hy
  obtain ⟨c,hc,ec,ed⟩ := walk (k:=k) (p:=p) hk (loss_nonneg k L) hx hy ht b eb
  have hcost := hc.trans (walk_mono (n:=registers k+n) (k:=k) p hb)
  have result := finish (hx:=hx) (hy:=hy) (δ:=8*calls k*(loss k L + err k p))
    (a:=aux k (registers k+n)) c hcost ec ed
  unfold errorLayer
  exact result

theorem plus_tail {a b c d : ℕ} (h : b+c ≤ d) : a+b+c ≤ a+d :=
  (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h _)

theorem stage (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L) :
    Implements k (spaceLayer k L p) (costLayer k L p) (errorLayer k L p) := by
  have hn := le_max_left (room k L) (width (Label (k+1)) + budget k p)
  have hx := Nat.add_le_add_left (fits hn).1 (registers k)
  have hy := Nat.add_le_add_left (fits hn).2.2 (registers k)
  have ht := plus_tail (a:=registers k) (b:=width (Label (k+1))) (c:=budget k p)
    (le_max_right (room k L) _)
  have result := stage_at (n:=bankSize k L p) hk L p h hn hx hy ht
  unfold spaceLayer costLayer widthLayer
  exact result

end FourierSchur.SmallGrowth

end
end

-- Small Cost Column
section

/-! Price the integer table separately from its coherent readout.
Only one score evaluation needs temporary storage at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize BitCircuit
open SmallPrepare (precision)
open SmallCornersBits (cap)
open SmallRows (opSize storeSize)
open SmallValid (Path)
open SmallColumn (tableCost labelCost labelSpace)
open LabelConversion (digits)
variable {k L : ℕ}

def buffer (L : ℕ) := precision L+1 + (16*score L + tree L)
def columns (L : ℕ) := 2*(192*score L+(precision L+1)) + tree L

theorem buffer_poly : IsPolynomial buffer :=
  (prec_poly.add (const 1)).add (((const 16).mul score_poly).add tree_poly)

theorem columns_poly : IsPolynomial columns :=
  ((const 2).mul (((const 192).mul score_poly).add (prec_poly.add (const 1)))).add tree_poly

theorem slot_digits (h : digits k ≤ L) : SmallPrepare.digits (cap k) ≤ L :=
  (Nat.clog_mono_right 2 (SmallRows.cap_k k)).trans h

theorem buffer_le (h : digits k ≤ L) :
    SmallColumn.space k L ≤ cap k * buffer L := by
  have h₁ := score_le h
  have h₂ := tree_le (cap_pos k) (slot_digits h)
  rw [SmallColumn.space,scores_width,buffer,Nat.mul_add _ (precision L+1)]
  apply Nat.add_le_add_left
  rw [Nat.mul_add _ (16*score L)]
  apply max_le
  · linarith only [h₁,Nat.zero_le (cap k * tree L)]
  · exact h₂.trans (Nat.le_add_left _ _)

theorem columns_le (h : digits k ≤ L) :
    SmallColumn.cost k L ≤ cap k ^ 2 * columns L := by
  have h₁ := Nat.mul_le_mul_left (cap k) (score_le h)
  have h₂ := tree_le (cap_pos k) (slot_digits h)
  have h₃ := Nat.mul_le_mul_right (tree L) (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (cap k))
  have h₄ := Nat.mul_le_mul_right (precision L+1) (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (cap k))
  unfold SmallColumn.cost tableCost columns
  linarith only [h₁,h₂,h₃,h₄]

theorem product_le (a b : ℕ) : a*b ≤ a^2 + b^2 := by
  have ht : (a:ℤ)*b ≤ (a:ℤ)^2 + (b:ℤ)^2 := by
    nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)+b)]
  exact_mod_cast ht

theorem ca_space {a b c t u e f k : ℕ} (h₁ : a ≤ b^2+f) (h₂ : b^2 ≤ 4*k+2)
    (h₃ : k+1 ≤ e) (h₄ : c ≤ 6*e) (h₅ : t ≤ 2*e) (h₆ : u ≤ 11000000000*e) :
    c+max (t+(16*0+u)) a ≤ 12000000000*e+f := by omega

theorem ca_cost {a b c t u v : ℕ} (h₁ : a ≤ v) (h₂ : b ≤ 2*t)
    (h₃ : t ≤ u) (h₄ : c ≤ 4000000000000*u) :
    2*(2*(192*0+b)+c)+a ≤ 9000000000000*u+v := by omega

theorem label_space_le (h : digits k ≤ L) :
    labelSpace k L ≤ 12000000000*storeSize k + buffer L ^ 2 := by
  have h₁ := (buffer_le h).trans (product_le _ _)
  have h₂ := SmallRows.cap_sq k
  have h₃ := (SmallRows.k_scale k).trans (SmallRows.room_scale k)
  have h₄ := SmallRows.data_size k
  have h₅ := SmallGrowth.path_store k
  have h₆ := (SmallRows.bounds k).1
  have he := ca_space h₁ h₂ h₃ h₄ h₅ h₆
  exact he

theorem label_cost_le (h : digits k ≤ L) :
    labelCost k L ≤ 9000000000000*opSize k + 4*(k+1)*columns L := by
  have hc := (columns_le h).trans (Nat.mul_le_mul_right (columns L)
    (show cap k ^ 2 ≤ 4*(k+1) by have := SmallRows.cap_sq k;omega))
  have h₂ := SmallGrowth.path_store k
  have h₃ := (SmallRows.op_ge k).1.trans (SmallRows.op_ge k).2
  have h₄ := (SmallRows.bounds k).2
  exact ca_cost hc h₂ h₃ h₄

end FourierSchur.SmallCost

end
end

-- Interaction Layer Next Acts Port
section

/-! Coherent port estimates indexed by the actual gate list.
Auxiliary lines are all included in the norm. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model SmallUniform
open scoped Classical
variable {X : Type} {n m k N P : ℕ} {ε δ : ℝ}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}
    {c d : Circuit N}

def PortAction (c : Circuit N) (x : X → Space n) (y : X → Space m) (ε : ℝ) : Prop :=
  ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∀ (I : Type) [Fintype I] (f : I → X) (a : I → ℂ),
    let u := ∑ i, a i • x (f i)
    let v := ∑ i, a i • y (f i)
    ‖u‖ = ‖v‖ ∧ ‖run c (ReachPad hn u) - ReachPad hm v‖ ≤ ε*‖u‖

namespace PortAction

theorem move (h : PortAction c x y ε) : RectShift.Move x y c.length ε := by
  obtain ⟨hn,hm,h⟩ := h
  refine ⟨?_,N,hn,hm,c,le_rfl,?_⟩
  · intro I inst f a
    exact (h I f a).1
  · intro I inst f a
    exact (h I f a).2

theorem of_exact (hn : n ≤ N) (hm : m ≤ N)
    (h : ∀ i, run c (ReachPad hn (x i)) = ReachPad hm (y i)) :
    PortAction c x y 0 := by
  refine ⟨hn,hm,?_⟩
  intro I inst f a
  have e : run c (ReachPad hn (∑ i, a i • x (f i))) = ReachPad hm (∑ i, a i • y (f i)) := by
    simp only [map_sum,map_smul,h]
  constructor
  · rw [← (ReachPad hn).norm_map,← (run c).norm_map,e,(ReachPad hm).norm_map]
  · rw [e,sub_self,norm_zero,zero_mul]

theorem symm (h : PortAction c x y ε) : PortAction (dagger c) y x ε := by
  obtain ⟨hn,hm,h⟩ := h
  refine ⟨hm,hn,?_⟩
  intro I inst f a
  obtain ⟨hi,he⟩ := h I f a
  refine ⟨hi.symm,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev,← hi]
  exact he

theorem pad (h : PortAction c x y ε) (hw : N ≤ P) :
    PortAction (widen hw c) x y ε := by
  obtain ⟨hn,hm,h⟩ := h
  refine ⟨hn.trans hw,hm.trans hw,?_⟩
  intro I inst f a
  obtain ⟨hi,he⟩ := h I f a
  refine ⟨hi,?_⟩
  rw [← ReachPad_comp hn hw,← ReachPad_comp hm hw,widen_run,← map_sub,LinearIsometry.norm_map]
  exact he

theorem seq (h : PortAction c x y ε) (g : PortAction d y z δ) :
    PortAction (c++d) x z (ε+δ) := by
  obtain ⟨hn,hm,h⟩ := h
  obtain ⟨hm',hk,g⟩ := g
  refine ⟨hn,hk,?_⟩
  intro I inst f a
  obtain ⟨hi,he⟩ := h I f a
  obtain ⟨hj,hf⟩ := g I f a
  refine ⟨hi.trans hj,?_⟩
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run d (ReachPad hm (∑ i, a i • y (f i)))) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub,(run d).norm_map]
    exact he
  · rw [hi]
    exact hf

theorem normalized [Fintype X] (hn : n ≤ N) (hm : m ≤ N)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (he : ∀ a : RectShift.UnitVec X, ‖run c (ReachPad hn (∑ i, a.val i • x i)) -
      ReachPad hm (∑ i, a.val i • y i)‖ ≤ ε) :
    PortAction c x y ε := by
  refine ⟨hn,hm,?_⟩
  intro I inst f a
  have hi : ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
    rw [← RectShift.group f a x,← RectShift.group f a y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hx _).trans (hy _).symm)
  refine ⟨hi,RectShift.scale hn hm c hi ?_⟩
  intro u hu
  let b := fun j => ∑ i, if j = f i then u * a i else 0
  have hg {l : ℕ} (v : X → Space l) : ∑ j, b j • v j = u • ∑ i, a i • v (f i) := by
    simp only [b,RectShift.group,Finset.smul_sum,smul_smul]
  have hb : ∑ i, ‖b i‖^2 = 1 := by rw [← hx,hg,hu,one_pow]
  rw [← hg,← hg]
  exact he ⟨b,hb⟩

end PortAction
end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Range
section

/-! # A binary-parameter generator for concatenation over a bounded range

The left component of the paired input determines the original parameter
and the right component selects the row. The row count is cheap to expand
to unary when charged against the resulting circuit. No table of circuits
is included in the encoding.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
open Polynomial (eval_add eval_mul eval_ofNat eval_one)

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_reindex (hC : Uniform parameters w C) {f : ℕ → ℕ} (hf : Fast f) :
    Uniform parameters (fun k => w (f k)) (fun k => C (f k)) := by
  refine uniform_pullback hC f parameters
    (fun s => unsigned (f (TMParse.number s)) ++ TMParse.rest s)
    (cat (fast_unsigned.comp (hf.comp TMParse.number_fast)) TMParse.rest_fast) ?_
  intro i p
  rw [query_eq,query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

theorem slot_stream (S : List (Slot n)) (p : ℕ) :
    Stream p (S.map Slot.g) (S.flatMap fun s => s.tape p) := by
  induction S with
  | nil => exact Stream.empty _ _
  | cons s r ih => exact Stream.cons ⟨s.read p,s.acc p,rfl⟩ ih

theorem stream_list (D : ℕ → Circuit n) (f : ℕ → Tape) (p : ℕ)
    (h : ∀ j, Stream p (D j) (f j)) (l : List ℕ) :
    Stream p (l.flatMap D) (l.flatMap f) := by
  induction l with
  | nil => exact Stream.empty _ _
  | cons i l ih => exact Stream.append (h i) ih

theorem length_member (D : ℕ → Circuit n) {l : List ℕ} (h : j ∈ l) :
    (D j).length ≤ (l.flatMap D).length := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

def rows (D : ∀ k, ℕ → Circuit (w k)) (r : ℕ → ℕ) (k : ℕ) :=
  (List.range (r k)).flatMap (D k)

def indexed (D : ∀ k, ℕ → Circuit (w k)) (z : ℕ) :=
  D z.unpair.1 z.unpair.2

theorem uniform_range (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (hl : ∀ k, r k ≤ (rows D r k).length)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by
  obtain ⟨S,hS,hu⟩ := SKInput.input (indexed D) hD
  let req := fun (q : ℕ × ℕ) j => description (S (Nat.pair q.1 j)) q.2
  let gen := fun q j => TMParse.rest (req q j)
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1) (g:=fun q => Ix.mk q.2)
    (binary_k (rows D r)) ((fast_id (α:=Ix × Ix)).snd.apply
      (u:=SmallEraseTM.input) (parse (rows D r)))
  have hk : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => unary (r q.1)) := unary_budget (rows D r) hr hl
  have he : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => (List.range (r q.1)).flatMap (gen q)) := by
    obtain ⟨P,hP⟩ := ha.output_bound
    obtain ⟨Q,hQ⟩ := hk.output_bound
    refine TMList.writes_flat_tabulate (k:=fun q => r q.1) (f:=gen) ha hk ?_
    let J := {t : (ℕ × ℕ) × ℕ // t.2 < r t.1.1}
    let a := fun t : J => ((t.val.1.1,Ix.mk t.val.1.2),Ix.mk t.val.2)
    let v := fun t : J => charge parameters (rows D r) t.val.1
    have hx : Writes v (fun t => code (a t)) (fun t => code (a t)) := by
      apply poly_id.apply (Q:=2*P+1+Q)
      intro t
      have hq := hQ t.val.1
      rw [unary_length] at hq
      change (EffectiveLibraryBits.pack (code (t.val.1.1,Ix.mk t.val.1.2))
        (unary t.val.2)).length ≤ _
      rw [TMList.pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
        ((unary_length t.val.2).le.trans (t.property.le.trans hq))
    have H := fast_id (α:=(ℕ × Ix) × Ix)
    have hi := (TMPair.pair.comp (H.fst.fst.pair (Small.of_fast H.snd).binary)).apply (u:=a) hx
    have hp := H.fst.snd.apply (u:=a) hx
    have hc : ∀ t : J, (indexed D (Nat.pair t.val.1.1 t.val.2)).length ≤ v t := by
      intro t
      have he := congrArg (fun u : ℕ × ℕ => (D u.1 u.2).length)
        (Nat.unpair_pair t.val.1.1 t.val.2)
      apply le_trans he.le
      unfold v EffectiveLibraryTime.charge
      exact (length_member (D t.val.1.1) (List.mem_range.mpr t.property)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hrow := TMRequestTable.row (params:=parameters) (C:=indexed D)
      (i:=fun t : J => Nat.pair t.val.1.1 t.val.2) (p:=fun t : J => t.val.1.2)
      S hu hi hp hc
    exact TMParse.rest_fast.apply (u:=fun t : J => req t.val.1 t.val.2) hrow
  have hs (q : ℕ × ℕ) (j : ℕ) : Stream q.2 (D q.1 j) (gen q j) := by
    have hstream (z : ℕ) : Stream q.2 (indexed D z) (TMParse.rest (description (S z) q.2)) := by
      rw [← hS z,description,TMParse.rest_unsigned]
      exact slot_stream (S z) q.2
    have hm (y : Tape) (u : ℕ × ℕ) (he : u = (q.1,j)) :
        Stream q.2 (D u.1 u.2) y → Stream q.2 (D q.1 j) y := by rw [he]; exact id
    exact hm _ _ (Nat.unpair_pair q.1 j) (hstream (Nat.pair q.1 j))
  have ht := (fast_unsigned.comp hw).apply (u:=Prod.fst) (binary_k (rows D r))
  apply (uniform_iff parameters (rows D r)).mpr
  refine ⟨_,ht.append he,?_⟩
  intro q
  obtain ⟨ts,h,he⟩ := stream_list (D q.1) (gen q) q.2 (hs q) (List.range (r q.1))
  exact ⟨ts,h,congrArg (fun x => unsigned (w q.1) ++ x) he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Spatial
section

/-! # Uniform placement at the physical addresses of the QFT induction -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (wires)

def block {m N : ℕ} (a : ℕ) (h : a+m ≤ N) (C : Circuit m) : Circuit N :=
  widen h (SchurControl.carry a C)

theorem block_length (a : ℕ) (h : a+m ≤ N) (C : Circuit m) :
    (block a h C).length = C.length := by
  rw [block,widen_length,SchurControl.length]

theorem uniform_block {w a u : ℕ → ℕ} {C : ∀ i, Circuit (w i)}
    (hC : Uniform parameters w C) (ha : Fast a) (hu : Fast u) (h : ∀ i, a i+w i ≤ u i) :
    Uniform parameters u (fun i => block (a i) (h i) (C i)) :=
  widen_uniform (carry_uniform hC ha) hu h

variable {a b u W : ℕ}

def localLayout (a : ℕ) (h : a+m ≤ N) :=
  nest (widenLayout h) (turn (flat a m))

theorem localLayout_val (h : a+m ≤ N) (i : Fin m) :
    (localLayout a h (.inl i)).val = a+i.val := rfl

theorem block_run (h : a+m ≤ N) (c : Circuit m) :
    run (block a h c) = extend (localLayout a h) (run c) := by
  rw [block,widen,SchurControl.carry,run_place,run_place,DesignInterval.extend_nest]
  rfl

theorem block_zero (h : 0+m ≤ m) (c : Circuit m) : run (block 0 h c) = run c := by
  rw [block_run]
  refine Eq.trans ?_ (DesignInterval.extend_full (run c))
  apply extend_eq_of_active
  intro i
  apply Fin.ext
  rw [localLayout_val,zero_add]
  rfl

theorem block_nested (h : a+m ≤ N) (g : b+N ≤ W) (h' : u+m ≤ W) (he : u = b+a)
    (c : Circuit m) :
    run (block b g (block a h c)) = run (block u h' c) := by
  rw [block_run,block_run,block_run,DesignInterval.extend_nest]
  apply extend_eq_of_active
  intro i
  apply Fin.ext
  change (localLayout b g (.inl (localLayout a h (.inl i)))).val = _
  rw [localLayout_val,localLayout_val,localLayout_val,he,add_assoc]

theorem block_append (h : a+m ≤ N) (c d : Circuit m) :
    block a h (c++d) = block a h c ++ block a h d := by
  simp only [block,widen,SchurControl.carry,place,List.map_append]

theorem block_top (h : 0+m ≤ N) (c : Circuit m) :
    run (block 0 h c) = run (widen (by omega : m ≤ N) c) := by
  rw [block_run,widen,run_place]
  apply extend_eq_of_active
  intro i
  apply Fin.ext
  rw [localLayout_val,zero_add]
  rfl

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Length Phase
section

/-! A single ordered phase script for all positive lengths. Apply it
in the actual binary registers and leave the vacuum component unchanged.
The error depends on the norm of the entire input, with no length factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler Matrix
open HeckeEncoding (Labels)
open HeckeFactor (encode)
open CutWidthProjection (Inputs)
open AppendPort (column)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open PhaseLogCoherent (Wref)
open TwoGroupsCoherent (family)
variable {M d w L : ℕ} {h A ε : ℝ}

abbrev UnitInput (M d w : ℕ) := RectShift.UnitVec (Inputs M d w)

def basis (hd : 1 ≤ d) (t : ℝ) (x : UnitInput M d w) :=
  ∑ q, x.val q • column hd t q

theorem basis_norm (hd : 2 ≤ d) (ht : 0 < h) (x : UnitInput M d w) :
    ‖basis (by omega) h x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [basis,column_norm hd ht,x.property,one_pow]

theorem lift_change (hd : 2 ≤ d) (ht : 0 < h) {G : ℕ}
    (hc : Close (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1) (basis (by omega) h) G ε) :
    AppendPort.Change M d w (by omega) h G ε := by
  unfold AppendPort.Change
  rw [← AppendPort.column_one]
  exact RectShift.normalized (column_norm hd zero_lt_one) (column_norm hd ht) hc.routed

variable [Nonempty (Fin d)]

def applied (l : List Query) (x : Coeff M d) : Amps M d :=
  fun k => if k.val = 0 then encoded 1 x k
    else PhaseLogCalls.run (family k.val d) l *ᵥ encoded 1 x k

def result (hd : 1 ≤ d) (l : List Query) (x : UnitInput M d w) :=
  load hd (applied l (extend x.val))

theorem vacuum (l : List Query) (x : Coeff M d) (k : Fin (M+1)) (hk : k.val = 0) :
    applied l x k = encoded h x k := by
  have e : encode k.val d h = encode k.val d 1 := hk.symm ▸ empty_encode d h
  rw [applied,if_pos hk,encoded,encoded,e]

theorem ideal_error (hd : 2 ≤ d) (n p : ℕ)
    (x : UnitInput M d w) (acc :
      (∑ k : Fin (M+1), ∑ i, ‖(TwoGroupsCoherent.act k.val d n p h *ᵥ
        (Wref k.val d 0 *ᵥ extend x.val k) - Wref k.val d h *ᵥ extend x.val k) i‖ ^ 2) ≤
      Real.exp (-A*L)^2 * ∑ k, ∑ a, ‖extend x.val k a‖^2) :
    ‖result (by omega) (program n p h) x - basis (by omega) (Real.exp (-Real.pi*h)) x‖ ≤
      Real.exp (-A*L) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [extend_sq,x.property,mul_one] at acc
  rw [result,basis,column_sum,load_dist hd]
  refine le_trans ?_ acc
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
  by_cases hk : k.val = 0
  · rw [vacuum (h:=Real.exp (-Real.pi*h)) _ _ _ hk,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [applied,if_neg hk,Pi.sub_apply,Wref,PhaseLogHecke.at_zero]
    exact le_rfl

theorem common_script (hA : 0 ≤ A) : ∃ B : ℝ, 0 < B ∧
    ∀ L : ℕ, 1 ≤ L → B ≤ L → ∃ n p : ℕ, Odd p ∧
      (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
      ∀ {M d w : ℕ} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
        (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∀ h ∈ Set.Icc (-1:ℝ) 0,
        Close (result (M:=M) (w:=w) (d:=d) (by omega)
          ((program n p (-1)).map (scale (-h))))
          (basis (by omega) (Real.exp (-Real.pi*h))) 0 (Real.exp (-A*L)) := by
  obtain ⟨B,hB,hs⟩ := TwoGroupsCoherent.coherent hA
  refine ⟨B,hB,?_⟩
  intro L hL hb
  obtain ⟨p,n,hp,_,hi,hacc⟩ := hs L (by exact_mod_cast hL)
  obtain ⟨_,hin,hcount⟩ := hi (-1) (by constructor <;> norm_num)
  have hc := hcount.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at hc
  refine ⟨n,p,hp,by exact_mod_cast hc,hin,?_⟩
  intro M d w _ hd hM hd' h hh
  rw [← (hi _ hh).1]
  refine Close.of_norm fun x => ideal_error hd n p x ?_
  exact (hacc (Fin (M+1)) Fin.val (fun _ => d) (fun _ => h) (fun _ => hh)
    (fun k => (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)).trans hM) (fun _ => hd')).2
      (extend x.val)

theorem finish (hd : 2 ≤ d) {l : List Query} {G : ℕ} {δ : ℝ}
    (hs : Close (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1) (result (by omega) l) G δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 ε) :
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h)) G (δ+ε) :=
  lift_change hd (Real.exp_pos _) (hs.trans he)

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Wide
section

/-! Algorithm 5.2, line 5, using the second change in the shared
capacity-M list. Apply the adjoint before changing the capacity. Only
the three Fourier calls use the boundary area d*v. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionBoundary
open Model NandCompiler RectShift
open AppendPort (column Change)
open GateBounds (narrow)

/-- The change acts on the original variable words of capacity M. -/
theorem decode_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd t) (fun q => ket (path q))
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := decode_one A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g t G δ hd hv hvw hL hN hc hf
  have h0 := h (M:=M) hd hv hvw hL hN hf
  rw [AppendPort.column_one (M:=M) (v:=v) hd] at h0
  unfold Change at hc
  exact hc.symm.trans h0

/-- Retain both clocks, both masks, and the sparse lower paths.
The source width W is independent of the Fourier width w, which may
be chosen to equal v. -/
theorem projected_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Move (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := decode_wide A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g t G δ hd hv hvw hL hN hδ hc hf r h' W
  exact projected hd (add_nonneg hδ (Real.exp_pos _).le)
    (h hd hv hvw hL hN hc hf)

/-- The same bound holds for the controlled decoder and its adjoint
after charging the physical cost of control. -/
theorem controlled_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Controlled (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (22*(G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c))))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := projected_wide A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g t G δ hd hv hvw hL hN hδ hc hf r h' W
  exact controlled (h hd hv hvw hL hN hδ hc hf)

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Columns
section

/-! Algorithm 5.2, line 3 on the actual encoded upper columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler BitCircuit AppendInsert Matrix RectShift
open RowCut (Words)
open CutLaw (act act_apply)
open CutWidthProjection (Inputs)
open RectMiddle (front_sum front_smul)
variable {M r d h w v : ℕ} {t : ℝ}

open RowRecursionSplit (mergedBits split_superposition)
open RowRecursionBoundary (block_column)
open AlphabetMask (low mergePair pair_injective Pair)

def initial (hu : 1 ≤ r+d) (t : ℝ) (x : Source M r d h w) :=
  front (code (lowerClock (key (r+d) x))) (AppendPort.column hu t (restrict r d h x))

theorem pair_column (hu : 1 ≤ r+d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    (∑ z, splitWords M w r d t z q • ket (mergedBits hu (⟨s,z⟩ : Upper M r d))) =
      front (code (lowerClock s)) (AppendPort.column hu t q) := by
  rcases q with ⟨k,p⟩
  unfold splitWords
  rw [block_column]
  have eq : AppendPort.column hu t (M:=M) (v:=w) ⟨k,p⟩ =
      ∑ z : Pair k.val (r+d), HeckeFactor.encode k.val (r+d) t z p.val •
        ket (NandCompiler.join (RectOne.variableWord hu k z.1) (RectOne.variableWord hu k z.2)) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [eq,front_sum]
  refine Fintype.sum_of_injective (mergePair (k:=k.val) (low r d))
    (pair_injective _) _ _ ?_ ?_
  · intro z hz
    have hzero : HeckeFactor.encode k.val (r+d) t z p.val = 0 :=
      HeckeSplit.unsupported_zero _ (HeckeCharacter.realization _ _) ht _ z hz p.val
    rw [hzero,zero_smul]
    simp [front]
  · intro y
    rw [front_smul,front_ket]
    rfl

theorem unsplit (hu : 1 ≤ r+d) (ht : 0 < t) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (mergedBits hu i)) = initial hu t x := by
  simp only [upperWords,Matrix.submatrix_apply,id_eq,AppendInsert.split]
  rw [block_column]
  exact pair_column hu ht _ _

def start (hu : 1 ≤ r+d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • initial hu t x

theorem start_eq (hu : 1 ≤ r+d) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    liftWords (mergedBits hu) (act (upperWords M w r d h t) ψ) = start hu t ψ := by
  simp only [liftWords,start,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← unsplit hu ht x,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (upperWords M w r d h t i x) (ψ x),mul_smul]

theorem split_exact (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w : ℕ) :
    Reach (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) (2 * AppendRoute.fee M) := by
  have hw := (split_superposition hd hn).reindex (fun ψ => act (upperWords M w r d h t) ψ)
  simp only [start_eq _ ht] at hw
  exact hw

theorem split_and_test (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (tested (by omega) t v) (2 * AppendRoute.fee M + 5000*M*(Nat.clog 2 (M+1)+1)) :=
  (split_exact hd hn ht h w).trans (exact_test (by omega) (by omega) (by omega) r h w v t)

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Cost
section

/-! The complete physical wiring overhead for either side of Insert
fits in one ordinary routing allowance, including both stable scans. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace FourierSchur.RowRecursionPath
open AppendRoute (Reg size size_le)
open RowRecursionSplit (unitPrice readPrice)
open BitCircuit (width width_product width_function)
open PulseRoute (rankCost widthN stepCost)
open StableRouting (count)
variable {M N : ℕ}

theorem rank_le (hm : 1 ≤ M) :
    192*rankFee M ≤ 410000*(M*(Nat.clog 2 (M+1)+1)^3) := by
  let b := Nat.clog 2 (M+1)+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hs : size M ≤ b := size_le M
  have hw : widthN M ≤ b := Nat.le_succ _
  have hl : Nat.clog 2 (2*M) ≤ b :=
    (Nat.clog_mono_right 2 (Nat.le_succ (2*M))).trans hs
  have hn : 192*SortedJoin.nodes (size M) (widthN M) M ≤ 390000*(M*b^3) := by
    have h := SortedJoin.budget_bound (size M) (widthN M) M hm
    apply le_trans (b:=SortedJoin.budget (size M) (widthN M) M) (by omega)
    calc
      _ ≤ 130000*M*(3*b)*b^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : size M+widthN M+Nat.clog 2 (2*M) ≤ 3*b))
          (Nat.pow_le_pow_left hl _)
      _ = 390000*(M*b^3) := by ring
  have hc : count M ≤ 2*M := by
    by_cases h : 1 < M
    · exact (Primitives.width_clog_lt M h).le
    rw [show M=1 by omega,count,Nat.clog_one_right,Primitives.width]
    decide
  have ht : stepCost (size M) M ≤ 28*b^3 := by
    have h : b ≤ b^3 := Nat.le_self_pow (by decide) _
    unfold stepCost
    omega
  have hu := Nat.mul_le_mul hc ht
  rw [show 2*M*(28*b^3) = 56*(M*b^3) by ring] at hu
  have hv : M ≤ M*b^3 := Nat.le_mul_of_pos_right _ (pow_pos hb _)
  change 192 * rankCost (size M) M ≤ 410000*(M*b^3)
  unfold rankCost
  omega

theorem digit_le (M : ℕ) :
    unitPrice M ≤ 800*(Nat.clog 2 (M+1)+1)^3 := by
  let b := Nat.clog 2 (M+1)+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hs : size M ≤ b := size_le M
  calc
    _ ≤ 200*(2*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : size M+1 ≤ 2*b) 2)
    _ = 800*b^2 := by ring
    _ ≤ 800*b^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))

theorem clockFee_le (hm : 1 ≤ M) (hn : N ≤ M) (d : ℕ) :
    clockFee M N d ≤ AppendRoute.fee M := by
  let b := Nat.clog 2 (M+1)+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hs : size M ≤ b := size_le M
  have hw : Nat.clog 2 (M+1) < b := Nat.lt_succ_self _
  have hw' := Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1)
  have hc : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have hk := Nat.le_mul_of_pos_left (b^3) hm
  have hm' := Nat.le_mul_of_pos_right M (show 0 < b^3 by positivity)
  have hr := rank_le hm
  change 192*rankFee M ≤ 410000*(M*b^3) at hr
  have hclock : readPrice M ≤ 20*(M*b^3) := by
    have hg : 4*size M + 7 + 2 + Nat.clog 2 (M+1)*3 ≤ 16*b^3 := by omega
    have h := Nat.mul_le_mul_left M hg
    rw [Nat.mul_left_comm M 16] at h
    unfold readPrice
    omega
  have hg : unitPrice M ≤ 800*b^3 := digit_le M
  have hx : castCost M ≤ 18*b^3 := by unfold castCost; omega
  have hy : castCost N ≤ 18*b^3 := by unfold castCost; omega
  have hread := Nat.mul_le_mul_left M hg
  rw [Nat.mul_left_comm M 800] at hread
  have he : N*4+1 ≤ 5*M := by omega
  have ht := Nat.mul_le_mul he (Nat.add_le_add hy hg)
  rw [show 5*M*(18*b^3+800*b^3) = 4090*(M*b^3) by ring] at ht
  have hvec := Nat.mul_le_mul_left M (hs.trans hc)
  have hpkt := Nat.mul_le_mul he (hw'.trans (hw.le.trans hc))
  rw [Nat.mul_assoc 5] at hpkt
  simp only [clockFee,RectWire.Packet,Reg,width_product,width_function,
    LabelConversion.packed_width,Fintype.card_fin]
  change 192*(castCost M+readFee M+writeFee M N) +
    3*((N*4+1)*Nat.clog 2 (N+1)+(Nat.clog 2 (M+1)+(M*size M+M*size M))) ≤ 15000000*M*b^3
  rw [Nat.mul_assoc 15000000]
  unfold readFee writeFee scanFee
  omega

theorem fee_le (hm : 1 ≤ M) (hn : N ≤ M) (d : ℕ) : fee M N d ≤ AppendRoute.fee M := by
  apply le_trans _ (clockFee_le hm hn d)
  simp only [fee,clockFee,width_product]
  omega

end FourierSchur.RowRecursionPath

end
end

-- Half Physical Column
section

/-! Identify the coefficients used by each physical halving with the
narrow columns of the reference Hecke basis. The width promise applies
to either arm, with the other word retained. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.HalfPhysical
open Tableaux InitPromise InitLaunch HalfOverlap
open InitHalving (jump jump_injective)
open QuerySegmentsWidth PhaseLogCoherent PrefixCoordinates WordCasimir
open HeckeEncoding (Labels)
open InitCoherent (Length)
open SiteWidth
variable {M k d r v : ℕ}

theorem support_up (hr : r ≤ d) (x : Domain M r v) : support d v x.val := by
  intro l hl
  exact x.property l (hl.imp_left (lt_of_le_of_lt hr))

def column (d : ℕ) (x : Domain M r v) (i : Length M) (p : Labels i.val d) :=
  coeff d x.val ⟨i,p⟩

theorem column_width (hr : r ≤ d) (x : Domain M r v) (i : Length M)
    (p : Labels i.val d) (h : v < width p.1.val) : column d x i p = 0 :=
  InitPromise.narrow (support_up hr x) ⟨i,p⟩ h

theorem column_norm (hr : r ≤ d) (x : Domain M r v) :
    (∑ i : Length M, ∑ p, ‖column d x i p‖^2) = 1 := by
  have e := congrArg (fun z : ℝ => z^2) (InitPromise.norm (support_up hr x))
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma,one_pow] at e
  exact e

theorem column_eq (hr : r ≤ d) (x : Domain M r v) (i : Length M) (t : ℝ)
    (p : AlphabetMask.Pair i.val d) :
    (image M hr t *ᵥ coeff r x.val) ⟨i,p⟩ =
    (HeckeFactor.encode i.val d t *ᵥ column d x i) p := by
  rw [image,Coherent.block_action,Matrix.mulVec,dotProduct]
  refine Fintype.sum_of_injective (jump hr) (jump_injective _ hr) _ _ ?_ ?_
  · rintro ⟨⟨s,hs⟩,P,Q⟩ h
    have he : r < height s := by
      by_contra! ht
      exact h ⟨⟨⟨s,ht⟩,P,Q⟩,rfl⟩
    unfold column
    rw [value,x.property _ (Or.inl he),mul_zero]
  · intro a
    rw [column,value,value]
    rfl

theorem at_parameter (hr : r ≤ d) (x : Domain M r v) (i : Length M) (h : ℝ)
    (p : AlphabetMask.Pair i.val d) :
    (image M hr (Real.exp (-Real.pi*h)) *ᵥ coeff r x.val) ⟨i,p⟩ =
      (Wref i.val d h *ᵥ column d x i) p := column_eq hr x i _ p

theorem both_arms (hr : r ≤ d) (x : Domain M r v) (i : Length M)
    (b : Bool) (y : Word i.val d) :
    Width v ((vec i.val d).symm fun z =>
      (image M hr 1 *ᵥ coeff r x.val) ⟨i,paired b y z⟩) := by
  have e (z : Word i.val d) :
      (image M hr 1 *ᵥ coeff r x.val) ⟨i,paired b y z⟩ =
      (Wref i.val d 0 *ᵥ column d x i) (paired b y z) := by
    simpa only [mul_zero,Real.exp_zero] using at_parameter hr x i 0 (paired b y z)
  simp_rw [e]
  exact superposed_arm _ (column_width hr x i) b y

end FourierSchur.HalfPhysical

end
end

-- Half Physical Start
section

/-! The initialization circuit followed by mask disposal on the
actual Fourier-support domain. Its estimate includes the rejected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.HalfPhysical
open InitLaunch (Domain)
open InitSchedule InitCapacity
variable {M j d r v b B : ℕ} {L A C : ℝ}

def price (M b : ℕ) := InitCompiled.budget M b + 200000*M*(b+1)

theorem start (hm : 2 ≤ M) (hr : r ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b)
    (hL : 1 ≤ L) (hf : fits M (precision A L) d) :
    Close (fun x : Domain M r v => InitWires.src x.val)
      (state (hm.trans hd) (hr.trans hd) 1) (price M b) (Real.exp (-A*L)/2) := by
  have h := (InitCompiled.initialization hm hd hb).reindex (fun x : Domain M r v => x.val)
  have e : (fun x : Domain M r v => InitCompiled.desired (hm.trans hd) x.val) =
      InitLaunch.prepared (hm.trans hd) (hr.trans hd) :=
    funext (fun x => InitLaunch.identity (hm.trans hd) (hr.trans hd) x)
  rw [e] at h
  exact (h.trans (unpack hm (hm.trans hd) (hr.trans hd) hb).close).mono le_rfl
    (by rw [add_zero]; exact accuracy hL hf)

theorem price_bound (hm : 2 ≤ M) (hw : (b:ℝ)+1 ≤ factor A C * L) :
    (price M b : ℝ) ≤ 2*10^53*M*(factor A C * L)^20 := by
  have hp : (b:ℝ)+1 ≤ ((b:ℝ)+1)^20 :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (by decide)
  have hq : 200000*(M:ℝ)*((b:ℝ)+1) ≤
      10^53*(M:ℝ)*((b:ℝ)+1)^20 := by gcongr; norm_num
  unfold price InitCompiled.budget
  push_cast
  calc
    _ ≤ 2*10^53*M*((b:ℝ)+1)^20 := by linarith
    _ ≤ _ := by gcongr

theorem launch (hm : 2 ≤ M) (hr : 0 < r) (hrm : r ≤ M) (hb : 0 < B)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let d := r + Encoding.up r B
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size d j)) ∧ fits M q (size d J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size d J+M ≤ 2^b ∧
      ∃ hd : M ≤ size d J, Routed (fun x : Domain M r v => InitWires.src x.val)
        (state (hm.trans hd) (hrm.trans hd) 1) (2*10^53*M*(factor A C * L)^20)
        (Real.exp (-A*L)/2) := by
  intro d q
  obtain ⟨J,hj,hf,hc,hd,hw⟩ := schedule M q (show 0 < d by unfold d; omega)
  have he := InitCapacity.width hL hA hC hu hrm hb
  have hcap : J ≤ bits M d q := by unfold bits; omega
  refine ⟨J,bits M d q,hj,hf,hcap,he,hw,hd,?_⟩
  exact (start (v:=v) hm hrm hd hw hL hf).routed.mono (price_bound hm he) le_rfl

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Prepare
section

/-! Construct the actual controlled rows, including every intermediate
sector condition, before supplying any coefficient vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem cut_schedule {rows : List (List (Tile k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs)
    (hx : Data (2*k) d w L p r C D A h) (hc : Capacity k L p) :
    List.Forall₂ (fun xs W => Works w L p r A C (cut D xs) W ∧
        Protects (source k) Prod.fst w xs W) rows
      (zs.map fun zs => (zs.map Prod.snd).prod) := by
  induction hm generalizing bs with
  | nil => exact .nil
  | @cons xs ys rows zs hm _ ih =>
    cases hb with
    | cons hy hb =>
      obtain ⟨_,hU,_⟩ := QuerySegmentsStatic.signal hm hy.base
      exact .cons ⟨⟨hU.2.2.1,QuerySegmentsTemplate.alphabet (source k) hx hc.2 hm hy⟩,
        row_protects _ _ hm hy.base⟩ (ih hb)

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by
  obtain ⟨rs,rows,hn,hr,hz,hlev,hl,hf⟩ := factor_timed k d
  obtain ⟨ss,he,ha,hb⟩ := rotate hk hd hD rs hr
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using (fun j => hf (h j))
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hL := (hh j₀).params.long
  obtain ⟨ts,ht,hvt,het⟩ := controlled_rows (X:=X) (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) P id (fun _ => Keeps w) hL ss
    (fun j => (ls j).flatten.reverse.prod) (fun j => hb (hh j) hc (hrot j))
  obtain ⟨cs,hcs,hvc,hec⟩ := controlled_rows (X:=X) (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) P (cut D) (Protects (source k) Prod.fst w)
    hL rows (fun j => ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod)
    (fun j => ⟨_,cut_schedule (hm j) (hy j) (hh j) hc,rfl⟩)
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
  · rw [List.length_append,← ht.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact allowed_rows _ _ ht (fun s h => (ha s h).1) _ h
    · exact allowed_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h⟩) _ h
  · intro y hy
    exact (List.mem_append.mp hy).elim (hvt y) (hvc y)
  · intro j
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (het j)).trans (hg j)

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Route Bill
section

/-! Size of the complete physical bank and its two static wire maps. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryPhysical QueryCapacity BitCircuit
open QueryPulseThreshold (threshold digits base)
open QueryCapacityPack (Seq)
variable {M d p L t n r : ℕ} {A : ℝ}

theorem wire_bound {K : ℕ} (hK : 0 < K) (hp : p ≤ L^t)
    (hd : Nat.clog 2 d ≤ L^t) (hl : 0 < L) :
    wiresCount p K d ≤ K * (11 * L^t) := by
  have hu : 1 ≤ L^t := Nat.one_le_pow _ _ hl
  rw [InteractionLayerLayout.wire_count]
  calc
    _ ≤ K * (2*p+5) + (K+K) + (K+K)*Nat.clog 2 d := by
      have hh := Nat.mul_le_mul_right (2*p+5) hK
      omega
    _ = K * (2*p+7+2*Nat.clog 2 d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left K (by omega)

theorem span_bound (l : List Slot) (hl : 0 < L) (hp : p ≤ L^t)
    (hs : ∀ g ∈ l, 0 < g.K ∧ Nat.clog 2 g.j ≤ L^t) :
    span p n l ≤ n + ((l.map Slot.key).map Prod.fst).sum * (11 * L^t) := by
  induction l with
  | nil => simp [span]
  | cons g l ih =>
    obtain ⟨hk,hj⟩ := hs g List.mem_cons_self
    have hu := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [span,List.map_cons,List.map_cons,List.sum_cons,add_mul]
    exact (Nat.add_le_add (wire_bound hk hp hj hl) hu).trans (le_of_eq (by
      simp only [Slot.key]
      omega))

theorem table_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) : span p n (table M {d}) ≤ n + M * L^(t+6) := by
  have hl := (base hL).1
  have ha := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hs (g : Slot) (hg : g ∈ table M {d}) : 0 < g.K ∧ Nat.clog 2 g.j ≤ L^t := by
    obtain ⟨hk,hj,_⟩ := table_mem.mp hg
    rw [Finset.mem_singleton.mp hj]
    exact ⟨bucket_pos hM hk,(Nat.le_add_right _ 1).trans
      (hb.trans (Nat.pow_le_pow_right (by omega) ht))⟩
  refine (span_bound _ (by omega) hp hs).trans ?_
  rw [table_map]
  apply Nat.add_le_add_left
  have hsizes : ({d} : Finset ℕ).card ≤ 2 := by simp
  have hh : 88 ≤ L^4 := (by decide : 88 ≤ 4^4).trans (Nat.pow_le_pow_left hl _)
  calc
    _ ≤ 2 * (L^2 * (4*M)) * (11*L^t) := Nat.mul_le_mul_right _
      ((requests_bill M hsizes).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)))
    _ = M * (L^t * L^2 * 88) := by ring
    _ ≤ M * (L^t * L^2 * L^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = M * L^(t+6) := by rw [← pow_add,← pow_add,Nat.add_assoc]

theorem routing_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hn : n ≤ M * L^t) :
    (768 + 3 * (n + width (Seq (2*M) d) + (n + (n + width (Seq (2*M) d))))) +
      (768 + 3 * (n + width (Seq (2*M) d) + span p n (table M {d}))) +
      width (QueryPhysical.Raw (2*M) 0) ≤ M * L^(t+10) := by
  let B := M * L^(t+6)
  have hl := (base hL).1
  have hpow (i : ℕ) (hi : i ≤ t+6) : M * L^i ≤ B :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi)
  have hn' := hn.trans (hpow t (by omega))
  have he := (InteractionLayerPrice.extra_bound hL hm).trans (hpow 4 (by omega))
  unfold InteractionLayerPrice.extra at he
  have hs := table_bound (n:=n) hL hM hm hd hp ht
  have h₁ : span p n (table M {d}) ≤ n+B := hs
  have h₂ : width (Seq (2*M) d) ≤ 2*B := by
    change width (Fin (2*M) → Fin d) ≤ 2*B
    rw [width_function,Fintype.card_fin,mul_assoc]
    have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left M ((Nat.le_add_right _ 1).trans hb)).trans
      (hpow 2 (by omega)))
  have h₃ : 16 ≤ B :=
    (show 16 ≤ L^2 from Nat.pow_le_pow_left hl 2).trans
      ((Nat.le_mul_of_pos_left _ hM).trans (hpow 2 (by omega)))
  have h₄ : B*256 ≤ M * L^(t+10) := by
    rw [show t+10 = t+6+4 by omega,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 4)
  omega

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lens
section

/-! Select each slot from an arbitrary superposition of complete rows.
Changing the selected word leaves all spectator bits invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical QueryCapacity
open NandCompiler (ket)
open GridFlagAux (turn pack_turn)
variable {n p M : ℕ} {g : Slot}

theorem table_nodup (M : ℕ) (sizes : Finset ℕ) : (table M sizes).Nodup := by
  rw [table,List.nodup_flatMap]
  refine ⟨?_,(Finset.nodup_toList _).imp ?_⟩
  · intro j _
    rw [List.nodup_flatMap]
    refine ⟨?_,(Finset.nodup_toList _).imp ?_⟩
    · intro K _
      exact (List.nodup_range).map (fun a b he => congrArg Slot.index he)
    · intro K J h g hk hj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hk
      obtain ⟨_,_,he⟩ := List.mem_map.mp hj
      exact h (congrArg Slot.K he.symm)
  · intro i j h g hi hj
    obtain ⟨_,_,hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨_,_,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,he⟩ := List.mem_map.mp hj
    exact h (congrArg Slot.j he.symm)

abbrev SlotBits (p : ℕ) := ∀ g : Slot, Bits (g.width p)

def rows (p : ℕ) (u : SlotBits p) (z : Bits n) : (l : List Slot) → Bits (span p n l)
  | [] => z
  | g::l => pack (flat (g.width p) (span p n l)) (rows p u z l) (u g)

theorem rows_eq (u v : SlotBits p) (z : Bits n) (l : List Slot)
    (he : ∀ g ∈ l, u g = v g) : rows p u z l = rows p v z l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [rows,rows,he g List.mem_cons_self,ih (fun k h => he k (List.mem_cons_of_mem _ h))]

theorem lens (p n : ℕ) {l : List Slot} (hd : l.Nodup) (hg : g ∈ l) :
    ∃ a, ∃ e : Model.Layout (span p n l) (g.width p) a,
      ∃ rest : SlotBits p → Bits n → Bits a,
        (∀ u z, rows p u z l = pack e (rest u z) (u g)) ∧
        (∀ u v z, (∀ h ∈ l, h ≠ g → u h = v h) → rest u z = rest v z) := by
  induction l with
  | nil => simp at hg
  | cons h l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hg with e|hg
    · subst h
      refine ⟨span p n l,flat (g.width p) (span p n l),fun u z => rows p u z l,
        fun _ _ => rfl,?_⟩
      intro u v z he
      exact rows_eq u v z l (fun h hh => he h (List.mem_cons_of_mem _ hh)
        (fun heq => hn (heq ▸ hh)))
    · obtain ⟨a,e,rest,hm,hr⟩ := ih hd hg
      refine ⟨a + h.width p,nest (turn (flat (h.width p) (span p n l))) e,
        fun u z => pack (flat a (h.width p)) (u h) (rest u z),?_,?_⟩
      · intro u z
        rw [rows,hm,pack_nest]
        exact (pack_turn (flat (h.width p) (span p n l)) (u h)
          (pack e (rest u z) (u g))).symm
      · intro u v z he
        exact congrArg₂ (pack (flat a (h.width p)))
          (he h List.mem_cons_self (fun heq => hn (heq ▸ hg)))
          (hr u v z (fun k hk => he k (List.mem_cons_of_mem _ hk)))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Owner
section

/-! Assign one physical occurrence to each paired row. The two binary masks
and every non-padding digit are projections of the same sorted payload. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryScan (Input len pair pair_mem pair_eq_iff)
open QueryCapacityPack QueryCapacity
open Model (Bits)
variable {M w d t : ℕ} {z : Input (2*M) w} {g : Slot} {i k : Fin (2*M)}

def owner (z : Input (2*M) w) (g : Slot) (i : Fin (2*M)) : Prop :=
  pair z i = i ∧ address z i = (g.K,g.index)

def slotOf (z : Input (2*M) w) (α : Fin (2*M) → ℕ) (i : Fin (2*M)) : Slot :=
  ⟨box z i,α (pair z i),placeAt z i (box z i)⟩

theorem unique_owner (hz : ∀ x, len z x ≤ M) (hi : owner z g i) (hk : owner z g k) : i = k :=
  hi.1.symm.trans (((pair_eq_iff z i k).mpr
    ((address_iff hz i k).mp (hi.2.trans hk.2.symm))).trans hk.1)

theorem get_owner (hz : ∀ x, len z x ≤ M) (α : Fin (2*M) → ℕ) (i : Fin (2*M)) :
    owner z (slotOf z α i) (pair z i) ∧ α (pair z i) = (slotOf z α i).j :=
  ⟨⟨(pair_eq_iff z _ _).mpr (pair_mem z i),(address_iff hz _ _).mpr (pair_mem z i)⟩,rfl⟩

theorem belongs {sizes : Finset ℕ} (hz : ∀ x, len z x ≤ M) {α : Fin (2*M) → ℕ}
    (ha : ∀ x, α x ∈ sizes) (i : Fin (2*M)) : slotOf z α i ∈ table M sizes :=
  table_mem.mpr ⟨(allotted hz i).1,ha _,(allotted hz i).2.2⟩

theorem owner_size (hz : ∀ x, len z x ≤ M) (hi : owner z g i) :
    g.K ∈ buckets M ∧ len z i ≤ g.K ∧ placeAt z i g.K = g.index := by
  have he : box z i = g.K := congrArg Prod.fst hi.2
  have hf : placeAt z i (box z i) = g.index := congrArg Prod.snd hi.2
  rw [← he]
  exact ⟨(allotted hz i).1,(allotted hz i).2.1,hf⟩

def readCell (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (g : Slot) (p : Fin g.K) : CellPair (Nat.clog 2 d) :=
  if hk : g.K ∈ buckets M then
    if hq : g.index * stride g.K + p.val < CapacityCircuit.N (2*M)
    then cell key τ u hk ⟨_,hq⟩ else ((false,0),(false,0))
  else ((false,0),(false,0))

theorem read_owner {key : Seq (2*M) d → Input (2*M) w} {u : Seq (2*M) d}
    (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M) (hi : owner (key u) g i) (p : Fin g.K) :
    readCell key τ u g p =
      ((mask (key u) i g.K false p,letter (key u) (digits u) i false p.val),
       (mask (key u) i g.K true p,letter (key u) (digits u) i true p.val)) := by
  obtain ⟨hk,_,ha⟩ := owner_size hz hi
  obtain ⟨q,hq,he⟩ := sorted_cell key τ u hz i hk (congrArg Prod.fst hi.2) p
  rw [ha] at hq
  have ht : g.index * stride g.K + p.val < CapacityCircuit.N (2*M) := hq ▸ q.isLt
  rw [readCell,dif_pos hk,dif_pos ht,show (⟨_,ht⟩ : Fin (CapacityCircuit.N (2*M))) = q
    from Fin.ext hq.symm]
  exact he

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Tags
section

/-! Retain the quantum branch tag during a shared pulse. A second copy
allows the same wires to feed the clock register of every occupied slot. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical BitCircuit
open QueryCapacityPack (Sector label embed Seq)
open InteractionLayerEvolve (Copies)
open SchurControl (store)
open NandCompiler (ket join)
variable {S X J : Type} [Fintype S] [DecidableEq S] [Fintype J]
  {n d m k f : ℕ} {τ : J → Bits n}

theorem keep {u : X → J → Space m} {v : X → J → Space k}
    (τ : J → Bits n)
    (h : Reach (fun a : X × J => u a.1 a.2) (fun a => v a.1 a.2) f) :
    Reach (fun x => store τ (u x)) (fun x => store τ (v x)) f := by
  obtain ⟨N,hm,hk,h₁,h₂,c,hc,he⟩ := h.left (fun a => τ a.2)
  refine ⟨N,hm,hk,h₁,h₂,c,hc,?_⟩
  intro x
  simp only [store,map_sum]
  exact Finset.sum_congr rfl (fun j _ => he (x,j))

def line (e : Fin k ≃ S) (t : Bits n) (v : Sector S d) :=
  ∑ y, v y • ket (join t (code (y ∘ e)))

def tagFee (k d n : ℕ) :=
  768 + 3 * (n + width (Seq k d) + (n + (n + width (Seq k d))))

theorem doubled (e : Fin k ≃ S) (τ : J → Bits n) (v : J → Sector S d) :
    store τ (fun j => line e (τ j) (v j)) =
      ∑ i : J × (S → Fin d), v i.1 i.2 • ket (join (τ i.1) (label e τ i)) := by
  rw [Fintype.sum_prod_type]
  simp only [store,line,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem duplicate (e : Fin k ≃ S) (hτ : Function.Injective τ) (v : X → J → Sector S d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => line e (τ j) (v x j))) (tagFee k d n) := by
  let u : J × (S → Fin d) → Bits n := fun a => τ a.1
  let y : J × (S → Fin d) → Bits (width (Seq k d)) := fun a => code (a.2 ∘ e)
  let z := label (d:=d) e τ
  have h : Copies z (fun a => join (u a) (z a)) :=
    (Copies.fst u y).pair (Copies.refl _)
  obtain ⟨N,h₁,h₂,h₃,h₄,c,hc,he⟩ := h.reach (Copies.snd u z)
  refine ⟨N,h₁,h₂,h₃,h₄,c,hc,?_⟩
  intro x
  dsimp only
  rw [doubled e τ (v x)]
  change run c (ReachPad h₁ (∑ i : J × (S → Fin d), v x i.1 i.2 • ket (z i))) =
    ReachPad h₂ (∑ i : J × (S → Fin d), v x i.1 i.2 • ket (join (u i) (z i)))
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun w => v x i.1 i.2 • w) (he i))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Share Bank
section

/-! Shared slot schedules with different representations in every length.
The packet decomposition, multiplicity of its terms and signed times may
vary with the branch. The ordered list of slots is the same for all. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open CountVacuum (tensor)
open GridFlagAux (turn)
open InteractionLayerRoute (Packet BankData start finish span linear_head linear_tail
  tail_schedule table table_map)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank)
variable {n p D M d G R : ℕ} {X : Type} {δ : ℝ} {lib : Library}
  {I : X → Type} [∀ x, Fintype (I x)]

theorem simultaneous (p : ℕ) (s : X → Bool → ℝ) (hs : ∀ x b, |s x b| ≤ 1)
    (l : List InteractionLayerRoute.Slot) (u : ∀ x, BankData (I x)) (z : ∀ x, I x → Space n)
    (hu : ∀ x, ∀ g ∈ l, ∀ i, (u x g i).good D) (a : ∀ x, I x → ℂ) :
    Schedule p D (l.map InteractionLayerRoute.Slot.key)
      (fun x => ∑ i, a x i • start p (s x) (u x) (z x) l i)
      (fun x => ∑ i, a x i • finish p D (s x) (u x) (z x) l i) := by
  induction l generalizing X with
  | nil => simp only [List.map_nil,Schedule,start,finish,InteractionLayerRoute.frame]
  | cons g l ih =>
    let y (x : X) := ∑ i, a x i • tensor ((u x g i).after p D (s x))
      (start p (s x) (u x) (z x) l i)
    refine ⟨y,⟨span p n l,flat (g.width p) (span p n l),?_⟩,?_⟩
    · intro x k
      change idealStep p g.K g.j D
        (split (flat (g.width p) (span p n l))
          (∑ i, a x i • tensor ((u x g i).before p (s x)) (start p (s x) (u x) (z x) l i)) k)
        (split (flat (g.width p) (span p n l))
          (∑ i, a x i • tensor ((u x g i).after p D (s x)) (start p (s x) (u x) (z x) l i)) k)
      rw [linear_head,linear_head]
      exact Packet.ideal p (s x) (hs x) (u x g) (hu x g List.mem_cons_self)
        (fun i => a x i * start p (s x) (u x) (z x) l i k)
    · apply tail_schedule (m:=g.width p) (n:=span p n l)
      change Schedule p D (l.map InteractionLayerRoute.Slot.key)
        (fun h : X × Bits (g.width p) => split (turn (flat (g.width p) (span p n l)))
          (∑ i, a h.1 i • tensor ((u h.1 g i).after p D (s h.1))
            (start p (s h.1) (u h.1) (z h.1) l i)) h.2)
        (fun h : X × Bits (g.width p) => split (turn (flat (g.width p) (span p n l)))
          (∑ i, a h.1 i • tensor ((u h.1 g i).after p D (s h.1))
            (finish p D (s h.1) (u h.1) (z h.1) l i)) h.2)
      simp only [linear_tail]
      exact ih (X:=X × Bits (g.width p)) (I:=fun h => I h.1)
        (fun h => s h.1) (fun h => hs h.1) (fun h => u h.1) (fun h => z h.1)
        (fun h r hr => hu h.1 r (List.mem_cons_of_mem _ hr))
        (fun h i => a h.1 i * (u h.1 g i).after p D (s h.1) h.2)

theorem grouped (hB : Bank lib p M d D G R δ) {sizes : Finset ℕ}
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {J : X × Positive M → Type} [∀ x, Fintype (J x)]
    (s : X × Positive M → Bool → ℝ) (hs : ∀ x b, |s x b| ≤ 1)
    (u : ∀ x, BankData (J x)) (z : ∀ x, J x → Space n)
    (hu : ∀ x, ∀ g ∈ table M sizes, ∀ i, (u x g i).good D)
    (a : ∀ x, J x → ℂ) (vac : X → ℂ)
    (hn : ∀ i, ‖collect vac (fun x => ∑ r, a x r •
      start p (s x) (u x) (z x) (table M sizes) r) i‖ ≤ 1) :
    Paid lib
      (collect vac (fun x => ∑ r, a x r • start p (s x) (u x) (z x) (table M sizes) r))
      (collect vac (fun x => ∑ r, a x r • finish p D (s x) (u x) (z x) (table M sizes) r))
      (capBill M*G) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by
  have h := simultaneous (I:=J) p s hs (table M sizes) u z hu a
  rw [table_map] at h
  obtain ⟨l,hl,hr⟩ := of_schedule h
  exact shared_bank hB vac hc hj hl (fun k i => hr (i,k)) hn

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Width Band
section

/-! Physical bucket, multiplicity and addresses for every positive length in a band. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryCapacity PrefixCoordinates InteractionLayerRoute
open InteractionLayerLedger.Comb (Dyadic axisFor)
variable {k M n t d : ℕ} {r : Row (Sites k)} (h : Dyadic r t)
  (hl : r.n ≤ 2^n) (i : Fin (n+1)) (j : Fin (2^n))

include h
theorem quotient :
    (∀ a ∈ left hl r.A r.B i j, a.1 = r.b ∧ a.2.val / 2^(t+i.val) = 2*j.val) ∧
    (∀ a ∈ right hl r.A r.B i j, a.1 = r.b ∧ a.2.val / 2^(t+i.val) = 2*j.val+1) := by
  cases i using Fin.cases with
  | zero =>
    exact ⟨fun a ha => let p := (sibling_addresses h hl j a).1.mp ha; ⟨p.1.1,p.2⟩,
      fun a ha => let p := (sibling_addresses h hl j a).2.mp ha; ⟨p.1.1,p.2⟩⟩
  | succ l =>
    have hq (a : Sites k) : a.2.val / 2^(t+l.succ.val) = ix t a / 2 / 2^l.val := by
      rw [Fin.val_succ,show t+(l.val+1) = t+1+l.val by omega,pow_add,pow_succ,
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      rfl

    constructor
    · intro a ha
      obtain ⟨ha,he⟩ := (interval_addresses h hl l j a).1.mp ha
      exact ⟨ha.1,(hq a).trans he⟩
    · intro a ha
      obtain ⟨ha,_,he⟩ := (interval_addresses h hl l j a).2.mp ha
      exact ⟨ha.1,(hq a).trans he⟩

theorem capacity (hk : k ≤ M) :
    let P := left hl r.A r.B i j
    let Q := right hl r.A r.B i j
    let K := scale M (t+i.val)
    P.card ≤ K ∧ Q.card ≤ K ∧
    ((P ∪ Q).Nonempty → (⟨K,d,j.val⟩ : Slot) ∈ table M {d}) := by
  obtain ⟨hp,hq⟩ := quotient h hl i j
  refine ⟨fits_capacity hk _ r.b _ hp,fits_capacity hk _ r.b _ hq,?_⟩
  rintro ⟨a,ha⟩
  refine table_mem.mpr ⟨scale_mem _ _,mem_singleton_self _,?_⟩
  apply slot_lt (a.2.isLt.trans_le hk)
  rcases mem_union.mp ha with h₁|h₂
  · exact (hp a h₁).2.ge
  · exact (Nat.le_succ _).trans_eq (hq a h₂).2.symm

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Evolve Cut
section

/-! Specializing the slot dynamics to a cut level. Physical letters have
their lower endpoint subtracted. A missing lane is always coded by zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel
open QueryCapacityPack (Sector)
variable {S : Type} [Fintype S] [DecidableEq S] {M K p d j m : ℕ}
    {rs : Layer S d} {r : Item S d}

def offset (m : ℕ) (l : Fin d) : Fin (interval m l).card ↪ Fin d where
  toFun u := ⟨(window m l).1 + u.val,by
    have h := u.isLt
    have he := interval_card m l
    have := window_bound m l
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem map_offset (m : ℕ) (l : Fin d) : univ.map (offset m l) = interval m l := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_map,card_univ,Fintype.card_fin])
  intro a ha
  obtain ⟨b,_,rfl⟩ := mem_map.mp ha
  have h := b.isLt
  have he := interval_card m l
  rw [mem_iff]
  change (window m l).1 ≤ (window m l).1 + b.val ∧
    (window m l).1 + b.val < (window m l).2
  omega

theorem cut_arms (e : Fin (2*M) ≃ S) (x : S → Fin d) (i : Fin (2*M))
    (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs) (hi : Hit e (x ∘ e) i r) :
    Arms (encode e rs m (x ∘ e)) i e x r.1.A r.1.B r.1.I := by
  constructor <;> intro a <;> rw [encode_live e _ i hl hs hr hi]
  · exact encode_false_iff e _ a hl hs hr
  · exact encode_true_iff e _ a hl hs hr

def origin (m : ℕ) (l : Fin d) : Fin (interval m l).card :=
  ⟨0,Finset.card_pos.mpr ⟨l,mem_self m l⟩⟩

def cutChart (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ) (x : S → Fin d) (i : Fin (2*M))
    (K : ℕ) :=
  chart (encode e rs m (x ∘ e)) i e K (offset m (x (e i))) x (origin m (x (e i)))

theorem cut_pulse (e : Fin (2*M) ≃ S) (x : S → Fin d) (i : Fin (2*M))
    (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs) (hi : Hit e (x ∘ e) i r)
    (hK : QueryScan.len (encode e rs m (x ∘ e)) i ≤ K)
    {o : S → Bool} {a b : Bool} (ha : ∀ l ∈ r.1.A, o l = a) (hb : ∀ l ∈ r.1.B, o l = b)
    (t : ElementaryFixed.W p) (D : ℕ) (s : ℝ) (v : Sector S d) :
    let c := cutChart e rs m x i K
    c.slice (QueryPrecision.evolution (MixedConnection.coupling o r.1.A r.1.B r.1.I) D s v) =
      InteractionLayerLayout.act D (control (encode e rs m (x ∘ e)) i K t (a ^^ b))
        (if a ^^ b then -s else s) (c.slice v) :=
  (cut_arms e x i hl hs hr hi).pulse
    ((map_offset m (x (e i))).trans ((hl.cells r hr).2 _ hi.2).symm)
      hK (hs.sep r hr) (origin m (x (e i))) t ha hb D s v

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Turn
section

/-! Static scan keys for a rotation. All letters of every participating
site are transported. Unused sites receive distinct singleton keys. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryScan (Input len freq)
variable {M n d : ℕ} (e : Fin (2*M) ≃ Sites M)
    (P Q : Fin n → Finset (Sites M))

def owner (s : Fin (2*M)) : Fin n ⊕ Fin (2*M) :=
  if h : ∃ l, e s ∈ P l ∪ Q l then .inl h.choose else .inr s

def rotationKey : Input (2*M) (BitCircuit.width (Fin (n+2*M))) :=
  fun s => (RectMark.addr (finSumFinEquiv (owner e P Q s)),decide (∃ l, e s ∈ Q l))

theorem owner_id (s t : Fin (2*M)) :
    (rotationKey e P Q s).1 = (rotationKey e P Q t).1 ↔ owner e P Q s = owner e P Q t := by
  simp only [rotationKey,RectMark.addr_inj.eq_iff,finSumFinEquiv.injective.eq_iff]

variable {P Q}
def Separated (P Q : Fin n → Finset (Sites M)) : Prop :=
  Pairwise fun i j => Disjoint (P i ∪ Q i) (P j ∪ Q j)

theorem Separated.unique (h : Separated P Q) {l r : Fin n} {s : Sites M}
    (hl : s ∈ P l ∪ Q l) (hr : s ∈ P r ∪ Q r) : l = r :=
  Classical.byContradiction fun hn => disjoint_left.mp (h hn) hl hr

theorem owner_iff (h : Separated P Q) (s : Fin (2*M)) (l : Fin n) :
    owner e P Q s = Sum.inl l ↔ e s ∈ P l ∪ Q l := by
  unfold owner
  split
  · rename_i hm
    rw [Sum.inl.injEq]
    exact ⟨fun he => he ▸ hm.choose_spec,fun hl => h.unique hm.choose_spec hl⟩
  · rename_i hm
    exact iff_of_false (by simp) (fun hl => hm ⟨l,hl⟩)

theorem rotation_arms (h : Separated P Q) (hd : ∀ l, Disjoint (P l) (Q l))
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l) (x : Sites M → Fin d) :
    Arms (rotationKey e P Q) i e x (P l) (Q l) univ := by
  have right (m : Fin (2*M)) (hm : e m ∈ P l ∪ Q l) :
      (rotationKey e P Q m).2 = true ↔ e m ∈ Q l := by
    change decide (∃ j, e m ∈ Q j) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj⟩
      have := h.unique hm (mem_union_right _ hj)
      exact this.symm ▸ hj
    exact fun hj => ⟨l,hj⟩
  constructor <;> intro m <;>
    rw [owner_id,(owner_iff e h _ l).mpr hi,owner_iff e h,and_iff_left (mem_univ _)]
  · constructor
    · rintro ⟨hm,hf⟩
      exact (mem_union.mp hm).resolve_right (fun hq => by
        have he := (right m hm).mpr hq
        simp [hf] at he)
    intro hp
    have hm : e m ∈ P l ∪ Q l := mem_union_left _ hp
    refine ⟨hm,?_⟩
    rw [Bool.eq_false_iff]
    exact fun ht => disjoint_left.mp (hd l) hp ((right m hm).mp ht)
  · exact ⟨fun ⟨hm,ht⟩ => (right m hm).mp ht,fun hq =>
      ⟨mem_union_right _ hq,(right m (mem_union_right _ hq)).mpr hq⟩⟩

theorem rotation_bound {b : Bool} (he : ∀ l, P l ∪ Q l ⊆ zone M b) (i : Fin (2*M)) :
    len (rotationKey e P Q) i ≤ M := by
  have h (c : Bool) : freq (rotationKey e P Q) i c ≤ M := by
    by_cases hl : ∃ l, e i ∈ P l ∪ Q l
    · let T := univ.filter (fun j : Fin (2*M) =>
          (rotationKey e P Q j).1 = (rotationKey e P Q i).1 ∧ (rotationKey e P Q j).2 = c)
      have hT (j : Fin (2*M)) (hj : j ∈ T) : (e j).1 = b := by
        have hh := (owner_id e P Q _ _).mp (mem_filter.mp hj).2.1
        rw [owner,owner,dif_pos hl] at hh
        split at hh
        · rename_i h
          exact (mem_filter.mp (he _ h.choose_spec)).2
        · contradiction
      have hI : Set.InjOn (fun j => (e j).2) T :=
        fun j hj k hk eq => e.injective (Prod.ext ((hT j hj).trans (hT k hk).symm) eq)
      change T.card ≤ M
      rw [← card_image_of_injOn hI]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    · have hT : univ.filter (fun j : Fin (2*M) =>
          (rotationKey e P Q j).1 = (rotationKey e P Q i).1 ∧
            (rotationKey e P Q j).2 = c) ⊆ {i} := by
        intro j hj
        have hh := (owner_id e P Q _ _).mp (mem_filter.mp hj).2.1
        rw [owner,owner,dif_neg hl] at hh
        split at hh
        · contradiction
        · exact mem_singleton.mpr (Sum.inr.inj hh)
      exact (card_le_card hT).trans (by rw [card_singleton]; have := i.isLt; omega)
  exact max_le (h false) (h true)

variable {b : Bool}

def rects (P Q : Fin n → Finset (Sites M)) (d : ℕ) (l : Fin n) :
    Rect (Sites M) (Fin d) := ⟨P l,Q l,univ⟩

theorem separated (h : Pulse (rects P Q d)) (blank : Fin d) : Separated P Q := by
  intro i l hne
  rcases h.2 hne with hs|hs
  · exact hs
  · exact (disjoint_left.mp hs (mem_univ blank) (mem_univ blank)).elim

theorem color (he : ∀ l, P l ∪ Q l ⊆ zone M b) (l : Fin n) :
    (∀ s ∈ P l, s.1 = b) ∧ (∀ s ∈ Q l, s.1 = b) :=
  ⟨fun _ h => (mem_filter.mp (he _ (mem_union_left _ h))).2,
    fun _ h => (mem_filter.mp (he _ (mem_union_right _ h))).2⟩

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Arms
section

/-! The actual masks, with arbitrary time and transpose controls, on both arms. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryScan QueryPhysical WordCasimir BlockWidth InteractionLayerRoute
variable {S : Type} [DecidableEq S] [Fintype S] {M K w d j D T : ℕ}
    {z : Input (2*M) w} {i : Fin (2*M)} {e : Fin (2*M) ≃ S}
    {α : Fin j ↪ Fin d} {x : S → Fin d} {A B : Finset S} {I : Finset (Fin d)}

theorem Arms.good (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (neg : Bool) (hw : T ≤ D)
    {v : V (2*M) d} (hA : Bound (A.map e.symm.toEmbedding) T v)
    (hB : Bound (B.map e.symm.toEmbedding) T v) :
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (chart z i e K α x u).slice (QueryFlow.physical e v)⟩ := by
  have hL : Bound (A.map e.symm.toEmbedding) D v := fun ξ => width_mono (hA ξ) hw
  have hR : Bound (B.map e.symm.toEmbedding) D v := fun ξ => width_mono (hB ξ) hw
  obtain ⟨hl,hr⟩ := h.sides hI hK hd u (ElementaryFixed.quant 0 0) neg
  exact ⟨Chart.fits _ e hl hL, Chart.fits _ e hr hR⟩

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Digits Induction
section

/-! Concatenate the physical QFT induction, sharing the same ancillary
bank at successive levels. All estimates hold on coherent input vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallDigits
open Model SmallCycleControl
open SmallLayer (Vec before)
open SmallGrowth (costLayer spaceLayer errorLayer)
open SmallCornersBits (cap)
open scoped Classical
variable {k N G L p : ℕ} {δ : ℝ}

theorem discard (h : SmallGrowth.Implements k N G δ) :
    Runs (fun x => SmallLayer.first k x) (fun x => SmallLayer.fourier (k+1) x)
      (fun x => ‖x‖) N (G + wires k) δ := by
  obtain ⟨hx,hy,c,hc,ec,_⟩ := h
  obtain ⟨d,hd,ed⟩ := drop hy
  have h' : Runs (fun x => SmallLayer.first k x) (fun x => SmallLayer.goal k x)
      (fun x => ‖x‖) N G δ := ⟨hx,hy,c,hc,ec⟩
  exact h'.exactEnd (z:=fun x => SmallLayer.fourier (k+1) x)
    ((Nat.le_add_left _ _).trans hy) d hd (fun _ => ed)

theorem layer (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L) :
    Runs (fun x => SmallLayer.first k x) (fun x => SmallLayer.fourier (k+1) x)
      (fun x => ‖x‖) (spaceLayer k L p) (costLayer k L p + wires k) (errorLayer k L p) :=
  discard (SmallGrowth.stage hk L p h)

def Fourier (k N G : ℕ) (δ : ℝ) :=
  Runs (@input k) (fun x => SmallLayer.fourier k x) (fun x => ‖x‖) N G δ

theorem lift_child (h : Fourier (k+1) N G δ) (hδ : 0 ≤ δ) :
    Runs (@input (k+2)) (fun x => SmallLayer.first (k+1) x) (fun x => ‖x‖)
      (registers (k+1)+N) G δ := by
  obtain ⟨hi,ho,c,hc,ec⟩ := h
  refine ⟨Nat.add_le_add_left hi _,Nat.add_le_add_left ho _,SchurControl.carry _ c,
    (SchurControl.length _ _).trans_le hc,fun x => ?_⟩
  have e (d : Digit (k+1)) := ec (slice x d)
  have u := SmallGrowth.carry_bound off (off_injective _) hi ho
    (fun d => input (slice x d))
    (fun d => SmallLayer.fourier (k+1) (slice x d))
    c hδ (fun d => by rw [input_norm]; exact e d)
  rw [← decompose,after_child] at u
  exact u.trans_eq (congrArg (fun t : ℝ => δ*t) (input_norm x))

def space (L p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => max (registers (k+1)+space L p (k+1)) (spaceLayer (k+1) L p)

def cost (L p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => cost L p (k+1) + (costLayer (k+1) L p + wires (k+1))

def loss (L p : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => loss L p (k+1) + errorLayer (k+1) L p

theorem loss_nonneg (L p : ℕ) (k : ℕ) : 0 ≤ loss L p (k+1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [loss]
    have h := SmallGrowth.loss_nonneg (k+1) L
    unfold errorLayer SmallLayer.err
    exact add_nonneg ih (by positivity)

theorem induction_circuit (k L p : ℕ) (h : ∀ j ≤ k, cap j ≤ 2^L) :
    Fourier (k+1) (space L p (k+1)) (cost L p (k+1)) (loss L p (k+1)) := by
  induction k with
  | zero =>
    refine ⟨le_rfl,le_rfl,[],le_rfl,fun x => ?_⟩
    have he : ReachPad (show size 1 ≤ 0 from le_rfl) (input x) =
        ReachPad (show SmallLayer.after 0 ≤ 0 from le_rfl) (SmallLayer.fourier 1 x) :=
      congrArg (ReachPad (show size 1 ≤ 0 from le_rfl)) (one x)
    have he' := sub_eq_zero.mpr he
    have hz : ‖(0 : Space 0)‖ ≤ (0:ℝ)*‖x‖ := by simp
    exact (congrArg norm he').trans_le hz
  | succ k ih =>
    exact (lift_child (ih (fun j hj => h j (Nat.le.step hj))) (loss_nonneg L p k)).thenRun
      (layer (Nat.succ_pos k) L p (h _ le_rfl))

end FourierSchur.SmallDigits

end
end

-- Small Cost Poly
section

/-! One polynomial for every precision-dependent primitive. In the
space estimate the path storage will use log n, not the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize Polynomial
open SmallValid (bits blocks)
open LabelConversion (digits)
variable {k L n : ℕ}

theorem eval_mono (P : Polynomial ℕ) {p q : ℕ} (h : p ≤ q) : P.eval p ≤ P.eval q := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [eval_add,eval_add]; exact Nat.add_le_add ha hb
  | monomial i a =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem compose_poly {f : ℕ → ℕ} (P : Polynomial ℕ) (hf : IsPolynomial f) :
    IsPolynomial (fun i => P.eval (f i)) := by
  obtain ⟨Q,e⟩ := hf
  exact ⟨P.comp Q,fun i => by rw [eval_comp,e]⟩

def tag (L : ℕ) := 192*((0+(2+0+(4*L+5)))+(0+2))+3*((L+1)+(L+1))
def prep (L : ℕ) := 1000000*(L+3)^3
def pulse (L : ℕ) :=
  tag L + 22*(prep L + YoungRotation.B.eval (L+2+(L+1)) + prep L) + tag L

theorem pulse_poly : IsPolynomial pulse := by
  have ht : IsPolynomial tag := by
    have he := ((const 2).add (const 0)).add (((const 4).mul index).add (const 5))
    have hh := (const 192).mul (((const 0).add he).add ((const 0).add (const 2)))
    have hi := index.add (const 1)
    exact hh.add ((const 3).mul (hi.add hi))
  have hp : IsPolynomial prep := (const 1000000).mul ((index.add (const 3)).pow 3)
  have hq := compose_poly YoungRotation.B ((index.add (const 2)).add (index.add (const 1)))
  exact (ht.add ((const 22).mul ((hp.add hq).add hp))).add ht

theorem pulse_bound (h : digits k ≤ L) : SmallCycleControl.budget k L ≤ pulse L := by
  have ht : SmallCycleControl.price k ≤ tag L := by
    change tag (digits k) ≤ _
    unfold tag
    gcongr
  have hp : SmallYoung.preprocessing (k+1) ≤ prep L := by
    change prep (digits k) ≤ _
    unfold prep
    gcongr
  have he : YoungRotation.B.eval (SmallYoung.w (k+1)+(L+1)) ≤
      YoungRotation.B.eval (L+2+(L+1)) :=
    eval_mono _ (Nat.add_le_add_right (Nat.add_le_add_right h _) _)
  unfold SmallCycleControl.budget SmallCycleControl.charge SmallYoung.fee pulse
  exact Nat.add_le_add (Nat.add_le_add ht (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add hp he) hp))) ht

def block (L : ℕ) := (L+1)^3
def span (L : ℕ) := 6*(L+1) + 4*block L^2*(L+1)
def poly (L : ℕ) :=
  1+(L+1)+block L+span L+block L^2*span L+buffer L^2+columns L+pulse L

theorem polynomial : IsPolynomial poly := by
  have hi := index.add (const 1)
  have hb : IsPolynomial block := hi.pow 3
  have hs : IsPolynomial span := ((const 6).mul hi).add (((const 4).mul (hb.pow 2)).mul hi)
  have h := ((((const 1).add hi).add hb).add hs).add ((hb.pow 2).mul hs)
  exact ((h.add (buffer_poly.pow 2)).add columns_poly).add pulse_poly

def memory (n L : ℕ) := n*(bits n + 1) + poly L
def work (n L : ℕ) := n*poly L

theorem covered (L : ℕ) :
    L+1 ≤ poly L ∧ block L ≤ poly L ∧ span L ≤ poly L ∧
    block L^2*span L ≤ poly L ∧ buffer L^2 ≤ poly L ∧ columns L ≤ poly L ∧ pulse L ≤ poly L := by
  unfold poly
  omega

end FourierSchur.SmallCost

end
end

-- Discrete Gaussian Arithmetic Score
section

/-! A rational approximation of the sine for the specified number of reflections. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits ElementarySeries
open scoped Real

def denom (b : ℕ) : ℝ := 4 * (2:ℝ)^(b+1) + 2

def sineHat (b p : ℕ) : ℝ :=
  (expPoly (expTerms p 5) Complex.I Complex.imLm).eval (piHat p / denom b)

theorem sine_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Small b) (hp : Small p) :
    Exact (fun a => sineHat (b a) (p a)) := by
  have hn := hp.exp_terms (Small.const 5)
  have h4 : Exact (fun _ : α => (4:ℝ)) := by simpa using (Small.const (α:=α) 4).exact
  have hd := (h4.mul (Exact.two.pow (hb.add (Small.const 1)))).add Exact.two
  exact (sine hn).value hn (fun _ => degree_exp (by unfold expTerms; omega) _ _)
    ((pi_exact hp).div hd)

theorem sine_error (b p : ℕ) :
    |sineHat b p - Real.sin (π / denom b)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by
  have hd : 1 ≤ denom b := by
    unfold denom
    linarith [show 0 ≤ (2:ℝ)^(b+1) by positivity]
  have hdp : 0 < denom b := by linarith
  have ht : ((2:ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ha := pi_error p
  have hr : |piHat p / denom b| ≤ (↑(5:ℕ):ℝ) := by
    rw [abs_div,abs_of_pos hdp]
    refine (div_le_self (abs_nonneg _) hd).trans ?_
    rw [abs_le] at ha ⊢
    push_cast
    constructor <;> linarith [Real.pi_pos,Real.pi_le_four]
  have he : |sineHat b p - Real.sin (piHat p / denom b)| ≤ ((2:ℝ)^(p+1))⁻¹ := by
    unfold sineHat
    generalize piHat p / denom b = x at hr ⊢
    have h := projection_error p 5 Complex.I Complex.imLm Complex.abs_im_le_norm
      (x:=x) (by simpa [norm_mul] using hr)
    rw [mul_comm Complex.I, Complex.exp_mul_I] at h
    simpa [Complex.imLm,← Complex.ofReal_sin,← Complex.ofReal_cos] using h
  rw [two_mul]
  refine (abs_sub_le _ (Real.sin (piHat p / denom b)) _).trans (add_le_add
    (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))) ?_)
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hdp]
  exact (div_le_self (abs_nonneg _) hd).trans ha

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Effective amplitude calibration with a single precision parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits
open scoped Real

def gain (b : ℕ) : ℝ := Real.sin (π / denom b) * 2^b * √(√2)

def gainHat (b p : ℕ) : ℝ :=
  sineHat b (p+b+4) * 2^b * rootHat (p+b+4)

theorem gain_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Small b) (hp : Small p) :
    Exact (fun a => gainHat (b a) (p a)) := by
  have h := (hp.add hb).add (Small.const 4)
  exact ((sine_exact hb h).mul (Exact.two.pow hb)).mul (root_exact h)

theorem pair_error (b p : ℕ) :
    |sineHat b p * rootHat p - Real.sin (π / denom b) * √(√2)| ≤
      16 * ((2:ℝ)^p)⁻¹ := by
  let s := Real.sin (π / denom b)
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have ht : ((2:ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hr : |rootHat p| ≤ 4 := by
    have h := abs_sub_abs_le_abs_sub (rootHat p) (√(√2))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    linarith [root_error p,root_bound]
  change |sineHat b p * rootHat p - s * √(√2)| ≤ _
  rw [show sineHat b p * rootHat p - s * √(√2) =
    (sineHat b p - s)*rootHat p + s*(rootHat p - √(√2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (sine_error b p) hr (abs_nonneg _) (by positivity))
    (mul_le_mul hs (root_error p) (abs_nonneg _) (by norm_num))).trans ?_
  linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]

theorem gain_error (b p : ℕ) : |gainHat b p - gain b| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [gainHat,gain,mul_right_comm (sineHat _ _),mul_right_comm (Real.sin _),← sub_mul,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^b)]
  refine (mul_le_mul_of_nonneg_right (pair_error b (p+b+4)) (by positivity : (0:ℝ)≤2^b)).trans_eq ?_
  rw [pow_add,pow_add]
  field_simp
  ring

theorem gain_bound (b : ℕ) : |gain b| ≤ 2 / 3 := by
  have hr : √(√2) ≤ 4 / 3 := by
    rw [Real.sqrt_le_iff,Real.sqrt_le_iff]
    norm_num
  have hs : |Real.sin (π / denom b)| * 2^b ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (by positivity : (0:ℝ)≤2^b)).trans ?_
    have hd : 0 < denom b := by unfold denom; positivity
    rw [abs_of_pos (by positivity : 0 < π / denom b),div_mul_eq_mul_div,div_le_iff₀ hd,
      denom,pow_succ]
    linarith [mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : (0:ℝ)≤2^b)]
  rw [gain,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by positivity : (0:ℝ)<2^b)]
  exact (mul_le_mul hs hr (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num)

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Exact signed cell coefficients and their binary coefficient-table generator. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Finset Polynomial

variable {α : Type} [Data α] {c j p w : α → ℕ} {θ : α → ℝ}

def entries (c : ℕ) : ℕ := 2*terms (c+4) 0 + 1
def upperPi (c : ℕ) : ℝ := piHat (2*c+16) + tolerance (2*c+16)

theorem terms_small (hc : Small c) : Small (fun a => terms (c a) 0) :=
  (((Small.const 30).mul ((((Small.const 2).mul hc).add (Small.const 0)).add
    (Small.const 4))).add hc).add (Small.const 3)

theorem entries_small (hc : Small c) : Small (fun a => entries (c a)) :=
  ((Small.const 2).mul (terms_small (hc.add (Small.const 4)))).add (Small.const 1)

theorem upper_exact (hc : Small c) : Exact (fun a => upperPi (c a)) := by
  have hp := ((Small.const 2).mul hc).add (Small.const 16)
  exact (pi_exact hp).add (Exact.two.pow hp).inv

theorem term_exact (hc : Small c) (hj : Small j) (hθ : Exact θ) :
    Exact (fun a => term (c a) (j a) (θ a)) :=
  ((hθ.neg.div (Exact.two.pow ((Small.const 2).mul hc))).pow hj).div
    (hj.factorial.mul (((Small.const 2).mul hj).add (Small.const 1)).exact)

theorem shape_coeffs (hc : Small c) (hθ : Exact θ) :
    Coeffs (fun a => shape (c a) (θ a)) := by
  apply Coeffs.sum (terms_small (hc.add (Small.const 4)))
    (fun a i => C (term (c a) i (θ a)) * ((X+1)^(2*i+1) - X^(2*i+1)))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have hn := ((Small.const 2).mul hi).add (Small.const 1)
  apply Coeffs.scale (term_exact (hc.comp h.fst) hi (hθ.comp h.fst))
  apply Coeffs.sub
  · simpa only [pow_one,map_one,one_mul] using
      Coeffs.binomial hn (Small.const 1) Exact.one Exact.one
  · simpa only [map_one,one_mul] using Coeffs.mono Exact.one hn

theorem shape_table (hc : Small c) (hw : Small w) (hp : Small p) :
    Fast (fun a => table (w a) (entries (c a)) (p a) 1 (shape (c a) (upperPi (c a)))) :=
  (shape_coeffs hc (upper_exact hc)).print hw (entries_small hc) hp (Small.const 1)

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Signed threshold quantization. The integer cut is clipped at both
ends, so out-of-range arithmetic error costs no extra factor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic

def cut (p : ℕ) (z : ℝ) : ℕ := min (2^(p+1)) ⌊(z+1)*2^p⌋₊

def mean (p k : ℕ) : ℝ := (2*k-(2:ℝ)^(p+1))/2^(p+1)

theorem cut_le (p : ℕ) (z : ℝ) : cut p z ≤ 2^(p+1) := min_le_left _ _

theorem mean_eq (p k : ℕ) : mean p k = (k:ℝ)/2^p - 1 := by
  rw [mean,pow_succ]
  field_simp

theorem cut_lt {p y : ℕ} (hy : y < 2^(p+1)) (z : ℝ) :
    y < cut p z ↔ (y:ℝ) + 1 ≤ (z+1)*2^p := by
  rw [cut,lt_min_iff,and_iff_right hy,← Nat.succ_le_iff,
    Nat.le_floor_iff' (by omega : y+1 ≠ 0),Nat.cast_succ]

theorem cut_error (p : ℕ) {z a ε : ℝ} (ha : |a| ≤ 1) (hz : |z-a| ≤ ε) :
    |mean p (cut p z) - a| ≤ ε + ((2:ℝ)^p)⁻¹ := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have he : 0 ≤ ε := (abs_nonneg _).trans hz
  have ht : 0 ≤ ((2:ℝ)^p)⁻¹ := by positivity
  rw [mean_eq,abs_le]
  constructor
  · by_cases h : cut p z < 2^(p+1)
    · have hh := not_le.mp (mt (cut_lt h z).mpr (lt_irrefl _))
      have hl := (lt_div_iff₀ (by positivity : (0:ℝ)<2^p)).mpr hh
      rw [add_div,one_div] at hl
      linarith
    · have h' := Nat.le_antisymm (cut_le p z) (not_lt.mp h)
      rw [h',Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_div_cancel_left₀ _ (by positivity)]
      linarith
  · cases h : cut p z with
    | zero => rw [Nat.cast_zero,zero_div]; linarith
    | succ y =>
      have hy : y < 2^(p+1) := by have := cut_le p z; omega
      have hl := (cut_lt hy z).mp (show y < cut p z by omega)
      rw [Nat.cast_succ]
      linarith [(div_le_iff₀ (by positivity : (0:ℝ)<2^p)).mpr hl]

end FourierSchur.DiscreteGaussianArithmetic
end

/-! The actual polynomial and threshold predicate. All widths, precision
counters and coefficients are shared across the entire superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Polynomial
open ElementaryPolynomial (evaluate precision)
open ElementaryFixed (val)
open DiscreteGaussianError (Within radius)

def scaled (c b p : ℕ) : Polynomial ℝ :=
  C (gainHat b (p+2)) * shape c (upperPi c)

def score {w : ℕ} (c b p : ℕ) (x : BitVec w) : ℝ :=
  if Within c x.toInt then val (evaluate w (entries c) p 2 (scaled c b p) x) else 0

def threshold {w : ℕ} (c b p : ℕ) (x : BitVec w) := cut p (score c b p x)

def wanted (c b : ℕ) (t : ℤ) : ℝ :=
  if Within c t then gain b * (shape c (upperPi c)).eval (t:ℝ) else 0

theorem scaled_degree (c b p : ℕ) : (scaled c b p).natDegree < entries c :=
  (natDegree_C_mul_le _ _).trans_lt (degree _ _)

theorem scaled_coeffs {α : Type} [Data α] {c b p : α → ℕ}
    (hc : Small c) (hb : Small b) (hp : Small p) :
    Coeffs (fun a => scaled (c a) (b a) (p a)) :=
  Coeffs.scale (gain_exact hb (hp.add (Small.const 2))) (shape_coeffs hc (upper_exact hc))

theorem scaled_table {α : Type} [Data α] {c b p w : α → ℕ}
    (hc : Small c) (hb : Small b) (hp : Small p) (hw : Small w) :
    Fast (fun a => table (w a) (entries (c a)) (p a) 2 (scaled (c a) (b a) (p a))) :=
  (scaled_coeffs hc hb hp).print hw (entries_small hc) hp (Small.const 2)

theorem radius_fast {α : Type} [Data α] {c : α → ℕ} (hc : Small c) :
    Fast (fun a => DiscreteGaussianError.radius (c a)) := by
  have hb := (((Small.const 2).mul (hc.add (Small.const 4))).add (Small.const 0)).add
    (Small.const 4)
  exact TMPair.nat_sqrt.comp (EffectiveLibraryBinary.nat_mul.comp
    ((A2TMSqrt.power ((Small.const 2).mul hc)).pair hb.binary))

theorem wanted_bound {c b : ℕ} {t : ℤ}
    (ht : Within c t → |(shape c (upperPi c)).eval (t:ℝ)| ≤ 3/2) :
    |wanted c b t| ≤ 1 := by
  unfold wanted
  split
  · rw [abs_mul]
    exact (mul_le_mul (gain_bound b) (ht ‹_›) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · norm_num

theorem score_error {w : ℕ} (c b p : ℕ) (x : BitVec w)
    (ht : Within c x.toInt → |(shape c (upperPi c)).eval (x.toInt:ℝ)| ≤ 3/2) :
    |score c b p x - wanted c b x.toInt| ≤ ((2:ℝ)^p)⁻¹ := by
  by_cases h : Within c x.toInt
  · rw [score,if_pos h]
    apply ElementaryPolynomial.eval_error p 2 (scaled_degree c b p) x
      ((wanted_bound ht).trans (by norm_num))
    rw [scaled,eval_mul,eval_C,wanted,if_pos h,← sub_mul,abs_mul]
    refine (mul_le_mul (gain_error b (p+2)) (ht h) (abs_nonneg _) (by positivity)).trans ?_
    rw [pow_add,pow_succ (2:ℝ) p]
    field_simp
    norm_num
  · simp only [score,wanted,if_neg h,sub_zero,abs_zero]
    positivity

theorem threshold_error {w : ℕ} (c b p : ℕ) (x : BitVec w)
    (ht : Within c x.toInt → |(shape c (upperPi c)).eval (x.toInt:ℝ)| ≤ 3/2) :
    |mean p (threshold c b p x) - wanted c b x.toInt| ≤ 2 * ((2:ℝ)^p)⁻¹ := by
  rw [two_mul]
  exact cut_error p (wanted_bound ht) (score_error c b p x ht)

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Print the rational hardware table from the original binary input.
One machine takes the full precision request on the ordinary Definition 2.1
tape. The running-time argument spends the circuit length on the index c. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open DiscreteGaussianError (radius)
open Polynomial (X eval_X)

def time (q : ℕ × ℕ) := q.1 + q.2 + (parameters.encode q.1).length

theorem index_writes : Writes time (query parameters)
    (fun q => code (Ix.mk q.1)) := by
  let C := fun _ : ℕ => ([] : Model.Circuit 0)
  have hx : Writes time (query parameters) (fun q => code q.1) := by
    exact (SmallUniform.binary_k C).reindex id X (fun q => by
      simp only [id_eq,C,charge,List.length_nil,eval_X,time]
      omega)
  have hn := TMPlaceCore.fast_unsigned.apply (u:=fun q : ℕ × ℕ => q.1) hx
  exact EffectiveLibraryArithmetic.decode (n:=fun q : ℕ × ℕ => q.1) hn X
    (fun q => by rw [eval_X,time]; omega)

def digits (c : ℕ) := 3*c+10

def packet (c b w : ℕ) :=
  (DiscreteGaussianError.radius c,table w (entries c) (digits c) 2 (scaled c b (digits c)))

theorem packet_fast {α : Type} [Data α] {c b w : α → ℕ}
    (hc : Small c) (hb : Small b) (hw : Small w) :
    Fast (fun a => packet (c a) (b a) (w a)) :=
  (radius_fast hc).pair (scaled_table hc hb
    (((Small.const 3).mul hc).add (Small.const 10)) hw)

theorem packet_writes {b w : ℕ → ℕ} (hb : Small (fun i : Ix => b i.val))
    (hw : Small (fun i : Ix => w i.val)) :
    Writes time (query parameters) (fun q => code (packet q.1 (b q.1) (w q.1))) :=
  (packet_fast (Small.of_fast (fast_id (α:=Ix))) hb hw).apply
    (u:=fun q : ℕ × ℕ => Ix.mk q.1) index_writes

theorem packet_charged {b w d : ℕ → ℕ} {C : ∀ c, Model.Circuit (d c)}
    (hb : Small (fun i : Ix => b i.val)) (hw : Small (fun i : Ix => w i.val))
    (hc : ∀ c, c ≤ (C c).length) :
    Writes (charge parameters C) (query parameters)
      (fun q => code (packet q.1 (b q.1) (w q.1))) := by
  exact (packet_writes hb hw).reindex id X (fun q => by
    simp only [id_eq,charge,time,eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hc q.1) _) _)

end FourierSchur.DiscreteGaussianArithmetic
end

/-! The signed threshold is a single fixed-width signed comparison. The
first operand is a zero extension and offset, the second an arithmetic shift. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open ElementaryFixed (W val)
open BitCircuit (HasCost)
variable {p d : ℕ}

def offset (d : ℕ) (y : BitVec (p+1)) : W d :=
  y.setWidth (2*d+4) + BitVec.ofInt _ (-(2:ℤ)^p)

theorem offset_value (hd : p ≤ d) (y : BitVec (p+1)) :
    (offset d y).toInt = (y.toNat:ℤ) - 2^p := by
  have he : y.setWidth (2*d+4) = BitVec.ofInt (2*d+4) y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.ofInt_natCast,BitVec.toNat_ofNat]
  rw [offset,he,← BitVec.ofInt_add,← sub_eq_add_neg]
  apply ElementaryBits.exact_cast (by omega)
  have hy : (y.toNat:ℤ) < 2^(p+1) := by exact_mod_cast y.isLt
  have ht : (2:ℤ)^p < 2^(2*d+4-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hy
  rw [abs_lt]
  constructor <;> omega

theorem compare_iff (hd : p ≤ d) (y : BitVec (p+1)) (z : W d) :
    y.toNat < cut p (val z) ↔ (offset d y).toInt < (z.sshiftRight (d-p)).toInt := by
  rw [cut_lt y.isLt,offset_value hd,BitVec.toInt_sshiftRight,
    ← ElementaryBits.floor_shift,← Int.add_one_le_iff,Int.le_floor,val]
  push_cast
  have hh : (2:ℝ)^d = 2^(d-p)*2^p := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [hh,add_mul,← div_div,div_mul_cancel₀ _ (by positivity)]
  constructor <;> intro h <;> linarith

def compareFee (d : ℕ) : ℕ :=
  4*(2*d+4)+7 + (8*(2*d+4+1)^2 + ((2*d+4)*2+2))

theorem compare_cost (hd : p ≤ d) :
    HasCost (fun x : BitVec (p+1) × W d => decide (x.1.toNat < cut p (val x.2)))
      (compareFee d) := by
  have hu := (ElementaryBits.zero_extend (p+1) (2*d+4)).comp
    (HasCost.fst (BitVec (p+1)) (W d))
  have ho := (BitArithmetic.add (2*d+4)).comp (hu.pair
    (HasCost.const _ (BitVec.ofInt (2*d+4) (-(2:ℤ)^p))))
  have hs := (ElementaryBits.shift_cost (2*d+4) (d-p) (by omega)).comp
    (HasCost.snd (BitVec (p+1)) (W d))
  simp only [compare_iff hd]
  exact ((ElementaryBits.compare (2*d+4) (by omega)).comp (ho.pair hs)).mono
    (by unfold compareFee; omega)

end FourierSchur.DiscreteGaussianArithmetic
end

/-! An explicit Boolean resource bound for the complete comparison on one
signed cell and an independent unsigned threshold register. The support
test is two integer comparisons even when the window exceeds the input. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open ElementaryFixed (W val)
open ElementaryPolynomial (precision gates evaluate eval_cost)
open BitCircuit (HasCost)
open DiscreteGaussianError (Within radius)
variable {w : ℕ}

def windowFee (w : ℕ) := 2*(2+(4*(w+2)+7))+1

theorem window_cost (c : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => decide (Within c x.toInt)) (windowFee w) := by
  let r : ℤ := min (radius c : ℤ) (2^w)
  have hr : |r| < 2^(w+2-1) := by
    rw [abs_of_nonneg (by unfold r; positivity : 0 ≤ r)]
    exact (min_le_right _ _).trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hx := (HasCost.id (BitVec w)).signExtend (w:=w+2) hw
  have hc := ElementaryBits.compare (w+2) (by omega)
  have hl := hc.comp (hx.pair (HasCost.const _ (BitVec.ofInt (w+2) (-r))))
  have hu := hc.comp (hx.pair (HasCost.const _ (BitVec.ofInt (w+2) r)))
  have he : (fun x : BitVec w => decide (Within c x.toInt)) =
      fun x => Bool.not (decide ((x.signExtend (w+2)).toInt < (BitVec.ofInt (w+2) (-r)).toInt)) &&
        decide ((x.signExtend (w+2)).toInt < (BitVec.ofInt (w+2) r).toInt) := by
    funext x
    rw [BitVec.toInt_signExtend_of_le (by omega),ElementaryBits.exact_cast (by omega) hr,
      ElementaryBits.exact_cast (by omega) (show |-r| < _ by rw [abs_neg]; exact hr)]
    have hi : x.toInt < 2^w := BitVec.toInt_lt.trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hlo := (abs_le.mp (ElementaryBits.abs_word x)).1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    change (-(radius c : ℤ) ≤ x.toInt ∧ x.toInt < (radius c : ℤ)) ↔
      (-r ≤ x.toInt ∧ x.toInt < r)
    rcases le_total (radius c : ℤ) (2^w) with hr' | hr'
    · rw [show r = (radius c:ℤ) from min_eq_left hr']
    · rw [show r = 2^w from min_eq_right hr']
      exact iff_of_true ⟨by omega,by omega⟩ ⟨hlo,hi⟩
  rw [he]
  exact (BitArithmetic.gate (fun x y => Bool.not x && y) hl hu).mono (by unfold windowFee; omega)

def prec (w c p : ℕ) := precision w (entries c) p 2

def kept (c b p : ℕ) (x : BitVec w) : W (prec w c p) :=
  if decide (Within c x.toInt) then evaluate w (entries c) p 2 (scaled c b p) x else 0

def keepFee (w c p : ℕ) :=
  windowFee w + (gates w (entries c) p 2+2) + (2*prec w c p+4)*3

theorem kept_cost (c b p : ℕ) (hw : 1 ≤ w) : HasCost (kept (w:=w) c b p) (keepFee w c p) :=
  (RoutingCircuit.select _).comp ((window_cost c hw).pair
    ((eval_cost w (entries c) p 2 hw (scaled c b p)).pair (HasCost.const _ 0)))

theorem kept_value (c b p : ℕ) (x : BitVec w) : val (kept c b p x) = score c b p x := by
  by_cases h : Within c x.toInt <;> simp [kept,score,h,val,prec]

def fee (w c p : ℕ) := keepFee w c p + compareFee (prec w c p)

theorem threshold_cost (c b p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : BitVec w × BitVec (p+1) => decide (z.2.toNat < threshold c b p z.1))
      (fee w c p) := by
  have hd : p ≤ prec w c p := by unfold prec precision; omega
  have hh := (compare_cost hd).comp ((HasCost.snd (BitVec w) (BitVec (p+1))).pair
    ((kept_cost c b p hw).comp (HasCost.fst (BitVec w) (BitVec (p+1)))))
  simp only [kept_value,Nat.zero_add] at hh
  exact hh

end FourierSchur.DiscreteGaussianArithmetic
end

end
