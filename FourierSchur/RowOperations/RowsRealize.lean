import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Foundations.GateBounds
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Hecke.InitialState
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Encodings.RectCorner
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.SchurTransform.MultisetShuffles
import Mathlib.Data.Nat.Factorial.BigOperators
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.DyadicFlag

-- Rows Realize
section

/-! # Recovering both standard tableaux from the two row words in Lemma 5.6

The column of a step is the number of earlier visits to its row.
Prefix monotonicity ensures that the resulting order respects the
partial order of the cells. Row and column numbers start at zero.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RowsRealize
open Tableaux HeckeEncoding
open BottomSort (rowAt)
open PathMarginals (turn)
open AlphabetRestriction (lengths)
open Finset

variable {k d : ℕ} {s : Shape k}

def count (w : Fin k → ℕ) (f i : ℕ) : ℕ :=
  (univ.filter fun j => j.val < f ∧ w j = i).card

def row (p : Labels k d) (b : Bool) (i : Fin k) : ℕ :=
  rowAt (turn b p).2.1 i

theorem row_lt (p : Labels k d) (b : Bool) (j : Fin k) : row p b j < d :=
  (BottomSort.row_bound _ _).trans_le (turn b p).1.property

theorem count_eq (p : Labels k d) (b : Bool) (f i : ℕ) :
    count (row p b) f i = CutLaw.input f b p i := by
  let T := (turn b p).2.1
  have h : CutLaw.input f b p i =
      ((path T (min f k)).filter fun a => (Tableaux.row a).val = i).card :=
    YoungPrefix.shape_weight (Nat.min_le_right f k) T (i+1) (Fin.last i)
  rw [h, count]
  refine Finset.card_bij (fun j _ => T.val.symm j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj, hw⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hw⟩
    rw [Equiv.apply_symm_apply]
    exact lt_min hj j.isLt
  · exact fun _ _ _ _ e => T.val.symm.injective e
  · intro a ha
    obtain ⟨ha, hr⟩ := mem_filter.mp ha
    refine ⟨T.val a, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, T.val.symm_apply_apply _⟩
    · exact (lt_min_iff.mp (mem_filter.mp ha).2).1
    · change (Tableaux.row (T.val.symm (T.val a))).val = i
      rw [Equiv.symm_apply_apply, hr]

theorem count_full (T : SYT s) : count (rowAt T) k = lengths s := by
  funext i
  change _ = BottomSort.count i s
  rw [BottomSort.count_positions i T]
  simp [count]

theorem rowAt_injective : Function.Injective (rowAt (s := s)) := by
  intro T U e
  suffices T.val.symm = U.val.symm from Subtype.ext (congrArg Equiv.symm this)
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ne (P Q : SYT s) (h : ∀ j, j < i → P.val.symm j = Q.val.symm j) :
        ¬ P.val.symm i < Q.val.symm i := by
      intro hlt
      have hi := Q.property hlt
      rw [Equiv.apply_symm_apply] at hi
      have hj := h _ hi
      rw [Equiv.symm_apply_apply] at hj
      exact hi.ne (P.val.symm.injective hj)
    have hr : Tableaux.row (T.val.symm i) = Tableaux.row (U.val.symm i) :=
      Fin.ext (congrFun e i)
    rcases le_total (col (T.val.symm i)) (col (U.val.symm i)) with h|h
    · exact (show T.val.symm i ≤ U.val.symm i from ⟨hr.le,h⟩).eq_of_not_lt (ne T U ih)
    · exact ((show U.val.symm i ≤ T.val.symm i from ⟨hr.ge,h⟩).eq_of_not_lt
        (ne U T (fun j hj => (ih j hj).symm))).symm

theorem ext {p q : Labels k d} (h : row p = row q) : p = q := by
  rcases p with ⟨⟨s,hs⟩,P,Q⟩
  rcases q with ⟨⟨u,hu⟩,U,V⟩
  have h₁ : rowAt P = rowAt U := congrFun h false
  have h₂ : rowAt Q = rowAt V := congrFun h true
  have he : s = u := HeckeBottom.shape_ext (by rw [← count_full P, ← count_full U, h₁])
  subst u
  rw [rowAt_injective h₁, rowAt_injective h₂]

/-- The n-th occurrence in a row is assigned the next free column there. -/
theorem count_step (w : Fin k → ℕ) (i : Fin k) {f : ℕ} (h : i.val < f) :
    count w i.val (w i) < count w f (w i) := by
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨hx, e⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, hx.trans h, e⟩
  · intro sub
    have hi := sub (mem_filter.mpr ⟨mem_univ i, h, rfl⟩)
    exact lt_irrefl _ (mem_filter.mp hi).2.1

theorem shape_for (w : Fin k → ℕ) (hd : ∀ j, w j < d) (ho : Antitone (count w k)) :
    ∃ s : Shape k, height s ≤ d ∧ ∀ i : Fin d, HighestWeight.shapeWeight s d i = count w k i := by
  let l : Fin d → ℕ := fun i => count w k i.val
  have hl : Antitone l := fun _ _ hij => ho hij
  have hk : (∑ i, l i) = k := by
    let v : Fin k → Fin d := fun j => ⟨w j, hd j⟩
    have hc (i : Fin d) : l i = (univ.filter fun j => v j = i).card := by
      simp only [l,count, Fin.isLt,true_and]
      congr 1
      apply filter_congr
      intro j _
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp_rw [hc]
    rw [← card_eq_sum_card_fiberwise (f := v) (by simp [Set.MapsTo]), card_univ, Fintype.card_fin]
  have hs := Partition.shape_of_partition l hl
  rw [hk] at hs
  obtain ⟨s,h₁,h₂⟩ := hs
  exact ⟨s,h₁,fun i => congrFun h₂ i⟩

theorem realize_one (w : Fin k → ℕ) (hd : ∀ j, w j < d)
    (ho : ∀ f, Antitone (count w f))
    (hs : ∀ i : Fin d, HighestWeight.shapeWeight s d i = count w k i) :
    ∃ T : SYT s, rowAt T = w := by
  have hc (j : Fin k) : ∃ c : Cell s,
      (Tableaux.row c).val = w j ∧ (col c).val = count w j.val (w j) := by
    let i : Fin d := ⟨w j, hd j⟩
    apply (Partition.in_row s i _).mp
    rw [hs i]
    exact count_step w j j.isLt
  choose a ha hb using hc
  have hle (i j : Fin k) (h : a i ≤ a j) : i ≤ j := by
    by_contra! hji
    have hr : (Tableaux.row (a i)).val ≤ (Tableaux.row (a j)).val := h.1
    have hc : (col (a i)).val ≤ (col (a j)).val := h.2
    rw [ha, ha] at hr
    rw [hb, hb] at hc
    exact (count_step w j (show j.val < i.val from hji)).not_ge ((ho i.val hr).trans hc)
  have bij : Function.Bijective a := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => le_antisymm (hle i j h.le) (hle j i h.ge),?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, s.property.1]
  let e := Equiv.ofBijective a bij
  have hm : StrictMono e.symm := by
    intro x y h
    refine lt_of_le_of_ne (hle _ _ ?_) (e.symm.injective.ne h.ne)
    change e (e.symm x) ≤ e (e.symm y)
    simpa only [Equiv.apply_symm_apply] using h.le
  exact ⟨⟨e.symm,hm⟩,funext ha⟩

/-- Yamanouchi words with matching final counts describe tableau pairs. -/
theorem realize (w : Bool → Fin k → ℕ) (hd : ∀ b j, w b j < d)
    (ho : ∀ b f, Antitone (count (w b) f)) (he : count (w false) k = count (w true) k) :
    ∃ p : Labels k d, row p = w := by
  obtain ⟨s,hs,hw⟩ := shape_for (w false) (hd false) (ho false k)
  obtain ⟨P,hP⟩ := realize_one (w false) (hd false) (ho false) hw
  rw [he] at hw
  obtain ⟨Q,hQ⟩ := realize_one (w true) (hd true) (ho true) hw
  refine ⟨⟨⟨s,hs⟩,P,Q⟩,?_⟩
  funext b
  cases b
  · exact hP
  · exact hQ

theorem count_antitone (p : Labels k d) (b : Bool) (f : ℕ) :
    Antitone (count (row p b) f) := by
  rw [show count (row p b) f = CutLaw.input f b p from funext (count_eq p b f)]
  exact AlphabetRestriction.lengths_mono _

theorem count_final (p : Labels k d) (b : Bool) : count (row p b) k = lengths p.1.val := by
  cases b
  · exact count_full p.2.1
  · exact count_full p.2.2

theorem characterization (w : Bool → Fin k → ℕ) :
    (∃! p : Labels k d, row p = w) ↔
      (∀ b j, w b j < d) ∧ (∀ b f, Antitone (count (w b) f)) ∧
      count (w false) k = count (w true) k := by
  constructor
  · rintro ⟨p,rfl,_⟩
    exact ⟨row_lt p, count_antitone p, (count_final p false).trans (count_final p true).symm⟩
  · rintro ⟨hd,ho,he⟩
    obtain ⟨p,hp⟩ := realize w hd ho he
    exact ⟨p,hp,fun q hq => ext (hq.trans hp.symm)⟩

end FourierSchur.RowsRealize

end
end

-- Row Halving Scale Route
section

/-! A routed implementation with charges on the **same** circuit.
The error is measured after embedding both vectors in the full physical
space, including any clean ancillary registers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical
variable {X : Type} {n m k R : ℕ} {δ ε B C : ℝ} {lib : Library} {l u : List ℕ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Trace (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

structure TracedMove (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) : Prop where
  iso : ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖
  circuit : ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended lib) c g l ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      ‖run c (ReachPad hn (∑ i, a i • x (f i))) - ReachPad hm (∑ i, a i • y (f i))‖ ≤
        δ * ‖∑ i, a i • x (f i)‖

theorem TracedMove.move (h : TracedMove lib x y B δ l) (hr : Priced lib R) :
    RectShift.Move x y (B + ((squares l*R:ℕ):ℝ)) δ := by
  obtain ⟨N,hx,hy,c,g,hg,hb,he⟩ := h.circuit
  refine ⟨h.iso,N,hx,hy,c,?_,he⟩
  exact (Nat.cast_le.mpr (priced (extended_priced hr) hb)).trans
    (by rw [Nat.cast_add]; exact add_le_add hg le_rfl)

namespace Trace

theorem local_gates (lib : Library) (h : Routed x y B δ) : Trace lib x y B δ [] := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  exact ⟨N,hx,hy,c,c.length,hc,.gates c,he⟩

theorem mono (h : Trace lib x y B δ l) (hB : B ≤ C) (he : δ ≤ ε) :
    Trace lib x y C ε l := by
  obtain ⟨N,hx,hy,c,g,hg,hb,hc⟩ := h
  exact ⟨N,hx,hy,c,g,hg.trans hB,hb,fun i => (hc i).trans he⟩

theorem both (h : Trace lib x y B δ l) :
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g l ∧ Billed (Extended lib) (dagger c) g l.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+squares l*R ∧
        (dagger c).length ≤ g+squares l.reverse*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ := by
  obtain ⟨N,hx,hy,c,g,hg,hb,hc⟩ := h
  refine ⟨N,hx,hy,c,g,hg,hb,hb.dagger,fun _ hr =>
    ⟨priced (extended_priced hr) hb,priced (extended_priced hr) hb.dagger⟩,fun i => ⟨hc i,?_⟩⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hc i

theorem symm (h : Trace lib x y B δ l) : Trace lib y x B δ l.reverse := by
  obtain ⟨N,hx,hy,c,g,hg,_,hb,_,hc⟩ := h.both
  exact ⟨N,hy,hx,dagger c,g,hg,hb,fun i => (hc i).2⟩

theorem trans (h : Trace lib x y B δ l) (h' : Trace lib y z C ε u) :
    Trace lib x z (B+C) (δ+ε) (l++u) := by
  obtain ⟨N,hx,hy,c,g,hg,hb,he⟩ := h
  obtain ⟨M,hy',hz,d,f,hf,ha,hd⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,_,hp,ep⟩ := hb.pad hN
  obtain ⟨q,_,hq,eq⟩ := ha.pad hM
  refine ⟨max N M,hx.trans hN,hz.trans hM,p++q,g+f,
    by rw [Nat.cast_add]; exact add_le_add hg hf,.seq hp hq,fun i => ?_⟩
  rw [run_append]
  have tri := dist_triangle (run q (run p (ReachPad (hx.trans hN) (x i))))
    (run q (ReachPad (hy.trans hN) (y i))) (ReachPad (hz.trans hM) (z i))
  simp only [dist_eq_norm] at tri
  refine tri.trans (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub, LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,
      LinearIsometry.norm_map]
    exact hd i

end Trace
end FourierSchur.RowHalvingScale

end
end

-- Shear End Register
section

/-! # E.3, normalized inputs and coherent occupation preparation

The controlled preparation only acts on the occupation wires and its
workspace. The reference and Hamiltonian index each label an orthogonal
block. No factor depending on either dimension enters the error.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ShearEndRegister

open Model Control GridFlagAux Finset BitCircuit CountLayout
open ExactThree (zeroBits ket ket_norm)
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearEndWires ShearEndLayout ShearEndAggregate ShearEndEncoder
open ShearGatesTensor (Joint)
open ShearGatesDecode (lift)
open LinearOccupationArray (N B)
open scoped Classical

variable {R : Type} [Fintype R] {n p κ t a : ℕ} {δ : ℝ}

theorem start_norm (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) :
    ‖start κ t s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 := by
  let f := fun u : Levels n => code (ShearEndWires.label u)
  have hf : Set.InjOn f s := by
    intro u hu v hv h
    exact inject hn hs hu hv (Encoding.inj h)
  let D := N (modes n) κ+t
  let C := B (modes n)
  have hh (i : Bits C) : split (flat D C) (start κ t s x) i =
      ∑ u ∈ s, x u • if i = f u then ket (zeroBits D) else 0 := by
    rw [start, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul,PiLp.smul_apply,branch_at]
    rfl
  rw [← (split (flat D C)).norm_map,PiLp.norm_sq_eq_of_L2]
  rw [← sum_subset (subset_univ (s.image f)) ?_,sum_image hf]
  · refine sum_congr rfl fun u hu => ?_
    rw [hh,sum_eq_single_of_mem u hu]
    · rw [if_pos rfl,norm_smul,ket_norm,mul_one]
    · exact fun v hv hne => by rw [if_neg (fun e => hne (hf hv hu e.symm)),smul_zero]
  · intro i _ hi
    rw [hh,sum_eq_zero]
    · simp
    · intro u hu
      rw [if_neg (fun h => hi (mem_image.mpr ⟨u,hu,h.symm⟩)),smul_zero]

def registered (κ t a : ℕ) (s : Finset (Levels n))
    (μ : R → Block n p → ℂ) (x : R → Block n p → Levels n → ℂ) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => clean _ a (register κ t s (μ r) (x r)))

theorem norm_one (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖registered κ t a s μ x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, PiLp.norm_sq_eq_of_L2, ← hμ]
  refine sum_congr rfl fun r _ => ?_
  change ‖clean _ a (register κ t s (μ r) (x r))‖^2 = _
  rw [LinearIsometry.norm_map,← (split (flat (SumWidth n κ t) (controlWidth n p))).norm_map,
    PiLp.norm_sq_eq_of_L2, ← (controls n p).sum_comp]
  refine sum_congr rfl fun h _ => ?_
  change ‖split _ (register κ t s (μ r) (x r)) (code h)‖^2 = _
  rw [read_register,norm_smul,mul_pow,start_norm hn s hs]
  by_cases hz : μ r h = 0
  · simp [hz]
  · rw [hx r h hz, mul_one]

def activeLayout (n p κ t a : ℕ) :
    Layout (widthAll n p κ t + a) (size n p (2*κ)) (t + B (modes n) + a) :=
  logical (d:=N (modes n) κ) (w:=controlWidth n p) (arrange n p (2*κ)) t (B (modes n)) a

def staged (n p κ t a : ℕ) (v : R → Space (size n p (2*κ))) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => embed (activeLayout n p κ t a) (v r))

def prepareGate (n p κ t a : ℕ) (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + a) :=
  insert (d:=N (modes n) κ) (t:=t) (b:=B (modes n)) (controlWidth n p) a J

theorem prepare_cost (J : Circuit (SumWidth n κ t)) :
    (prepareGate n p κ t a J).length = J.length := by
  exact insert_length _ _ _

theorem preparation (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t)) (hJ : Tested (κ:=κ) (t:=t) s δ J) (hδ : 0 ≤ δ)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖lift (prepareGate n p κ t a J) (registered κ t a s μ x) -
      staged n p κ t a (prepared (2*κ) s μ x)‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ r, ∑ h, ‖μ r h‖^2 * δ^2 := by
      refine sum_le_sum fun r _ => ?_
      rw [PiLp.sub_apply]
      change ‖run (prepareGate n p κ t a J) (clean _ a (register κ t s (μ r) (x r))) -
        embed (activeLayout n p κ t a) (atCell (2*κ) s (μ r) (x r))‖^2 ≤ _
      rw [activeLayout,prepareGate,insert_bound, ← (controls n p).sum_comp]
      refine sum_le_sum fun h _ => ?_
      change ‖run J (split (flat _ _) _ (code h)) -
        branch (zeroBits _) (clean _ _ (split (flat _ _) _ (code h)))‖^2 ≤ _
      rw [read_register, match_cells hn s hs, map_smul, map_smul, map_smul, ← smul_sub,
        norm_smul, mul_pow]
      by_cases hz : μ r h = 0
      · simp [hz]
      · have hu := hJ (x r h)
        rw [hx r h hz, Real.sqrt_one, mul_one] at hu
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, hμ, one_mul]

end FourierSchur.ShearEndRegister

end
end

-- Tensor Accuracy
section

/-! # Section 8. A single precision schedule for all four calls and the shear -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAccuracy
open GateBounds ShearEndEncoder

theorem restrict {D : GateBounds.Data} {l a : ℕ} {g e : ℝ}
    (h : (full D l).has g e) : (short D l a).has g e := by
  obtain ⟨k,c,hc,he⟩ := h
  refine ⟨k,c,hc,?_⟩
  rintro u v ⟨x,_,hu,hv⟩ h
  exact he u v ⟨x,fun j hj => False.elim (hj trivial),hu,hv⟩ h

theorem ratio {A b L : ℝ} (hb : 0 ≤ b) (hl : 1 ≤ L) :
    (b+1)*Real.exp (-(A+b)*L) ≤ Real.exp (-A*L) := by
  have h := (Real.add_one_le_exp b).trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hb hl))
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos (-(A+b)*L)).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem precision {A L : ℝ} (hA : 0 < A) (hl : 1 ≤ L) :
    let δ := Real.exp (-(A+10)*L)
    0 < δ ∧ δ ≤ 1/10 ∧ Real.exp (-(A+12)*L) ≤ δ/3 ∧
    4*δ+(2*(δ+δ)+δ) ≤ Real.exp (-A*L) := by
  have hb := ratio (A:=A) (show (0:ℝ) ≤ 10 by norm_num) hl
  have he := ratio (A:=A+10) (show (0:ℝ) ≤ 2 by norm_num) hl
  rw [show A+10+2 = A+12 by ring] at he
  have h := Real.exp_le_one_iff.mpr (show -A*L ≤ 0 by nlinarith)
  have hδ := Real.exp_pos (-(A+10)*L)
  dsimp
  exact ⟨hδ,by linarith,by linarith,by linarith⟩

theorem scale (A c : ℝ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ κ : ℕ, threshold A c * L ≤ κ ∧ (κ:ℝ) ≤ (threshold A c+1)*L := by
  have ht : 2 ≤ threshold A c := le_max_left _ _
  have hx := Nat.ceil_lt_add_one (show 0 ≤ threshold A c * L by nlinarith)
  exact ⟨_,Nat.le_ceil _,by linarith⟩

end FourierSchur.TensorAccuracy

end
end

-- C Build Program
section

/-! C.4. Boolean composition of the two scans, site evaluators and
exact precision promotion to the elimination circuit. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CBuild
open COneLaw CBuildBase CBuildLists CBuildBlocks BitCircuit
variable {m L : ℕ}

def compute (m L : ℕ) (q : Option Bool) (x : RawInput m L) : Band m L :=
  fun i => blocks L q (contexts m L x i)

def budget : Polynomial ℕ := CBuildLists.budget + CBuildBlocks.budget

theorem compute_cost (m L : ℕ) (q : Option Bool) :
    HasCost (compute m L q) (m * budget.eval L) := by
  have h (i : Fin m) := (blocks_cost L q).comp ((HasCost.id (Fin m → Context L)).get i)
  have hh := HasCost.tabulate (f := fun i (x : Fin m → Context L) => blocks L q (x i)) h
  rw [Fintype.card_fin,zero_add] at hh
  rw [budget,Polynomial.eval_add,Nat.mul_add]
  exact hh.comp (contexts_cost m L)

def streams (m L : ℕ) (x : RawInput m L) : CTwoPack.Input m L :=
  (compute m L none x,compute m L (some false) x,compute m L (some true) x)

def packed (m L : ℕ) (x : RawInput m L) : CTwoPack.Output m L :=
  CTwoPack.pack (streams m L x)

def packedBudget : Polynomial ℕ := (budget + (budget + budget)) + CTwoPack.budget

theorem packed_cost (m L : ℕ) :
    HasCost (packed m L) (m * packedBudget.eval L) := by
  simp only [packedBudget,Polynomial.eval_add,Nat.mul_add]
  exact (CTwoPack.pack_cost m L).comp ((compute_cost m L none).pair
    ((compute_cost m L (some false)).pair (compute_cost m L (some true))))

theorem choice (x : RawInput m L) (q : Option Bool) :
    CTwoPack.choose (streams m L x) q = compute m L q x := by
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

end FourierSchur.CBuild

end
end

-- Small Probability Estimate
section

/-! A.7. Every entry of the actual integer score table is a directed
approximation. This includes all padding entries and diagrams with a
single possible extension. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallProbability
open Tableaux SmallFourier SmallCorner SmallCornersBits Finset
open SmallPrepare (Estimate precision)
open scoped Classical
variable {k p L : ℕ} {s : Shape k}

theorem term_lower (i : Up s) (j : Fin (cap k)) :
    Lower (term p (book s) (up s i) j) (model i j) 1 := by
  by_cases h : j ∈ Set.range (down s)
  · obtain ⟨j,rfl⟩ := h
    rw [term,if_pos ((down_valid s _).mpr ⟨j,rfl⟩),model_at,← mate_pos]
    exact Lower.floor (ratio_range i j) (ratio_floor p i j)
  · rw [term,if_neg (mt (down_valid s j).mp h),model_else i j h]
    obtain ⟨h₀,h₁,h₂⟩ := Lower.one p
    exact ⟨h₀,h₁,h₂.trans zero_le_one⟩

theorem fold_lower (i : Up s) (l : List (Fin (cap k))) :
    Lower (fold p (term p (book s) (up s i)) l) (l.map (model i)).prod
      (2*l.length) := by
  induction l with
  | nil =>
    simp only [fold,List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,mul_zero]
    exact Lower.one p
  | cons j l ih =>
    rw [fold,List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    convert (term_lower i j).multiply ih using 1
    ring

theorem table_lower (s : Shape k) (i : Fin (cap k)) :
    Lower (out k p (book s) i) (prob s i) (2*cap k) := by
  by_cases h : i ∈ Set.range (up s)
  · obtain ⟨u,rfl⟩ := h
    have h₀ := fold_lower (p:=p) u univ.toList
    rw [prod_map_toList,paired,length_toList,card_univ,Fintype.card_fin] at h₀
    rw [out,if_pos ((up_valid s _).mpr ⟨u,rfl⟩),prob_up]
    exact h₀
  · rw [invalid s p i h,prob_else s i h]
    constructor <;> simp

theorem estimate (s : Shape k) :
    Estimate (L:=L) (out k (precision L) (book s)) (prob s) := by
  intro j
  have h := table_lower (p:=precision L) s j
  rw [SmallPrepare.weight]
  have hpos : (0:ℝ) < 2^precision L := by positivity
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr h.low)
  · rw [← mul_div_cancel_right₀ (prob s j) hpos.ne',← sub_div]
    exact div_le_div_of_nonneg_right h.high hpos.le

theorem prepare (k L : ℕ) (h : cap k ≤ 2^L) :
    let a := fun s : Shape k => out k (precision L) (book s)
    ∃ t, t ≤ SmallPrepare.price (cap k) L ∧
      ∃ c : Model.Circuit (BitCircuit.width (SmallPrepare.Scores (cap k) L) +
        SmallPrepare.digits (cap k) + t),
      c.length ≤ SmallPrepare.price (cap k) L ∧
        ∃ f : Shape k → SmallPrepare.Addr (cap k) → ℂ,
        COneCost.Column a f t c ∧
          ∀ s, ∑ z, ‖f s z - (Real.sqrt (SmallPrepare.spread (prob s) z) : ℂ)‖^2 ≤
            (5*(cap k:ℝ)*COneError.scale L)^2 :=
  SmallPrepare.circuit h _ prob total (fun s => estimate s)

end FourierSchur.SmallProbability

end
end

-- Query Capacity Pack
section

/-! # Lemma 6.1. End-to-end clean routing from the original alphabet

These circuits prepare and erase the entire capacity input, including
all metadata used to route the modified payloads back. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits Model NandCompiler QueryPhysical
variable {n d w t K : ℕ}

def size (n d w : ℕ) := w+Nat.clog 2 d+Nat.clog 2 (2*n+1)+1
def fee (n d w K : ℕ) := rawFee n d w K (n*QueryScan.rate n w)

theorem coherent {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i))))
      (packedState (fun x i => records key (time x i) (u x i)) β) (fee n d w K) :=
  coherent_raw hd hk (QueryScan.compile n w) time u β

theorem erase {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (packedState (fun x i => records key (time x i) (u x i)) β)
      (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i)))) (fee n d w K) :=
  (coherent hd hk time u β).symm

theorem join_bound {b : ℕ} (hn : 0 < n) (hb : b ≤ 2*size n d w) :
    joinCost n b ≤ n*(2000000*(size n d w)^3) := by
  let L := size n d w
  let a := width (Key n)
  let k := Nat.clog 2 (2*(n+n))
  have hL : 0 < L := by unfold L size; omega
  have hL₃ : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have ha : a ≤ 2*L := by
    change Nat.clog 2 (2*n+1)+(Nat.clog 2 (2*n+1)+1) ≤ 2*L
    unfold L size
    omega
  have hk : k ≤ L := by
    have h : k ≤ Nat.clog 2 (2*n+1)+1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have := Nat.le_pow_clog (by decide : 1 < 2) (2*n+1)
      omega
    unfold L size
    omega

  change b ≤ 2*L at hb
  have h₁ : SortedJoin.nodes a b (n+n) ≤ n*(1300000*L^3) := by
    have hs := SortedJoin.budget_bound a b (n+n) (by omega)
    have h' : SortedJoin.nodes a b (n+n) ≤ SortedJoin.budget a b (n+n) := by omega
    have hu : a+b+k ≤ 5*L := by omega
    exact h'.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
      (Nat.pow_le_pow_left hk 2)).trans_eq (by ring))
  have h₂ : 2+2*((a+1)*2+2)+(2+b*3) ≤ 26*L^3 := by omega
  calc
    joinCost n b = SortedJoin.nodes a b (n+n) + n*(2+2*((a+1)*2+2)+(2+b*3)) := by
      change n*2+((n+n)*((a+1)*2+2)+SortedJoin.nodes a b (n+n)+n*(2+b*3)) = _
      ring
    _ ≤ n*(1300000*L^3) + n*(26*L^3) := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
    _ ≤ n*(2000000*L^3) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

theorem fee_bound (hn : 0 < n) (d w K : ℕ) :
    fee n d w K ≤ 192*K+n*(2000000000000*(size n d w)^3) := by
  let b := Nat.clog 2 d
  let L := size n d w
  let j := Nat.clog 2 (2*n+1)
  let R := width (CapacityInput.Record n (bits b))
  let A := width (Seq n d)+width (Bundle n d w)
  have hL : 0 < L := by unfold L size; omega
  have hL₃ : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hb : b ≤ L := by unfold b L size; omega
  have hj : j ≤ L := by unfold j L size; omega
  have hw : w ≤ L := by unfold L size; omega
  have hc : bits b ≤ 2*L := by rw [bits_eq]; unfold b L size; omega

  have hR : R ≤ 5*L := by
    have h : R = j+(j+(j+bits b)) := by
      simp only [R,width_product,SortedJoin.width_word]
      rfl
    omega
  have hA : A ≤ n*(13*L^3) := by
    have e : A = n*b+(n*(w+1)+n*(j+(1+(j+(j+1))))+n*R) := by
      simp only [A,R,Seq,Bundle,Meta,Marks,QueryScan.Input,Raw,width_product,width_function,
        SortedJoin.width_word,Fintype.card_fin]
      rfl
    rw [e,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hs : QueryScan.rate n w ≤ 10000000000*L^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold L size; omega) _)
  have h₁ : joinCost n b ≤ n*(2000000*L^3) :=
    join_bound (d:=d) (w:=w) hn (by change b ≤ 2*L; omega)
  have h₂ : joinCost n (bits b) ≤ n*(2000000*L^3) := join_bound (d:=d) (w:=w) hn hc
  have h₃ : 2+R*3+width (Word b)*3+(7*b+9) ≤ 40*L^3 := by
    rw [SortedJoin.width_word]
    omega
  have h₄ := Nat.mul_le_mul_left n hs
  have h₅ := Nat.mul_le_mul_left n h₃
  have e : fee n d w K =
      192*(K+n*QueryScan.rate n w+(joinCost n b+joinCost n b+joinCost n (bits b))+
        n*(2+R*3+width (Word b)*3+(7*b+9))) + 3*A := by
    change 192*(K+n*QueryScan.rate n w+(joinCost n b + joinCost n b+n*(2+R*3))+
      (joinCost n (bits b)+n*(width (Word b)*3)+n*(7*b+9)))+3*A = _
    ring
  rw [e]
  change 192*(_+_)+3*A ≤ 192*K+n*(2000000000000*L^3)
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left 192 (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (le_refl K) h₄) (Nat.add_le_add (Nat.add_le_add h₁ h₁) h₂)) h₅))
    (Nat.mul_le_mul_left 3 hA))
  ring_nf
  gcongr
  norm_num

end FourierSchur.QueryCapacityPack

end
end

-- Small Rows Index
section

/-! A.7. Three lookups per diagram return the row number plus one,
and the two row lengths at a drop. The extra key k is reserved for
rows with no drop and has payload zero. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits Index)
open SmallValid (spanSize)
open SmallBatch (Realizes of_cost)
open scoped Classical
variable {k : ℕ}

def field (a : Option Bool) (x : Profile k) (j : Fin k) : Index k :=
  match a with
  | none => idx k (j.val+1)
  | some b => readRow x (if b then j.val+1 else j.val)

def stream (a : Option Bool) (x : Profile k) : Table (digits k) k :=
  indexed x (field a x)

def get (hk : 0 < k) (a : Option Bool) (x : Profile k) :=
  query hk (keys k) (stream a x)

theorem get_correct (hk : 0 < k) (a : Option Bool) (s : Shape k) :
    get hk a (profile s) = lookupValue s (field a (profile s)) :=
  aggregate_eq hk _ (fun i j _ h => (same_key s _ i j h).le) _ _ (hit s _)

def perRow (k : ℕ) :=
  2+2+(4*digits k+5) + (2+2) + (digits k+digits k)*3
def streamPrice (k : ℕ) := 2+k*rankStep k + k*perRow k
abbrev State (k : ℕ) := Profile k × (Fin (k+1) → Index k)

theorem field_cost (a : Option Bool) (j : Fin k) :
    HasCost (fun x : Profile k => field a x j) 2 := by
  cases a with
  | none => exact HasCost.const _ _
  | some b => exact read_cost _ _

theorem stream_cost (a : Option Bool) (k : ℕ) : HasCost (stream (k:=k) a) (streamPrice k) := by
  let tag (j : Fin k) (v : State k) :=
    if dropAt v.1 j.val then (v.2 j.castSucc,field a v.1 j) else (idx k k,(0 : Index k))
  have h (j : Fin k) : HasCost (tag j) (perRow k) := by
    let x := HasCost.fst (Profile k) (Fin (k+1) → Index k)
    let y := HasCost.snd (Profile k) (Fin (k+1) → Index k)
    have hd := (drop_cost k j.val).comp x
    have hu := (y.get j.castSucc).pair ((field_cost a j).comp x)
    have he := (select (Index k × Index k)).comp
      (hd.pair (hu.pair (HasCost.const _ (idx k k,(0 : Index k)))))
    have hw : width (Index k × Index k) = digits k + digits k :=
      congrArg₂ Nat.add (SortedJoin.width_word _) (SortedJoin.width_word _)
    simp only [Nat.zero_add,hw] at he
    exact he
  have ht := (rank_cost k).bind (HasCost.tabulate h)
  rw [Fintype.card_fin] at ht
  exact ht

def fieldRoom (k : ℕ) := width (Table (digits k) k) +
  (16*streamPrice k + scratch k (digits k) (cap k))
def fieldPrice (k : ℕ) := 2*(192*streamPrice k+width (Table (digits k) k)) +
  price k (digits k) (cap k)

theorem get_cost (hk : 0 < k) (a : Option Bool) :
    Realizes (get hk a) (fieldRoom k) (fieldPrice k) := by
  have hs : spanSize k+cap k ≤ 8*2^digits k := by
    have := LabelConversion.fits k
    have := SmallValid.span_le hk
    have := cap_k k
    omega
  have ht := (of_cost (stream_cost a k)).comp
    (query_cost hk (keys k) (Nat.succ_pos _) hs)
  unfold fieldRoom fieldPrice get
  exact ht

end FourierSchur.SmallRows

end
end

-- Hodge Basis
section

/-! # Equation (D.6). Signed complement on a normalized wedge

The column words need only give a valid rectangle. For the conventional
orientation use the increasing reference filling in each full column.
For the standard order-sum basis use increasing words on both halves.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeBasis
open RectSpec RectHodge Tableaux HodgeData
variable {k n v d : ℕ} {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}
  {E : Type} [AddCommMonoid E] [Module ℂ E]

def column (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (G : Word k d → E) (z : Word n d) :=
  ∑ x, (kernel m u a b x z / (factor m u : ℂ)) • G x

theorem synthesize (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (G : Word k d → E) (f : Word n d → ℂ) :
    ∑ z, f z • column m u a b G z = ∑ x, hodge m u a b f x • G x := by
  simp only [column,hodge,Finset.smul_sum,smul_smul,← mul_div_assoc,Finset.sum_div,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem signed_column (hf : fills m u a b) (hz : fills m u y z)
    (G : Word k d → E) (p : Stab u) :
    sign p.val • column m u a b G (z ∘ p.val) =
      (kernel m u a b y z / scale u) • wedge m y G := by
  let F := fun x => (kernel m u a b x (z ∘ p.val) / (factor m u:ℂ)) • G x
  have hF : ∀ x, ¬ fills u m (z ∘ p.val) x → F x = 0 := by
    intro x hx
    unfold F
    rw [kernel_zero hf (fun h => hx (RectHodge.flip h)),zero_div,zero_smul]
  change sign p.val • (∑ x, F x) = _
  rw [sum_fiber (RectHodge.flip (shifted hz p)) F hF,Finset.smul_sum,wedge,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold F
  rw [kernel_right hf,kernel_left hf,smul_smul,smul_smul,smul_smul,← mul_div_assoc,
    ← mul_assoc (sign p.val),sign_square,one_mul,scale_factor]
  congr 1
  change sign q.val * kernel m u a b y z / (scale m * scale u) =
    kernel m u a b y z / scale u * (scale m)⁻¹ * sign q.val
  field_simp [scale_ne]

theorem D6 (hf : fills m u a b) (hz : fills m u y z) (G : Word k d → E) :
    wedge u z (column m u a b G) = kernel m u a b y z • wedge m y G := by
  rw [wedge]
  simp only [signed_column hf hz G,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul,← scale_sq]
  congr 1
  change scale u * scale u * (scale u)⁻¹ * (kernel m u a b y z / scale u) = _
  field_simp [scale_ne]

end FourierSchur.HodgeBasis

end
end

-- Schur Wiring
section

/-! # Section 3.1. One coherent coset front end for all lengths through n -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit GateBounds
open Coset (Sorted Perm fullJ)
open Tableaux (Word)
open CosetPad (pad sorted perm)
open scoped Classical

variable {n d : ℕ}

theorem keep_ket {a : ℕ} (k : Fin (n+1)) (y : Bits a) :
    keep k (ket y) = ket (join (code k) y) := by
  rw [keep,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem start_eq (a : VariableInput n d) :
    wireStart a = ∑ k : Fin (n+1), ∑ x, a.val k x • ket (join (code k)
      ((SchurCode.code n (d+n)).input (pad (Nat.le_of_lt_succ k.isLt) x))) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [state,input_expansion,extendInput,CosetPad.sum_input _ _
    (fun x => ket ((SchurCode.code n (d+n)).input x))]
  simp only [keep,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem end_eq (a : VariableInput n d) :
    wireEnd a = ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val,
      fullJ (a.val k) μ g • ket (join (code k)
        (join (code (sorted (Nat.le_of_lt_succ k.isLt) μ).val)
          ((FourierCode.code n).input ⟨Fin.last n,perm (Nat.le_of_lt_succ k.isLt) g⟩))) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := CosetPad.sum_output (Nat.le_of_lt_succ k.isLt) (a.val k)
    (fun μ g => ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
  refine (congrArg (keep k) he).trans ?_
  simp only [keep,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem start (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (variableSource (n:=n) hd) wireStart (10000*overhead n d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := setup n d hn hd
  have hj (k : Fin (n+1)) (x : Word k.val d) :
      run c (ReachPad hx (ket (variableWord hd k x))) =
        ReachPad hy (ket (join (code k) ((SchurCode.code n (d+n)).input
          (pad (Nat.le_of_lt_succ k.isLt) x)))) := he ⟨k,x⟩
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  simp only [variableSource,start_eq,map_sum,map_smul,hj]

def variableTarget (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val, fullJ (a.val k) μ g •
    ket (variableFrame k (sorted (Nat.le_of_lt_succ k.isLt) μ).val g)

theorem finish (n d : ℕ) (hn : 2 ≤ n) :
    Reach (wireEnd (n:=n) (d:=d)) variableTarget (90000*overhead n d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := reframe n d hn
  have hj (k : Fin (n+1)) (μ : Sorted k.val (Fin d)) (g : Perm k.val) :
      run c (ReachPad hx (ket (join (code k)
        (join (code (sorted (Nat.le_of_lt_succ k.isLt) μ).val)
          ((FourierCode.code n).input ⟨Fin.last n,perm (Nat.le_of_lt_succ k.isLt) g⟩))))) =
        ReachPad hy (ket (variableFrame k (sorted (Nat.le_of_lt_succ k.isLt) μ).val g)) :=
    he ⟨k,(sorted (Nat.le_of_lt_succ k.isLt) μ).val,g⟩
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  simp only [variableTarget,end_eq,map_sum,map_smul,hj]

def wiringBudget (n d : ℕ) (δ : ℝ) :=
  budget n (d+n) δ + 100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)

theorem wiring (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (variableSource hd) (fun a : VariableInput n d =>
      ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val, fullJ (a.val k) μ g •
        ket (variableFrame k (sorted (Nat.le_of_lt_succ k.isLt) μ).val g))
      (wiringBudget n d δ) δ := by
  have h := ((start n d hn hd).close.trans (parallel n d hn hd δ hδ hδ')).trans
    (finish n d hn).close
  refine h.mono ?_ (by simp)
  rw [wiringBudget,Nat.mul_assoc 100000]
  unfold overhead bits
  omega

end FourierSchur.SchurFront

end
end

-- Rect FJ State
section

/-! # Lemma 5.2. Coherent Schur synthesis and the padded input words -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurFront RectRegisters
open scoped Classical
variable {n d v : ℕ}

abbrev UnitVec (n d v : ℕ) := {α : Branch n d v → ℂ // ∑ i, ‖α i‖^2 = 1}
abbrev All (n d : ℕ) := Σ k : Fin (n+1), SchurLabel k.val d

def regular (α : Branch n d v → ℂ) (l : All n d) : ℂ :=
  if h : width l.2.1 ≤ v then α ⟨l,h⟩ else 0

def amplitudes (α : Branch n d v → ℂ) (k : Fin (n+1)) (l : SchurLabel k.val d) :=
  regular α ⟨k,l⟩

theorem support (α : Branch n d v → ℂ) (k : Fin (n+1)) (l : SchurLabel k.val d)
    (h : ¬width l.1 ≤ v) : amplitudes α k l = 0 := dif_neg h

theorem expand {m : ℕ} (α : Branch n d v → ℂ) (p : ∀ k : Fin (n+1), SchurLabel k.val d → Space m) :
    (∑ i, α i • p i.val.1 i.val.2) = ∑ k, ∑ l, amplitudes α k l • p k l := by
  rw [← Fintype.sum_sigma' (α:=fun k : Fin (n+1) => SchurLabel k.val d) (fun k l => amplitudes α k l • p k l)]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have hn : ¬ width l.2.1 ≤ v := fun h => hl ⟨⟨l,h⟩,rfl⟩
    rw [support α _ _ hn,zero_smul]
  · intro i
    simp only [amplitudes,regular,dif_pos i.property]

def words (α : Branch n d v → ℂ) (k : Fin (n+1)) := synthesis (amplitudes α k)

theorem words_norm (α : Branch n d v → ℂ) :
    ∑ k, ∑ x, ‖words α k x‖^2 = ∑ i, ‖α i‖^2 := by
  simp only [words,synthesis_norm]
  rw [← Fintype.sum_sigma' (α:=fun k : Fin (n+1) => SchurLabel k.val d) (fun k l => ‖amplitudes α k l‖^2)]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have hn : ¬ width l.2.1 ≤ v := fun h => hl ⟨⟨l,h⟩,rfl⟩
    rw [support α _ _ hn,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · intro i
    simp only [amplitudes,regular,dif_pos i.property]

def input (α : UnitVec n d v) : VariableInput n d :=
  ⟨words α.val,(words_norm α.val).trans α.property⟩

theorem expand_src (hd : 2 ≤ d) (α : Branch n d v → ℂ) :
    (∑ i, α i • src hd i) = ∑ k, ∑ x, words α k x • ket (variableWord hd k x) := by
  rw [show (∑ i, α i • src hd i) = _ from expand α (basis hd)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [words,synthesis,Finset.sum_apply,Pi.smul_apply,Finset.sum_smul,basis,
    Finset.smul_sum,smul_assoc]
  rw [Finset.sum_comm]

theorem word_injective (hd : 2 ≤ d) :
    Function.Injective (fun i : VarWord n d => variableWord hd i.1 i.2) := by
  rintro ⟨k,x⟩ ⟨j,y⟩ h
  simp only [variableWord,Fisher.join_eq] at h
  have he : k = j := BitCircuit.Encoding.inj h.1
  subst j
  have h' : zeroWord hd k x = zeroWord hd k y := BitCircuit.Encoding.inj h.2
  have hxy : x = y := by
    funext i
    have hi := Nat.le_of_lt_succ k.isLt
    simpa only [zeroWord,Fin.val_castLE,dif_pos i.isLt] using congrFun h' (Fin.castLE hi i)
  rw [hxy]

theorem norm_src (hd : 2 ≤ d) (α : Branch n d v → ℂ) :
    ‖∑ i, α i • src hd i‖^2 = ∑ i, ‖α i‖^2 := by
  have h := congrArg (fun t : ℝ => t^2)
    (ShuffleLift.norm_basis _ (word_injective (n:=n) hd) (fun i => words α i.1 i.2))
  simp only [Fintype.sum_sigma,PiLp.norm_sq_eq_of_L2] at h
  rw [expand_src,PiLp.norm_sq_eq_of_L2]
  exact h.trans (words_norm α)

def contents (n d : ℕ) : SchurVariable.R n d :=
  fun k μ => pad k μ.val

theorem contents_injective (k : Fin (n+1)) : Function.Injective (contents n d k) := by
  intro x y h
  exact Subtype.ext (CosetPad.pad_injective (Nat.le_of_lt_succ k.isLt) h)

theorem contents_eq (k : Fin (n+1)) (μ : Coset.Sorted k.val (Fin d)) :
    contents n d k μ = (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val := rfl

end FourierSchur.RectFJ

end
end

-- Small Cycle Run
section

/-! A.7. The controlled coset cycle. The gate count accumulates over the
k adjacent transpositions, the size of the scratch bank does not. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Tableaux SmallFourier SmallYoung Model Control BitCircuit
open scoped Classical
variable {k n B : ℕ} {X : Type}

theorem bank {x y : X → Space n} (h : Reach x y B) :
    ∃ c : Circuit (n+B), c.length ≤ B ∧ ∀ i, run c (clean n B (x i)) = clean n B (y i) := by
  obtain ⟨N,hx,hy,hN,_,c,hc,he⟩ := h
  obtain ⟨C,hC,e⟩ := ReachPad_place hN c
  refine ⟨C,hC.trans_le hc,fun i => ?_⟩
  simpa only [ReachPad_comp,ReachPad_add] using
    (e (ReachPad hx (x i))).trans (congrArg (ReachPad hN) (he i))

abbrev Amps (k : ℕ) := Digit k → FourierLabel (k+1) → ℂ
abbrev wires (k : ℕ) := registers k + width (SmallValid.Label (k+1))
def budget (k p : ℕ) := charge k (fee (k+1) p)

def joint (z : Amps k) : Space (wires k) :=
  SchurControl.store off (fun d => input (z d))

def partialAction (i : Digit k) (z : Amps k) : Amps k :=
  fun d => action (partialCycle i d) (z d)

theorem energy (z : Amps k) :
    ‖joint z‖^2 = ∑ d, ‖input (z d)‖^2 :=
  SchurControl.energy off (off_injective k) _

theorem energy_eq (z : Amps k) : ‖joint z‖^2 = ∑ d, ∑ L, ‖z d L‖^2 := by
  rw [energy]
  simp only [input_norm,EuclideanSpace.norm_sq_eq]

theorem partial_norm (i : Digit k) (z : Amps k) :
    ‖joint (partialAction i z)‖ = ‖joint z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [energy,partialAction,action_norm]

theorem start_action (z : Amps k) : partialAction (Fin.last k) z = z := by
  funext d L
  rw [partialAction,start,action_one]

theorem finish_action (z : Amps k) : partialAction 0 z = fun d => action (cycle d) (z d) := by
  funext d
  rw [partialAction,finish]

def updated (i : Fin k) (z : Amps k) : Amps k :=
  fun d => if d < i.succ then action (Equiv.swap i.castSucc i.succ) (z d) else z d

theorem advance_action (i : Fin k) (z : Amps k) :
    updated i (partialAction i.succ z) = partialAction i.castSucc z := by
  funext d
  rw [updated,partialAction,partialAction,advance]
  split <;> simp only [action_mul]

def edited (i : Fin k) (c s : BitVec (w (k+1)) → ℝ) (z : Amps k) (d : Digit k) :=
  if d < i.succ then image i.castSucc i.succ c s (z d) else input (z d)

theorem approximate {p : ℕ} {c s : BitVec (w (k+1)) → ℝ}
    (hr : Reflection (k:=k+1) c s (YoungRotation.B.eval (w (k+1)+(p+1)))) (i : Fin k) :
    Reach joint (fun z => SchurControl.store off (edited i c s z)) (budget k p) := by
  have a := superposition (i:=i.castSucc) (j:=i.succ) rfl hr
  let T := Σ _ : Amps k, Digit k
  have h := controlled (a.reindex (fun j : T => j.1 j.2)) (fun j => j.2) i.succ
  have u := Reach.sum h (fun _ _ => (1:ℂ))
  simp only [one_smul] at u
  exact u

theorem edit_error (i : Fin k) (p : ℕ) (c s : BitVec (w (k+1)) → ℝ)
    (hc : ∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹)
    (hs : ∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹)
    (z : Amps k) :
    ‖SchurControl.store off (edited i c s z) - joint (updated i z)‖ ≤
      ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
  have he : SchurControl.store off (edited i c s z) - joint (updated i z) =
      SchurControl.store off (fun d => edited i c s z d - input (updated i z d)) := by
    simp only [joint,SchurControl.store,map_sub,Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he,SchurControl.energy _ (off_injective k),mul_pow,energy,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [edited,updated]
  split
  · apply (SmallYoung.error (i:=i.castSucc) (j:=i.succ) rfl _ _ _ (by positivity) hc hs).trans_eq
    rw [input_norm,pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]
  · rw [sub_self,norm_zero]
    positivity

theorem single (i : Fin k) (p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ budget k p ∧
      ∀ z : Amps k, ‖run c (clean _ _ (joint z)) - clean _ _ (joint (updated i z))‖ ≤
        ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
  obtain ⟨c,s,hc,hs,hr⟩ := YoungRotation.rotate (w (k+1)) (p+1)
  obtain ⟨C,hC,e⟩ := bank (approximate (c:=c) (s:=s) (p:=p) hr i)
  refine ⟨C,hC,fun z => ?_⟩
  rw [e,← map_sub,LinearIsometry.norm_map]
  exact edit_error i p c s hc hs z

end FourierSchur.SmallCycleControl

end
end

-- Small Erase
section

/-! A.7. Exact success row with a binary padded digit. The extra bit is
also the scratch flag used by the controlled cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallErase
open Model NandCompiler Control GridAmplification Real
open SmallCycleControl (Digit bits registers off)
open SKTwoRotation (lo hi lo_ne_hi)
open UniformDigitCoin (join_eq)
open scoped Classical
variable {m k : ℕ}

def rounds (m : ℕ) := ⌈Real.sqrt ((2^m : ℕ) : ℝ)⌉₊
def amplitude (m : ℕ) := sin (angle (rounds m)) * (Real.sqrt 2)^m

theorem length_scale (m : ℕ) :
    Real.sqrt ((2^m : ℕ) : ℝ) = (Real.sqrt 2)^m := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,mul_comm,
    pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_cast

theorem scale (m : ℕ) :
    1 ≤ rounds m ∧ (rounds m:ℝ) ≤ 2 * Real.sqrt ((2^m : ℕ):ℝ) ∧
      amplitude m ∈ Set.Icc (0:ℝ) 1 := by
  unfold amplitude
  rw [← length_scale]
  exact SmallAmplify.control (2^m) (show 0 < (2:ℕ)^m by positivity)

def tilt (m : ℕ) : Gate (m+1) :=
  ⟨1,.inl rfl,m,last m,COneRotation.rotate (arccos (amplitude m))⟩

theorem tilt_row (x : Bits m) :
    split (flat m 1) ((tilt m).act (ket (join x (zeros 1)))) (zeros 1) =
      (amplitude m : ℂ) • ket x := by
  obtain ⟨ha,hb⟩ := (scale m).2.2
  apply PiLp.ext
  intro y
  change (tilt m).act _ (join y lo) = _
  have he (s : Bits 1) : join y s = pack (last m) y s :=
    (MultiPhase.pack_swap y s).symm
  rw [he,← split_pack,tilt,Gate.act,extend_block]
  change COneRotation.turn (arccos (amplitude m)) (split (last m) _ y) lo = _
  rw [COneRotation.turn_lo,split_pack,split_pack,← he,← he,Real.cos_arccos (by linarith) hb]
  have ht : hi ≠ zeros 1 := lo_ne_hi.symm
  have hl : lo = zeros 1 := rfl
  by_cases h : x = y <;> simp [ket,join_eq,h,ht,hl,eq_comm]

theorem number_empty (m : ℕ) : BinaryQFT.number (zeros m) = 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    change 2 * BinaryQFT.number (zeros n) + 0 = 0
    rw [ih]

def digit (m : ℕ) : Circuit (m+1) :=
  [tilt m] ++ place (flat m 1) (BinaryQFT.transform m)

theorem digit_cost (m : ℕ) : (digit m).length ≤ 1 + (m^2+m) := by
  rw [digit,List.length_append,place_length]
  exact Nat.add_le_add_left (BinaryQFT.transform_cost _) _

theorem digit_row (x : Bits m) :
    run (digit m) (ket (join x (zeros 1))) (join (zeros m) (zeros 1)) =
      (sin (angle (rounds m)) : ℂ) := by
  rw [digit,run_append]
  change split (flat m 1) (run (place _ _) ((tilt m).act _)) (zeros 1) (zeros m) = _
  rw [place_run,tilt_row,map_smul,PiLp.smul_apply,smul_eq_mul]
  change (amplitude m : ℂ) * Generation.entry m (run (BinaryQFT.transform m)) (zeros m) x = _
  rw [BinaryQFT.transform_entry,number_empty]
  simp only [Errors.kernel,Errors.phase,Nat.cast_zero,mul_zero,zero_div,Complex.exp_zero,
    amplitude,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

def blank (k : ℕ) : Bits (registers k) := join (zeros (bits k)) (zeros 1)

theorem row (d : Digit k) :
    run (digit (bits k)) (ket (off d)) (blank k) =
        (sin (angle (rounds (bits k))) : ℂ) := by
  rw [SmallCycleControl.off,GridFlagAux.code_pair]
  exact digit_row (BitCircuit.code d)

end FourierSchur.SmallErase

end
end

-- Tensor Two
section

/-! # Section 8. Physical shuffles on the row and paired alphabets -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.TensorTwo
open Coset NandCompiler BitCircuit Model TensorBundle
open ShuffleRow TensorFiber
open scoped Classical
variable {X I A : Type} [Fintype I] [Encoding A] {l a d : ℕ} {δ : ℝ}

theorem runShuffle (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (q : I → A) (hq : Function.Injective q) (ψ : X → I → Row l d)
    (hn : ∀ x, ∑ i, ‖ψ x i‖^2 ≤ 1) :
    Routed (fun x => ∑ i, ∑ μ, ψ x i μ • ket (code (q i, μ.val)))
      (fun x => ∑ i, ∑ z, symmetric l (Fin d) (ψ x i) z • ket (code (q i,z)))
      (MultisetShuffle.budget l d δ) δ := by
  have h := TensorShuffle.joint hd he he' (fun i => code (q i))
    (Encoding.inj.comp hq) ψ hn
  simp only [SchurControl.store,TensorShuffle.start,TensorShuffle.finish,
    map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  simp only [GridFlagAux.code_pair]
  exact h

variable (q : I → A) (m : I → Tags l a) (f : X → I → Data l a → ℂ)

def start (x : X) :=
  ∑ i, ∑ y, f x i y • ket (code ((q i,y),(m i).val))

def middle (x : X) :=
  ∑ i, ∑ y, ∑ w, symmetric l (Fin (a+1)) (basis (m i) (f x i y)) w •
    ket (code ((q i,y),w))

def rotated (x : X) :=
  ∑ i, ∑ y, ∑ w, symmetric l (Fin (a+1)) (basis (m i) (f x i y)) w •
    ket (code (q i,scatter y w))

def target (x : X) :=
  ∑ i, ∑ μ, compress row val (m i) (f x i) μ • ket (code (q i,μ.val))

theorem first (hq : Function.Injective q) (ha : 2 ≤ a) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1) :
    Routed (start q m f) (middle q m f) (MultisetShuffle.budget l (a+1) δ) δ := by
  have hi : Function.Injective (fun z : I × Data l a => (q z.1,z.2)) :=
    fun _ _ h => Prod.ext (hq (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h := runShuffle (l:=l) (by omega : 2 ≤ a+1) he he' _ hi
    (fun x z => basis (m z.1) (f x z.1 z.2))
    (fun x => by simp only [Fintype.sum_prod_type,basis_norm]; exact hn x)
  have one (p : I) (y : Data l a) (x : X) :
      (∑ μ : Tags l a, basis (m p) (f x p y) μ • ket (code ((q p,y),μ.val))) =
        f x p y • ket (code ((q p,y),(m p).val)) := by
    rw [Finset.sum_eq_single (m p)]
    · simp [basis]
    · intro i _ hi'
      simp [basis,hi']
    · simp
  simp only [Fintype.sum_prod_type,one] at h
  exact h

theorem second (hq : Function.Injective q) (ha : 2 ≤ a) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1) (hf : ∀ x i, TensorFiber.Fixed (m i) (f x i)) :
    Routed (rotated q m f) (target q m f) (MultisetShuffle.budget l ((a+1)*a) δ) δ := by
  have h := runShuffle (l:=l) (by nlinarith : 2 ≤ (a+1)*a) he he' q hq
    (fun x i => compress row val (m i) (f x i))
    (fun x => by simp only [mass (hf x _)]; exact hn x)
  simp only [← Equiv.sum_comp (layout l a),Fintype.sum_prod_type,layout,
    Equiv.coe_fn_mk,amplitude (hf _ _)] at h
  exact h.symm

end FourierSchur.TensorTwo

end
end

-- Schur Back
section

/-! Equation (2.6) in the physical input layout of the Schur decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurBack
open Model NandCompiler BitCircuit Tableaux GateBounds
variable {n d K B : ℕ} {δ : ℝ}

abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

abbrev Spectra (n d : ℕ) := Coset.Sorted n (Fin d) → Coset.Spectrum (SYT (k:=n))

def physical (μ : Coset.Sorted n (Fin d)) (L : FourierLabel n) :
    Space (BitCircuit.width (DecodeBridge.Input n d)) :=
  ket (join (BitCircuit.code μ.val) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

def assemble (n d : ℕ) : Spectra n d →ₗ[ℂ] Space (BitCircuit.width (DecodeBridge.Input n d)) where
  toFun x := ∑ μ : Coset.Sorted n (Fin d), ∑ L : FourierLabel n,
    x μ L.1 L.2.1 L.2.2 • physical μ L
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => add_smul _ _ _
  map_smul' z x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply,smul_assoc]

def src (a : UnitInput n d) : Space (BitCircuit.width (DecodeBridge.Input n d)) :=
  ∑ μ : Coset.Sorted n (Fin d), ∑ L : FourierLabel n,
    CosetJoint.image a.val μ L.1 L.2.1 L.2.2 •
      ket (join (BitCircuit.code μ.val) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

def dst (a : UnitInput n d) : Space (SchurCode.code n d).wires :=
  load (SchurCode.code n d).output (Canonical.transform a.val)

theorem column (l : SchurLabel n d) :
    assemble n d (CosetJoint.joint l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
        physical (SchurBasis.μ l.2.1) ⟨l.1,T,l.2.2⟩ := by
  change (∑ μ : Coset.Sorted n (Fin d), ∑ L : FourierLabel n,
    CosetJoint.joint l μ L.1 L.2.1 L.2.2 • physical μ L) = _
  rw [Finset.sum_eq_single (SchurBasis.μ l.2.1)]
  · simp only [CosetJoint.joint,if_true,Fintype.sum_sigma]
    rw [Finset.sum_eq_single l.1]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single l.2.2]
      · simp [Coset.column,SchurBasis.coeff]
      · intro Y _ hy
        simp [Coset.column,hy]
      · simp
    · intro t _ ht
      simp [Coset.column,ht]
    · simp
  · intro μ _ hμ
    simp [CosetJoint.joint,hμ]
  · simp

theorem src_image (a : UnitInput n d) :
    src a = ∑ l, Canonical.transform a.val l • assemble n d (CosetJoint.joint l) := by
  change assemble n d (CosetJoint.image a.val) = _
  rw [CosetJoint.equation_2_6,map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

theorem norm_transform (a : UnitInput n d) :
    ‖WithLp.toLp 2 (Canonical.transform a.val)‖ = 1 := by
  rw [← Coherent.load_norm (SchurCode.code n d).output]
  refine Eq.trans ?_ a.property
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    Physical.load_inner,Physical.load_inner,Canonical.inner]

/-! The decoder's final padding is precisely the leading-wire inclusion
of the Schur output register. -/

theorem width_eq (n d : ℕ) :
    (SchurCode.code n d).wires + DecodeBridge.gap n d =
      BitCircuit.width (DecodeBridge.Input n d) :=
  DecodeBridge.output_width n d

theorem fits (n d : ℕ) :
    (SchurCode.code n d).wires ≤ BitCircuit.width (DecodeBridge.Input n d) :=
  (Nat.le_add_right _ _).trans_eq (width_eq n d)

theorem padded_zeros {m k : ℕ} (e : m+k = BitCircuit.width (DecodeBridge.Input n d))
    (x : Bits m) :
    DecodeBridge.padded (n:=n) (d:=d) e x = Reach.leading (BitCircuit.width (DecodeBridge.Input n d)) x := by
  change join x (zeros k) ∘ Fin.cast e.symm = _
  rw [Reach.leading_join]
  rfl

theorem padded_dst (a : UnitInput n d) :
    ReachPad (fits n d) (dst a) =
      ∑ l, Canonical.transform a.val l • ket (DecodeBridge.endCode l) := by
  rw [dst,SignPost.load_eq,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hp : DecodeBridge.endCode l = Reach.leading (BitCircuit.width (DecodeBridge.Input n d))
      ((SchurCode.code n d).output l) :=
    padded_zeros (n:=n) (d:=d) (width_eq n d) ((SchurCode.code n d).output l)
  rw [map_smul,ReachPad_ket,hp]
  rfl

theorem drop_padding (n d : ℕ) :
    Reach (fun a : UnitInput n d => ∑ l, Canonical.transform a.val l • ket (DecodeBridge.endCode l))
      dst (DecodeBridge.gap n d) := by
  refine ⟨BitCircuit.width (DecodeBridge.Input n d),le_rfl,fits n d,Nat.le_add_right _ _,
    (width_eq n d).ge,[],Nat.zero_le _,?_⟩
  intro a
  rw [ReachPad_self,padded_dst]
  rfl

/-! Section 3.1. The decoder acts on the whole joint Fourier image.
Its error is measured on normalized inputs to the Schur transform. -/

theorem src_expansion (a : UnitInput n d) :
    src a = ∑ l, Canonical.transform a.val l • DecodePhysical.src l := by
  rw [src_image]
  exact Finset.sum_congr rfl fun l _ => congrArg (Canonical.transform a.val l • ·) (column l)

theorem decoded (h : DecodePhysical.Decoded n d B δ) :
    Close (@src n d)
      (fun a => ∑ l, Canonical.transform a.val l • DecodePhysical.dst l) B δ := by
  obtain ⟨u,hu,c,hc,_,he⟩ := h
  refine Close.of_circuit c hu hc ?_
  intro a
  have h := (he (Canonical.transform a.val)).1
  rw [norm_transform,mul_one] at h
  rw [src_expansion]
  exact h

def budget (n d K : ℕ) := DecodePhysical.budget n d K + DecodeBridge.gap n d

theorem back (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : RefineCode.Prepared n d K δ) :
    Close (@src n d) dst (budget n d K) δ := by
  have h := decoded (DecodePhysical.decode hn hd hδ hp)
  simpa only [budget,add_zero] using h.trans (drop_padding n d).close

theorem gap_le (hn : 2 ≤ n) (d : ℕ) : DecodeBridge.gap n d ≤ CosetCode.sortCost n d := by
  apply (Nat.sub_le _ _).trans
  rw [DecodeBridge.input_width]
  have h := DecodePhysical.sort_units hn d
  unfold CosetCode.w at h
  omega

theorem budget_le (hn : 2 ≤ n) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 5000000000*n*(Nat.clog 2 d)*(Nat.clog 2 n + 1)^3 + 4*K := by
  have h := DecodePhysical.budget_le n hd K
  unfold budget DecodePhysical.budget
  unfold DecodePhysical.budget CosetCode.w at h
  nlinarith only [h,gap_le hn d,Nat.zero_le (CosetCode.sortCost n d)]

end FourierSchur.SchurBack

end
end

-- TM Eval
section

/-! # A.6. Polynomial-time numerical evaluation of every allowed word

The input is the requested precision, represented by the length of a bit
string, and a tagged list of library letters with their wire layouts.
The output encoding is the matrix of integer pairs used by the compiler.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library EffectiveLibraryBits SKEvaluateCore

theorem fast_initial (n : ℕ) :
    Fast (fun q : List Bool => initial n q.length) := by
  apply TMMatrix.assemble (fun q : List Bool => initial n q.length)
  intro i j
  by_cases he : i = j
  · simp only [initial, if_pos he]
    exact TMMultiply.fast_power_of_two.pair (fast_const 0)
  · simp only [initial, if_neg he]
    exact fast_const _

theorem fast_eval (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : SKCompiler.Access) (hy : SKCompiler.Reliable G Y) (hp : SKInput.Supplied G Y) :
    Fast (fun z : List Bool × TMList.Rows (TMLetter.Letter G n) =>
      SKCompiler.source Y n (z.2.vals.map TMLetter.Letter.g) z.1.length) := by
  exact finish Y
    (fast_raw hn Y hy (fast_initial n) (TMRead.fast_placed n Y hp)
      (TMMultiply.fast_multiply n) (fun A _ h => TMMatrix.size_le A h))
    (TMMultiply.fast_round n)

theorem fast_and_accurate (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : SKCompiler.Access) (hy : SKCompiler.Reliable G Y) (hp : SKInput.Supplied G Y) :
    let f := fun z : Input G n =>
      SKCompiler.source Y n (z.2.vals.map TMLetter.Letter.g) z.1.length
    Fast f ∧ ∀ z : Input G n, Accurate (run (z.2.vals.map TMLetter.Letter.g)) (f z) z.1.length := by
  intro f
  refine ⟨fast_eval n hn Y hy hp,fun z => ?_⟩
  exact SKEvaluate.accurate hn (feed Y n) _ _
    (fun g hg => hy g.active g.U (TMLetter.allowed _ g hg) _)

end FourierSchur.TMEval

end
end

-- TM Adjoint Gate
section

/-!
# Definition 2.1, taking the adjoint of a gate description

The input is exactly one gate record, with no width tag or other advice.
After extracting the addresses, the arity bit selects a matrix of size
two or four. Unused branches of the typed machine receive a zero matrix.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMAdjointGate
open Computability Model Model.Generation EffectiveLibraryBits
open EffectiveLibraryOutput (heading)
open TMPlaceCore (cat fast_unsigned)

theorem fast_adjoint (k : ℕ) : Fast (adjoint (k:=k)) := by
  apply TMMatrix.assemble
  intro i j
  have h := TMMatrix.coordinate (id : Numerators k → _) fast_id j i
  exact h.fst.pair (EffectiveLibraryBinary.int_neg.comp h.snd)

/-- Only the actual record is on the tape. In particular its ambient width
and the exact unitary are not additional inputs to the machine. -/
structure Entry where
  width : ℕ
  g : Gate width
  A : Numerators g.active

instance : Data Entry := ⟨fun e => record e.g e.A⟩

def large (e : Entry) := decide (e.g.active = 2)
def raw (e : Entry) := (large e,TMParse.wire e.g 0,TMParse.wire e.g 1,code e.A)

theorem fast_raw : Fast raw := by
  have h : Fast (code : Entry → Tape) := fast_id (α:=Entry)
  have he : (fun e : Entry => TMParse.extract (code e)) = raw := by
    funext e
    exact TMParse.extract_record e.g e.A
  rw [← he]
  exact TMParse.extract_fast.comp h

def one (e : Entry) : Numerators 1 :=
  if h : e.g.active = 1 then h ▸ e.A else 0

def two (e : Entry) : Numerators 2 :=
  if h : e.g.active = 2 then h ▸ e.A else 0

theorem fast_one : Fast one := by
  have he (e : Entry) : code (one e) = if large e then code (0 : Numerators 1) else code e.A := by
    rcases e with ⟨n,⟨k,hk,a,w,U⟩,A⟩
    rcases hk with rfl|rfl <;> rfl
  unfold Fast
  simp only [he]
  exact fast_raw.fst.branch (fast_const (code (0 : Numerators 1))) fast_raw.snd.snd.snd

theorem fast_two : Fast two := by
  have he (e : Entry) : code (two e) = if large e then code e.A else code (0 : Numerators 2) := by
    rcases e with ⟨n,⟨k,hk,a,w,U⟩,A⟩
    rcases hk with rfl|rfl <;> rfl
  unfold Fast
  simp only [he]
  exact fast_raw.fst.branch fast_raw.snd.snd.snd (fast_const (code (0 : Numerators 2)))

theorem fast_body : Fast (fun e : Entry => code (adjoint e.A)) := by
  have ht : Fast (fun e => code (adjoint (two e))) := (fast_adjoint 2).comp fast_two
  have ho : Fast (fun e => code (adjoint (one e))) := (fast_adjoint 1).comp fast_one
  have he : (fun e : Entry => code (adjoint e.A)) = (fun e =>
      if large e then code (adjoint (two e)) else code (adjoint (one e))) := by
    funext e
    rcases e with ⟨n,⟨k,hk,a,w,U⟩,A⟩
    rcases hk with rfl|rfl <;> rfl
  rw [he]
  exact fast_raw.fst.branch ht ho

theorem fast_header : Fast (fun e : Entry => heading e.g) := by
  have ha := fast_unsigned.comp fast_raw.snd.fst
  have hb := fast_unsigned.comp fast_raw.snd.snd.fst
  have he : (fun e : Entry => heading e.g) = (fun e =>
      if large e then [Γ'.bra] ++ unsigned 2 ++
        (unsigned (TMParse.wire e.g 0) ++ unsigned (TMParse.wire e.g 1))
      else [Γ'.bra] ++ unsigned 1 ++ unsigned (TMParse.wire e.g 0)) := by
    funext e
    rcases e.g.arity with h|h
    · simpa only [large,h,show decide ((1:ℕ) = 2) = false by decide,
        Bool.false_eq_true,if_false] using (TMParse.one_heading e.g h).1
    · simpa only [large,h,decide_true,if_true] using TMParse.two_heading e.g h
  rw [he]
  exact fast_raw.fst.branch (cat (fast_const _) (cat ha hb)) (cat (fast_const _) ha)

def output (e : Entry) := record e.g.dagger (adjoint e.A)

theorem output_eq (e : Entry) : output e = heading e.g ++ code (adjoint e.A) ++ [Γ'.ket] :=
  TMMatrix.record_eq e.g.dagger (adjoint e.A)

theorem fast_output : Fast output := by
  rw [show output = _ from funext output_eq]
  exact cat (cat fast_header fast_body) (fast_const _)

end FourierSchur.TMAdjointGate

end
end

-- TM Request Table
section

/-!
# A.6. Querying the target generator throughout the precision range

The very same machine that supplies the target descriptions is invoked on
every precision, with every occurrence in its original position. The cost
is charged to the enlarged circuit, which is at least as long as the target.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.TMRequestTable
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryTime
open EffectiveLibraryScan EffectiveLibraryLoop EffectiveLibraryBits TMList SKInput
open Polynomial

variable {ι σ : Type} {params : Encoding ι Bool} {width : ι → ℕ}
  {C : ∀ i, Circuit (width i)}
  {D : ∀ t : ι × ℕ, Circuit (width t.1+1)}
  {w : σ → ℕ} {x : σ → Tape} {i : σ → ι} {p k : σ → ℕ}

theorem row (L : ∀ i, List (Slot (width i)))
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hp : Writes w x (fun j => unary (p j)))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => description (L (i j)) (p j)) := by
  obtain ⟨P,hP⟩ := hi.output_bound
  obtain ⟨Q,hQ⟩ := hp.output_bound
  have hq : Writes w x (fun j => query params (i j,p j)) := by
    exact hi.append ((hi.then_apply (Poly.const [.comma])).append
      (EffectiveLibraryArithmetic.encode hp))
  apply hq.trans
  refine hu.reindex (fun j => (i j,p j)) (X+Q+P) ?_
  intro j
  have h₁ := hP j
  have h₂ := hQ j
  rw [List.length_map] at h₁
  rw [unary_length] at h₂
  rw [eval_add,eval_add,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (hc j) h₂) h₁

theorem rows (L : ∀ i, List (Slot (width i)))
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hk : Writes w x (fun j => unary (k j)))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => code (Rows.mk ((List.range (k j)).map (description (L (i j)))))) := by
  obtain ⟨P,hP⟩ := hi.output_bound
  obtain ⟨Q,hQ⟩ := hk.output_bound
  refine writes_tabulate (f:=fun j => description (L (i j))) hi hk ?_
  let J := {q : σ × ℕ // q.2 < k q.1}
  let y (t : J) := (params.encode (i t.val.1)).map Γ'.bit
  let z (t : J) := unary t.val.2
  let u (t : J) := pack (y t) (z t)
  have ha : Writes (fun t : J => w t.val.1) u (fun t => pack (y t) (z t)) := by
    apply poly_id.apply (Q:=2*P+1+Q)
    intro t
    have hh := hQ t.val.1
    rw [unary_length] at hh
    dsimp only [u]
    rw [pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
      ((unary_length t.val.2).le.trans (t.property.le.trans hh))
  exact row (i:=fun t : J => i t.val.1) (p:=fun t : J => t.val.2)
    L hu (writes_fst ha) (writes_snd ha) (fun t => hc _)

theorem length (L : ∀ i, List (Slot (width i)))
    (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => code (C (i j)).length) := by
  have hh := row (i:=i) (p:=fun _ => 0) L hu hi (hi.then_apply (Poly.const [])) hc
  have hz := TMTranspose.count_writes (N:=fun j => width (i j))
    (fun j => L (i j)) (fun _ => 0) hh
  have he (a : ι) : (L a).length = (C a).length := by rw [← hL,List.length_map]
  simp only [he] at hz
  exact EffectiveLibraryInteger.unsigned_iff.mp (EffectiveLibraryArithmetic.encode hz)

/-- All precisions from zero through the logarithmic budget plus 32.
There is no upper bound on the binary reciprocal r. -/
theorem table (L : ∀ i, List (Slot (width i)))
    (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hD : ∀ t, (C t.1).length ≤ (D t).length) :
    Writes (charge (requests params) D) (query (requests params))
      (fun t => unary (Nat.log 2 ((C t.1.1).length*(t.1.2+3)))) ∧
    Writes (charge (requests params) D) (query (requests params))
      (fun t => code (Rows.mk ((List.range (Nat.log 2 ((C t.1.1).length*(t.1.2+3))+33)).map
        (description (L t.1.1))))) := by
  have hi := TMRequest.original params D
  have hr := TMRequest.reciprocal params D
  have hc (t : (ι × ℕ) × ℕ) : (C t.1.1).length ≤ charge (requests params) D t :=
    (hD t.1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hT := length (i:=fun t : (ι × ℕ) × ℕ => t.1.1) L hL hu hi hc
  have hk := TMRequest.budget hT hr
  refine ⟨hk,?_⟩
  have hk' := EffectiveLibraryArithmetic.add (n:=fun _ => 33) hk
    (hk.then_apply (Poly.const (unary 33)))
  exact rows (i:=fun t : (ι × ℕ) × ℕ => t.1.1) L hu hi hk' hc

end FourierSchur.TMRequestTable

end
end

-- TM Transpose
section

/-! # A.6. Transposing precision-indexed descriptions to gate streams
Every stage, including the loop over gate indices, operates on a fixed
data type with no dependence on the input arity, length or precision.
On malformed tapes an absent record is read as the empty tape. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput
open TMParse (wire)

variable {n : ℕ}

abbrev Record := Bool × ℕ × ℕ × Rows Tape

def headTape (x : Rows Tape) : Tape := x.vals[0]?.getD []

theorem headTape_fast : Fast headTape :=
  (fast_get ([] : Tape)).comp (fast_id.pair (fast_const ([] : List Bool)))

def nthSlot (z : List Bool × Tape) :=
  TMParse.extract ((TMParse.split z.2).2.vals[z.1.length]?.getD [])

theorem nthSlot_fast : Fast nthSlot := by
  have h := fast_id (α:=List Bool × Tape)
  exact TMParse.extract_fast.comp ((fast_get ([] : Tape)).comp
    ((TMParse.split_fast.snd.comp h.snd).pair h.fst))

def row (z : Rows Tape × List Bool) : Record :=
  let r := nthSlot (z.2,headTape z.1)
  (r.1,r.2.1,r.2.2.1,Rows.mk (z.1.vals.map (fun t => (nthSlot (z.2,t)).2.2.2)))

theorem row_fast : Fast row := by
  have h := fast_id (α:=Rows Tape × List Bool)
  have r := nthSlot_fast.comp (h.snd.pair (headTape_fast.comp h.fst))
  have v := (fast_map nthSlot_fast.snd.snd.snd).comp (h.snd.pair h.fst)
  exact r.fst.pair (r.snd.fst.pair (r.snd.snd.fst.pair v))

def transpose (x : Rows Tape) : Rows Record :=
  Rows.mk ((positions (gateCount (headTape x)).length).vals.map (fun i => row (x,i)))

set_option maxHeartbeats 800000 in
theorem transpose_fast : Fast transpose := by
  have ht : Fast (fun x : Rows Tape => positions (gateCount (headTape x)).length) :=
    positions_fast.comp (gateCount_fast.comp headTape_fast)
  have h := (fast_map (f:=row) row_fast).comp ((fast_id (α:=Rows Tape)).pair ht)
  dsimp only at h
  unfold transpose
  exact h

def atPrecisions (ps : List ℕ) (s : Slot n) : Record :=
  (decide (s.g.active = 2),wire s.g 0,wire s.g 1,Rows.mk (ps.map (fun p => code (s.read p))))

def entry (k : ℕ) (s : Slot n) : Record := atPrecisions (List.range (k+33)) s

theorem nthSlot_description (L : List (Slot n)) (i : ℕ) (hi : i < L.length) (p : ℕ) :
    nthSlot (tick i,description L p) =
      (decide (L[i].g.active = 2),wire L[i].g 0,wire L[i].g 1,code (L[i].read p)) := by
  simp only [nthSlot,TMParse.split_description,tick_length,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,TMParse.extract_slot]

theorem row_description (L : List (Slot n)) (i : ℕ) (hi : i < L.length)
    (p : ℕ) (ps : List ℕ) :
    row (Rows.mk ((p::ps).map (description L)),tick i) = atPrecisions (p::ps) L[i] := by
  have hh : headTape (Rows.mk ((p::ps).map (description L))) = description L p := rfl
  simp only [row,hh,nthSlot_description L i hi,List.map_map,
    Function.comp_def,atPrecisions]

theorem transpose_all (L : List (Slot n)) (ps : List ℕ) (hne : ps ≠ []) :
    transpose (Rows.mk (ps.map (description L))) = Rows.mk (L.map (atPrecisions ps)) := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have hh : headTape (Rows.mk ((p::ps).map (description L))) = description L p := rfl
    rw [transpose,hh,gateCount_description,List.length_replicate]
    apply congrArg Rows.mk
    apply List.ext_getElem
    · simp [positions]
    intro i hi hj
    have hi' : i < L.length := by simpa using hj
    simp only [positions,List.getElem_map,List.getElem_range]
    exact row_description L i hi' p ps

theorem transpose_description (L : List (Slot n)) (k : ℕ) :
    transpose (Rows.mk ((List.range (k+33)).map (fun p => description L p))) =
      Rows.mk (L.map (entry k)) := by
  apply transpose_all
  intro he
  have h := congrArg List.length he
  rw [List.length_range,List.length_nil] at h
  omega

theorem transpose_writes {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (k : ι → ℕ)
    (h : Writes w x (fun i => code (Rows.mk ((List.range (k i+33)).map (description (L i)))))) :
    Writes w x (fun i => code (Rows.mk ((L i).map (entry (k i))))) := by
  have hw := transpose_fast.apply
    (u:=fun i => Rows.mk ((List.range (k i+33)).map (description (L i)))) h
  simpa only [transpose_description] using hw

end FourierSchur.TMTranspose

end
end

-- TM Advance
section

/-! # Running one stage on a polynomial-time finite-stack machine -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TMAdvance
open Model Generation Library EffectiveLibraryBits TMIndex TMStage TMList TMNet SKSelect
variable {G : Alphabet} {n : ℕ} {M : Read n}

def Checks (G : Alphabet) (M : Read n) : Prop :=
  (∀ t, Fast (fun z : List Bool × Numerators n × Book G n =>
    TMNet.find M z.1.length t z.2.1 z.2.2)) ∧
  Fast (fun z : List Bool × Book G n => squeeze M z.1.length z.2)

theorem update (hc : Closed G) (hm : Checks G M) (T : Book G n) :
    Fast (fresh hc M T) := by
  have hl := fast_id (α := History G n)
  have hk : Fast (fun L : History G n => u L.vals.length) := fast_length
  have ha := half hk
  have h₀ := TMIndex.get T hl (sub_const ha 2)
  have h₁ := TMIndex.get T hl (add_const ha 14)
  have h₂ := TMIndex.get T hl (add_const ha 30)
  have hj := TMWord.fast_join G n
  have ht := hj.comp (h₀.pair (hj.comp (h₁.pair h₂)))
  have hw := (TMWord.fast_words hc n (2^n-1)).comp ht
  have hs := hm.2.comp (hk.pair hw)
  simp only [TMIndex.length] at hs
  exact TMIndex.choose (p := fun L => L.vals.length < 100) (lt_const hk 100)
    (fast_const T) hs

abbrev S (G : Alphabet) (n : ℕ) := Input n × State G n

theorem step (hc : Closed G) (hm : Checks G M) (T : Book G n) :
    Fast (fun z : S G n => advance hc M T z.1 z.2) := by
  have hv := fast_id (α := S G n)
  have hl := hv.snd.fst
  have hk : Fast (fun z : S G n => u z.2.1.vals.length) := fast_length.comp hl
  have hb := (update hc hm T).comp hl
  have hh := fast_append.comp (hl.pair (fast_singleton.comp hb))
  have ha := add_const hk 32
  have hA := TMIndex.get (fun _ _ => (0,0)) hv.fst ha
  have hj := (TMWord.fast_join G n).comp ((fast_singleton.comp hv.snd.snd).pair hb)
  have hz : Fast (fun z : S G n => decide (z.2.1.vals.length = 0)) := by
    simpa only [Nat.lt_one_iff] using lt_const hk 1
  have hd := TMIndex.choose (p := fun z : S G n => z.2.1.vals.length = 0)
    hz (fast_const T) hj
  have hs := (hm.1 (65536+2)).comp (ha.pair (hA.pair hd))
  simp only [TMIndex.length] at hs
  exact hh.pair hs

end FourierSchur.TMAdvance

end
end

-- A2 TM Ratio
section

/-! # A.2. Polynomial-time exact fractions with variable-length sums and products -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Finset

def Represents (r : Pair) (v : ℝ) : Prop := 0 < r.2 ∧ v = (r.1:ℝ)/r.2

theorem Represents.add {r s : Pair} {x y : ℝ} (hr : Represents r x) (hs : Represents s y) :
    Represents (plus r s) (x+y) := by
  obtain ⟨h,rfl⟩ := hr
  obtain ⟨k,rfl⟩ := hs
  refine ⟨mul_pos h k, ?_⟩
  simp only [plus,Int.cast_add,Int.cast_mul]
  field_simp

theorem Represents.mul {r s : Pair} {x y : ℝ} (hr : Represents r x) (hs : Represents s y) :
    Represents (times r s) (x*y) := by
  obtain ⟨h,rfl⟩ := hr
  obtain ⟨k,rfl⟩ := hs
  refine ⟨mul_pos h k, ?_⟩
  simp only [times,Int.cast_mul,div_mul_div_comm]

variable {α β : Type} [Data α] [Data β] {f g : α → ℝ} {n : α → ℕ}

def Exact (f : α → ℝ) : Prop := ∃ r : α → Pair, Fast r ∧ ∀ a, Represents (r a) (f a)

theorem Exact.comp {h : β → α} (hf : Exact f) (hh : Fast h) :
    Exact (fun b => f (h b)) := by
  obtain ⟨r,hr,er⟩ := hf
  exact ⟨_,hr.comp hh,fun b => er (h b)⟩

theorem Exact.integer {f : α → ℤ} (hf : Fast f) : Exact (fun a => (f a:ℝ)) := by
  exact ⟨_,hf.pair (fast_const (1:ℤ)),fun a => by simp [Represents]⟩

theorem Small.exact (hn : Small n) : Exact (fun a => (n a:ℝ)) := by
  simpa using Exact.integer (nat_cast.comp hn.binary)

theorem Exact.zero : Exact (fun _ : α => (0:ℝ)) := by
  simpa using (Small.const (α:=α) 0).exact

theorem Exact.one : Exact (fun _ : α => (1:ℝ)) := by
  simpa using (Small.const (α:=α) 1).exact

theorem Exact.two : Exact (fun _ : α => (2:ℝ)) := by
  simpa using (Small.const (α:=α) 2).exact

theorem Exact.add (hf : Exact f) (hg : Exact g) : Exact (fun a => f a + g a) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  exact ⟨_,plus_fast.comp (hr.pair hs),fun a => (er a).add (es a)⟩

theorem Exact.mul (hf : Exact f) (hg : Exact g) : Exact (fun a => f a * g a) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  exact ⟨_,times_fast.comp (hr.pair hs),fun a => (er a).mul (es a)⟩

theorem Exact.neg (hf : Exact f) : Exact (fun a => -f a) := by
  obtain ⟨r,hr,er⟩ := hf
  refine ⟨_,(int_neg.comp hr.fst).pair hr.snd,fun a => ⟨(er a).1,?_⟩⟩
  simp only [(er a).2,Int.cast_neg,neg_div]

theorem Exact.sub (hf : Exact f) (hg : Exact g) : Exact (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Exact.branch {p : α → Prop} [DecidablePred p] (hp : Fast (fun a => decide (p a)))
    (hf : Exact f) (hg : Exact g) : Exact (fun a => if p a then f a else g a) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  refine ⟨_,hp.branch hr hs, fun a => ?_⟩
  simp only [decide_eq_true_eq]
  split
  · exact er a
  · exact es a

theorem Exact.inv (hf : Exact f) : Exact (fun a => (f a)⁻¹) := by
  obtain ⟨r,hr,er⟩ := hf
  have hz := int_eq.comp (hr.fst.pair (fast_const 0))
  refine ⟨_,hz.branch (fast_const ((0,1):Pair))
    ((int_mul.comp (hr.snd.pair hr.fst)).pair (int_mul.comp (hr.fst.pair hr.fst))),?_⟩
  intro a
  simp only [decide_eq_true_eq]
  rw [(er a).2]
  by_cases h : (r a).1 = 0
  · simp [h,Represents]
  · rw [if_neg h]
    refine ⟨mul_self_pos.mpr h,?_⟩
    simp only [Int.cast_mul,inv_div]
    exact (mul_div_mul_right _ _ (Int.cast_ne_zero.mpr h)).symm

theorem Exact.div (hf : Exact f) (hg : Exact g) : Exact (fun a => f a / g a) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Exact.sum (hn : Small n) (f : α → ℕ → ℝ)
    (hf : Exact (fun p : α × Ix => f p.1 p.2.val)) :
    Exact (fun a => ∑ i ∈ range (n a), f a i) := by
  obtain ⟨r,hr,er⟩ := hf
  let v := fun a i => r (a,⟨i⟩)
  refine ⟨_,fold_fast hn plus (0,1) plus_fast height_plus v hr,?_⟩
  intro a
  dsimp only
  induction n a with
  | zero => simp [fold,Represents]
  | succ j ih =>
    rw [fold,Finset.sum_range_succ]
    exact ih.add (er (a,⟨j⟩))

theorem Exact.prod (hn : Small n) (f : α → ℕ → ℝ)
    (hf : Exact (fun p : α × Ix => f p.1 p.2.val)) :
    Exact (fun a => ∏ i ∈ range (n a), f a i) := by
  obtain ⟨r,hr,er⟩ := hf
  let v := fun a i => r (a,⟨i⟩)
  refine ⟨_,fold_fast hn times (1,1) times_fast height_times v hr,?_⟩
  intro a
  dsimp only
  induction n a with
  | zero => simp [fold,Represents]
  | succ j ih =>
    rw [fold,Finset.prod_range_succ]
    exact ih.mul (er (a,⟨j⟩))

theorem Exact.pow (hf : Exact f) (hn : Small n) :
    Exact (fun a => f a ^ (n a)) := by
  have h := Exact.prod hn (fun a _ => f a) (hf.comp fast_id.fst)
  simpa using h

theorem Small.factorial (hn : Small n) : Exact (fun a => ((n a).factorial:ℝ)) := by
  have h := Exact.prod hn (fun _ i => ((i+1:ℕ):ℝ))
    (((Small.of_fast (fast_id (α:=α × Ix)).snd).add (Small.const 1)).exact)
  simp only [← Nat.cast_prod,Finset.prod_range_add_one_eq_factorial] at h
  exact h

theorem Small.choose {k : α → ℕ} (hn : Small n) (hk : Small k) :
    Exact (fun a => ((n a).choose (k a):ℝ)) := by
  have he (a : α) : ((n a).choose (k a):ℝ) =
      if k a ≤ n a then ((n a).factorial:ℝ) / ((k a).factorial * ((n a - k a).factorial:ℝ)) else 0 := by
    split
    · rename_i h
      apply (eq_div_iff (by positivity)).mpr
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    · rename_i h
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  simp only [he]
  exact Exact.branch (hk.le hn) (hn.factorial.div (hk.factorial.mul (hn.sub hk).factorial)) Exact.zero

end FourierSchur.A2TM

end
end

-- Query Capacity Track
section

/-! # Lemma 6.1. Bisection layers with their exact site and letter supports

Commutativity by itself would not imply that letters are used only once.
A track keeps the rectangles, their connection matrices and the permitted
alphabet sizes for each layer. Its interpretation is the exact product.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

abbrev Wire (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :=
  Rect S α × Op (Space S α)

def InBox (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (g : Wire S α) : Prop :=
  Disjoint g.1.A g.1.B ∧ g.1.sites ⊆ E ∧ g.1.I ⊆ I ∧
    ∃ J, C d g.1.A g.1.B g.1.I J h g.2

def Batch (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (B : Finset ℕ)
    (xs : List (Wire S α)) : Prop :=
  (∀ g ∈ xs, InBox d h E I g ∧ g.1.I.card ∈ B) ∧
    xs.Pairwise (fun g g' => Apart g.1 g'.1)

variable {g z : Wire S α} {xs ys : List (Wire S α)}

theorem InBox.mono (hg : InBox d h E I g) (hs : E ⊆ T) (ht : I ⊆ K) : InBox d h T K g :=
  ⟨hg.1,hg.2.1.trans hs,hg.2.2.1.trans ht,hg.2.2.2⟩

theorem InBox.apart (hg : InBox d h E I g) (hz : InBox d h F J z)
    (hd : Disjoint E F ∨ Disjoint I J) : Apart g.1 z.1 :=
  hd.imp (fun h => h.mono hg.2.1 hz.2.1) (fun h => h.mono hg.2.2.1 hz.2.2.1)

theorem InBox.commutes (hg : InBox d h E I g) (hz : InBox d h F J z)
    (hd : Apart g.1 z.1) : Commute g.2 z.2 := by
  obtain ⟨_,ha⟩ := hg.2.2.2
  obtain ⟨_,hb⟩ := hz.2.2.2
  exact cc hg.1 hz.1 ha hb (Or.symm hd)

theorem InBox.slice (hg : InBox d h E I g) : Slice d h E I g.2 := by
  obtain ⟨J,hj⟩ := hg.2.2.2
  exact ⟨_,_,_,J,hg.1,hg.2.1,hg.2.2.1,hj⟩

theorem Batch.pulse (hx : Batch d h E I B xs) :
    Pulse (fun i => (xs.get i).1) := by
  refine ⟨fun i => (hx.1 _ (List.get_mem _ _)).1.1,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact List.pairwise_iff_get.mp hx.2 i j h
  · exact Apart.symm (List.pairwise_iff_get.mp hx.2 j i h)

theorem Batch.combine (hx : Batch d h E I B xs) (hy : Batch d h F J B ys)
    (hd : Disjoint E F ∨ Disjoint I J) (he : E ⊆ T) (hf : F ⊆ T)
    (hi : I ⊆ K) (hj : J ⊆ K) : Batch d h T K B (xs ++ ys) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hm|hm
    · exact ⟨(hx.1 _ hm).1.mono he hi,(hx.1 _ hm).2⟩
    · exact ⟨(hy.1 _ hm).1.mono hf hj,(hy.1 _ hm).2⟩
  · exact List.pairwise_append.mpr ⟨hx.2,hy.2,
      fun _ hm _ hn => (hx.1 _ hm).1.apart (hy.1 _ hn).1 hd⟩

def Track (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → Op (Space S α) → Prop
  | [], X => X = 1
  | B :: bs, X => ∃ xs Y, Batch d h E I B xs ∧ Track d h E I bs Y ∧
      X = Y * (xs.map Prod.snd).prod

variable {bs cs : List (Finset ℕ)} {X Y : Op (Space S α)}

theorem idle (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : Track d h E I bs 1 := by
  induction bs with
  | nil => rw [Track]
  | cons b bs ih => rw [Track]; exact ⟨[],1,by simp [Batch],ih,by simp⟩

theorem Track.commutes (hx : Track d h E I bs X) (hz : InBox d h F J z)
    (hd : Disjoint E F ∨ Disjoint I J) : Commute X z.2 := by
  induction bs generalizing X with
  | nil => rw [Track] at hx; rw [hx]; exact Commute.one_left _
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨xs,Y,hxs,hy,rfl⟩ := hx
    refine (ih hy).mul_left (Commute.list_prod_left _ _ ?_)
    intro g hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
    exact (hxs.1 _ hw).1.commutes hz ((hxs.1 _ hw).1.apart hz hd)

theorem Track.par (hx : Track d h E I bs X) (hy : Track d h F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J) (he : E ⊆ T) (hf : F ⊆ T)
    (hi : I ⊆ K) (hj : J ⊆ K) : Track d h T K bs (X*Y) := by
  induction bs generalizing X Y with
  | nil =>
    rw [Track] at hx hy ⊢
    rw [hx,hy,one_mul]
  | cons b bs ih =>
    rw [Track] at hx hy ⊢
    obtain ⟨xs,U,hxs,hU,rfl⟩ := hx
    obtain ⟨ys,V,hys,hV,rfl⟩ := hy
    refine ⟨xs ++ ys,U*V,hxs.combine hys hd he hf hi hj,ih hU hV,?_⟩
    have hc : Commute (xs.map Prod.snd).prod V := by
      apply Commute.list_prod_left
      intro g hg
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
      exact (hV.commutes (hxs.1 _ hw).1 (hd.imp (fun h => h.symm) (fun h => h.symm))).symm
    rw [List.map_append,List.prod_append]
    simp only [mul_assoc,hc.left_comm]

theorem Track.seq (hx : Track d h E I bs X) (hy : Track d h E I cs Y) :
    Track d h E I (bs ++ cs) (Y*X) := by
  induction bs generalizing X with
  | nil =>
    rw [Track] at hx
    rwa [List.nil_append,hx,mul_one]
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨xs,Z,hxs,hz,rfl⟩ := hx
    rw [List.cons_append,Track]
    exact ⟨xs,Y*Z,hxs,ih hz,(mul_assoc _ _ _).symm⟩

theorem Track.rows (hx : Track d h E I bs X) :
    ∃ ls : List (List (Wire S α)), List.Forall₂ (Batch d h E I) bs ls ∧
      (ls.map fun xs => (xs.map Prod.snd).prod).reverse.prod = X := by
  induction bs generalizing X with
  | nil =>
    rw [Track] at hx
    exact ⟨[],.nil,hx.symm⟩
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨xs,Y,hxs,hy,rfl⟩ := hx
    obtain ⟨ls,hls,he⟩ := ih hy
    exact ⟨xs::ls,.cons hxs hls,by rw [List.map_cons,List.reverse_cons,List.prod_append,he,
      List.prod_singleton]⟩

end FourierSchur.QueryCapacity
end

/-! # The rooted site and alphabet schedules -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {A B : Finset S} {I : Finset α}

theorem alphabet {t : TwistTree.Tree I} {X : Op (Space S α)}
    (hab : Disjoint A B) (hu : Product d A B h t X) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track d h (A ∪ B) I bs X := by
  induction t generalizing bs X with
  | leaf =>
    rw [Product] at hu
    rw [hu]
    exact idle _ _ _ _ _
  | @branch I J l r il ir =>
    rw [depth] at hn
    rw [Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    cases bs with
    | nil => simp at hn
    | cons b bs =>
      rw [List.length_cons,Nat.succ_le_succ_iff,max_le_iff] at hn
      have hw : I.card ∈ b := hb 0 (by simp) (by simp [widths])
      have hb' (i : ℕ) (hi : i < bs.length) : widths l i ∪ widths r i ⊆ bs[i] := by
        have ht := hb (i+1) (by simpa using hi)
        rw [widths] at ht
        exact ht
      have hr := ir hR bs hn.2 (fun i hi => subset_union_right.trans (hb' i hi))
      have hl := il hL bs hn.1 (fun i hi => subset_union_left.trans (hb' i hi))
      let z : Wire S α := (⟨A,B,I⟩,W)
      rw [Track]
      refine ⟨[z],R*L,?_,hr.par hl (.inr (disjoint_children I J).symm)
        (Subset.refl _) (Subset.refl _) (filter_subset _ _) (filter_subset _ _),?_⟩
      · refine ⟨?_,by simp⟩
        intro w h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨⟨hab,Subset.refl _,Subset.refl _,J,hW⟩,hw⟩
      · simp [z]

def agenda {I : Finset α} (t : TwistTree.Tree I) := (List.range (depth t)).map (widths t)

def plan {I : Finset α} (t : TwistTree.Tree I) (n : ℕ) := (List.replicate n (agenda t)).flatten

omit [Fintype α] in
theorem plan_length (t : TwistTree.Tree I) (n : ℕ) : (plan t n).length = n * depth t := by
  induction n with
  | zero => simp [plan]
  | succ n ih =>
    rw [plan,List.replicate_succ,List.flatten_cons,List.length_append,← plan,ih]
    simp [agenda,Nat.succ_mul,add_comm]

omit [Fintype α] in
theorem plan_width {t : TwistTree.Tree I} (ht : Balanced t) (n : ℕ) :
    ∀ B ∈ plan t n, B.card ≤ 2 := by
  intro B hB
  obtain ⟨l,hl,hB⟩ := List.mem_flatten.mp hB
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hB
  exact two_sizes ht i

theorem sites [Nonempty α] (d : S → Bool) (h : ℝ) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (n : ℕ) (hn : height s ≤ n) :
    Track d h s.support I (plan t n) (eval d h t s) := by
  induction s generalizing n with
  | empty | leaf => rw [eval]; exact idle _ _ _ _ _
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := alphabet hd (cut_product d h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda])
      have hpar : Track d h (l.support ∪ r.support) I (plan t n)
          (eval d h t r * eval d h t l) :=
        (ir hr n hn.2).par (il hl n hn.1) (.inl hd.symm)
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons,eval]
      exact hcut.seq hpar

end FourierSchur.QueryCapacity

end
end

-- Seed Tree
section

/-! # Lemma 6.3. The principal vector lies in the transported image for every site tree -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedTree

open PrefixCoordinates SeedFrame SeedClassical HeckeTensor PhaseLogHecke PhaseLogImage
open TwistTree TwoGroupsSibling TwoGroupsWeights Matrix

variable {k d : ℕ} {h : ℝ} {I : Finset (Sites k)} {W : O k d}

theorem motion (T : Realization k d)
    (hw : Motion Prod.fst Finset.univ h I W) : Commute W (P T) := by
  exact hw.commutes fun hab _ hbd _ hf => SeedImage.invariant T hab hbd hf

variable [Nonempty (Fin d)] {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}

theorem equality (T : Realization k d) (h : ℝ) (t : TwistTree.Tree (Finset.univ : Finset (Fin d)))
    {s r : Site (Sites k)} (hs : s.Valid) (he : s.leaves = r.leaves) :
    eval Prod.fst h t s * P T * star (eval Prod.fst h t s) =
    eval Prod.fst h t r * P T * star (eval Prod.fst h t r) := by
  obtain ⟨X,hx,he⟩ := site_independence Prod.fst h t hs he
  rw [← he,star_mul,mul_assoc (eval _ _ _ r) X,(motion T hx).eq,
    ← mul_assoc (eval _ _ _ r) (P T) X,mul_assoc,← mul_assoc X,
    Unitary.mul_star_self_of_mem hx.unitary,one_mul]

theorem seed (T : Realization k d) (h : ℝ) (ht : Ordered t) {s : Site (Sites k)}
    (hs : s.leaves = (List.finRange k).map (Prod.mk false) ++
      (List.finRange k).reverse.map (Prod.mk true)) :
    Seed (Real.exp (-Real.pi*h)) ((op k d).symm (eval Prod.fst h t s) * atParameter T 0) := by
  have he : (wrap (List.finRange k)).leaves = s.leaves := (leaves _).trans hs.symm
  obtain ⟨X,hx,heval⟩ := site_independence Prod.fst h t (valid (List.nodup_finRange k)) he
  have hp : P T (X (vec 1)) = X (vec 1) := by
    rw [← mul_apply_eq_comp,← (motion T hx).eq,mul_apply_eq_comp,P_identity]
  refine SeedBasis.from_image T (eval_unitary _ _ _ _) hp
    (pow_ne_zero k (scalar_ne h d)) ?_
  rw [← mul_apply_eq_comp,heval]
  exact SeedBasis.wrapped k h ht

end FourierSchur.SeedTree

end
end

-- Half Route Gates
section

/-! # Algorithm 5.3. Computing the out-of-alphabet bit and changing letter widths -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HalfRoute
open BitCircuit RoutingCircuit SchurFront
open GateBounds (bits)
variable {M j d : ℕ}

def clip (hj : 2 ≤ j) (z : Fin d) : Fin j :=
  if e : z.val < j then ⟨z.val,e⟩ else ⟨0,by omega⟩

theorem clip_cost (hj : 2 ≤ j) (h : j ≤ d) :
    HasCost (clip (d:=d) hj) (7*bits d+9) := by
  rcases h.eq_or_lt with he|hlt
  · subst d
    have e : clip (d:=j) hj = id := by
      funext i
      simp [clip,i.isLt]
    rw [e]
    exact (HasCost.id _).mono (Nat.zero_le _)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  letI : NeZero j := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  exact SchurTrim.clip_cost

def high (j : ℕ) (z : Fin d) := decide (j ≤ z.val)

theorem high_cost (h : j ≤ d) :
    HasCost (high (d:=d) j) (4*bits d+10) := by
  rcases h.eq_or_lt with he|hlt
  · subst d
    have e : high (d:=j) j = fun _ => false := by
      funext i
      simp [high,not_le.mpr i.isLt]
    rw [e]
    exact (HasCost.const _ _).mono (by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  letI : NeZero n := ⟨by omega⟩
  exact SchurTrim.fresh _ _

def scan : {m : ℕ} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _+1, f => f 0 || scan (fun i => f i.succ)

theorem scan_cost (m : ℕ) : HasCost (scan (m:=m)) (m+2) := by
  induction m with
  | zero => exact HasCost.const _ false
  | succ m ih =>
    have h := HasCost.id (Fin (m+1) → Bool)
    have ht : HasCost (fun f : Fin (m+1) → Bool => fun i : Fin m => f i.succ) 0 :=
      (HasCost.tabulate (fun i : Fin m => h.get i.succ)).mono (by simp)
    exact (BitArithmetic.gate (· || ·) (h.get 0) (ih.comp ht)).mono (by omega)

theorem scan_false {m : ℕ} (f : Fin m → Bool) : scan f = false ↔ ∀ i, f i = false := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan,Bool.or_eq_false_iff,ih,Fin.forall_fin_succ]

def bad (j : ℕ) (x : Layout M d) : Bool :=
  scan (fun i => high j (x.1.2 i)) || scan (fun i => high j (x.2.2 i))

theorem bad_false (x : Layout M d) : bad j x = false ↔
    (∀ i, (x.1.2 i).val < j) ∧ (∀ i, (x.2.2 i).val < j) := by
  simp [bad,scan_false,high]

def flagCost (M d : ℕ) := 2*(M*(4*bits d+10)+(M+2))+1

theorem bad_cost (h : j ≤ d) : HasCost (bad (M:=M) (d:=d) j) (flagCost M d) := by
  have test : HasCost (fun z : Tableaux.Word M d => fun i => high j (z i)) (M*(4*bits d+10)) :=
    (HasCost.tabulate (fun i => (high_cost h).comp ((HasCost.id (Tableaux.Word M d)).get i))).mono (by simp)
  have side := ((scan_cost M).comp test).comp (HasCost.snd (Fin (M+1)) (Tableaux.Word M d))
  exact (BitArithmetic.gate (· || ·) (side.comp (HasCost.fst _ _))
    (side.comp (HasCost.snd _ _))).mono (by unfold flagCost; omega)

theorem map_cost {s : ℕ} {f : Fin d → Fin j} (hf : HasCost f s) :
    HasCost (fun z : Layout M d =>
      ((z.1.1, fun i => f (z.1.2 i)),(z.2.1,fun i => f (z.2.2 i)))) (2*(M*s)) := by
  have letters : HasCost (fun z : Tableaux.Word M d => fun i => f (z i)) (M*s) :=
    (HasCost.tabulate (fun i => hf.comp ((HasCost.id (Tableaux.Word M d)).get i))).mono (by simp)
  have side := (HasCost.fst (Fin (M+1)) (Tableaux.Word M d)).pair (letters.comp (HasCost.snd (Fin (M+1)) (Tableaux.Word M d)))
  exact ((side.comp (HasCost.fst _ _)).pair
    (side.comp (HasCost.snd _ _))).mono (by omega)

end FourierSchur.HalfRoute

end
end

-- Rect Cut
section

/-! # Lemma 5.2. Splitting the completed word and routing the complement controls -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RectCut
open Model NandCompiler BitCircuit RoutingCircuit RectRegisters RectSlide
open Tableaux (Word)
open SchurFront (zeroWord variableWord)
open HodgeCode (Control)
open FisherParallel (Raw)
variable {N d v : ℕ}

abbrev Key (N d v : ℕ) :=
  Σ i : Item N d v, Word i.l.val d × Word i.n d

abbrev Buf (N d : ℕ) := Fin (N+1) × Word N d
abbrev Start (N d v : ℕ) := (Raw (W N) × Control N d v) × Buf N d
abbrev Cut (N d v : ℕ) := (Raw (W N) × Buf N d) × Control N d v × Buf N d

def before (hd : 2 ≤ d) (q : Key N d v) : Start N d v :=
  let i := q.1
  ((⟨i.copyQ⟩,i.metaData),i.last,zeroWord hd i.last (Fin.append q.2.1 q.2.2))

def after (hd : 2 ≤ d) (q : Key N d v) : Cut N d v :=
  let i := q.1
  ((⟨i.copyQ⟩,i.l,zeroWord hd i.l q.2.1),i.metaData,i.short,zeroWord hd i.short q.2.2)

def z (hd : 2 ≤ d) : Fin d := ⟨0,by omega⟩

theorem front (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    splice i.l (zeroWord hd i.last (Fin.append x y)) (fun _ => z hd) =
      zeroWord hd i.l x := by
  funext j
  unfold splice zeroWord
  by_cases hj : j.val < i.l.val
  · rw [if_pos hj,dif_pos (show j.val < i.last.val from hj.trans_le (Nat.le_add_right ..)),
      dif_pos hj]
    exact Fin.append_left x y ⟨j.val,hj⟩
  · rw [if_neg hj,dif_neg hj]
    rfl

theorem rear (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    slide (z hd) true i.l.val (zeroWord hd i.last (Fin.append x y)) =
      zeroWord hd i.short y := by
  funext j
  have hs := i.size
  have ht₁ : i.last.val = N := i.size
  have ht₂ : i.short.val = i.n := rfl
  simp only [slide,if_true,zeroWord]
  by_cases hj : j.val < i.short.val
  · rw [dif_pos (show j.val+i.l.val < N by omega),dif_pos hj]
    rw [dif_pos (show j.val+i.l.val < i.last.val by omega)]
    exact (congrArg (Fin.append x y) (Fin.ext (Nat.add_comm _ _))).trans
      (Fin.append_right x y ⟨j.val,hj⟩)
  · rw [dif_neg (show ¬j.val+i.l.val < N by omega),dif_neg hj]
    rfl

theorem rev_eq (i : Item N d v) : Fin.rev i.l = i.short := by
  apply Fin.ext
  have := i.size
  simp only [Fin.val_rev,Item.short]
  omega

theorem fuse_eq (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    fuse (z hd) i.l (zeroWord hd i.l x) (zeroWord hd i.short y) =
      zeroWord hd i.last (Fin.append x y) := by
  funext j
  have hs := i.size
  have ht₁ : i.last.val = N := i.size
  have ht₂ : i.short.val = i.n := rfl
  simp only [fuse,splice,slide,Bool.false_eq_true,if_false,zeroWord]
  rw [dif_pos (show j.val < i.last.val by omega)]
  by_cases hj : j.val < i.l.val
  · rw [if_pos hj,dif_pos hj]
    exact (Fin.append_left x y ⟨j.val,hj⟩).symm
  · rw [if_neg hj,dif_pos (Nat.le_of_not_lt hj)]
    have ht : j.val-i.l.val < i.short.val := by omega
    rw [dif_pos ht]
    exact (Fin.append_right x y ⟨j.val-i.l.val,ht⟩).symm.trans
      (congrArg (Fin.append x y) (Fin.ext (by simp only [Fin.val_natAdd]; omega)))

theorem split_from (hd : 2 ≤ d) :
    From (before (N:=N) (v:=v) hd) (after hd) (splitBill N d) := by
  have h := From.self (before (N:=N) (v:=v) hd)
  have ht := parts_cost (z hd) h.fst.snd.fst h.snd.snd
  let w := fun q : Key N d v =>
    (zeroWord hd q.1.l q.2.1,q.1.short,zeroWord hd q.1.short q.2.2)
  have ht' : From (before hd) w (splitBill N d) := by
    change From _ (fun q : Key N d v => parts (z hd) q.1.l
      (zeroWord hd q.1.last (Fin.append q.2.1 q.2.2))) _ at ht
    simp only [parts,front,rear,rev_eq] at ht
    exact ht
  have g := From.self (fun q => ((before hd q).1,w q))
  exact (h.fst.pair ht').trans (t:=0)
    ((g.fst.fst.pair (g.fst.snd.fst.pair g.snd.fst)).pair (g.fst.snd.pair g.snd.snd))
    |>.weaken (by omega)

theorem join_from (hd : 2 ≤ d) :
    From (after (N:=N) (v:=v) hd) (before hd) (2+splitBill N d) := by
  have h := From.self (after (N:=N) (v:=v) hd)
  have ht := fuse_cost (z hd) h.fst.snd.fst h.fst.snd.snd h.snd.snd.snd
  change From _ (fun q : Key N d v => fuse (z hd) q.1.l (zeroWord hd q.1.l q.2.1)
    (zeroWord hd q.1.short q.2.2)) _ at ht
  simp only [fuse_eq] at ht
  have he (i : Item N d v) : i.last = Fin.last N := Fin.ext i.size
  have hlast : From (after (N:=N) (v:=v) hd) (fun q => q.1.last) 2 := by
    simp only [he]
    exact LabelRankBits.const _ _
  exact ((h.fst.fst.pair h.snd.fst).pair (hlast.pair ht)).weaken (by omega)

abbrev Final (N d v : ℕ) := (Raw (W N) × Control N d v) × Buf N d × Buf N d

def flat (a : Cut N d v) : Final N d v := ((a.1.1,a.2.1),a.1.2,a.2.2)

theorem switch (N d v : ℕ) :
    Reach (fun a : Cut N d v => ket (code a)) (fun a => ket (code (flat a)))
      (3*(width (Cut N d v)+width (Final N d v))) := by
  have h := From.self (id (α:=Cut N d v))
  have g := From.self (flat (N:=N) (d:=d) (v:=v))
  have hf : From id (flat (N:=N) (d:=d) (v:=v)) 0 :=
    (h.fst.fst.pair h.snd.fst).pair (h.fst.snd.pair h.snd.snd)
  have hg : From (flat (N:=N) (d:=d) (v:=v)) id 0 :=
    (g.fst.fst.pair g.snd.fst).pair (g.fst.snd.pair g.snd.snd)
  simpa only [Nat.zero_add,Nat.mul_zero,id_eq] using Reach.of_from hf hg

theorem code_before (hd : 2 ≤ d) (q : Key N d v) :
    code (before hd q) = join q.1.tag (variableWord hd q.1.last (Fin.append q.2.1 q.2.2)) := by
  unfold before
  simp only [DyadicFlag.code_pair]
  rfl

theorem code_after (hd : 2 ≤ d) (q : Key N d v) :
    code (after hd q) = join (join q.1.copyQ (variableWord hd q.1.l q.2.1))
      (join (code q.1.metaData) (variableWord hd q.1.short q.2.2)) := by
  unfold after
  simp only [DyadicFlag.code_pair]
  rfl

theorem code_flat (hd : 2 ≤ d) (i : Item N d v) (x y : Word i.l.val d) :
    code (flat (N:=N) (d:=d) (v:=v)
      ((⟨i.copyQ⟩,i.l,zeroWord hd i.l x),i.metaData,i.l,zeroWord hd i.l y)) =
      join i.tag (join (variableWord hd i.l x) (variableWord hd i.l y)) := by
  simp only [flat,DyadicFlag.code_pair]
  rfl

end FourierSchur.RectCut

end
end

-- Interaction Layer Width Threshold
section

/-! Loading both masks for an entire range of lengths. Each site needs
one comparison against a fixed cutoff and two choices of fixed labels. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open RoutingCircuit BitCircuit RoutingRecord
variable {X A : Type} [Encoding A] {M w n : ℕ} {x : X → A}

def bounded (M v : ℕ) : Fin (M+1) := ⟨min v M,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem boundary (k : Fin (M+1)) (v : ℕ) : bounded M v < k ↔ v < k.val := by
  change min v M < k.val ↔ _
  omega

def chooseKeys (limit : Fin n → ℕ) (u v : QueryScan.Input n w)
    (enabled : Bool) (k : Fin (M+1)) : QueryScan.Input n w :=
  fun s => if limit s < k.val then (if enabled then u s else v s) else v s

def keyFee (M n w : ℕ) :=
  n * (RectSlide.compareBill M + ((0 + (2 + 2) + width (Word w × Bool) * 3) + 2) +
    width (Word w × Bool) * 3)

theorem keys_from {k : X → Fin (M+1)} {en : X → Bool} (hk : From x k 0)
    (ha : From x en 0) (limit : Fin n → ℕ) (u v : QueryScan.Input n w) :
    From x (fun a => chooseKeys limit u v (en a) (k a)) (keyFee M n w) := by
  unfold keyFee
  apply From.tab
  intro i
  have c := RectSlide.lt_cost hk (bounded M (limit i))
  have a := (ha.pair ((LabelRankBits.const x (u i)).pair (LabelRankBits.const x (v i)))).map
    (select (Word w × Bool))
  have t := (c.pair (a.pair (LabelRankBits.const x (v i)))).map (select (Word w × Bool))
  simpa only [chooseKeys,decide_eq_true_eq,boundary] using t

end FourierSchur.InteractionLayerAddress

end
end

-- Rect Create Base
section

/-! # Lemma 5.2. Fixed data and prefix cells of the rectangular completion -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RectCreate
open Tableaux RectRegisters RectSpec RectWire GateBounds

variable {N d v : ℕ}

def initial (i : Item N d v) : Packet N := pkt ⟨i.l,i.r,i.P,i.Q⟩

def complete (i : Item N d v) : Packet N :=
  pkt ⟨i.last,i.L.R,standardize i.top,i.L.S⟩

def headBlock (l : Fin (N+1)) (R : Shape l.val) (hr : height R ≤ d) :=
  let G := HighestWeight.highest R hr
  (l,pad l (SchurBasis.μ G).val,pkt ⟨l,R,standardize G,standardize G⟩)

def header (i : Item N d v) := headBlock i.last i.L.R i.L.hr

theorem full_frame {r : Shape N} (he : N = d*v)
    (hr : height r ≤ d) (hc : width r ≤ v) :
    r.val = RectLayout.frame d v N := by
  apply Finset.ext
  intro z
  rw [RectLayout.frame_mem]
  constructor
  · intro hz
    exact ⟨(Finset.le_sup (f:=fun a : Fin N × Fin N => a.1.val+1) hz).trans hr,
      (Finset.le_sup (f:=fun a : Fin N × Fin N => a.2.val+1) hz).trans hc⟩
  rintro ⟨hu,hv⟩
  obtain ⟨x,hx⟩ := (RectLayout.loc_bijective he hr hc).2 (⟨z.1.val,hu⟩,⟨z.2.val,hv⟩)
  have ez : x.val = z := Prod.ext
    (Fin.ext (congrArg (fun p => p.1.val) hx)) (Fin.ext (congrArg (fun p => p.2.val) hx))
  exact ez ▸ x.property

theorem head_eq {l l' : Fin (N+1)} {r : Shape l.val} {r' : Shape l'.val}
    (hr : height r ≤ d) (hc : width r ≤ v) (hr' : height r' ≤ d) (hc' : width r' ≤ v)
    (he : l.val = d*v) (he' : l'.val = d*v) :
    headBlock l r hr = headBlock l' r' hr' := by
  have h : l = l' := Fin.ext (he.trans he'.symm)
  subst l'
  have h' : r = r' := Subtype.ext ((full_frame he hr hc).trans (full_frame he hr' hc').symm)
  subst r'
  rfl

theorem header_eq (he : N = d*v) (i j : Item N d v) : header i = header j :=
  head_eq i.L.hr i.L.wr j.L.hr j.L.wr (i.size.trans he) (j.size.trans he)

theorem front (i : Item N d v) (j : Fin i.l.val) :
    (row (i.L.S.val.symm (Fin.castAdd i.n j))).val = (row (i.P.val.symm j)).val ∧
    (col (i.L.S.val.symm (Fin.castAdd i.n j))).val = (col (i.P.val.symm j)).val := by
  have hr := congrArg Fin.val (i.L.initial j)
  change (row (i.L.S.val.symm (Fin.castAdd i.n j))).val = (row (i.P.val.symm j)).val at hr
  have he := (HeckeUniform.starts_iff _ _).mp i.L.starts j
  unfold YoungIrrep.colVal content at he
  exact ⟨hr,by omega⟩

end FourierSchur.RectCreate

end
end
