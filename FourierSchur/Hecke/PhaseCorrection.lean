import FourierSchur.RowOperations.RowsRealize
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Hecke.InitialState
import FourierSchur.Encodings.RectCorner
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.LinearAlgebra.Basis.VectorSpace
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.SchurTransform.MultisetShuffles

-- Query Segments Wire
section

/-!
# The three-angle Hamiltonians of an actual bisection layer

Disjointness of the *rectangles* is used to commute full time-dependent fields,
which is stronger than commutation of the endpoint transports.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsWire
open Finset Filter Topology TwistSites TwistData TwistSignal SiteConnection MixedConnection
open HilbertConnection Transport QueryCapacity ModeDecomposition Connection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {A B : Finset S} {I J : Finset α}

def phase (J : Finset α) (t : ℝ) (u : α) : ℂ := if u ∈ J then cis (-t) else 1

def weighted (d : S → Bool) (A B : Finset S) (I J : Finset α) (t : ℝ) : Op (Space S α) :=
  ∑ i ∈ I, ∑ j ∈ I, (phase J t i * star (phase J t j)) • (block d A i j * block d B j i)

theorem rotated (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (t : ℝ) :
    turn (numberOp d B J) t (coupling d A B I) = weighted d A B I J t := by
  obtain ⟨E,n,hE,hn⟩ := resolution_of_integer_spectrum _
    (count_self (block_star d B) J) (integer_spectrum d B J)
  have ha := omega_adjacent (block_law d B) (block_commute d hab) I J hE hn
  have hm := decomposition hE ha t
  rw [hn] at hm
  refine hm.trans ?_
  simp only [Infinity.field,omega,mode_terms,Finset.smul_sum,← Finset.sum_add_distrib,weighted]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ht := term_bracket (block_law d B) (block_commute d hab) J i j
  rw [← hn] at ht
  simp only [mode_project hE n ht]
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    norm_num [phase,SiteConnection.charge,hi,hj,cis_star,cis_neg_mul]

theorem field (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (h t : ℝ) :
    turn (numberOp d B J) t (pole d A B I h) = residue h (weighted d A B I J t) := by
  rw [← rotated d hab]
  simp only [turn,pole,residue,mul_smul_comm,smul_mul_assoc]

def cut (d : S → Bool) (h : ℝ) (g : Wire S α) : Finset α := by
  classical
  exact if hc : ∃ J, C d g.1.A g.1.B g.1.I J h g.2 then hc.choose else ∅

def current (d : S → Bool) (h : ℝ) (t : ℝ) (g : Wire S α) :=
  residue h (weighted d g.1.A g.1.B g.1.I (cut d h g) t)

theorem separate (d : S → Bool) (h s t : ℝ) {g z : Wire S α} (hgz : Apart g.1 z.1) :
    Commute (current d h s g) (current d h t z) := by
  unfold current residue weighted
  apply Commute.smul_left
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.smul_right
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_left _ _ _ fun j hj =>
    Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_
  exact ((TwistTree.separate d (Or.symm hgz) hi hj hu hv).smul_left _).smul_right _

def idle (R : Type*) [CStarAlgebra R] : Signal R :=
  ⟨0,0,0,by simp,by simp⟩

theorem idle_limit (R : Type*) [CStarAlgebra R] : (idle R).limit 1 := by
  refine ⟨(idle R).hb,(idle R).hp,(unitary R).one_mem,fun _ => 1,rfl,?_,?_⟩
  · intro t _
    simpa [idle,twist,Infinity.field] using hasDerivAt_const t (1:R)
  · apply (tendsto_const_nhds (x := (1:R)) (f := 𝓝[>] (0:ℝ))).congr
    intro t
    simp [idle,transport,stripped,Infinity.framed,Infinity.frame]

variable {E : Finset S} {h : ℝ} {sizes : Finset ℕ} {xs : List (Wire S α)}

theorem wire {g : Wire S α} (hg : InBox d h E I g) :
    ∃ X : Signal (Op (Space S α)), X.limit g.2 ∧ ∀ t, X.wave t = current d h t g := by
  have hc : C d g.1.A g.1.B g.1.I (cut d h g) h g.2 := by
    rw [cut,dif_pos hg.2.2.2]
    exact hg.2.2.2.choose_spec
  obtain ⟨X,hx⟩ := models_exist d hg.1 g.1.I (cut d h g) h
  exact ⟨X,hx.limit_iff.mpr hc,fun t => (hx.rotated t).trans (field d hg.1 _ _ _ _)⟩

theorem commutes {g : Wire S α} (d : S → Bool) (h s t : ℝ)
    (hc : ∀ z ∈ xs, Apart g.1 z.1) :
    Commute (current d h s g) (xs.map (current d h t)).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons]
    exact (separate d h s t (hc z (by simp))).add_right
      (ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)))

theorem batch (hx : Batch d h E I sizes xs) :
    ∃ X : Signal (Op (Space S α)), X.limit (xs.map Prod.snd).prod ∧
      ∀ t, X.wave t = (xs.map (current d h t)).sum := by
  induction xs with
  | nil =>
    refine ⟨idle _,idle_limit _,fun t => ?_⟩
    simp [Signal.wave,idle,Infinity.field]
  | cons g zs ih =>
    obtain ⟨X,hX,hex⟩ := wire (hx.1 g (by simp)).1
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hx.2
    obtain ⟨Y,hY,hey⟩ := ih ⟨fun z hz => hx.1 z (List.mem_cons_of_mem _ hz),hb⟩
    refine ⟨combine X Y,QuerySegmentsProduct.product hX hY ?_,fun t => ?_⟩
    · intro s t
      rw [hex,hey]
      exact commutes d h s t ha
    · rw [wave_add,hex,hey,List.map_cons,List.sum_cons]

end FourierSchur.QuerySegmentsWire

end
end

-- Two Groups Conclusion
section

/-!
# Lemmas 6.3 and 6.4 on the defining and reversed dual combs

The operator is built from the regularized ODE limits. Its action on
the Hecke columns, including both geometric inputs to sector rigidity,
is a conclusion for any ordered balanced alphabet tree.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsConclusion
open Set Matrix TwistTree PrefixCoordinates TwoGroupsProduct TwoGroupsCount
open TwoGroupsSibling HeckeTensor HeckeEncoding PhaseLogHecke
open HolomorphicProduct HolomorphicPhase

variable {k d : ℕ} [Nonempty (Fin d)]
  {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}

def S (k : ℕ) (t : TwistTree.Tree (Finset.univ : Finset (Fin d))) (h : ℝ) :
    Matrix (Register k d) (Register k d) ℂ :=
  (op k d).symm (eval Prod.fst h t (comb k))

theorem compiled (T : Realization k d) (ht : Ordered t) (hb : Balanced t) :
    ∃ P : Connections k d, P.length = (2*k+1)*(d-1) ∧
      (P.length:ℝ) ≤ budget k d ∧ (∀ F ∈ P, Factor (budget k d) F) ∧
      matrix P = S k t ∧ Carries T P := by
  obtain ⟨L,hl,hf,he⟩ := program k hb
  have hn : (L.length:ℝ) ≤ budget k d := by
    rw [hl,budget]
    exact le_add_of_nonneg_left (by linarith [lower (Sites k) (Fin d)])
  refine ⟨HolomorphicPrefix.convert L,(HolomorphicPrefix.length L).trans hl,
    by rw [HolomorphicPrefix.length]; exact hn,HolomorphicPrefix.factors hf,?_,?_⟩
  · funext h
    rw [HolomorphicPrefix.matrix_eq,he]
    rfl
  · apply HolomorphicPrefix.carries (budget_ge k d) hn hf
    · intro h _
      rw [he]
      exact SeedTree.seed T h ht (comb_leaves k)
    · intro h _
      rw [he]
      exact TwoGroupsSectors.sectors T h ht

theorem columns (T : Realization k d) (ht : Ordered t) (hb : Balanced t)
    {h : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (x : Labels k d) :
    ∃ r : ℝ, S k t h *ᵥ (fun i => atParameter T 0 i x) =
      Transport.cis r • (fun i => atParameter T h i x) := by
  obtain ⟨P,_,_,_,he,hc⟩ := compiled T ht hb
  rw [← he]
  exact hc h hh x

theorem phase_path (T : Realization k d) (ht : Ordered t) (hb : Balanced t) :
    S k t 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
      ∀ h ∈ Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
        Transport.cis (φ h) • (fun i => atParameter T h i x) := by
  obtain ⟨P,_,hn,hf,he,hc⟩ := compiled T ht hb
  obtain ⟨Y,hy,hr⟩ := analytic_path (budget_ge k d) P hn hf
  have heq (h : ℝ) (hh : h ∈ Icc (-1:ℝ) 0) : Y h = matrix P h :=
    hr h ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hq : CarriesLines T Y := by
    intro h hh
    rw [heq h hh]
    exact hc h hh
  rw [← he]
  constructor
  · rw [← heq 0 (by norm_num),Complex.ofReal_zero,hy.zero]
  intro x
  have hk : 0 < budget k d := by linarith [budget_ge k d]
  obtain ⟨L,hL,hφ⟩ := PhaseLogLine.line_phase hk hy (label_line hq x)
  refine ⟨PhaseLogBounds.phase L,hL.phase_zero,hL.phase_continuous hk,fun h hh => ?_⟩
  rw [← heq h hh]
  exact hφ h hh

theorem lemma_6_3 (T : Realization k d) :
    ∃ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
      Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 d ∧
      S k t 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
        ∀ h ∈ Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
          Transport.cis (φ h) • (fun i => atParameter T h i x) := by
  obtain ⟨t,ht,hb,hd⟩ := balanced_tree (Finset.univ : Finset (Fin d))
  rw [Finset.card_univ,Fintype.card_fin] at hd
  exact ⟨t,ht,hb,hd,phase_path T ht hb⟩

omit [Nonempty (Fin d)] in
theorem exponential {L : ℝ} (hl : 1 ≤ L) (hk : (k:ℝ) ≤ Real.exp L)
    (hd : (d:ℝ) ≤ Real.exp L) : budget k d ≤ Real.exp (8*L) := by
  have e1 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  have e2 := pow_le_pow_right₀ e1 (show 1 ≤ 4 by norm_num)
  rw [pow_one] at e2
  have e3 := pow_le_pow_right₀ e1 (show 2 ≤ 4 by norm_num)
  have e4 : (k:ℝ) * d ≤ Real.exp L ^ 2 := by
    rw [sq]
    exact mul_le_mul hk hd (by positivity) (by positivity)
  have e5 := pow_le_pow_left₀ (by positivity) e4 2
  rw [mul_pow,← pow_mul] at e5
  have e6 := Real.add_one_le_exp L
  have e7 : 11 ≤ Real.exp L ^ 4 := by
    have hv := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp L by linarith) 4
    linarith
  rw [show 8*L = ((8:ℕ):ℝ)*L by norm_num,Real.exp_nat_mul,show 8 = 4+4 by norm_num,pow_add]
  norm_num at e5
  refine (budget_le k d).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e7 (by positivity)))
  linarith [e4.trans e3,hd.trans e2,e1.trans e2]

open PhaseLogCalls PhaseLogRetained PhaseLogComplete

theorem lemma_6_4 {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ k d : ℕ, ∀ [Nonempty (Fin d)],
      (k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          PhaseLogResult.program n p h = (PhaseLogResult.program n p (-1)).map (scale (-h)) ∧
          Inside h (PhaseLogResult.program n p h) ∧ ((PhaseLogResult.program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ T : Realization k d, ∀ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
            Ordered t → Balanced t →
            (run (S k t) (PhaseLogResult.program n p h))ᴴ * run (S k t) (PhaseLogResult.program n p h) = 1 ∧
            Accurate T (run (S k t) (PhaseLogResult.program n p h)) h (Real.exp (-A*L)) := by
  obtain ⟨B,hb,hs⟩ := HolomorphicPhase.lemma_6_4 ha (by norm_num : (0:ℝ) ≤ 8)
  refine ⟨B,hb,fun L hl => ?_⟩
  obtain ⟨p,hp,hp',hc⟩ := hs L hl
  refine ⟨p,hp,hp',fun k d _ hk hd => ?_⟩
  obtain ⟨n,hn⟩ := hc _ (budget_ge k d) (exponential hl hk hd)
  refine ⟨n,fun h hh => ?_⟩
  obtain ⟨hr,hi,hw,hf⟩ := hn h hh
  refine ⟨hr,hi,hw,fun T t ht hb => ?_⟩
  obtain ⟨P,_,hsize,hf',he,hm⟩ := compiled T ht hb
  rw [← he]
  exact hf k d T P hsize hf' hm

end FourierSchur.TwoGroupsConclusion

end
end

-- Half Route Mark
section

/-! # Algorithm 5.3. A reversible tagged result for all inputs

The length of each word is retained. In the event of failure the full input is
retained alongside a true flag. On success the full-width spare register is
zero and the main registers occupy the smaller alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HalfRoute
open BitCircuit RoutingCircuit SchurFront
open GateBounds (bits)
variable {M j d : ℕ}

abbrev Result (M j d : ℕ) := Layout M j × Bool × Layout M d

def empty (M : ℕ) (hd : 2 ≤ d) : Layout M d :=
  ((0,fun _ => ⟨0,by omega⟩),(0,fun _ => ⟨0,by omega⟩))

def narrow (hj : 2 ≤ j) (x : Layout M d) : Layout M j :=
  ((x.1.1,fun i => clip hj (x.1.2 i)),(x.2.1,fun i => clip hj (x.2.2 i)))

def widen (h : j ≤ d) (x : Layout M j) : Layout M d :=
  ((x.1.1,fun i => Fin.castLE h (x.1.2 i)),(x.2.1,fun i => Fin.castLE h (x.2.2 i)))

def mark (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M d) : Result M j d :=
  if bad j x then (empty M hj,true,x) else (narrow hj x,false,empty M (hj.trans h))

def recover (h : j ≤ d) (x : Result M j d) : Layout M d :=
  if x.2.1 then x.2.2 else widen h x.1

theorem recover_mark (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M d) :
    recover h (mark hj h x) = x := by
  cases e : bad j x with
  | true => simp [recover,mark,e]
  | false =>
    have he := (bad_false x).mp e
    simp only [recover,mark,e,Bool.false_eq_true,if_false,widen,narrow]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · funext i
      exact Fin.ext (by simp [clip,he.1 i])
    · funext i
      exact Fin.ext (by simp [clip,he.2 i])

theorem widened (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M j) :
    data (hj.trans h) (extend h x) = widen h (data hj x) := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
    funext i <;> simp only [data,extend,zeroWord,widen,InitHalving.pair,
      AlphabetRestriction.includeWord] <;> split <;> rfl

theorem mark_widen (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M j) :
    mark hj h (widen h x) = (x,false,empty M (hj.trans h)) := by
  have he : bad j (widen h x) = false :=
    (bad_false _).mpr ⟨fun i => (x.1.2 i).isLt,fun i => (x.2.2 i).isLt⟩
  have hc : narrow hj (widen h x) = x := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;> funext i
    · exact Fin.ext (by simp [narrow,widen,clip,(x.1.2 i).isLt])
    · exact Fin.ext (by simp [narrow,widen,clip,(x.2.2 i).isLt])
  simp [mark,he,hc]

theorem success (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M j) :
    mark hj h (data (hj.trans h) (extend h x)) = (data hj x,false,empty M (hj.trans h)) := by
  rw [widened,mark_widen]

theorem flag_zero (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M d) :
    bad j (data (hj.trans h) x) = false ↔
    (∀ i, (x.2.1 i).val < j) ∧ (∀ i, (x.2.2 i).val < j) := by
  rw [bad_false]
  have side (w : Tableaux.Word x.1.val d) :
      (∀ i, (zeroWord (hj.trans h) x.1 w i).val < j) ↔ (∀ i, (w i).val < j) := by
    constructor
    · intro e i
      simpa only [zeroWord,Fin.val_castLE,dif_pos i.isLt] using
        e (Fin.castLE (Nat.le_of_lt_succ x.1.isLt) i)
    · intro e i
      unfold zeroWord
      split
      · exact e _
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hj
  exact and_congr (side _) (side _)

theorem failure (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M d)
    (e : (∃ i, j ≤ (x.2.1 i).val) ∨ ∃ i, j ≤ (x.2.2 i).val) :
    mark hj h (data (hj.trans h) x) = (empty M hj,true,data (hj.trans h) x) := by
  have he : bad j (data (hj.trans h) x) ≠ false := by
    intro ht
    have ht' := (flag_zero hj h x).mp ht
    rcases e with ⟨i,hi⟩|⟨i,hi⟩
    · exact not_le_of_gt (ht'.1 i) hi
    · exact not_le_of_gt (ht'.2 i) hi
  simp [mark,Bool.eq_true_of_not_eq_false he]

def forwardCost (M j d : ℕ) :=
  flagCost M d + ((2+(2+0))+(2*(M*(7*bits d+9))+(2+2))) + width (Result M j d)*3

def reverseCost (M d : ℕ) :=
  0+(0+2*(M*(bits d*2)))+width (Layout M d)*3

theorem mark_cost (hj : 2 ≤ j) (h : j ≤ d) :
    HasCost (mark (M:=M) hj h) (forwardCost M j d) := by
  have fail := (HasCost.const (Layout M d) (empty M hj)).pair
    ((HasCost.const (Layout M d) true).pair (HasCost.id (Layout M d)))
  have good := (map_cost (M:=M) (clip_cost hj h)).pair
    ((HasCost.const (Layout M d) false).pair (HasCost.const (Layout M d) (empty M (hj.trans h))))
  have hfg := (RoutingCircuit.select (Result M j d)).comp
    ((bad_cost (M:=M) h).pair (fail.pair good))
  exact hfg

theorem recover_cost (h : j ≤ d) : HasCost (recover (M:=M) h) (reverseCost M d) := by
  have z := HasCost.snd (Layout M j) (Bool × Layout M d)
  have f := (HasCost.fst Bool (Layout M d)).comp z
  have g := (HasCost.snd Bool (Layout M d)).comp z
  have q := (map_cost (M:=M) (SchurTrim.widen h)).comp
    (HasCost.fst (Layout M j) (Bool × Layout M d))
  have hrec := (RoutingCircuit.select (Layout M d)).comp (f.pair (g.pair q))
  exact hrec.mono (by unfold reverseCost; omega)

end FourierSchur.HalfRoute

end
end

-- Rect Create Cells
section

/-! # Lemma 5.2. Reading and restoring the actual four-field records -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectCreate
open Tableaux RectRegisters RectSpec RectWire GateBounds FourierCode

variable {N d v : ℕ}

def field (p : Packet N) (j : Fin N) (z : Fin 4) :=
  p.data (finProdFinEquiv (j,z)).succ

theorem occupied (l : Fin (N+1)) (r : Shape l.val) (P Q : SYT r)
    (j : Fin N) (hj : j.val < l.val) (z : Fin 4) :
    (field (pkt ⟨l,r,P,Q⟩) j z).val = (coords ⟨r,P,Q⟩ ⟨j.val,hj⟩ z).val :=
  pair_record l ⟨r,P,Q⟩ j hj z

theorem blank (l : Fin (N+1)) (r : Shape l.val) (P Q : SYT r)
    (j : Fin N) (hj : l.val ≤ j.val) (z : Fin 4) :
    field (pkt ⟨l,r,P,Q⟩) j z = 0 :=
  padding _ _ _ hj

theorem q_fields (i : Item N d v) (j : Fin N) :
    field (copy i) j 0 = field (initial i) j 2 ∧
    field (copy i) j 1 = field (initial i) j 3 ∧
    field (copy i) j 2 = field (initial i) j 2 ∧
    field (copy i) j 3 = field (initial i) j 3 := by
  unfold initial copy
  rcases lt_or_ge j.val i.l.val with h|h
  · refine ⟨?_,?_,?_,?_⟩ <;> apply Fin.ext <;> rw [occupied _ _ _ _ j h,occupied _ _ _ _ j h] <;> rfl
  · simp only [blank _ _ _ _ j h, and_self]

theorem p_blank (i : Item N d v) (j : Fin N) (h : i.l.val ≤ j.val) (z : Fin 4) :
    field (initial i) j z = 0 := blank _ _ _ _ j h z

theorem top_fields (i : Item N d v) (j : Fin N) :
    field (complete i) j 0 = field (header i).2.2 j 0 ∧
    field (complete i) j 1 = field (header i).2.2 j 1 := by
  have h : j.val < i.last.val := j.isLt.trans_eq i.size.symm
  change _ = field (pkt ⟨i.last,i.L.R,standardize i.top,standardize i.top⟩) j 0 ∧
    _ = field (pkt ⟨i.last,i.L.R,standardize i.top,standardize i.top⟩) j 1
  unfold complete
  unfold Item.last at *
  constructor <;> apply Fin.ext <;> rw [occupied _ _ _ _ j h,occupied _ _ _ _ j h] <;> rfl

theorem p_fields (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    field (complete i) j 2 = field (initial i) j 0 ∧
    field (complete i) j 3 = field (initial i) j 1 := by
  have h : j.val < i.last.val := j.isLt.trans_eq i.size.symm
  unfold complete initial
  unfold Item.last at *
  constructor <;> apply Fin.ext <;> rw [occupied _ _ _ _ j h,occupied _ _ _ _ j hj]
  · exact (front i ⟨j.val,hj⟩).1
  · exact (front i ⟨j.val,hj⟩).2

theorem tail_fields (i : Item N d v) (j : Fin N) (hj : i.l.val ≤ j.val) :
    (field (complete i) j 2).val = (order i j).2.val ∧
    (field (complete i) j 3).val = (order i j).1.val := by
  have h : j.val < i.last.val := j.isLt.trans_eq i.size.symm
  let u : Fin i.n := ⟨j.val-i.l.val,by have := i.size; omega⟩
  have he : (⟨j.val,h⟩ : Fin i.last.val) = Fin.natAdd i.l.val u := by
    apply Fin.ext
    exact (Nat.add_sub_of_le hj).symm
  unfold complete
  unfold Item.last at *
  rw [order_right i j hj,occupied _ _ _ _ j h,occupied _ _ _ _ j h,he]
  exact ⟨rfl,rfl⟩

end FourierSchur.RectCreate

end
end

-- Rect One
section

/-! # Lemma 5.2. The one-letter alphabet, including the empty tableau -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.RectOne
open Model NandCompiler RectRegisters RectWire RoutingCircuit BitCircuit
open Tableaux (SYT Word Shape row col height)
open FisherParallel (Raw)

variable {k N d v : ℕ}

def variableWord (_hd : 1 ≤ d) (l : Fin (N+1)) (x : Word l.val d) : Bits (A N d) :=
  if h : 2 ≤ d then SchurFront.variableWord h l x else join (code l) (zeros _)

def final (hd : 1 ≤ d) (i : Item N d v) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 i.P i.Q i.hd x y •
    ket (join (variableWord hd i.l x) (variableWord hd i.l y))

theorem final_eq (hd : 2 ≤ d) (i : Item N d v) :
    final (by omega) i = i.final hd := by
  simp only [final,variableWord,dif_pos hd,Item.final]

theorem amplitude {r : Shape k} (hd : height r ≤ 1) (P Q : SYT r)
    (x y : Word k 1) : RectTrace.W1 P Q hd x y = 1 := by
  obtain ⟨a,ha,ea⟩ := RectTrace.W1_pos P Q hd (RectPhase.phase_pos hd P)
    (RectPhase.phase_pos hd Q) (RectPhase.off hd P)
  rw [Subsingleton.elim (RectSpec.rows P hd) x,Subsingleton.elim (RectSpec.rows Q hd) y] at ea
  have hn := RectTrace.W1_norm P Q hd
  rw [Fintype.sum_subsingleton _ x,Fintype.sum_subsingleton _ y,ea,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hn
  have he : a = 1 := by nlinarith
  rw [ea,he,Complex.ofReal_one]

theorem row_zero {r : Shape k} (hd : height r ≤ 1) (P : SYT r) (j : Fin k) :
    (row (P.val.symm j)).val = 0 := by
  have h := (RectSpec.rows P hd j).isLt
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

theorem column_index {r : Shape k} (hd : height r ≤ 1) (P : SYT r) (j : Fin k) :
    col (P.val.symm j) = j := by
  let c := fun i => col (P.val.symm i)
  have hs : StrictMono c := by
    intro a b h
    by_contra! e
    have hr : row (P.val.symm b) ≤ row (P.val.symm a) := by
      rw [Fin.le_def,row_zero hd P b,row_zero hd P a]
    have h' := P.property.monotone (show P.val.symm b ≤ P.val.symm a from ⟨hr,e⟩)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h'
    exact h.not_ge h'
  let σ := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hs.injective)
  exact congrFun (Tuple.unique_monotone (f:=id) (σ:=σ) (τ:=Equiv.refl _)
    hs.monotone monotone_id) j

def input (i : Item N 1 v) : Packet N := pkt ⟨i.l,i.r,i.P,i.Q⟩

def output (i : Item N 1 v) :=
  let blank : Raw (CosetCode.n N 1) := ⟨zeros _⟩
  ((i.l,blank),(i.l,blank))

theorem pair_code {X Y : Type} [Encoding X] [Encoding Y] (x : X) (y : Y) :
    code (x,y) = join (code x) (code y) := by
  change Fin.append (code x) (code y) = _
  apply bits_ext
  · intro j
    change Fin.append (code x) (code y) (Fin.castAdd (width Y) j) = _
    rw [Fin.append_left,join_left]
  · intro j
    change Fin.append (code x) (code y) (Fin.natAdd (width X) j) = _
    rw [Fin.append_right,join_right]

theorem output_eq (i : Item N 1 v) : ket (code (output i)) = final (by decide) i := by
  simp only [output,pair_code,final,amplitude,Fintype.sum_unique,one_smul,
    variableWord,dif_neg (by decide : ¬ 2 ≤ 1)]
  rfl

def payload (j : Fin N) (z : Fin 4) : Fin (N+1) := ![0,j.castSucc,0,j.castSucc] z

theorem payload_eq (i : Item N 1 v) (j : Fin N) (z : Fin 4) (hj : j.val < i.l.val) :
    (input i).data (finProdFinEquiv (j,z)).succ = payload j z := by
  apply Fin.ext
  refine (FourierCode.pair_record i.l ⟨i.r,i.P,i.Q⟩ j hj z).trans ?_
  fin_cases z
  · exact row_zero i.hd i.P ⟨j.val,hj⟩
  · exact congrArg Fin.val (column_index i.hd i.P ⟨j.val,hj⟩)
  · exact row_zero i.hd i.Q ⟨j.val,hj⟩
  · exact congrArg Fin.val (column_index i.hd i.Q ⟨j.val,hj⟩)

theorem forward : From (input (N:=N) (v:=v)) output 4 := by
  have hl : From (input (N:=N) (v:=v)) Item.l 0 :=
    (RectCreate.unpack (From.self _)).get 0
  have h := hl.pair (SchurTrim.constant _ (⟨zeros _⟩ : Raw (CosetCode.n N 1)))
  exact h.pair h

def recordFee (N : ℕ) := 12*(Nat.clog 2 (N+1)+1)

theorem inverse :
    From (output (N:=N) (v:=v)) input ((N*4+1)*recordFee N) := by
  have hl : From (output (N:=N) (v:=v)) Item.l 0 := (From.self _).fst.fst
  apply RectCreate.assemble
  · exact hl.weaken (Nat.zero_le _)
  intro j z
  have h := SchurTrim.choose (SchurTrim.before j hl)
    (SchurTrim.constant _ (payload j z)) (SchurTrim.constant _ 0)
  apply SparseLookup.from_eq (h.weaken (show _ ≤ recordFee N from ?_))
  · intro i
    simp only [decide_eq_true_eq]
    split
    · exact (payload_eq i j z ‹_›).symm
    · exact (FourierCode.padding (FourierCode.pairs ⟨i.l,i.r,i.P,i.Q⟩) j z (not_lt.mp ‹_›)).symm
  change 4*Nat.clog 2 (N+1)+7+(2+2)+Nat.clog 2 (N+1)*3 ≤ 12*(Nat.clog 2 (N+1)+1)
  omega

def budget (N : ℕ) := 4000*(N*4+1)*(Nat.clog 2 (N+1)+1)

theorem input_eq (i : Item N 1 v) : code (input i) = i.input := pkt_code _

theorem reach (N v : ℕ) :
    Reach (fun i : Item N 1 v => ket i.input) (final (by decide)) (budget N) := by
  have h := Reach.of_from (forward (N:=N) (v:=v)) inverse
  simp only [input_eq,output_eq] at h
  apply h.mono
  have hz : CosetCode.n N 1 = 0 := by
    change width (Fin N → Fin 1) = 0
    rw [width_function,show width (Fin 1) = 0 from Nat.clog_one_right 2,Nat.mul_zero]
  change 192*(4+(N*4+1)*recordFee N) + 3*((N*4+1)*Nat.clog 2 (N+1) +
    ((Nat.clog 2 (N+1)+CosetCode.n N 1)+(Nat.clog 2 (N+1)+CosetCode.n N 1))) ≤ _
  rw [hz]
  unfold budget recordFee
  nlinarith only [Nat.zero_le N,Nat.zero_le (Nat.clog 2 (N+1)),Nat.zero_le (N*Nat.clog 2 (N+1))]

theorem budget_bound :
    ∃ C : ℕ, ∀ N, 1 ≤ N → budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  refine ⟨20000,fun N hN => ?_⟩
  exact Nat.mul_le_mul (show 4000*(N*4+1) ≤ 20000*N by omega) (Nat.le_self_pow (by decide) _)

end FourierSchur.RectOne

end
end

-- Hodge Complement Math
section

/-! # Appendix D.3. Identifying the ordered complementary filling -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeComplement
open Tableaux HodgeCode
variable {N d v n k : ℕ}

abbrev Grid (N d v : ℕ) := Fin (v+N) × Fin (d+N)
abbrev Row (N d v : ℕ) := Bool ×ₗ (Fin (v+N) ×ₗ Fin (d+N))

def padded (hk : k ≤ N) (m : Word k v) (y : Word k d) : Fin N → Grid N d v :=
  fun i => (CosetPad.pad hk m i,CosetPad.pad hk y i)

def wide (N : ℕ) (x : Fin v × Fin d) : Grid N d v :=
  (Fin.castLE (Nat.le_add_right _ _) x.1,Fin.castLE (Nat.le_add_right _ _) x.2)

def slots (hN : N = d*v) : Fin N → Grid N d v :=
  wide N ∘ (Fintype.equivOfCardEq (α:=Fin N) (β:=Fin v × Fin d) (by simp [hN,mul_comm]))

def marked (x : Fin N → Grid N d v) (r : Grid N d v) : Bool :=
  decide (∃ i, x i = r)

def rows (hN : N = d*v) (x : Fin N → Grid N d v) : Fin N → Row N d v :=
  RectWire.ranked (marked x) ∘ slots hN

def extract (r : Row N d v) (i : Fin N) : Fin (d+N) :=
  if (ofLex r).1 then Fin.natAdd d i else (ofLex (ofLex r).2).2

variable {m : Word k v} {u : Word n v} {y : Word k d} {z : Word n d}

theorem split_cover (h : RectHodge.fills m u y z) :
    Function.Bijective (Fin.append (fun i => (m i,y i)) (fun j => (u j,z j))) := by
  have he : Fin.append (fun i => (m i,y i)) (fun j => (u j,z j)) =
      fun i => (Fin.append m u i,Fin.append y z i) := by
    funext j
    cases j using Fin.addCases <;> simp
  rw [he]
  exact h

theorem prefix_clear (hn : n ≤ N) (h : RectHodge.fills m u y z) (i : Fin k) :
    marked (padded hn u z) (wide N (m i,y i)) = false := by
  apply decide_eq_false
  rintro ⟨j,e⟩
  have ha := congrArg (fun p : Grid N d v => p.1.val) e
  have hb := congrArg (fun p : Grid N d v => p.2.val) e
  change (CosetPad.pad hn u j).val = (m i).val at ha
  change (CosetPad.pad hn z j).val = (y i).val at hb
  by_cases hj : j.val < n
  · rw [CosetPad.pad_lt _ _ _ hj] at ha hb
    have he : (Sum.inl i : Fin k ⊕ Fin n) = Sum.inr ⟨j.val,hj⟩ :=
      (RectHodge.fills_iff.mp h).1 (Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm))
    contradiction
  · rw [CosetPad.pad_ge _ _ _ (le_of_not_gt hj)] at ha
    omega

theorem suffix_marked (hn : n ≤ N) (u : Word n v) (z : Word n d) (j : Fin n) :
    marked (padded hn u z) (wide N (u j,z j)) = true := by
  apply decide_eq_true
  exact ⟨Fin.castLE hn j,Prod.ext (Fin.ext (CosetPad.pad_at hn u j))
    (Fin.ext (CosetPad.pad_at hn z j))⟩

theorem wide_order (N : ℕ) (hm : Monotone m) (hy : ordered m y) :
    StrictMono (toLex ∘ fun j => wide N (m j,y j)) := by
  intro i j hij
  refine Prod.Lex.toLex_lt_toLex'.mpr ⟨hm hij.le,?_⟩
  intro he
  exact hy i j hij (Fin.ext (congrArg (fun a : Fin (v+N) => a.val) he))

def enumerate (hN : N = d*v) : Fin N ≃ Fin v × Fin d :=
  Fintype.equivOfCardEq (by simp [hN,mul_comm])

theorem permute (hN : N = d*v) (sz : k+n=N) (hf : RectHodge.fills m u y z) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, slots hN (σ i) =
      Fin.append (fun j => wide N (m j,y j)) (fun j => wide N (u j,z j)) (Fin.cast sz.symm i) := by
  let f := Equiv.ofBijective _ (split_cover hf)
  refine ⟨(finCongr sz.symm).trans (f.trans (enumerate hN).symm),fun i => ?_⟩
  change wide N (enumerate hN ((enumerate hN).symm (f (Fin.cast sz.symm i)))) = _
  rw [Equiv.apply_symm_apply]
  change wide N (Fin.append (fun j => (m j,y j)) (fun j => (u j,z j)) (Fin.cast sz.symm i)) = _
  cases Fin.cast sz.symm i using Fin.addCases <;> simp

theorem correct (hN : N = d*v) (hk : k ≤ N) (hn : n ≤ N) (sz : k+n=N)
    (m : Word k v) (u : Word n v) (y : Word k d) (z : Word n d)
    (hm : Monotone m) (hu : Monotone u) (hy : ordered m y) (hz : ordered u z)
    (hf : RectHodge.fills m u y z) :
    ∃ σ : Equiv.Perm (Fin N), StrictMono (rows hN (padded hn u z) ∘ σ) ∧
      ∀ i, extract (rows hN (padded hn u z) (σ i)) i = CosetPad.pad hk y i := by
  obtain ⟨σ,he⟩ := permute hN sz hf
  have hx := prefix_clear hn hf
  have hz' := suffix_marked hn u z
  have hs := RectWire.ranked_strict (marked (padded hn u z))
    (fun j => wide N (m j,y j)) (fun j => wide N (u j,z j))
    (wide_order N hm hy) (wide_order N hu hz) hx hz'
  refine ⟨σ,?_,?_⟩
  · intro i j hij
    simp only [rows,Function.comp_apply,he]
    exact hs (show Fin.cast sz.symm i < Fin.cast sz.symm j from hij)
  · intro i
    simp only [rows,Function.comp_apply,he]
    by_cases hp : i.val < k
    · have hi : Fin.cast sz.symm i = Fin.castAdd n ⟨i.val,hp⟩ := Fin.ext rfl
      rw [hi,Fin.append_left]
      simp only [extract,RectWire.ranked,ofLex_toLex,hx,Bool.false_eq_true,if_false,
        CosetPad.pad,dif_pos hp]
      rfl
    · let j : Fin n := ⟨i.val-k,by omega⟩
      have hi : Fin.cast sz.symm i = Fin.natAdd k j := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hp)).symm
      rw [hi,Fin.append_right]
      simp only [extract,RectWire.ranked,ofLex_toLex,hz',if_true,CosetPad.pad,dif_neg hp]

end FourierSchur.HodgeComplement

end
end

-- Rect Wire
section

/-! # D.3. Rebuilding the rectangular layout and its coherent controls from Q -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RoutingCircuit BitCircuit RoutingRecord
open GateBounds (bits)

variable {N d v : ℕ}

def sortFee (N : ℕ) := RectMark.budget N + (N*1+2) + sortBill N

theorem sorted_from (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (f : Bool → Bool) (y : Item N d v → Fin N → Fin v × Fin d)
    (hs : ∀ i, Function.Bijective (y i) ∧ StrictMono (ranked (f ∘ marked i) ∘ y i)) :
    From copy y (sortFee N) := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero v := ⟨by omega⟩
  have hd' : d ≤ N := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' : v ≤ N := (Nat.le_mul_of_pos_left v (by omega : 0 < d)).trans_eq he.symm
  have hN : 2 ≤ N := hd.trans hd'
  let q : Fin N ≃ Fin v × Fin d := (finCongr he).trans
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
  let x := fun i : Item N d v => ranked (f ∘ marked i) ∘ q
  let σ := fun i => (Equiv.ofBijective (y i) (hs i).1).trans q.symm
  have hr (i : Item N d v) (j : Fin N) : q (σ i j) = y i j := q.apply_symm_apply _
  have hm (i : Item N d v) : StrictMono (x i ∘ σ i) := by
    have h : x i ∘ σ i = ranked (f ∘ marked i) ∘ y i := by
      funext j
      exact congrArg (ranked (f ∘ marked i)) (hr i j)
    rw [h]
    exact (hs i).2
  let m := fun i : Item N d v => marked i ∘ q
  have hf : From m (fun i => f ∘ m i) (N*1) :=
    From.tab fun j => (((From.self m).get j).pair ((From.self m).get j)).map
      (HasCost.binary (fun b _ => f b))
  have hc := hf.pair (SchurTrim.constant m (q : Fin N → Fin v × Fin d))
  have hw : From m x (N*1+2) := by
    refine hc.trans (t:=0) ?_
    have h := From.self (fun i => (f ∘ m i, (q : Fin N → Fin v × Fin d)))
    apply From.wires
    intro j
    exact ((h.fst.get j).pair ((h.snd.get j).map (asLex _ _))).map (asLex _ _)
  have ht := ((mask_from hN hd' hv' q).trans hw).trans (sort_rows hN hd' hv' x σ hm)
  refine ht.trans (t:=0) ?_
  have h := From.self (fun i j => x i (σ i j))
  apply From.wires
  intro j
  apply SparseLookup.from_eq ((((h.get j).map (asPair _ _)).snd).map (asPair _ _))
  exact fun i => hr i j

def padFee (N : ℕ) := N*(20*(bits (N+1)+1))

theorem pad_from {X : Type} (hd : d ≤ N)
    (l : X → Fin (N+1)) (u : ∀ i, Tableaux.Word (l i).val d)
    (x : X → Tableaux.Word N d) (hx : ∀ i (j : Fin N), ∀ hj : j.val < (l i).val,
      x i j = u i ⟨j.val,hj⟩) :
    From (fun i => (l i,x i)) (fun i => pad (l i) (u i)) (padFee N) := by
  let a := fun i => (l i,x i)
  have h := From.self a
  apply From.tab
  intro j
  have hb := SchurTrim.before j h.fst
  have hs := (h.snd.get j).map (SchurTrim.widen (Nat.le_add_right d N))
  have hu := SchurTrim.choose hb hs (SchurTrim.constant a (Fin.natAdd d j))
  have hg : bits (d+N) ≤ bits (N+1)+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have h' := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
    unfold bits
    omega
  apply SparseLookup.from_eq (hu.weaken (show _ ≤ 20*(bits (N+1)+1) from ?_))
  · intro i
    simp only [a,decide_eq_true_eq,pad]
    split
    · rw [hx i j ‹_›]
    · rfl
  change _ + (_ + _) + bits (d+N)*3 ≤ _
  omega

def revFee (N : ℕ) := 13*bits (N+1)+8

def budget (N : ℕ) := 4*(revFee N+sortFee N+padFee N)

theorem ordered (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (copy (N:=N) (d:=d) (v:=v)) order (budget N) := by
  exact (sorted_from he hd hv Bool.not order order_spec).weaken (by unfold budget; omega)

theorem short_from :
    From (copy (N:=N) (d:=d) (v:=v)) Item.short (revFee N) := by
  have h := (length_from (N:=N) (d:=d) (v:=v)).map (rev_cost N)
  rw [Nat.zero_add] at h
  apply SparseLookup.from_eq h
  intro i
  apply Fin.ext
  rw [Fin.val_rev]
  change _ = i.n
  have := i.size
  omega

theorem pad_coord {e : ℕ} (he : e ≤ N) (l : Item N d v → Fin (N+1))
    (u : ∀ i, Tableaux.Word (l i).val e) (y : Item N d v → Fin N → Fin v × Fin d)
    (p : Fin v × Fin d → Fin e) (hp : HasCost p 0)
    (hx : ∀ i (j : Fin N), ∀ hj : j.val < (l i).val, p (y i j) = u i ⟨j.val,hj⟩)
    (hl : From copy l (revFee N)) (hy : From copy y (sortFee N)) :
    From copy (fun i => pad (l i) (u i)) (revFee N+sortFee N+padFee N) := by
  have h : From y (fun i => p ∘ y i) 0 :=
    From.wires fun j => ((From.self y).get j).map hp
  exact (hl.pair (hy.trans h)).trans (pad_from he l u _ hx)

theorem metadata (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (copy (N:=N) (d:=d) (v:=v)) Item.metaData (budget N) := by
  have hd' := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' := (Nat.le_mul_of_pos_left v (by omega : 0 < d)).trans_eq he.symm
  have a := sorted_from he hd hv Bool.not order order_spec
  have b := sorted_from he hd hv id reverseOrder reverseOrder_spec
  have l := (length_from (N:=N) (d:=d) (v:=v)).weaken (Nat.zero_le (revFee N))
  have h₁ := pad_coord hv' Item.l Item.ms order Prod.fst (HasCost.fst _ _)
    (fun i j h => congrArg Prod.fst (order_left i j h)) l a
  have h₂ := pad_coord hv' Item.short Item.us reverseOrder Prod.fst (HasCost.fst _ _)
    (fun i j h => congrArg Prod.fst (reverseOrder_left i j h)) short_from b
  have h₃ := pad_coord hd' Item.l Item.a order Prod.snd (HasCost.snd _ _)
    (fun i j h => congrArg Prod.snd (order_left i j h)) l a
  have h₄ := pad_coord hd' Item.short Item.b reverseOrder Prod.snd (HasCost.snd _ _)
    (fun i j h => congrArg Prod.snd (reverseOrder_left i j h)) short_from b
  exact (length_from.pair (h₁.pair (h₂.pair (h₃.pair h₄)))).weaken (by unfold budget; omega)

theorem budget_bound :
    ∃ C : ℕ, ∀ N, 2 ≤ N → budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  obtain ⟨C,h⟩ := RectMark.budget_bound
  refine ⟨4*(C+1100),fun N hN => ?_⟩
  have hg : Nat.clog 2 (N+1)+1 ≤ (Nat.clog 2 (N+1)+1)^3 := Nat.le_self_pow (by decide) _
  have hm := Nat.mul_le_mul_left N hg
  have hu := Nat.mul_le_mul_right (Nat.clog 2 (N+1)+1) hN
  unfold budget revFee sortFee padFee sortBill bits
  nlinarith only [h N hN,hm,hu,hN,Nat.zero_le (Nat.clog 2 (N+1)),Nat.zero_le (N*Nat.clog 2 (N+1))]

end FourierSchur.RectWire

end
end

-- Cut Insert Times
section

/-! Prefix times before and after deleting a bottom row. Rows of a
residual are counted in the original clock, skipping retained letters. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

def tally (x : Fin k → Fin r ⊕ ℕ) (f i : ℕ) :=
  (univ.filter fun a => a.val < f ∧ x a = Sum.inr i).card

def slot (u : Mask k r m) (j : Fin m) : Fin k :=
  (u.property.full j).choose

theorem slot_spec (u : Mask k r m) (j : Fin m) : u.val (slot u j) = Sum.inr j :=
  (u.property.full j).choose_spec

theorem slot_order (u : Mask k r m) : StrictMono (slot u) :=
  fun i j h => u.property.slot_lt (slot_spec u i) (slot_spec u j) h

theorem time_iff (f : ℕ) (u : Mask k r m) (j : Fin m) :
    j.val < time f u ↔ (slot u j).val < f := by
  have h : time f u = (univ.filter fun i => (slot u i).val < f).card := by
    unfold time
    congr 1
    apply filter_congr
    intro i _
    constructor
    · rintro ⟨a,ha,h⟩
      rwa [u.property.slot_eq (slot_spec u i) h]
    · exact fun hi => ⟨_,hi,slot_spec u i⟩
  rw [h]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp (fun i => (slot u i).val < f)
    (fun i l hil hl => lt_of_le_of_lt (show (slot u l).val ≤ (slot u i).val from (slot_order u).monotone hil) hl)

theorem input_card (p : Labels k d) (b : Bool) (f i : ℕ) :
    input f b p i = (univ.filter fun a => a.val < f ∧ row p b a = i).card :=
  input_count f b p i

theorem tally_mask (u : Mask k r m) (w : Fin m → ℕ) (f i : ℕ) :
    (univ.filter fun a => a.val < time f u ∧ w a = i).card =
      tally (fun a => Sum.map id w (u.val a)) f i := by
  unfold tally
  refine card_bij (fun a _ => slot u a) ?_ (fun _ _ _ _ h => (slot_order u).injective h) ?_
  · intro j hj
    obtain ⟨he,hi⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, (time_iff f u j).mp he, by simp [slot_spec,hi]⟩
  · intro a ha
    obtain ⟨he,hi⟩ := (mem_filter.mp ha).2
    cases h : u.val a with
    | inl x => simp [h] at hi
    | inr j =>
      have ej : slot u j = a := u.property.slot_eq (slot_spec u j) h
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,(time_iff f u j).mpr (by rwa [ej]),?_⟩,ej⟩
      simpa [h] using hi

theorem output_tally (z : Residual k r d) (b : Bool) (f i : ℕ) :
    output f b z i = tally (flat z b) f i := by
  rw [output,input_card]
  exact tally_mask _ _ _ _

def trim (f : ℕ) (b : Bool) (p : Labels k (d+1)) := f - input f b p d

variable {p : Labels k (d+1)} {a : Labels m d} {e : Bool → Fin m → Fin k}

theorem trim_count (ha : Deletes d p a e) (f : ℕ) (b : Bool) :
    (univ.filter fun j => (e b j).val < f).card + input f b p d = min f k := by
  let S := univ.filter fun i : Fin k => i.val < f
  have ht : S.card = min f k := by
    let emb : Fin (min f k) → Fin k := Fin.castLE (min_le_right _ _)
    rw [← Fintype.card_fin (min f k),← card_univ]
    symm
    refine card_bij (fun j _ => emb j) ?_ (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val k) h)) ?_
    · exact fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt.trans_le (min_le_left _ _)⟩
    · intro i hi
      exact ⟨⟨i.val,lt_min (mem_filter.mp hi).2 i.isLt⟩,mem_univ _,Fin.ext rfl⟩
  have he : (univ.filter fun j => (e b j).val < f).card =
      (S.filter fun i => ¬row p b i = d).card := by
    refine card_bij (fun j _ => e b j) ?_ (fun _ _ _ _ h => (ha.mono b).injective h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,
        (ha.kept b _).mp (Set.mem_range_self _)⟩
    · intro i hi
      obtain ⟨j,rfl⟩ := (ha.kept b i).mpr (mem_filter.mp hi).2
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).1).2⟩,rfl⟩
  have hb : input f b p d = (S.filter fun i => row p b i = d).card := by
    rw [input_card]
    simp only [S,filter_filter]
  rw [he,hb,add_comm,card_filter_add_card_filter_not,ht]

theorem trim_iff (ha : Deletes d p a e) (f : ℕ) (b : Bool) (j : Fin m) :
    j.val < trim f b p ↔ (e b j).val < f := by
  have hh : j.val < (univ.filter fun i => (e b i).val < f).card ↔ (e b j).val < f :=
    Fin.lt_card_filter_univ_iff_apply_of_imp (fun i => (e b i).val < f)
      (fun i l hil hl => lt_of_le_of_lt (show (e b l).val ≤ (e b i).val from (ha.mono b).monotone hil) hl)
  have ht := trim_count ha f b
  unfold trim
  omega

theorem input_trim (ha : Deletes d p a e) (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    input (trim f b p) b a i = input f b p i := by
  rw [input_card,input_card]
  refine card_bij (fun j _ => e b j) ?_ (fun _ _ _ _ h => (ha.mono b).injective h) ?_
  · intro j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(trim_iff ha f b j).mp h₁,(ha.rows b j).trans h₂⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    obtain ⟨u,rfl⟩ := (ha.kept b j).mpr (by omega)
    exact ⟨u,mem_filter.mpr ⟨mem_univ _, (trim_iff ha f b u).mpr h₁,
      (ha.rows b u).symm.trans h₂⟩,rfl⟩

theorem output_bottom {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) (f : ℕ) (b : Bool) :
    output f b y d = input f b p (r+d) := by
  rw [output_tally,input_card,tally]
  exact congrArg card (filter_congr fun i _ => and_congr_right' (aligned_iff.mp h b i).symm)

end FourierSchur.CutInsert

end
end

-- Cut Insert Base
section

/-! The bottom-step insertion matrix. Its coefficients are precisely those
of the smaller alphabet cut, selected by the reversible insertion relation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

def packed (y : Residual k r d) : Paired k r d :=
  ⟨y.1, fun j => ⟨row y.2 false j,row_lt _ _ _⟩, fun j => ⟨row y.2 true j,row_lt _ _ _⟩⟩

theorem pack_eq (y : Residual k r d) (b : Bool) (i : Fin k) :
    ((if b then (mergePair (low r d) (packed y)).2 else (mergePair (low r d) (packed y)).1)
      i).val = Sum.elim Fin.val (r + ·) (flat y b i) := by
  cases b
  · unfold flat chosenMask
    simp only [Bool.false_eq_true,if_false,mergePair,packed,Hecke.fill]
    cases y.1.2.1.val i <;> rfl
  · unfold flat chosenMask
    simp only [if_true,mergePair,packed,Hecke.fill]
    cases y.1.2.2.val i <;> rfl

theorem flat_ext {y z : Residual k r d} (h : ∀ b i, flat y b i = flat z b i) : y = z := by
  have he : packed y = packed z := by
    apply pair_injective (low r d)
    apply Prod.ext
    · funext i
      apply Fin.ext
      exact (pack_eq y false i).trans
        ((congrArg (Sum.elim Fin.val (r + ·)) (h false i)).trans (pack_eq z false i).symm)
    · funext i
      apply Fin.ext
      exact (pack_eq y true i).trans
        ((congrArg (Sum.elim Fin.val (r + ·)) (h true i)).trans (pack_eq z true i).symm)
  obtain ⟨u,y⟩ := y
  obtain ⟨v,z⟩ := z
  have hv : u = v := congrArg Sigma.fst he
  subst v
  have hr : y = z := by
    have he' := (Sigma.mk.inj he).2
    have hp := eq_of_heq he'
    apply row_ext
    intro b i
    cases b
    · exact congrArg (fun a => (a.1 i).val) hp
    · exact congrArg (fun a => (a.2 i).val) hp
  subst z
  rfl

variable {p q : Labels k (r+d+1)} {y y' : Residual k r (d+1)}
  {a a' : Labels m (r+d)} {z z' : Residual m r d}

theorem same_pattern (hp : Aligned p y) (hq : Aligned q y) (b : Bool) (i : Fin k) :
    row p b i = r+d ↔ row q b i = r+d :=
  (hp b i).trans (hq b i).symm

theorem flat_short {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e)
    (hy : Inserts p y a z) (b : Bool) (i : Fin m) : flat y b (e b i) = flat z b i := by
  obtain ⟨e',f,ha',hz,hm,_⟩ := hy
  rw [(deletes_unique ha ha').2]
  exact flat_kept hz hm b i

theorem short_unique (h : Inserts p y a z) (h' : Inserts p y a' z') :
    a = a' ∧ z = z' := by
  have ha := h.choose_spec.choose_spec.1
  have ha' := h'.choose_spec.choose_spec.1
  obtain ⟨rfl,_⟩ := deletes_unique ha ha'
  exact ⟨rfl,flat_ext fun b i => (flat_short ha h b i).symm.trans (flat_short ha h' b i)⟩

theorem long_unique (h : Inserts p y a z) (h' : Inserts p y' a z) : y = y' := by
  have h₁ := h
  have h₂ := h'
  obtain ⟨e,_,ha,_,_,hm⟩ := h₁
  obtain ⟨_,_,_,_,_,hm'⟩ := h₂
  apply flat_ext
  intro b i
  by_cases hi : row p b i = r+d
  · exact ((aligned_iff.mp hm b i).mp hi).trans ((aligned_iff.mp hm' b i).mp hi).symm
  obtain ⟨u,rfl⟩ := (ha.kept b i).mpr hi
  exact (flat_short ha h b u).trans (flat_short ha h' b u).symm

abbrev Family (r d : ℕ) := ∀ m : ℕ, Matrix (Residual m r d) (Labels m (r+d)) ℂ

def Entry (A : Family r d) (p : Labels k (r+d+1)) (y : Residual k r (d+1)) (c : ℂ) : Prop :=
  ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d), Inserts p y a z ∧ A m z a = c

theorem entry_unique {A : Family r d} {x x' : ℂ} (h : Entry A p y x) (h' : Entry A p y x') : x = x' := by
  obtain ⟨m,a,z,ha,rfl⟩ := h
  obtain ⟨m',a',z',ha',rfl⟩ := h'
  have he := ha.choose_spec.choose_spec.1
  have he' := ha'.choose_spec.choose_spec.1
  have h₁ := delete_size he
  have h₂ := delete_size he'
  have hm : m = m' := by omega
  subst m'
  obtain ⟨rfl,rfl⟩ := short_unique ha ha'
  rfl

def V_of_A (k r d : ℕ) (A : Family r d) :
    Matrix (Residual k r (d+1)) (Labels k (r+d+1)) ℂ :=
  Matrix.of fun y p => if h : ∃ c, Entry A p y c then h.choose else 0

def V (k r d : ℕ) (t : ℝ) := V_of_A k r d (fun m => U (low r d) m t)

theorem V_of_A_apply (A : Family r d) (h : Inserts p y a z) : V_of_A k r d A y p = A m z a := by
  have he : Entry A p y (A m z a) := ⟨m,a,z,h,rfl⟩
  have hh : ∃ c, Entry A p y c := ⟨_,he⟩
  rw [V_of_A,Matrix.of_apply,dif_pos hh]
  exact entry_unique hh.choose_spec he

theorem V_of_A_witness {A : Family r d} (h : V_of_A k r d A y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Inserts p y a z ∧ A m z a ≠ 0 := by
  rw [V_of_A,Matrix.of_apply] at h
  split at h
  · rename_i he
    obtain ⟨m,a,z,ha,hc⟩ := he.choose_spec
    exact ⟨m,a,z,ha,hc.symm ▸ h⟩
  · contradiction

theorem V_apply (t : ℝ) (h : Inserts p y a z) : V k r d t y p = U (low r d) m t z a :=
  V_of_A_apply (fun m => U (low r d) m t) h

theorem V_witness (h : V k r d t y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Inserts p y a z ∧ U (low r d) m t z a ≠ 0 :=
  V_of_A_witness (A := fun m => U (low r d) m t) h

theorem V_aligned (h : V k r d t y p ≠ 0) : Aligned p y := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,ha⟩,_⟩ := V_witness h
  exact ha

theorem V_short {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e)
    (h : V k r d t y p ≠ 0) :
    ∃ z : Residual m r d, Inserts p y a z ∧ U (low r d) m t z a ≠ 0 := by
  obtain ⟨m',a',z',⟨e',f,ha',hz,hm,hl⟩,hu⟩ := V_witness h
  have h₁ := delete_size ha
  have h₂ := delete_size ha'
  have h' : m = m' := by omega
  subst m'
  obtain ⟨rfl,rfl⟩ := deletes_unique ha ha'
  exact ⟨z',⟨e,f,ha,hz,hm,hl⟩,hu⟩

end FourierSchur.CutInsert

end
end

-- Cut Ratio Prefix
section

/-! Prefix lengths determine the original times of all retained
row steps. The relative order of two rows determines their scalar. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioPrefix
open HeckeEncoding HeckeSplit CutRatioDelete CutRatioUnique CutRatioSmall
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open AlphabetMask (Mask Tag)
open CutLaw (input output time)
open Finset

variable {k m n r c d i j f a b : ℕ} {t : ℝ}

def Matches (Δ : ℕ) (p : Labels k (r+d+1)) (y : Residual k r (d+1)) : Prop :=
  ∀ f, f ≤ k → ∀ b i, Δ ≤ i → i ≤ d → input f b p (r+i) = output f b y i

theorem before (u : Mask k r m) (x : Fin m) (f : ℕ) :
    x.val < time f u ↔ ∃ a : Fin k, a.val < f ∧ u.val a = Sum.inr x := by
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  rintro i j h ⟨a,ha,he⟩
  rcases eq_or_lt_of_le h with rfl | h'
  · exact ⟨a,ha,he⟩
  obtain ⟨b,hb⟩ := u.property.full j
  exact ⟨b,lt_trans (show b.val < a.val from u.property.slot_lt hb he h') ha,hb⟩

theorem time_last (u : Mask k r m) : time k u = m := by
  unfold time
  rw [filter_true_of_mem (by
    intro x _
    obtain ⟨a,ha⟩ := u.property.full x
    exact ⟨a,a.isLt,ha⟩),card_univ,Fintype.card_fin]

theorem before_iff (u : Mask k r m) {x : Fin m} {j : Fin k} (h : u.val j = Sum.inr x)
    (f : ℕ) : x.val < time f u ↔ j.val < f := by
  rw [before]
  constructor
  · rintro ⟨a,ha,e⟩
    exact (u.property.slot_eq e h) ▸ ha
  · exact fun hj => ⟨j,hj,h⟩

theorem time_surj (u : Mask k r m) (h : f ≤ m) : ∃ j ≤ k, time j u = f := by
  rcases eq_or_lt_of_le h with rfl|h'
  · exact ⟨k,le_rfl,time_last u⟩
  let x : Fin m := ⟨f,h'⟩
  obtain ⟨j,hj⟩ := u.property.full x
  refine ⟨j.val,j.isLt.le,?_⟩
  refine le_antisymm (le_of_not_gt fun h => (lt_irrefl _ ((before_iff u hj _).mp h))) ?_
  by_contra! hn
  let y : Fin m := ⟨time j.val u,lt_trans hn h'⟩
  obtain ⟨l,hl⟩ := u.property.full y
  have hlt := u.property.slot_lt hl hj (show y < x from hn)
  exact lt_irrefl _ ((before_iff u hl j.val).mpr hlt)

theorem time_bound (u : Mask k r m) (f : ℕ) : time f u ≤ m :=
  (card_filter_le _ _).trans_eq (by simp)

theorem input_rows (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i = (univ.filter fun x : Fin k => x.val < f ∧ row p b x = i).card :=
  CutLaw.input_count f b p i

def occurs (y : Residual k r d) (b : Bool) (i : ℕ) (x : Fin k) : Prop :=
  ∃ j, (chosenMask b y.1).val x = Sum.inr j ∧ row y.2 b j = i

theorem output_rows (f : ℕ) (b : Bool) (y : Residual k r d) (i : ℕ) :
    output f b y i = (univ.filter fun x : Fin k => x.val < f ∧ occurs y b i x).card := by
  let u := chosenMask b y.1
  rw [output,input_rows]
  refine card_bij (fun j _ => (u.property.full j).choose) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hr⟩ := (mem_filter.mp hj).2
    have he := (u.property.full j).choose_spec
    exact mem_filter.mpr ⟨mem_univ _,(before_iff u he f).mp hl,j,he,hr⟩
  · intro j _ l _ e
    exact Sum.inr.inj ((u.property.full j).choose_spec.symm.trans
      ((congrArg u.val e).trans (u.property.full l).choose_spec))
  · intro x hx
    obtain ⟨hl,j,he,hr⟩ := (mem_filter.mp hx).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(before_iff u he f).mpr hl,hr⟩,
      u.property.slot_eq (u.property.full j).choose_spec he⟩

theorem prefix_iff (P Q : Fin k → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ f, f ≤ k →
      (univ.filter fun x : Fin k => x.val < f ∧ P x).card =
      (univ.filter fun x : Fin k => x.val < f ∧ Q x).card) (x : Fin k) : P x ↔ Q x := by
  let S (R : Fin k → Prop) [DecidablePred R] (f : ℕ) := univ.filter fun x : Fin k => x.val < f ∧ R x
  have hs (R : Fin k → Prop) [DecidablePred R] : R x ↔ (S R x.val).card < (S R (x.val+1)).card := by
    constructor
    · intro hr
      apply card_lt_card
      constructor
      · intro a h
        obtain ⟨ht,hR⟩ := (mem_filter.mp h).2
        exact mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_lt ht,hR⟩
      · intro hn
        exact lt_irrefl _ (mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ x,Nat.lt_succ_self _,hr⟩))).2.1
    · intro hl
      by_contra hn
      apply hl.not_ge
      apply card_le_card
      intro a ha
      obtain ⟨ht,hR⟩ := (mem_filter.mp ha).2
      have he : a.val ≠ x.val := fun e => hn ((Fin.ext e) ▸ hR)
      exact mem_filter.mpr ⟨mem_univ _,by omega,hR⟩
  rw [hs P,hs Q]
  exact iff_of_eq (congrArg₂ (· < ·) (h x.val x.isLt.le) (h (x.val+1) x.isLt))

theorem matched_rows {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (b : Bool) (i : ℕ) (h : ∀ f, f ≤ k → input f b p (r+i) = output f b y i)
    (x : Fin k) : row p b x = r+i ↔ occurs y b i x := by
  refine prefix_iff (fun j => row p b j = r+i) (occurs y b i) ?_ x
  intro f hf
  exact (input_rows f b p (r+i)).symm.trans ((h f hf).trans (output_rows f b y i))

theorem aligned_of_matches {p : Labels k (r+d+1)} {y : Residual k r (d+1)} {Δ : ℕ}
    (hΔ : Δ ≤ d) (h : Matches Δ p y) : Aligned p y :=
  fun b => matched_rows b d (fun f hf => h f hf b d hΔ le_rfl)

theorem lengths_equal {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (i : ℕ) (h : ∀ f, f ≤ k → input f false p (r+i) = output f false y i) :
    lengths p.1.val (r+i) = lengths y.2.1.val i := by
  have e := h k le_rfl
  rwa [CutLaw.input_total _ le_rfl,CutLaw.output_total _ le_rfl] at e

theorem flags {p q : Labels k (d+1)}
    (h : ∀ b f, f ≤ k → input f b p d = input f b q d) :
    ∀ b i, row p b i = d ↔ row q b i = d := by
  intro b i
  exact prefix_iff (fun j => row p b j = d) (fun j => row q b j = d) (fun f hf =>
    (input_rows f b p d).symm.trans ((h b f hf).trans (input_rows f b q d))) i

theorem align_prefix {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) (f : ℕ) (b : Bool) : input f b p (r+d) = output f b y d := by
  rw [input_rows,output_rows]
  congr 1
  exact filter_congr fun x _ => and_congr_right fun _ => h b x

theorem input_threshold (p : Labels k c) (s : Bool) (i a f : ℕ)
    (ha : a < lengths p.1.val i) :
    a < input f s p i ↔ BottomFactors.time (turn s p).2.1 i a < f := by
  let P := (turn s p).2.1
  have hs : (turn s p).1 = p.1 := by cases s <;> rfl
  have ha' : a < BottomSort.count i (turn s p).1.val := by rw [hs]; exact ha
  let x := BottomFactors.cell (turn s p).1.val i a ha'
  let j := P.val x
  have hp : P.val.symm j = x := P.val.symm_apply_apply _
  have hr : row p s j = i := by
    change (Tableaux.row (P.val.symm j)).val = _
    rw [hp]
    exact (BottomFactors.cell_spec _ _ _ ha').1
  have hc : a = (univ.filter fun l : Fin k => l.val < j.val ∧ row p s l = i).card := by
    have e := column_number P j
    have he : BottomSort.rowAt P j = i := hr
    rw [he] at e
    conv_lhs at e => rw [hp]
    exact (BottomFactors.cell_spec _ _ _ ha').2.symm.trans e
  rw [input_rows,BottomFactors.time,dif_pos ha']
  change a < _ ↔ j.val < f
  rw [hc]
  constructor
  · intro h
    by_contra! h'
    apply h.not_ge
    apply card_le_card
    intro l hl
    obtain ⟨hl₁,hl₂⟩ := (mem_filter.mp hl).2
    exact mem_filter.mpr ⟨mem_univ _,hl₁.trans_le h',hl₂⟩
  · intro h
    apply card_lt_card
    constructor
    · intro l hl
      obtain ⟨hl₁,hl₂⟩ := (mem_filter.mp hl).2
      exact mem_filter.mpr ⟨mem_univ _,hl₁.trans h,hl₂⟩
    · intro hn
      exact lt_irrefl _ (mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ j,h,hr⟩))).2.1

end FourierSchur.CutRatioPrefix

end
end

-- Cut Law Matrix
section

/-! # Testing a Schur expansion against an arbitrary shape observable

Applying a linear functional to a variable residual alphabet realizes
the conditional expectation recursively. Only the restriction of the
functional to the Schur span is used.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Branching (schur below)
open RowCut (pad trunc)
open ResidualLaw (weights)
open Finset

variable {d r c : ℕ} {q : ℝ}

abbrev Test (d : ℕ) := (Fin d → ℂ) → ℂ
abbrev Dom (d : ℕ) := {l : Fin d → ℕ // Antitone l}

def synth (d : ℕ) : (Dom d →₀ ℂ) →ₗ[ℂ] Test d :=
  Finsupp.linearCombination ℂ (fun m x => schur m.val x)

theorem independent (d : ℕ) : Function.Injective (synth d) := by
  apply LinearIndependent.finsuppLinearCombination_injective
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro S
  exact SchurIndependent.independent (fun i : ↥S => i.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun i => i.val.property)

def sample (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ) : Test d →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun m : Dom d =>
    ((RowCut.Z d q (pad m.val) * g (pad m.val) : ℝ) : ℂ))).comp (synth d).leftInverse

theorem sample_schur (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ)
    (l : Fin d → ℕ) (hl : Antitone l) :
    sample q d g (schur l) = ((RowCut.Z d q (pad l) * g (pad l) : ℝ) : ℂ) := by
  let f : Dom d →₀ ℂ := Finsupp.single ⟨l,hl⟩ 1
  have he : schur l = synth d f := by simp [synth,f]
  have hh := DFunLike.congr_fun
    (LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (independent d))) f
  change (synth d).leftInverse (synth d f) = f at hh
  rw [he,sample,LinearMap.comp_apply,hh]
  simp [f]

theorem schur_scale (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℂ) (a : ℂ) :
    schur m (fun i => a * x i) = a ^ (∑ i, m i) * schur m x := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    conv_lhs => rw [schur]
    conv_rhs => rw [schur]
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have hle : (∑ i, t i) ≤ ∑ i, m i := by
      rw [Fin.sum_univ_castSucc]
      exact (sum_le_sum (fun i _ => (Branching.mem_below.mp ht i).2)).trans (Nat.le_add_right _ _)
    rw [Branching.stripWeight_eq ht, Branching.stripWeight_eq ht, mul_pow, ih t (fun i => x i.castSucc)]
    rw [show a ^ (∑ i, m i) =
        a ^ ((∑ i, m i) - ∑ i, t i) * a ^ (∑ i, t i) by
          rw [← pow_add, Nat.sub_add_cancel hle]]
    ring

/-- The variables for surviving letters come first. The removed
letters occur in descending order of their indices. -/
def alphabet (q : ℝ) (x : Fin d → ℂ) : (r : ℕ) → Fin (d+r) → ℂ
  | 0 => x
  | r+1 => Fin.snoc (fun i => (q : ℂ) * alphabet q x r i) 1

theorem branch_test (q : ℝ) (d r : ℕ) (l : Fin (d+r+1) → ℕ) :
    (fun x : Fin d → ℂ => schur l (alphabet q x (r+1))) =
    ∑ m ∈ below l, (q : ℂ) ^ (∑ i, m i) •
      (fun x : Fin d → ℂ => schur m (alphabet q x r)) := by
  funext x
  rw [alphabet, Branching.restrict_schur, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  exact schur_scale _ _ _ _

theorem pad_sum (l : Fin d → ℕ) :
    ∑ i ∈ range d, pad l i = ∑ i, l i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [pad]

theorem sample_branch (hq : 0 < q) (hq' : q < 1) (d : ℕ)
    (g : RowCut.Shape → ℝ) (r : ℕ) (l : Fin (d+r) → ℕ) (hl : Antitone l) :
    sample q d g (fun x => schur l (alphabet q x r)) =
      ((RowCut.Z (d+r) q (pad l) * expect q d g r (pad l) : ℝ) : ℂ) := by
  induction r with
  | zero => exact sample_schur q d g l hl
  | succ r ih =>
    have hn := (RowCut.Z_pos hq hq' (RowCut.pad_antitone hl) (d+r+1)).ne'
    rw [branch_test, map_sum, expect, RowCut.supportSet, RowCut.trunc_pad, Finset.sum_image
      (Function.LeftInverse.injective (RowCut.trunc_pad (n:=d+r))).injOn, Finset.mul_sum,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_smul, ih m (Branching.dominant_below hl hm), smul_eq_mul, RowCut.prob,
      pad_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp
    rfl

end FourierSchur.CutLaw

/-! # Reordering variables for a low-interval cut -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut)
open ResidualLaw (weights)
open ThresholdTrace (placed placed_left placed_right joinLetters)

variable {d r c : ℕ}

theorem cardinal (C : Cut r d c) : c = d+r := by
  have h := Fintype.card_congr (joinLetters C)
  simpa [Nat.add_comm] using h.symm

theorem shift (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (i : Fin d) :
    (C.r i).val = r+i.val := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨b,hb⟩ := AlphabetJoin.translate C
    let f (j : Fin r) : Fin (C.r 0).val := ⟨(C.l j).val,hC j 0⟩
    have h : r ≤ (C.r 0).val := by
      have hi : Function.Injective f := fun j k h => C.hl (Fin.ext (congrArg (@Fin.val (C.r 0).val) h))
      simpa using Fintype.card_le_of_injective f hi
    have x := hb (Fin.last d)
    have y := hb 0
    have hc := cardinal C
    simp only [Fin.val_last,Fin.val_zero] at x y
    rw [hb i]
    omega

theorem weight_shift (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (q : ℝ) :
    weights q c ∘ C.r = fun i => (q:ℂ)^r * weights q d i := by
  funext i
  rw [Function.comp_apply, weights, shift C hC]
  simp [pow_add,weights]

theorem alphabet_apply (q : ℝ) (x : Fin d → ℂ) (r : ℕ) (i : Fin (d+r)) :
    alphabet q x r i = if hi : i.val < d then (q:ℂ)^r * x ⟨i.val,hi⟩
      else (q:ℂ)^(d+r-1-i.val) := by
  induction r with
  | zero => simp [alphabet,show i.val < d from i.isLt]
  | succ r ih =>
    cases i using Fin.lastCases with
    | last => simp [alphabet]
    | cast i =>
      rw [alphabet,Fin.snoc_castSucc, ih i]
      simp only [Fin.val_castSucc]
      by_cases hi : i.val < d
      · simp [hi,pow_succ', mul_assoc]
      · have he (j : ℕ) (hj : j < d+r) : d+r.succ-1-j = d+r-1-j+1 := by omega
        rw [dif_neg hi,dif_neg hi,he i.val i.isLt,pow_succ']

def index (d r : ℕ) (i : Fin (d+r)) : Fin (d+r) :=
  if hi : i.val < d then ⟨r+i.val,by omega⟩ else ⟨d+r-1-i.val,by omega⟩

def shuffle (d r : ℕ) : Equiv.Perm (Fin (d+r)) :=
  Equiv.ofBijective (index d r) (Finite.injective_iff_bijective.mp (by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    unfold index at h
    split at h <;> split at h <;> simp only at h <;> omega))

theorem placed_shuffle (C : Cut r d (d+r)) (hC : ∀ i j, C.l i < C.r j)
    (q : ℝ) (x : Fin d → ℂ) :
    placed C (fun i => (q:ℂ)^r * x i) (weights q (d+r) ∘ C.l) ∘ shuffle d r =
      alphabet q x r := by
  funext i
  rw [alphabet_apply,Function.comp_apply,show shuffle d r i = index d r i from rfl]
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have he : index d r i = C.r j := by
      apply Fin.ext
      rw [index,dif_pos hi,shift C hC]
    rw [dif_pos hi,he]
    exact congrFun (placed_right C _ _) j
  · rw [dif_neg hi]
    rcases C.covers (index d r i) with ⟨a,ha⟩|⟨a,ha⟩
    · rw [← ha]
      refine (congrFun (placed_left C _ _) a).trans ?_
      simp only [Function.comp_apply,weights,ha,index,dif_neg hi,Complex.ofReal_pow]
    · have he := congrArg Fin.val ha
      rw [shift C hC,index,dif_neg hi] at he
      simp only at he
      omega

end FourierSchur.CutLaw

/-! # Arbitrary shape observables on the compressed density matrix -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut)
open ResidualLaw (weights schur_weight Supported)
open ThresholdTrace
open HeckeTensor HeckeCharacter
open ResidualTrace (Good trace_select schur_perm)
open HighestWeight (shapeWeight shapeWeight_antitone)
open Tableaux (Shape height)
open RowCut (pad)
open Branching (schur)
open Finset
variable {k c d r : ℕ} {q t : ℝ}

theorem sample_expand (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 0 < t) (hq : 0 < q) (hq' : q < 1) (A : Blocks k) (g : RowCut.Shape → ℝ) :
    sample q d g (fun x =>
      (D k (placed C (fun i => (q:ℂ)^r * x i) (weights q c ∘ C.l)) * lift k c t A).trace) =
      ∑ i : Index k r d, (g (pad (label i)) : ℂ) *
        (coeff C ht A (weights q c ∘ C.l) i * schur (label i) (weights q c ∘ C.r)) := by
  have he : (fun x : Fin d → ℂ =>
      (D k (placed C (fun i => (q:ℂ)^r * x i) (weights q c ∘ C.l)) * lift k c t A).trace) =
      ∑ i : Index k r d, (coeff C ht A (weights q c ∘ C.l) i *
        ((q:ℂ)^r) ^ (∑ j, label i j)) • schur (label i) := by
    funext x
    rw [trace_expand C ht,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc,schur_scale]
  rw [he,map_sum,weight_shift C hC]
  apply sum_congr rfl
  intro i _
  have hi : Antitone (label i) := shapeWeight_antitone _ _
  have hw := schur_weight hq hq' _ (RowCut.pad_antitone hi) d
  rw [RowCut.trunc_pad] at hw
  rw [map_smul,smul_eq_mul,sample_schur q d g _ hi,Complex.ofReal_mul,schur_scale,hw]
  ring

theorem sum_measure (C : Cut r d c) (ht : 0 < t) (A : Blocks k) (g : RowCut.Shape → ℝ)
    (w : Fin c → ℂ) (S : Finset (Fin d → ℕ))
    (hS : ∀ i : Index k r d, label i ∈ S) :
    ∑ a ∈ S, (g (pad a) : ℂ) * measure C t a (D k w * lift k c t A) =
      ∑ i : Index k r d, (g (pad (label i)) : ℂ) *
        (coeff C ht A (w ∘ C.l) i * schur (label i) (w ∘ C.r)) := by
  conv_lhs => rw [← placed_eq C w]
  simp only [measure_expand C ht,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (label i) (hS i),if_pos rfl]
  intro a _ ha
  rw [if_neg ha.symm,zero_mul,mul_zero]

theorem trace_law (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 0 < t) (hq : 0 < q) (hq' : q < 1) (s : Shape k) (hs : height s ≤ c)
    (M : Mat k c) (hM : Supported t (shapeWeight s c) (weights q c) M)
    (g : RowCut.Shape → ℝ) (S : Finset (Fin d → ℕ))
    (hS : ∀ i : Index k r d, label i ∈ S) :
    ∑ a ∈ S, (g (pad a) : ℂ) * measure C t a M =
      M.trace * (expect q d g r (pad (shapeWeight s c)) : ℂ) := by
  have hc := cardinal C
  subst c
  obtain ⟨A,rfl,hA⟩ := hM
  let l := shapeWeight s (d+r)
  let z : ℂ := ∑ u : Good k (d+r), if shapeWeight u.val (d+r) = l then (A u.val).trace else 0
  have hz (v : Fin (d+r) → ℂ) :
      (D k v * lift k (d+r) t A).trace = z * schur l v := by
    have he := trace_select ht v A l
    rwa [hA] at he
  have he : (fun x : Fin d → ℂ =>
      (D k (placed C (fun i => (q:ℂ)^r * x i) (weights q (d+r) ∘ C.l)) *
        lift k (d+r) t A).trace) = z • (fun x => schur l (alphabet q x r)) := by
    funext x
    rw [hz,Pi.smul_apply,smul_eq_mul,← placed_shuffle C hC q x,schur_perm s hs]
  have hl : Antitone l := shapeWeight_antitone _ _
  have hw := schur_weight hq hq' _ (RowCut.pad_antitone hl) (d+r)
  rw [RowCut.trunc_pad] at hw
  rw [sum_measure C ht A g _ S hS,← sample_expand C hC ht hq hq',he,map_smul,
    smul_eq_mul,sample_branch hq hq' _ _ _ _ hl,Complex.ofReal_mul,hz,hw,mul_assoc]

end FourierSchur.CutLaw

/-! # The full iterated law for residual prefix lengths on both paths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut low)
open ResidualLaw (weights)
open ThresholdTrace
open ThresholdProject (projection chosenMask)
open ThresholdPullback (through_split)
open PathMarginals (prefixPath marginal marginal_trace prefix_height marginal_supported)
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open HeckeFactor (U)
open AlphabetRestriction (lengths)
open Matrix
open RowCut (pad)

variable {k c d r : ℕ} {t : ℝ}

def shortened (k n : ℕ) (b : Bool) (z : Residual (k+n) r d) : Fin d → ℕ :=
  ThresholdBasis.shape (MaskPrefix.size_le k n (chosenMask b z.1)) b z.2

theorem sum_projection (k n : ℕ) (b : Bool) (g : RowCut.Shape → ℝ)
    (S : Finset (Fin d → ℕ)) (hS : ∀ z : Residual (k+n) r d, shortened k n b z ∈ S) :
    diagonal (fun z : Residual (k+n) r d => (g (output k b z):ℂ)) =
      ∑ a ∈ S, (g (pad a):ℂ) • projection k n r b a := by
  ext y z
  rw [Matrix.sum_apply]
  by_cases hy : y = z
  · subst z
    rw [diagonal_apply_eq,output_shape,Finset.sum_eq_single_of_mem (shortened k n b y) (hS y)]
    · simp [projection,ThresholdProject.weight,shortened]
    · intro a _ ha
      unfold shortened at ha
      rw [Matrix.smul_apply,projection,diagonal_apply_eq,ThresholdProject.weight,if_neg ha.symm,
        smul_zero]
  · simp [projection,hy]

theorem prefix_law_aux (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (g : RowCut.Shape → ℝ) (k n : ℕ) (b : Bool) :
    (U C (k+n) t)ᴴ * diagonal (fun z => (g (output k b z):ℂ)) * U C (k+n) t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (input k b p):ℂ)) := by
  have hp := zero_lt_one.trans ht
  have hq := pow_pos (inv_pos.mpr hp) 2
  have hq' : t⁻¹^2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ ht) (by decide)
  let S := (Finset.univ.image (shortened (r:=r) (d:=d) k n b)) ∪
    (Finset.univ.image (label (k:=k) (r:=r) (d:=d)))
  have hx (z : Residual (k+n) r d) : shortened k n b z ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hy (i : Index k r d) : label i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [sum_projection k n b g S hx,Matrix.mul_assoc,Matrix.sum_mul,Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,through_split C hp]
  ext p u
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,pullback,Matrix.of_apply]
  rw [trace_law C hC hp hq hq' _ (prefix_height k n b u) _
    (marginal_supported hp _ _ _ _ _) g S hy,marginal_trace hp,diagonal_apply]
  by_cases h : p = u
  · subst u
    rw [if_pos rfl,if_pos rfl,one_mul,input_shape (Nat.le_add_right k n)]
    rfl
  · simp [h, Ne.symm h]

theorem total (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (g : RowCut.Shape → ℝ) (k : ℕ) :
    (U C k t)ᴴ * diagonal (fun z => (g (lengths z.2.1.val):ℂ)) * U C k t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (lengths p.1.val):ℂ)) := by
  have e := prefix_law_aux C hC ht g k 0 false
  simp only [Nat.add_zero,output_total k le_rfl,input_total k le_rfl] at e
  exact e

theorem prefixLaw (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (g : RowCut.Shape → ℝ) (k f : ℕ) (b : Bool) :
    (U C k t)ᴴ * diagonal (fun z => (g (output f b z):ℂ)) * U C k t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (input f b p):ℂ)) := by
  rcases le_total f k with hf|hf
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf
    exact prefix_law_aux C hC ht g f n b
  · simp only [output_total f hf,input_total f hf]
    exact total C hC ht g k

theorem low_order (r d : ℕ) : ∀ i j, (low r d).l i < (low r d).r j := by
  intro i j
  change i.val < r + j.val
  omega

theorem sum_diag {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Matrix Y X ℂ) (g : Y → ℝ) (x : X) :
    (Aᴴ * diagonal (fun y => (g y:ℂ)) * A) x x =
      ((∑ y, g y * ‖A y x‖^2:ℝ) : ℂ) := by
  rw [mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_diagonal,conjTranspose_apply,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.star_def,← Complex.conj_mul']
  ring

theorem support_general (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (f : ℕ) (b : Bool) (p : Labels k c) (y : Residual k r d)
    (h : U C k t y p ≠ 0) (i : ℕ) :
    input f b p (r+i) ≤ output f b y i ∧ output f b y i ≤ input f b p i := by
  let g : RowCut.Shape → ℝ := fun m => if m i = output f b y i then 1 else 0
  by_contra hbad
  have hzero : expect (t⁻¹^2) d g r (input f b p) = 0 := by
    apply expect_zero
    · intro j hj
      exact input_zero f b p j (by rw [cardinal C]; exact hj)
    · intro m hm
      apply if_neg
      intro he
      apply hbad
      rw [← he]
      exact hm i
  have he := congrArg (fun M : Matrix (Labels k c) (Labels k c) ℂ => M p p) (prefixLaw C hC ht g k f b)
  rw [sum_diag,diagonal_apply_eq,hzero,Complex.ofReal_zero] at he
  have hh : ∀ z : Residual k r d, 0 ≤ g (output f b z) * ‖U C k t z p‖ ^ 2 := by
    intro z
    apply mul_nonneg _ (sq_nonneg _)
    unfold g
    split <;> norm_num
  have hp : 0 < g (output f b y) * ‖U C k t y p‖ ^ 2 := by
    simp [g,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)]
  exact (lt_of_lt_of_le hp (Finset.single_le_sum (fun z _ => hh z) (Finset.mem_univ _))).ne'
    (Complex.ofReal_eq_zero.mp he)

theorem support (ht : 1 < t) (f : ℕ) (b : Bool) (i : ℕ) (_hi : i < d)
    (p : Labels k (r+d)) (y : Residual k r d) (h : U (low r d) k t y p ≠ 0) :
    input f b p (r+i) ≤ output f b y i :=
  (support_general _ (low_order r d) ht f b p y h i).1

end FourierSchur.CutLaw

end
end
end
end
end

-- Cut Law Filters
section

/-! # Match filters for matrices with diagonal pullback -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open RowCut (Words filters oneFilter)
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k : ℕ} {e : ℝ}

abbrev act (A : Matrix Y X ℂ) : Words X →L[ℂ] Words Y :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq Y] in
theorem act_apply (A : Matrix Y X ℂ) (ψ : Words X) (y : Y) :
    act A ψ y = ∑ x, A y x * ψ x := rfl

omit [DecidableEq Y] in
theorem act_sub (A B : Matrix Y X ℂ) : act (A-B) = act A - act B := by
  ext ψ y
  simp only [act_apply,_root_.sub_apply,PiLp.sub_apply,Matrix.sub_apply,sub_mul,
    Finset.sum_sub_distrib]

omit [DecidableEq Y] in
theorem act_contract (A : Matrix Y X ℂ) (hA : Aᴴ * A = 1) : ‖act A‖ ≤ 1 := by
  have h := CutWidthProjection.norm_bound A (fun _ => 1)
    (by simpa using hA) (show (0:ℝ) ≤ 1 by norm_num) (fun _ => le_rfl)
  exact le_of_sq_le_sq (h.trans_eq (one_pow 2).symm) zero_le_one

/-- A diagonal law for each output length together with its tail against
the prescribed input length. -/
def Bound (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (e : ℝ) : Prop :=
  ∀ p, ∃ F : (ℕ → ℝ) → ℝ, (∀ (g : ℕ → ℝ) u,
    (Aᴴ * diagonal (fun y => (g (b y).val : ℂ)) * A) p u =
      if p = u then (F g : ℂ) else 0) ∧
    F (fun i => if i = (a p).val then 0 else 1) ≤ e

omit [Fintype X] in
theorem bound_eq (A : Matrix Y X ℂ) (hA : Aᴴ * A = 1)
    (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (he : 0 ≤ e)
    (h : ∀ y p, A y p ≠ 0 → b y = a p) : Bound A a b e := by
  intro p
  refine ⟨fun g => g (a p).val,?_,by simpa using he⟩
  intro g u
  calc
    _ = (g (a p).val:ℂ) * (Aᴴ * A) p u := by
      rw [mul_apply,mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_diagonal,conjTranspose_apply]
      by_cases hy : A y p = 0
      · simp [hy]
      · rw [h y p hy]
        ring
    _ = _ := by rw [hA,one_apply]; split <;> simp

def dropped (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    Matrix Y X ℂ :=
  Matrix.of fun y x => if b y = a x then 0 else A y x

omit [DecidableEq Y] in
theorem dropped_eq (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    act (dropped A a b) = act A - oneFilter a b (act A) := by
  ext ψ y
  rw [_root_.sub_apply,PiLp.sub_apply,RowCut.oneFilter_spec a b (act A) ψ y,act_apply,
    act_apply,act_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : b y = a p
  · simp [dropped,RowCut.mask,h]
  · simp [dropped,RowCut.mask,h,Ne.symm h]

theorem dropped_bound (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1))
    (he : 0 ≤ e) (h : Bound A a b e) : ‖act (dropped A a b)‖^2 ≤ e := by
  choose F hF hp using h
  apply CutWidthProjection.norm_bound (dropped A a b)
    (fun p => F p (fun i => if i = (a p).val then 0 else 1)) _ he hp
  ext p u
  let g (i : ℕ) : ℝ := if i = (a p).val ∨ i = (a u).val then 0 else 1
  trans (Aᴴ * diagonal (fun y => (g (b y).val:ℂ)) * A) p u
  · rw [mul_apply,mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_diagonal,conjTranspose_apply,conjTranspose_apply]
    by_cases h₁ : b y = a p <;> by_cases h₂ : b y = a u <;>
      simp [dropped,g,Fin.val_inj,h₁,h₂]
  · rw [hF,diagonal_apply]
    by_cases hu : p = u
    · subst u
      simp [g]
    · simp [hu]

theorem filter_step (A : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (he : 0 ≤ e) (h : Bound A (a n) (b n) e) :
    ‖filters a b n (act A) - filters a b (n+1) (act A)‖^2 ≤ e := by
  rw [show filters a b (n+1) (act A) =
    filters a b n (oneFilter (a n) (b n) (act A)) from rfl,
    ← RowCut.filters_sub,← dropped_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (RowCut.filters_contract _ _ _ _) _).trans
    (dropped_bound _ _ _ he h)

omit [DecidableEq Y] in
theorem filter_formula (A : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (ψ : Words X) (y : Y) :
    filters a b n (act A) ψ y = ∑ x, if ∀ i < n, a i x = b i y then A y x * ψ x else 0 := by
  induction n generalizing A with
  | zero => simp [filters, Matrix.mulVec, dotProduct]
  | succ n ih =>
    let B := A - dropped A (a n) (b n)
    have he : act B = oneFilter (a n) (b n) (act A) := by
      unfold B
      rw [act_sub,dropped_eq,sub_sub_cancel]
    rw [filters,← he,ih]
    apply Finset.sum_congr rfl
    intro p _
    have hh : (∀ i < n+1, a i p = b i y) ↔
        (∀ i < n, a i p = b i y) ∧ a n p = b n y := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h,hn⟩ i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
        · exact h i h'
        · exact hn
    simp only [hh]
    by_cases hn : a n p = b n y
    · simp [B,dropped,hn]
    · simp [B,dropped,hn,Ne.symm hn]

omit [DecidableEq Y] in
theorem filter_relation (A B : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (s : X → ℝ) (v : Y → ℝ)
    (h : ∀ p y, (∀ i < n, a i p = b i y) → v y • A y p = s p • B y p) (ψ : Words X) :
    RowCut.diagonal v (filters a b n (act A) ψ) =
      filters a b n (act B) (RowCut.diagonal s ψ) := by
  ext y
  change v y • _ = _
  rw [filter_formula,filter_formula,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : ∀ i < n, a i p = b i y
  · rw [if_pos he,if_pos he,← smul_mul_assoc,h p y he,smul_mul_assoc,← mul_smul_comm]
    rfl
  · simp [he]

omit [DecidableEq X] [DecidableEq Y] in
theorem single_error {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {d r K N : ℕ}
    {A B : Words X →L[ℂ] Words Y} (h : RowCut.Comparison q d r K N A B) :
    ‖A-B‖ ≤ (2*K*((r:ℝ)+1)+4*N)*Real.sqrt (q^d/(1-q)) := by
  let z := q^d/(1-q)
  have hz : 0 ≤ z := div_nonneg (pow_nonneg hq _) (sub_nonneg.mpr hq'.le)
  have hp : q^d ≤ z := by
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    exact mul_le_of_le_one_right (pow_nonneg hq _) (sub_le_self 1 hq)
  have hs : q^d ≤ Real.sqrt z := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hz, sq]
    exact (mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq'.le)).trans hp
  obtain ⟨F,G,s,v,hF,hG,hf,hg,hA,hB,ha,hb,hr⟩ := h
  rw [← hF, ← hG]
  have hf0 := RowCut.chain_estimate F K _ (fun j hj => RowCut.coarse_root r (hf j hj) hz)
  have hg0 := RowCut.chain_estimate G K _ (fun j hj => RowCut.coarse_root r (hg j hj) hz)
  have hm := (RowCut.matched_bound hq hq' (F K) (G K) hA hB s v ha hb hr).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)) (by norm_num))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F K) _).trans
  apply (add_le_add hf0 (norm_sub_le_norm_sub_add_norm_sub _ (G K) _)).trans
  rw [norm_sub_rev (G K)]
  exact (add_le_add le_rfl (add_le_add hm hg0)).trans_eq (by unfold z; ring)

end FourierSchur.CutLaw

end
end

-- Cut Width Parts
section

/-! The excess and capped diagrams in the width argument, and their
normalized first-block marginal. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthParts
open Tableaux HeckeTensor HeckeCharacter HeckePrefix HeckeEncoding Matrix
open HeckeInitialTrace (density density_trace traceSuffix_apply)
open CutWidthJoint
open HighestWeight (shapeWeight shapeWeight_antitone)
open AlphabetRestriction (lengths includeWord)
variable {d m k n : ℕ} {t : ℝ}

/-- Decompose every allowed partition, including an empty excess or
an empty capped part. The two components have a joint summand of the
original type at every positive deformation parameter. -/
theorem excess_copy (s : Shape m) (hs : height s ≤ d) (v : ℕ) :
    ∃ k n : ℕ, k+n = m ∧
      ∃ (a : Shape k) (b : Shape n) (c : Shape (k+n)), height a ≤ d ∧ height b ≤ d ∧
      height c ≤ d ∧ lengths c = lengths s ∧
      (∀ i, lengths a i = lengths s i - v) ∧
      (∀ i, lengths b i = min v (lengths s i)) ∧ width b ≤ v ∧
      ∀ (t : ℝ), 0 < t → ∀ P : SYT a, ∀ Q : SYT b, joint d t P Q c ≠ 0 := by
  let l := shapeWeight s d
  let A : Fin d → ℕ := fun i => l i - v
  let B : Fin d → ℕ := fun i => min v (l i)
  have ha : Antitone A := fun _ _ e => Nat.sub_le_sub_right (shapeWeight_antitone s d e) v
  have hb : Antitone B := fun _ _ e => min_le_min_left _ (shapeWeight_antitone s d e)
  have he : l = A + B := by
    funext i
    change l i = l i-v + min v (l i)
    omega
  have hm : (∑ i, A i) + (∑ i, B i) = m := by
    rw [← Finset.sum_add_distrib]
    have h : ∑ i, l i = m := by
      unfold l
      rw [← HighestWeight.highest_weight s hs, HighestWeight.weight_sum]
    rw [he] at h
    exact h
  obtain ⟨a,ha₀,ha₁⟩ := Partition.shape_of_partition A ha
  obtain ⟨b,hb₀,hb₁⟩ := Partition.shape_of_partition B hb
  have hc : ∃ c : Shape ((∑ i, A i) + (∑ i, B i)), height c ≤ d ∧ shapeWeight c d = l := by
    rw [hm]
    exact ⟨s,hs,rfl⟩
  obtain ⟨c,hc₀,hc₁⟩ := hc
  have h₁ (i : ℕ) : lengths a i = lengths s i - v := by
    by_cases hi : i < d
    · exact congrFun ha₁ ⟨i,hi⟩
    simp [AlphabetRestriction.lengths_zero a i (by omega),
      AlphabetRestriction.lengths_zero s i (by omega)]
  have h₂ (i : ℕ) : lengths b i = min v (lengths s i) := by
    by_cases hi : i < d
    · exact congrFun hb₁ ⟨i,hi⟩
    simp [AlphabetRestriction.lengths_zero b i (by omega),
      AlphabetRestriction.lengths_zero s i (by omega)]
  refine ⟨_,_,hm,a,b,c,ha₀,hb₀,hc₀,?_,h₁,h₂,?_,?_⟩
  · funext i
    by_cases hi : i < d
    · exact congrFun hc₁ ⟨i,hi⟩
    rw [AlphabetRestriction.lengths_zero c i (by omega),
      AlphabetRestriction.lengths_zero s i (by omega)]
  · rw [CutWidthProjection.width_first,h₂]
    exact min_le_left _ _
  · intro t ht P Q
    exact joint_nonzero ht ha₀ hb₀ hc₀ (by rw [ha₁,hb₁,hc₁]; exact he) P Q

open ThresholdPullback (appendWords)
open HeckeInitialTrace (traceSuffix_star character_eq)
open PrefixContents (traceSuffix_trace)
open ResidualTrace (select)

theorem parallel_pull_entry (X : Mat k d) (Y : Mat (k+n) d) (x : Word k d)
    (z : Word n d) (w : Word (k+n) d) :
    (parallel X (1 : Mat n d) * Y) (Fin.append x z) w =
      ∑ i : Word k d, X x i * Y (Fin.append i z) w := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (appendWords k n d), Fintype.sum_prod_type]
  simp [appendWords, parallel_entry, Matrix.one_apply, mul_ite, ite_mul]

theorem parallel_pull (X : Mat k d) (Y : Mat (k+n) d) :
    traceSuffix k n (parallel X (1 : Mat n d) * Y) = X * traceSuffix k n Y := by
  ext x y
  rw [traceSuffix_apply, Matrix.mul_apply]
  simp only [parallel_pull_entry, traceSuffix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

def weighted (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : Mat (k+n) d :=
  D (k+n) (powers t) * joint d t P Q s

theorem joint_lift (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    ∃ A : Blocks (k+n), lift (k+n) d t A = joint d t P Q s := by
  obtain ⟨B,hB,_⟩ := parallel_mem ht d (unit P P) (unit Q Q)
  refine ⟨select _ (shapeWeight s d) * B, ?_⟩
  rw [map_mul,hB]
  rfl

theorem weighted_star (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    (weighted d t P Q s)ᴴ = weighted d t P Q s := by
  obtain ⟨A,hA⟩ := joint_lift d ht P Q s
  have hd : (D (k+n) (powers (d:=d) t))ᴴ = D (k+n) (powers t) := by
    simp [D, Matrix.diagonal_conjTranspose, Hecke.weight, powers]
  rw [weighted, Matrix.conjTranspose_mul, joint_star ht, hd, ← hA, (D_commute ht _ _).eq]

theorem prefix_action (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    lift k d t (unit P P) * traceSuffix k n (weighted d t P Q s) =
      traceSuffix k n (weighted d t P Q s) := by
  obtain ⟨B,hB,_⟩ := parallel_mem ht d (unit P P) (1 : Blocks n)
  rw [map_one] at hB
  have hc := (central t B (shapeWeight s d)).eq
  rw [← parallel_pull, ← hB, weighted, ← Matrix.mul_assoc, ← (D_commute ht _ B).eq,
    Matrix.mul_assoc, joint, ← Matrix.mul_assoc (lift (k+n) d t B), ← hc, Matrix.mul_assoc
      (lift (k+n) d t (select _ (shapeWeight s d))), hB, pair, parallel_mul, unit_product, one_mul]

theorem marginal_scalar (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    ∃ z : ℂ, traceSuffix k n (weighted d t P Q s) = z • density d t P := by
  have hl := prefix_action d ht P Q s
  have hr := congrArg Matrix.conjTranspose hl
  simp only [Matrix.conjTranspose_mul, traceSuffix_star, weighted_star _ ht,
    HeckeCharacter.unit_star _ ht] at hr
  obtain ⟨A,hA⟩ := joint_lift d ht P Q s
  obtain ⟨B,hB⟩ := traceSuffix_mem (d:=d) ht k n A
  rw [hA] at hB
  change traceSuffix k n (weighted d t P Q s) = _ at hB
  refine ⟨B a P P, ?_⟩
  conv_lhs => rw [← hr, ← hl, hB]
  rw [← Matrix.mul_assoc, ← (D_commute ht _ _).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← map_mul, ← map_mul, ← mul_assoc, HeckeInitial.sandwich, map_smul, Matrix.mul_smul]
  rfl

theorem weighted_trace (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    (weighted d t P Q s).trace = (Z s (principal t d) : ℂ) := by
  rw [weighted, joint_character ht ha hb hs hsum P Q, character_eq]

/-- The whole reduced density matrix of the first block, normalized by the
partition function of the joint summand. -/
theorem normalized_marginal (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s) =
      (Z a (principal t d) : ℂ)⁻¹ • density d t P := by
  have za : (Z a (principal t d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Z_pos a ha _ (principal_pos ht d)).ne'
  have zs : (Z s (principal t d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Z_pos s hs _ (principal_pos ht d)).ne'
  obtain ⟨z,hz⟩ := marginal_scalar d ht P Q s
  have hz' : z * (Z a (principal t d) : ℂ) = (Z s (principal t d) : ℂ) := by
    rw [← density_trace d ht P, ← smul_eq_mul, ← Matrix.trace_smul, ← hz, traceSuffix_trace,
      weighted_trace ht ha hb hs hsum]
  rw [hz,smul_smul]
  congr 1
  apply mul_right_cancel₀ za
  rw [mul_assoc, hz', inv_mul_cancel₀ za, inv_mul_cancel₀ zs]

theorem restrict_density {r : ℕ} (hr : r ≤ d) (ht : 0 < t) (P : SYT a) (x y : Word k r) :
    density d t P (includeWord (Fin.castLE hr) x) (includeWord (Fin.castLE hr) y) =
      density r t P x y := by
  rw [density, density, D, D, Matrix.diagonal_mul, Matrix.diagonal_mul,
    AlphabetRestriction.entry_restrict (AlphabetRestriction.cast_strict hr) ht]
  rfl

/-- The probability that every first-block symbol is in the low alphabet
is the ratio in (5.8), also when the block is empty. -/
theorem low_probability {r : ℕ} (hr : r ≤ d) (ht : 0 < t)
    (ha : height a ≤ d) (hb : height b ≤ d) (hs : height s ≤ d)
    (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d) (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s)
    (X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace =
      ((Z a (principal t r) / Z a (principal t d) : ℝ) : ℂ) := by
  dsimp only
  rw [normalized_marginal ht ha hb hs hsum, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.trace_smul]
  have he : (density d t P).submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr)) =
      density r t P := by
    ext x y
    exact restrict_density hr ht P x y
  rw [he, density_trace r ht, Complex.ofReal_div, smul_eq_mul, div_eq_inv_mul]

open AlphabetRestriction (lengths_mono lengths_zero Z_principal)
open CutWidthProjection (size_eq width_first)

/-- The actual excess tableau has the required height bound. -/
theorem excess_short {M v : ℕ} (hpos : 0 < d) (hs : height s ≤ d) (hm : k+n ≤ M)
    (hv : width s ≤ v ∨ 2*M ≤ d*v) (he : ∀ i, lengths a i = lengths s i - v) :
    2 * height a < d := by
  rw [width_first] at hv
  obtain ⟨h,hh,hz,_⟩ := CutWidthLaw.excess_height (lengths_mono s) hpos
    (fun i hi => lengths_zero s i (hs.trans hi)) ((size_eq s hs).le.trans hm) hv
  have ha : height a ≤ h := by
    apply Finset.sup_le
    intro p hp
    have hl : p.2.val < lengths a p.1.val :=
      (Partition.in_row a p.1 p.2.val).mpr ⟨⟨p,hp⟩,rfl,rfl⟩
    by_contra! hc
    have hz' := hz p.1.val (by omega)
    rw [he] at hl
    omega
  omega

/-- Failure of low support in the first block, for the normalized
density of the actual joint projection. -/
theorem exception {r M v : ℕ} (hr : r ≤ d) (hlarge : 3*d ≤ 4*r)
    (hpos : 0 < d) (ht : 1 < t) (ha : height a ≤ d) (hb : height b ≤ d) (hs : height s ≤ d)
    (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (hm : k+n ≤ M) (hv : width s ≤ v ∨ 2*M ≤ d*v) (he : ∀ i, lengths a i = lengths s i - v)
    (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s)
    1 - ((X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace).re ≤
      (M:ℝ) * (t⁻¹^2)^((d+3)/4) := by
  have hh := excess_short hpos hs hm hv he
  have har : height a ≤ r := by omega
  have ht' := zero_lt_one.trans ht
  have hq : 0 < t⁻¹ ^ 2 := by positivity
  have hq' : t⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ht) (by decide)
  have hh' := RowCut.hook_bound hq hq' har hr (lengths_mono a) (lengths_zero a)
  have hsize : ∑ i ∈ Finset.range (height a), lengths a i ≤ M :=
    (AlphabetRestriction.lengths_sum a).le.trans (by omega)
  dsimp only
  rw [low_probability hr ht' ha hb hs hsum, Complex.ofReal_re, Z_principal a har ht,
    Z_principal a ha ht]
  exact hh'.trans (mul_le_mul (by exact_mod_cast hsize)
    (pow_le_pow_of_le_one hq.le hq'.le (by omega)) (by positivity) (by positivity))

end FourierSchur.CutWidthParts

end
end

-- Init Norm
section

/-! # Lemma 5.3. The squared norm of a difference from its positive diagonal overlap -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitNorm
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
variable {A B : Matrix Y X ℂ} {c : X → ℝ}

omit [Fintype X] in
theorem gram (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Aᴴ * B = Matrix.diagonal fun x => (c x : ℂ)) :
    (A - B)ᴴ * (A - B) = Matrix.diagonal fun x => ((2*(1-c x):ℝ) : ℂ) := by
  have h' : Bᴴ * A = Matrix.diagonal fun x => (c x : ℂ) := by
    have hr := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose] at hr
    rw [hr]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ha,h,h',hb]
  ext i j
  by_cases e : i = j
  · subst j
    simp
    ring
  · simp [e]

theorem estimate (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Aᴴ * B = Matrix.diagonal fun x => (c x : ℂ))
    {δ : ℝ} (hd : 0 ≤ δ) (hc : ∀ i, 1 - δ ≤ c i) :
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2 * δ := by
  exact CutWidthProjection.norm_bound _ _ (gram ha hb h) (by positivity)
    (fun i => by linarith only [hc i])

theorem right_isometry {Z : Type} [Fintype Z] [DecidableEq Z] (A : Matrix Y X ℂ)
    (U : Matrix X Z ℂ) (hu : Uᴴ * U = 1) :
    ‖(A * U).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro ψ hψ
  change ‖WithLp.toLp 2 ((A * U) *ᵥ ψ.ofLp)‖ ≤ _
  rw [← Matrix.mulVec_mulVec]
  have hu' : ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ = 1 :=
    (Orthogonality.norm_mulVec U hu _).trans hψ
  have h := A.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (U *ᵥ ψ.ofLp))
  rw [hu',mul_one] at h
  exact h

end FourierSchur.InitNorm

end
end

-- Shear End
section

/-! # E.3 with physical preparation, vacuum and decoding

One fixed circuit works on every promised control and arbitrary finite
references. Its input and target are vectors in the full physical space.
The occupied slots and the vacuum slots share one array encoder.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ShearEnd

open Model Matrix
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearGatesDecode (lift sandwich)
open ShearGatesHorner ShearGatesAccuracy ShearGatesBudget
open ShearEndAction ShearEndWires ShearEndAggregate ShearEndEncoder ShearEndRegister
open ShearEndCircuit ShearEndBudget
open scoped Matrix.Norms.L2Operator

variable {n p κ l d : ℕ} {A c L K τ : ℝ}

/-- Physical inputs include all zero registers. The two conclusions
compare the forward and reversed gate lists to the two ideal states. -/
def Implements (κ l : ℕ) (promise : Block n p → Mat n → Prop)
    (cost ε : ℝ) : Prop :=
  ∃ t a : ℕ, ((widthAll n p κ t + a : ℕ):ℝ) ≤ cost ∧
    ∃ C : Circuit (widthAll n p κ t + a),
      (C.length:ℝ) ≤ cost ∧ ((dagger C).length:ℝ) ≤ cost ∧
    ∀ (U : Block n p → Mat n) (R : Type) [Fintype R] (μ : R → Block n p → ℂ),
      (∑ r, ∑ h, ‖μ r h‖^2 = 1) → (∀ r h, μ r h ≠ 0 → promise h (U h)) →
    ∀ x : R → Block n p → Coeff n,
      (∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖x r h j‖^2 = 1) →
      let v := registered κ t a (cutoff n l) μ x
      let w := registered κ t a (cutoff n l) μ (output l U x)
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖lift C v - w‖ ≤ ε ∧ ‖lift (dagger C) w - v‖ ≤ ε

theorem reverse {R : Type} [Fintype R] {m : ℕ}
    (C : Circuit m) (v w : ShearGatesTensor.Joint R m) :
    ‖lift (dagger C) w - v‖ = ‖lift C v - w‖ := by
  have he : lift (dagger C) w = (lift C).symm w := by
    apply PiLp.ext
    intro i
    change run (dagger C) (w i) = (run C).symm (w i)
    rw [run_dagger]
  rw [he,← (lift C).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem compose (hτ : Rank.omega < τ) (hK : 0 < K)
    (hn : 1 ≤ n) (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    {F : Block n p → Mat n} {promise : Block n p → Mat n → Prop}
    (hF : Physical (2*κ) F (budget K τ n p κ))
    (hU : ∀ h V, promise h V → V ∈ unitaryGroup (Fin n) ℂ ∧
      ‖F h - V‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    Implements κ l promise (bound (constant K) τ n p κ) (Real.exp (-A*L)) := by
  obtain ⟨a,hw,G,hg,_,hG,_⟩ := hF
  have hs : ∀ i ∈ cutoff n l, ∑ j, i j ≤ n^2 := fun i hi => (degree i hi).trans hl
  obtain ⟨t,ht,J,hj,hJ⟩ := physical hn hA hL ha hk (cutoff n l) hs
  obtain ⟨S,he,hS⟩ := apply_exact hG t
  have hcost := price hn hτ hK ht hj hw hg
  let C := sandwich (prepareGate n p κ t a J) S
  have hb : (C.length:ℝ) ≤ bound (constant K) τ n p κ := by
    rw [show C.length = 2*J.length+G.length by
      rw [show C = sandwich (prepareGate n p κ t a J) S from rfl,
        ShearGatesDecode.length, ShearEndRegister.prepare_cost,he]]
    exact hcost.2
  refine ⟨t,a,hcost.1,C,hb,by rw [dagger_cost]; exact hb,?_⟩
  intro U R _ μ hμ hp x hx
  have hy : ∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖output l U x r h j‖^2 = 1 := by
    intro r h hz
    rw [output,norm_transfer,hx r h hz]
  have hr := simulate hn hl hL ha hk hG J hJ S hS μ hμ x hx
    (fun r h hz => (hU h (U h) (hp r h hz)).1)
    (fun r h hz => (hU h (U h) (hp r h hz)).2)
  exact ⟨norm_one hn _ hs μ hμ x hx, norm_one hn _ hs μ hμ _ hy, hr,
    (reverse C _ _).trans_le hr⟩

theorem supplied (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Implements (n:=n) (p:=p) κ l (ShearGates.Supplied κ d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := with_supplied hτ
  refine ⟨constant K, constant_pos hK, ?_⟩
  intro n p l κ d A c L hn hp hl hd hA hL ha hk
  exact compose hτ hK hn hl hA hL ha hk
    (h n p κ d hn hp (threshold_bound hL hk).1 hd) (fun _ _ hx => hx)

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Implements (n:=n) (p:=p) κ l (ShearGates.Hamiltonian d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := with_exponential hτ
  refine ⟨constant K,constant_pos hK,?_⟩
  intro n p l κ d A c L hn hp hl hd hA hL ha hk
  refine compose hτ hK hn hl hA hL ha hk
    (h n p κ d hn hp (threshold_bound hL hk).1 hd) ?_
  intro x V hv
  obtain ⟨hh,hm,rfl⟩ := hv
  have : NeZero n := ⟨by omega⟩
  have hw : precision κ d + 3 ≤ work p κ d := by unfold work; omega
  obtain ⟨hu,hf⟩ := control_error hw x hh hm
  exact ⟨hu,hf.trans (ShearGatesTaylor.halfwidth κ)⟩

end FourierSchur.ShearEnd

end
end

-- C Build Coherent
section

/-! C.4. Select the three coefficient blocks of each row under quantum
bit and unknown-site controls, with clean reversible workspace. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCoherent
open CBuildBase CBuild CBuildLists COneLaw BitCircuit RoutingCircuit
open CTwoSystem (precision)
open Model NandCompiler FanInTwo
variable {m L : ℕ}

abbrev Flags (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)
abbrev Input (m L : ℕ) := RawInput m L × Flags m
abbrev Table (m L : ℕ) := CTwoPack.Output m L × Flags m
abbrev Block (L : ℕ) := CTwoRound.M (Lane L) (precision L)
abbrev Output (m L : ℕ) := Fin m → Block L × Block L × Block L

def row (i : Fin m) (x : Table m L) : Block L × Block L × Block L :=
  let u := x.1 i
  (if x.2.2 i then u.1 else if x.2.1 i then u.2.2.1 else u.2.1,u.2.2.2)

def generate (m L : ℕ) (x : Input m L) : Output m L :=
  fun i => row i (packed m L x.1,x.2)

theorem row_cost (i : Fin m) (L : ℕ) :
    HasCost (fun x : Table m L => row i x) (width (Block L)*3 + width (Block L)*3) := by
  let M := Block L
  have t := ((HasCost.fst (CTwoPack.Output m L) (Flags m)).get i)
  have a := (HasCost.fst M (M × M × M × M)).comp t
  have b := (HasCost.snd M (M × M × M × M)).comp t
  have c := (HasCost.fst M (M × M × M)).comp b
  have d := (HasCost.snd M (M × M × M)).comp b
  have e := (HasCost.fst M (M × M)).comp d
  have f := (HasCost.snd M (M × M)).comp d
  have ht := HasCost.snd (CTwoPack.Output m L) (Flags m)
  have hp := ((HasCost.fst (Fin m → Bool) (Fin m → Bool)).comp ht).get i
  have hu := ((HasCost.snd (Fin m → Bool) (Fin m → Bool)).comp ht).get i
  have hs := (RoutingCircuit.select M).comp (hp.pair (e.pair c))
  have hr := ((RoutingCircuit.select M).comp (hu.pair (a.pair hs))).pair f
  simp only [zero_add,add_zero] at hr
  exact hr

def blockBits : Polynomial ℕ :=
  let r : Polynomial ℕ := 3+2*((Polynomial.X+1)*3+1)*(100*Polynomial.X+1)
  r*(r*(400000*Polynomial.X^2+4))

def budget : Polynomial ℕ := packedBudget + (blockBits*3 + blockBits*3)

theorem width_eq (L : ℕ) : width (Block L) = blockBits.eval L := by
  change Fintype.card (Lane L) * (Fintype.card (Lane L) * (2*precision L+4)) = _
  rw [CTwoPack.card_lane]
  simp [precision,blockBits,CFour.width,CFourNumeric.degree]
  ring

theorem input_width (m L : ℕ) : width (Input m L) = m * (2*(L+2)+4) := by
  change Fintype.card (Fin m) * (Fintype.card Bool * (L+2) + Fintype.card Bool * 1) +
    (Fintype.card (Fin m) * 1 + Fintype.card (Fin m) * 1) = _
  simp
  ring

theorem output_width (m L : ℕ) : width (Output m L) = m * (3*blockBits.eval L) := by
  change Fintype.card (Fin m) * (width (Block L)+(width (Block L)+width (Block L))) = _
  rw [Fintype.card_fin,width_eq]
  ring

theorem generate_cost (m L : ℕ) :
    HasCost (generate m L) (m * budget.eval L) := by
  have h := HasCost.tabulate (f := fun i (x : Table m L) => row i x) (fun i => row_cost i L)
  have hp := (packed_cost m L).comp (HasCost.fst (RawInput m L) (Flags m))
  have hs := h.comp (hp.pair (HasCost.snd (RawInput m L) (Flags m)))
  rw [Fintype.card_fin,zero_add,add_zero,width_eq] at hs
  refine hs.mono ?_
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact le_of_eq (by ring)

theorem generated {n : ℕ} (s : Lists m n) (L : ℕ) (p : Fin m → Bool)
    (U : Finset (Fin m)) (i : Fin m) :
    let A := CTwoBase.band (packed m L (encoded s L))
    let z := generate m L (encoded s L,p,fun j => decide (j ∈ U)) i
    CTwoRound.decode z.1 = CTwoSystem.diagonal A p U i ∧
      CTwoRound.decode z.2.1 = A.lo i ∧ CTwoRound.decode z.2.2 = A.hi i := by
  refine ⟨?_,rfl,rfl⟩
  by_cases hi : i ∈ U
  · simp only [generate,row,hi,decide_true,if_true,CTwoSystem.diagonal]
    rfl
  · cases h : p i <;> simp only [generate,row,hi,h,decide_false,if_true,Bool.false_eq_true,
      if_false,CTwoSystem.diagonal] <;> rfl

theorem coherent (m L : ℕ) :
    ∃ g : Bits (width (Input m L)) → Bits (width (Output m L)),
      (∀ x, g (code x) = code (generate m L x)) ∧
      ∃ u, u ≤ 16*(m*budget.eval L) ∧
      ∃ c : Circuit (width (Input m L)+width (Output m L)+u),
        c.length ≤ 192*(m*budget.eval L) + width (Output m L) ∧
        Bennett.BothWays c (xorPerm g) ∧
        ∀ C : Submodule ℂ (Space (width (Input m L)+width (Output m L))),
          CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0 :=
  (generate_cost m L).coherent

end FourierSchur.CBuildCoherent

end
end

-- C Build Theorem
section

/-! C.4. End-to-end statement for the computed coefficients, with
restriction to any individual list, blank padding, and coherent evaluation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildTheorem
open CBuild CBuildBase CBuildLists CBuildBand CBuildValues CBuildBlank
open Interpolation COneLaw CFourSystem CFourPrincipal CFourRoute
open CFourSlots CFourCoeff CFourTransfer CFourKernel
open Matrix Finset
variable {m n L : ℕ} (s : Lists m n)

def system (L : ℕ) := CTwoBase.band (packed m L (encoded s L))

theorem update (L : ℕ) (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V)) (i j : Fin m) (hij : i ≠ k ∨ j ≠ k) :
    CTwoSystem.entry (system s L) p U i j = CTwoSystem.entry (system s L) q V i j := by
  by_cases he : i = j
  · subst j
    obtain ⟨hp,hU⟩ := h i (hij.elim id id)
    simp only [CTwoSystem.entry,if_true,CTwoSystem.diagonal,hp,hU]
  · simp only [CTwoSystem.entry,if_neg he]

theorem width (m L : ℕ) :
    BitCircuit.width (CTwoPack.Output m L) =
    m * (5 * (CFour.width L * (CFour.width L * (400000*L^2+4)))) := by
  let r := Fintype.card (Lane L) * (Fintype.card (Lane L) * (2*CTwoSystem.precision L+4))
  change Fintype.card (Fin m) * (r+(r+(r+(r+r)))) = _
  rw [Fintype.card_fin]
  unfold r CTwoSystem.precision
  rw [CTwoPack.card_lane]
  ring

def embed (L : ℕ) (b : Fin s.count) (J : Finset (Fin (s.len b))) :
    CFour.Vars J L → Fin m × Lane L :=
  fun x => let y := (fiber J).symm x; (s.ix ⟨b,y.1.val⟩,y.2)

theorem block (hN : 32*n ≤ 2^L) (p : Bits m) (U : Finset (Fin m))
    (b : Fin s.count) (J : Finset (Fin (s.len b))) :
    (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) =
      CBuildModel.matrix (sites s hN b) (weights (slice s L b)) J (s.read p b) (cut s U b) := by
  have hl := CBuildBand.layout (sites s hN b) (weights (slice s L b)) J (s.read p b) (cut s U b)
  ext i j
  obtain ⟨⟨i,x⟩,rfl⟩ := (fiber J).surjective i
  obtain ⟨⟨j,y⟩,rfl⟩ := (fiber J).surjective j
  rw [system,decoded s hN]
  simp only [embed,original,submatrix_apply,Equiv.symm_apply_apply,of_apply,entry_same]
  exact congrFun (congrFun hl (i,x)) (j,y)

def approx (hN : 32*n ≤ 2^L) (b : Fin s.count) : Output (s.len b) :=
  CBuildModel.output (sites s hN b) (weights (slice s L b))

theorem error (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    EuclideanLE (approx s hN b - E (s.nodes b) (shiftScale (size L))) (1/size L^80) :=
  CFourNumeric.assembled_error (sites s hN b)
    (CBuildModel.approx _ _ (list_valid s hN b))

theorem equations (hN : 32*n ≤ 2^L) (p : Bits m) (U : Finset (Fin m))
    (b : Fin s.count) (J : Finset (Fin (s.len b))) (hJ : Interval J) :
    (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (approx s hN b))
        (CFourRoute.P (plan (sites s hN b) (Deg L)) J * inject (sites s hN b) J)) =
      fromRows (restricted (selected (s.read p b) (cut s U b) (approx s hN b)) J) 0 := by
  rw [block s hN]
  exact CBuildModel.column_equations _ _ J (list_valid s hN b) hJ _ _

theorem pad (hN : 32*n ≤ 2^L) {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original (system s L) p U)) J) (CTwoSystem.scale L) :=
  blank_band e _ he p U (interval s hN p U) J hJ

theorem lemma_C_4 (hN : 32*n ≤ 2^L) :
    BitCircuit.HasCost (packed m L) (m * packedBudget.eval L) ∧
    Fintype.card (Lane L) = CFour.width L ∧
    BitCircuit.width (CTwoPack.Output m L) =
      m * (5 * (CFour.width L * (CFour.width L * (400000*L^2+4)))) ∧
    (∀ p U, Tridiagonal (original (system s L) p U)) ∧
    (∀ p U J, Interval J →
      Bounds (CTwoSystem.full (system s L) p U J) ((2:ℝ)^(7500*L^2))) ∧
    (∀ b, EuclideanLE (approx s hN b - E (s.nodes b) (shiftScale (size L))) (1/size L^80)) ∧
    (∀ p U b (J : Finset (Fin (s.len b))), Interval J →
      (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) *
        fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (approx s hN b))
          (CFourRoute.P (plan (sites s hN b) (Deg L)) J * inject (sites s hN b) J)) =
        fromRows (restricted (selected (s.read p b) (cut s U b) (approx s hN b)) J) 0) :=
  ⟨packed_cost _ _, CTwoPack.card_lane _, width _ _, original_tri _, interval s hN,
    error s hN, equations s hN⟩

end FourierSchur.CBuildTheorem

end
end

-- C Two
section

/-! # Lemma C.2. A fixed Boolean computation of the conditional probabilities

The site count and bit widths fix the circuit. List lengths, all boundary flags
and the input coordinates are data. The current output is produced before the
next bit is read. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace FourierSchur.CTwo
open COneLaw BitCircuit RoutingCircuit

def budget : Polynomial ℕ := CBuild.packedBudget + CTwoComplexity.budget

theorem polynomial : ElementarySize.IsPolynomial (fun L => budget.eval L) :=
  ⟨budget,fun _ => rfl⟩

theorem lemma_C_2 {m n L : ℕ} (hN : 32*n ≤ 2^L) :
    CTwoResult (fun x : Lists m n => CBuildLists.encoded x L)
      (fun x => COneLaw.cond x (2^L)) L (budget.eval L) := by
  rw [budget, Polynomial.eval_add]
  apply CTwoAssemble.algorithm hN
    (fun x => CBuild.packed m L (CBuildLists.encoded x L)) (CBuildBand.u false) CBuildBand.v
  · exact ⟨_,CBuild.packed_cost m L,fun _ => rfl⟩
  · exact fun x => CBuild.correct x hN

end FourierSchur.CTwo

end
end

-- Small Probability Table
section

/-! A.7. Compile the full table in batches of one output column. The
multiplication history for one addable corner is erased before computing
the next. Thus gate count is quadratic and workspace linear in the
corner capacity, up to polynomial factors in bit lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallProbability
open SmallCornersBits BitCircuit RoutingCircuit ElementaryBits
open scoped Classical
variable {k p : ℕ}

def divPrice (k p : ℕ) :=
  deltaPrice k + deltaPrice k + ElementaryRatio.divCharge (width k) p + (p+1)*2

def termPrice (k p : ℕ) := divPrice k p + 2 + (p+1)*3
def scorePrice (k p : ℕ) := 2 + cap k * (termPrice k p + multPrice p) + 2 + (p+1)*3

theorem quotient_cost (p : ℕ) (i j : Fin (cap k)) :
    HasCost (fun z : Data k => quotient p (z.1 i) (z.2 j) (z.1 (skip i j)))
      (divPrice k p) := by
  let a := HasCost.fst (Line k) (Line k)
  let b := HasCost.snd (Line k) (Line k)
  have u := (delta_cost k).comp ((a.get i).pair (b.get j))
  have v := (delta_cost k).comp ((a.get i).pair (a.get (skip i j)))
  have h := (ElementaryRatio.div_cost (width k) p (by unfold width;omega)).comp (u.pair v)
  have r := (zero_extend _ (p+1)).comp ((HasCost.snd _ _).comp h)
  simp only [Nat.zero_add,Nat.add_zero] at r
  exact r

theorem term_cost (p : ℕ) (i j : Fin (cap k)) :
    HasCost (fun z : Data k => term p z i j) (termPrice k p) := by
  have a := (HasCost.fst _ _).comp ((HasCost.snd (Line k) (Line k)).get j)
  have b := (quotient_cost p i j).pair (HasCost.const _ (unit p))
  have h := (select (Word p)).comp (a.pair b)
  simp only [Nat.zero_add] at h
  exact h

theorem fold_cost (p : ℕ) (i : Fin (cap k)) (l : List (Fin (cap k))) :
    HasCost (fun z : Data k => fold p (term p z i) l)
      (2 + l.length * (termPrice k p + multPrice p)) := by
  induction l with
  | nil => simpa [fold] using HasCost.const (Data k) (unit p)
  | cons j l ih =>
    simp only [fold,List.length_cons]
    exact ((mul_cost p).comp ((term_cost p i j).pair ih)).mono (by ring_nf;exact le_rfl)

theorem score_cost (p : ℕ) (i : Fin (cap k)) :
    HasCost (fun z : Data k => out k p z i) (scorePrice k p) := by
  have a := (HasCost.fst _ _).comp ((HasCost.fst (Line k) (Line k)).get i)
  have b := (fold_cost p i Finset.univ.toList).pair (HasCost.const _ (0 : Word p))
  have h := (select (Word p)).comp (a.pair b)
  simp only [Nat.zero_add,Finset.length_toList,Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem table (k p : ℕ) :
    SmallBatch.Realizes (out k p) (16 * scorePrice k p)
      (cap k * (192 * scorePrice k p + (p+1))) := by
  have h := SmallBatch.batch (fun i : Fin (cap k) => SmallBatch.of_cost (score_cost p i))
  exact h

end FourierSchur.SmallProbability

end
end

-- Rect FJ Fourier
section

/-! # Lemma 5.2. One width-restricted Fourier call on all retained lengths -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable
open RectRegisters (Branch)
variable {n d v : ℕ} {g η : ℝ}

theorem joint (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) :
    Routed (fun a : UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) g η := by
  obtain ⟨b,c,hc,h⟩ := hf
  change Circuit (W n+b) at c
  have hw := Nat.le_add_right (W n) b
  have ht := Nat.add_le_add_left hw (t n d)
  have hu := Nat.add_le_add_left ht (u n)
  refine ⟨_,hu,hu,carry (u n) (carry (t n d) c),?_,fun a => ?_⟩
  · rw [length,length]
    exact hc
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => BitCircuit.code (contents n d k μ)) :=
    BitCircuit.Encoding.inj.comp (contents_injective k)
  unfold keep
  rw [difference ht _ hi]
  calc
    _ ≤ ∑ k, η^2 * (∑ x, ‖(input a).val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hj k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k ((input a).val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (scaled c h _ _ (valid k (amplitudes a.val k) (support a.val k) μ)) 2
    _ = η^2 := by rw [← Finset.mul_sum,(input a).property,mul_one]

theorem execute (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) (d : ℕ) :
    Routed (fun a : UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) g η := by
  have h := joint (d:=d) hη hf
  have he : (fun a : UnitVec n d v => ∑ i, a.val i • RectRegisters.dst i) =
      (fun a => onLabels (contents n d) (input a)) :=
    funext fun a => (target_amplitudes a).symm
  rw [he]
  simp only [keep,store,src,dst,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

end FourierSchur.RectFJ

end
end

-- Small Layer
section

/-! A.7. The two physical codes for one induction step. Surjectivity
onto all valid labels is essential for reflecting about the code. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open scoped Classical InnerProductSpace
variable {k : ℕ}

abbrev Vec (k : ℕ) := EuclideanSpace ℂ (Perm k)
abbrev before (k : ℕ) := registers k + width (Label k)
abbrev after (k : ℕ) := width (Label (k+1))

theorem source_onto (z : Digit k → FourierLabel k → ℂ) :
    ∃ x : Vec (k+1), source x = z := by
  choose f hf using fun d => transform_surjective k (z d)
  refine ⟨WithLp.toLp 2 (fun g => f ((Errors.removeDigit k) g).1 ((Errors.removeDigit k) g).2),?_⟩
  funext d
  have e (g : Perm k) : Errors.removeDigit k (cycle d * lift g) = (d,g) := by
    rw [← insert_eq]
    exact (Errors.removeDigit k).apply_symm_apply _
  simp only [source,e,hf]

theorem sum_transform (x y : Perm k → ℂ) :
    transform (x+y) = transform x + transform y := by
  simp only [transform_eq,Matrix.mulVec_add]

theorem scale_transform (c : ℂ) (x : Perm k → ℂ) :
    transform (c • x) = c • transform x := by
  simp only [transform_eq,Matrix.mulVec_smul]

def fourier (k : ℕ) : Vec k →ₗᵢ[ℂ] Space (width (Label k)) where
  toFun x := input (transform x)
  map_add' x y := by
    change input (transform (x.ofLp + y.ofLp)) = _
    simp only [sum_transform,input,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    change input (transform (c • x.ofLp)) = c • input (transform x)
    simp only [scale_transform,input,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  norm_map' x := by
    change ‖input (transform x)‖ = ‖x‖
    rw [input_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact transform_norm _

def layerInput (k : ℕ) (x : Vec (k+1)) : Space (before k) :=
  SchurControl.store off (fun d => input (source x d))

theorem first_add (k : ℕ) (x y : Vec (k+1)) :
    layerInput k (x+y) = layerInput k x + layerInput k y := by
  have h (d : Digit k) : source (x+y : Vec (k+1)) d = source x d + source y d :=
    sum_transform (fun g => x (cycle d * lift g)) (fun g => y (cycle d * lift g))
  simp only [layerInput,SchurControl.store,h,input,Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]

theorem first_smul (k : ℕ) (c : ℂ) (x : Vec (k+1)) :
    layerInput k (c • x) = c • layerInput k x := by
  have h (d : Digit k) : source (c • x : Vec (k+1)) d = c • source x d :=
    scale_transform c (fun g => x (cycle d * lift g))
  simp only [layerInput,SchurControl.store,h,input,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,
    smul_smul,← map_smul]

theorem first_norm (k : ℕ) (x : Vec (k+1)) : ‖layerInput k x‖ = ‖x‖ := by
  change ‖SchurControl.store off (fun d => input (source x d))‖ = ‖x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [SchurControl.energy off (off_injective k)]
  simp only [input_norm,EuclideanSpace.norm_sq_eq]
  exact source_norm _

def first (k : ℕ) : Vec (k+1) →ₗᵢ[ℂ] Space (before k) where
  toFun := layerInput k
  map_add' := first_add k
  map_smul' := first_smul k
  norm_map' := first_norm k

theorem first_eq (x : Vec (k+1)) :
    first k x = ∑ d, tagged (off d) (input (source x d)) := rfl

theorem fourier_eq (x : Vec k) : fourier k x = input (transform x) := rfl

end FourierSchur.SmallLayer

end
end

-- Tensor Bill Cost
section

/-! # Lemma 3.3. Identification with the actual two-shuffle circuit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorBill
open GateBounds (bits)
open TensorCall (Header)

theorem compression_eq (l a : ℕ) (δ : ℝ) :
    compression l a δ = TensorCompress.cost (Header l) l a δ := rfl

theorem pass_eq (l a : ℕ) (δ : ℝ) :
    pass l a δ =
      100000*l*(bits a+1) + TensorCompress.cost (Header l) l a δ +
        2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a := rfl

theorem fee_eq (l a : ℕ) (δ : ℝ) :
    fee l a δ =
      2*(100000*l*(bits a+1) + TensorCompress.cost (Header l) l a δ +
        2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a) := rfl

end FourierSchur.TensorBill

end
end

-- Tensor Encode
section

/-! # Section 8. One physical encoder from symmetric words to count registers -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorPayload
open Model BitCircuit NandCompiler TensorPad GateBounds
open TensorCall (header)
open SchurFront (VariableInput)
open scoped Classical
variable {l a : ℕ} [NeZero l] [NeZero a] {δ : ℝ}

def key (t : T l a) := header t.val

theorem header_inj : Function.Injective (@key l a _) :=
  TensorCall.header_injective.comp Subtype.val_injective

theorem trim (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorTwo.target (key (l:=l)) (tag ha) f) (registers ha)
      (2000000000000*a^2*(bits a+1)^3) := by
  refine lift ha (fun t μ => ket (code (key t,μ.val)))
    (fun t μ => ket (code (key t,source ha t μ))) ?_
  exact finish ha hl (fun s : Support l a ha => s.val.1)
    (fun s => s.val.2) (fun s => (valid ha s).1)

theorem encode (ha : 2 ≤ a) (hl : l ≤ a^2) (he : 0 < δ) (he' : δ ≤ 1/10) :
    RoutedBoth (TensorCall.encoded (l:=l) ha) (numbers ha) (TensorBill.pass l a δ) (δ+δ) := by
  have h₁ : Routed (TensorCall.encoded (l:=l) ha)
      (TensorTwo.start key (tag ha) f) (↑(100000*l*(bits a+1) : ℕ)) 0 :=
    (TensorPad.start ha hl).close.routed
  have h₂ : Routed (TensorTwo.start (key (l:=l)) (tag ha) f)
      (TensorTwo.target key (tag ha) f) (TensorBill.compression l a δ) (δ+δ) := by
    obtain ⟨w,hx,hy,c,hc,h⟩ := TensorCompress.compress (key (l:=l)) (tag ha) f
      header_inj ha hl he he' (fun x => (norm_f x).le) (fixed ha)
    exact ⟨w,hx,hy,c,hc,fun x => (h x).1⟩
  have h := ((h₁.trans h₂).trans (trim ha hl).close.routed).trans (count ha hl).close.routed
  simpa only [TensorBill.pass,Nat.cast_add,zero_add,add_zero] using h.both

end FourierSchur.TensorPayload

end
end
