import FourierSchur.Hecke.Algebra
import Mathlib.Algebra.Order.Archimedean.Basic
import FourierSchur.Foundations.MatrixMultiplication
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.ExteriorPowers.ExteriorFlowAdjoint
import FourierSchur.ExteriorPowers.ExteriorHaarOpen
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.AlphabetCircuits.SignalPort
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.SparsePulses.SampleFull

-- Main Physical Improve
section

/-! A fixed integral number of square-root extractions suffices for
each round. The number of rounds is independent of all input sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.MainPhysical.Improve

def delta (k : ℕ) := (1/2:ℝ)^k
def step (p₀ : ℝ) (k : ℕ) (p : ℝ) :=
  max (p₀+delta k) ((1-delta k/2)*p)

theorem bounds (k : ℕ) :
    0 < delta k ∧ delta k ≤ 1 ∧ 0 < 1-delta k/2 ∧ 1-delta k/2 < 1 := by
  have h : 0 < delta k := pow_pos (by norm_num) _
  have h' : delta k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨h,h',by linarith,by linarith⟩

theorem select {p₀ q : ℝ} (h : p₀ < q) : ∃ k : ℕ, p₀+delta k < q := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/2:ℝ) < 1)
  exact ⟨k,by unfold delta; linarith⟩

theorem iterate_estimate {p₀ : ℝ} (h : 0 ≤ p₀) (k n : ℕ) :
    0 ≤ (step p₀ k)^[n] 6 ∧
    (step p₀ k)^[n] 6 ≤ max (p₀+delta k) ((1-delta k/2)^n*6) := by
  obtain ⟨hd,_,hc,hc'⟩ := bounds k
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨by norm_num,le_max_right _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,pow_succ',mul_assoc]
    have ha : 0 ≤ p₀+delta k := by linarith
    refine ⟨ha.trans (le_max_left _ _),max_le (le_max_left _ _) ?_⟩
    apply (mul_le_mul_of_nonneg_left ih.2 hc.le).trans
    rcases le_total (p₀+delta k) ((1-delta k/2)^n*6) with hq|hq
    · rw [max_eq_right hq]
      exact le_max_right _ _
    · rw [max_eq_left hq]
      exact (mul_le_of_le_one_left ha hc'.le).trans (le_max_left _ _)

theorem finite {p₀ q : ℝ} (hp : 0 ≤ p₀) (hq : p₀ < q) :
    ∃ k n : ℕ, p₀+delta k < q ∧ (step p₀ k)^[n] 6 < q := by
  obtain ⟨k,hk⟩ := select hq
  have h6 : 0 < q/6 := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h6 (bounds k).2.2.2
  exact ⟨k,n,hk,(iterate_estimate hp k n).2.trans_lt (max_lt hk
    ((lt_div_iff₀ (by norm_num : (0:ℝ)<6)).mp hn))⟩

theorem close {P : ℝ → Prop} {p₀ q : ℝ} (hp : 0 ≤ p₀) (hq : p₀ < q)
    (first : P 6) (next : ∀ k : ℕ, ∀ p, 0 ≤ p → P p → P (step p₀ k p)) :
    ∃ p, 0 ≤ p ∧ p < q ∧ P p := by
  obtain ⟨k,n,_,hn⟩ := finite hp hq
  have result (m : ℕ) : P ((step p₀ k)^[m] 6) := by
    induction m with
    | zero => exact first
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact next k _ (iterate_estimate hp k m).1 ih
  exact ⟨_,(iterate_estimate hp k n).1,hn,result n⟩

end FourierSchur.MainPhysical.Improve

end
end

-- Main Physical Rounds
section

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MainPhysical.Improve

theorem last {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ (p₀ : ℝ) (k n : ℕ), 0 < p₀ ∧ Rank.omega < 2+p₀ ∧
      (∀ m : ℕ, 0 < (step p₀ k)^[m] 6) ∧
      2 + step p₀ k ((step p₀ k)^[n] 6) < τ := by
  let p₀ := (Rank.omega+τ)/2 - 2
  have hp : 0 < p₀ := by unfold p₀; linarith [Rank.two_le_omega]
  have hq : p₀ < τ-2 := by unfold p₀; linarith
  obtain ⟨k,n,hk,hn⟩ := finite hp.le hq
  have hpos (m : ℕ) : 0 < (step p₀ k)^[m] 6 := by
    cases m with
    | zero => norm_num
    | succ m =>
      rw [Function.iterate_succ_apply',step]
      exact lt_max_of_lt_left (add_pos hp (bounds k).1)
  refine ⟨p₀,k,n,hp,by unfold p₀; linarith,hpos,?_⟩
  have hx := (mul_le_of_le_one_left (hpos n).le (bounds k).2.2.2.le).trans_lt hn
  have hy : step p₀ k ((step p₀ k)^[n] 6) < τ-2 := max_lt hk hx
  linarith

end FourierSchur.MainPhysical.Improve

end
end

-- Query Narrow Tables
section

/-! Every query and every intermediate layer obey the promise of §6, on
the physical control/word registers. No pulse oracle or circuit hypothesis
occurs in the construction of these tables. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsRows QuerySegmentsSession
open QuerySegmentsFlags QuerySegmentsTargets TwoGroupsCoherent QueryPulseThreshold
open PhaseLogCalls QueryPulse

variable {k d w L M D r n t : ℕ} {A : ℝ} {X J : Type}
  [Fintype J] [Nonempty J] [Nonempty (Fin d)]

theorem propagate {m : ℕ} (h : J → ℝ) (ys : Query → List (Layer J k d w m))
    (l : List Query)
    (hs : ∀ q ∈ l, ∀ f : X → J → Full k d, OnBasis w f → Width (ys q) f)
    (v : X → J → Full k d)
    (hv : Ready h (family k d) (domain w) l v) :
    Ready h (family k d) (fun q f => Width (ys q) f) l v := by
  induction l generalizing v with
  | nil => trivial
  | cons q l ih =>
    exact ⟨hs q (by simp) _ hv.1,ih (fun _ hu => hs _ (List.mem_cons_of_mem _ hu)) _ hv.2⟩

theorem tables (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (ha : 0 ≤ A) (hl : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hM : k ≤ M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (l : List Query) (hi : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      (∀ q ∈ l, ∀ j, total (ys q) j = op k d (family k d (branch h q j).parameter)) ∧
      ∀ v : X → J → Full k d, Ready h (family k d) (domain w) l v →
        Ready h (family k d) (fun q f => Width (ys q) f) l v := by
  have hk' : (k:ℝ) ≤ Real.exp (1*L) := by simpa using (Nat.cast_le.mpr hM).trans hm
  have hd' : (d:ℝ) ≤ Real.exp (1*L) := by simpa using (Nat.cast_le.mpr hd).trans hD
  have hd0 : 0 < d := Fin.pos_iff_nonempty.mpr inferInstance
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd0.trans_le hd
  have build (q : Query) (hq : q ∈ l) :
      ∃ zs : Layers J k d w L r A, WellFormed P X D L r A zs ∧
        (∀ j, total zs j = op k d (family k d (branch h q j).parameter)) ∧
        (∀ v : X → J → Full k d, OnBasis w v → Width zs v) := by
    have hg := scaled hh (hi q hq)
    have hx (j : J) := QueryPulseThreshold.data (k := k) (d := d) (w := w)
      (by linarith : 1 ≤ A+6) le_rfl hl h₁ (by exact_mod_cast hM.trans hMD)
      (Nat.cast_le.mpr hd) (Nat.cast_le.mpr hw) (by simpa using hD) hk'
      (hg j).1 (hg j).2.1 (hg j).2.2
    obtain ⟨j₀⟩ := ‹Nonempty J›
    obtain ⟨ys,hn,hb,hv,he,hr⟩ := prepare (X:=X) P hk hd0 (zero_lt_one.trans_le h₁)
      (fun j => (branch h q j).parameter) (fun j => (hx j).1) (hx j₀).2
    exact ⟨ys,⟨hn.trans (QuerySegmentsBudget.rounds_bound hl hk' hd'),hb,hv⟩,he,hr⟩
  choose! ys hy using build
  exact ⟨ys,fun q hq => (hy q hq).1,fun q hq => (hy q hq).2.1,
    propagate h ys l (fun q hq => (hy q hq).2.2)⟩

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Promises
section

/-! Section 6.1, proof of the intermediate promises in the whole
phase-corrected script. Both the timing tables and the retained parameter
are independent of the input vector. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsFlags
open QuerySegmentsTargets TwoGroupsCoherent QueryPulseThreshold QueryPulse
open PhaseLogCalls PhaseLogRetained QueryCapacityPack

variable {k d w M D r n t : ℕ} {A : ℝ} {X J : Type}
  [Fintype J] [Nonempty J] [Nonempty (Fin d)]

theorem promises (e : Fin n ≃ Sites k) {τ : J → Model.Bits t} (hτ : Function.Injective τ)
    (ha : 0 ≤ A) :
    let P := QueryCapacityPack.embed d e hτ
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+6) 1 r ≤ L → B ≤ L →
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → d ≤ D →
    (D:ℝ) ≤ Real.exp L → ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r A),
      RealEncoding P ∧ l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      (∀ q ∈ l, ∀ j, total (ys q) j = op k d (family k d (branch h q j).parameter)) ∧
      ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Ready h (family k d) (fun q f => Width (ys q) f) l (fun i => data (fun _ => 0) (x i)) ∧
        Close (fun i => pack P (fun j => op k d
          (run (family k d) (l.map (scale (-(h j))))) (data (fun _ => 0) (x i) j)))
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L)) := by
  intro P
  obtain ⟨B,hB,hc⟩ := realize_program (J:=J) (X:=X) (k:=k) (d:=d)
    (n:=t+BitCircuit.width (Seq n d)) ha
  refine ⟨B,hB,?_⟩
  intro L hL hl hk hkM hM hMD hw hd hD h hh
  have h4 := (QueryPulseThreshold.base hL).1
  obtain ⟨l,hlp,hi,hn,hacc⟩ := hc L (by omega)
  have hn' : l.length ≤ L^3 := by
    have h₁ := hn.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at h₁
    exact_mod_cast h₁
  obtain ⟨ys,hv,he,hr⟩ := tables (X:=X) P ha hL hk hkM hM hMD hw hd hD h hh l hi
  refine ⟨l,ys,real_encoding d e hτ,hn',hi,hv,he,?_⟩
  intro x hx hw'
  have hg : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0 := fun j => ⟨(hh j).1,(hh j).2.1⟩
  refine ⟨hr _ ?_,hacc ((Nat.cast_le.mpr hkM).trans hM)
    ((Nat.cast_le.mpr hd).trans hD) h hg P x hx⟩
  obtain ⟨u,p,rfl⟩ := hlp
  exact all_queries h hg u p x hw'

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Sector
section

/-! A single length sector with the graded cost of every tensor call. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsBank
open QuerySegmentsTargets QueryPulseThreshold QueryPhysical QueryPulse
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed real_encoding)
variable {k d w M D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library} {X : Type}

variable [Nonempty (Fin d)]

theorem charged_sector (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Query → Layers Unit k d w L r (A+4),
      (∀ q ∈ program n p (-1), WellFormed (carrier k d) X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ program n p (-1), QuerySegmentsSession.Priced (carrier k d) X M D L r t (A+4) (ys q)) →
        ∀ x : X → QuerySegmentsTargets.Coeff Unit k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        InteractionLayerPrice.Paid lib (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1))) (bill M L r t A (program n p (-1)))
          (InteractionLayerPrice.peak M D G)
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  obtain ⟨ys,hy,he⟩ := paid_run (X:=X) (carrier k d)
    (by linarith : 0 ≤ A+4) hl hk hkM hM hMD hw hD (fun _ => h) (fun _ => hh)
    hb.letters hb.scale (real_encoding d (source k) tag_injective) _ hi
  refine ⟨ys,hy,?_⟩
  intro hp x hx hv
  have hnorm : QuerySegmentsFlags.normalized (carrier k d) (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  exact he hb hδ ht hG hp _ hnorm
    (QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩) n p x hv)

end FourierSchur.InteractionLayerLength

end
end

-- Pulse Slot Bank Join Sectors
section

/-! The same typed phase program is selected before the input
at all lengths. Its price components retain the original denominator D. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QuerySegmentsTargets (data energy)
open QueryPhysical (TwoWay Library)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open SmallCapacity (Approx)
variable {M d w D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library}

variable [Nonempty (Fin d)]

theorem charged_sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1))) (bill M L r t A (program n p (-1)))
        (InteractionLayerPrice.peak M D G)
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  have all (k : Fin (M+1)) (hk : 0 < k.val) :=
    charged_sector (X:=UnitInput M d w) ha hl hk (Nat.le_of_lt_succ k.isLt)
      hM hMD hw hD hh hb hδ ht hG hi
  choose! ys hy using all
  refine ⟨ys,fun k hk => (hy k hk).1,?_⟩
  intro hp k hk
  have u := (hy k hk).2 (hp k hk) (part k) (part_norm k) (part_width k)
  simp only [part_start,part_stop k hk] at u
  exact u

end FourierSchur.InteractionLayerLength

end
end

-- Pulse Slot Bank Join Joint
section

/-! The direct multi-length construction also accepts an arbitrary
device rate. The sector certificates still have the separate bills.
The direct composition keeps its explicit overhead per length. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RectShift
open SmallCapacity (Approx)
open SmallCycleControl (off)
open SchurControl (store)
open PhaseLogCalls (Query)
open QueryPhysical (TwoWay)
open RectRegisters (A)
open AppendPort (column)
open CutWidthProjection (Inputs)
variable {M d w k G : ℕ} {δ ε h : ℝ} {X : Type}

open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

theorem charged_joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          (∀ k : Fin (M+1), 0 < k.val →
            InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
              (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
              (bill M L r t a (program n p (-1))) (bill M L r t a (program n p (-1)))
              (InteractionLayerPrice.peak M D G)
              ((program n p (-1)).length * Real.exp (-(a+4)*L))) ∧
          AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
            (directPrice M d (bill M L r t a (program n p (-1)) +
              bill M L r t a (program n p (-1))*R)) (Real.exp (-a*L))) := by
  obtain ⟨B,hB,hs⟩ := common_script (show 0 ≤ a+1 by linarith)
  refine ⟨B,hB,?_⟩
  intro L r hl hb
  have hL := (base hl).1
  obtain ⟨n,p,hp,hcount,hi,he⟩ := hs L (by omega) hb
  refine ⟨n,p,hp,hcount,hi,?_⟩
  intro M d w D G R t _ δ h lib hd hM hMD hw hD hh hbank hδ ht hG
  obtain ⟨ys,hy,hu⟩ := charged_sectors ha hl hM hMD hw hD hh hbank hδ ht hG hi
  refine ⟨ys,hy,?_⟩
  intro hpay
  refine ⟨hu hpay,?_⟩
  have hc := he (w:=w) hd hM ((Nat.cast_le.mpr hbank.scale).trans hD) h ⟨hh.1,hh.2.1⟩
  apply RectEncoder.weaken (direct hd _ (by positivity) (fun k hk => QueryPhysical.both ((hu hpay k hk).close hbank.prices)) hc) le_rfl
  exact aggregate_error hL hM hcount a

end FourierSchur.InteractionLayerLength

end
end

-- Group Pulse Coherent
section

/-! # Algorithms 7.1 and 7.2. Coherent times with the grouped length test

The continuously generated group factors are individually controlled
by the exact length test. This comparison includes the retained seed
and an arbitrary reference, prior to discretization of the fields.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

def groupDifference (k l g r L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    States k l g r →ₗ[ℂ] Space k l g r D.n :=
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  let T := groupWord k l D.n L countPower (chosen r hg dual) (schedule L dual y) σ
  let e := preparation k l g r dual D
  let U := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
  (T^n).comp e - e.comp U.toLinearMap

theorem groupDifference_apply (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (ψ : States k l g r) :
    let n := repetitions L (A+1) a
    let σ := PaddedTime.scale y n
    let T := groupWord k l D.n L countPower (chosen r hg dual) (schedule L dual y) σ
    groupDifference k l g r L A a hg dual D y ψ =
      (T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ) := by
  intro n σ T
  exact LinearMap.sub_apply _ _ _

variable [NeZero g] [NeZero r]

theorem groupLoop_scaled
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (ψ : States k l g r)
    (hψ : SetZero ψ) :
    ‖groupDifference k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ ‖ψ‖ * Real.exp (-A*L) := by
  by_cases h₀ : ψ = 0
  · rw [h₀,map_zero,norm_zero,norm_zero,zero_mul]
  have hn : (‖ψ‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h₀
  let z := (‖ψ‖:ℂ)⁻¹
  have hu : ‖z • ψ‖ = 1 := by
    unfold z
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  have hx : ‖groupDifference k l g r L A a (chosen_count hg) dual D y (z • ψ)‖ ≤
      Real.exp (-A*L) := by
    rw [groupDifference_apply]
    exact groupLoop_unit (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (a:=a)
      hg hr dual D hL ha hl hs hC hD hk hk' hA hd he y hy (z • ψ) (hψ.smul z) hu
  rw [map_smul,norm_smul] at hx
  have hz : ‖z‖ = ‖ψ‖⁻¹ := by
    rw [show z = (‖ψ‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  rw [hz] at hx
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr h₀)).mp hx

theorem groupLoop_coherent {I : Type*}
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : I → ℝ) (hy : ∀ i, |y i| ≤ ((g*r:ℕ):ℝ)/d) (ψ : I → States k l g r)
    (hψ : ∀ i, SetZero (ψ i)) (hn : HasSum (fun i => ‖ψ i‖^2) 1) :
    let v := fun i => groupDifference k l g r L A a (chosen_count hg) dual D (y i) (ψ i)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-A*L) := by
  intro v
  exact sum_control (fun i => ‖v i‖) (fun i => ‖ψ i‖) hn (Real.exp_pos (-A*L)).le
    (fun i => ⟨norm_nonneg _,groupLoop_scaled (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (a:=a)
      hg hr dual D hL ha hl hs hC hD hk hk' hA hd he (y i) (hy i) (ψ i) (hψ i)⟩)

end FourierSchur.HaarTail

end
end

-- Exterior Haar Trace
section

/-! The trace identity and H.1 with absolute constant 60, including empty and partial words. -/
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

variable {dual : Bool}

theorem partial_product {f : Fin 2 → Option (Fin 2)} (hf : Numerical.Partial f)
    (A : Fin 2 → Haar.Mat g) (B : Fin 2 → Haar.Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    ExteriorFlow.Product (generators k l g r dual) 0 0
      (Matrix.of fun i j => Numerical.partialBlock f A B i j • 1) := by
  obtain ⟨M,hM⟩ := Numerical.realize hf A B ha hb
  rw [← hM]
  exact .numerical M

theorem trace_gram {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (X : Matrix I I (Module.End ℂ H)) (v : H) :
    inner ℂ v (Matrix.trace (Xᴴ * X) v) = ((∑ i, ∑ j, ‖X i j v‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    LinearMap.sum_apply,Module.End.mul_apply,inner_sum,LinearMap.star_eq_adjoint,
    LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [sum_comm]
  rfl

theorem evaluation_trace (D : Design (g*r)) (ψ : States k l g r) (X : Word k l g r) :
    (∑ z, inner ℂ (seed dual D ψ z)
      (Matrix.trace (Xᴴ * X) (seed dual D ψ z))) =
        ((‖evaluate dual D ψ X‖^2 : ℝ) : ℂ) := by
  rw [evaluate_energy,sum_rotate,Complex.ofReal_sum]
  exact sum_congr rfl fun z _ => trace_gram X (seed dual D ψ z)

theorem h_one_trace [NeZero g] [NeZero r] {D : Design (g*r)} {X : Word k l g r}
    (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (seed dual D ψ z)
      (Matrix.trace (Xᴴ * X) (seed dual D ψ z))) =
      ((‖evaluate dual D ψ X‖^2 : ℝ) : ℂ) ∧
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(60*d) * (g:ℝ)^(2*u) := by
  refine ⟨evaluation_trace D ψ X,(h_one h hR hdm hk hl ψ hψ).trans ?_⟩
  by_cases hd : d = 0
  · subst d; simp
  have h₀ : (1:ℝ) ≤ 60*d := by exact_mod_cast (show 1 ≤ 60*d by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h₀ (show 48*d ≤ 60*d by omega)) (by positivity)) (by positivity)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Isometry
section

/-! Exact isometry of the seeded exterior state at every pulse prefix, including arbitrary references. -/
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

open ExteriorFlow (measured)
variable (dual : Bool) (D : Design (g*r)) (H : ℕ → Op (W k l g r)) (t : ℕ → ℝ)
    (h : ℕ)

theorem sqrt_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {p : ℝ} (hp : 0 ≤ p) (ψ φ : E) :
    inner ℂ ((Real.sqrt p : ℂ) • ψ) ((Real.sqrt p : ℂ) • φ) = (p:ℂ) * inner ℂ ψ φ := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc]
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt hp]

theorem seed_inner (ψ φ : States k l g r) :
    (∑ z, inner ℂ (seed dual D ψ z) (seed dual D φ z)) = inner ℂ ψ φ := by
  calc
    _ = ∑ z, (D.p z : ℂ) * inner ℂ ψ φ := by
      apply sum_congr rfl
      intro z _
      simp only [seed,initial_inner,HaarPair.basisChange_inner]
      exact sqrt_inner (D.nonneg z) ψ φ
    _ = _ := by rw [← sum_mul,← Complex.ofReal_sum,D.total]; simp

theorem isometric_seed (ψ : States k l g r) :
    (∑ z, ‖seed dual D ψ z‖^2) = ‖ψ‖^2 := by
  have he := congrArg Complex.re (seed_inner dual D ψ ψ)
  rw [Complex.re_sum] at he
  simp only [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact he

theorem run_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → Op E) (hG : ∀ i < h, IsSelfAdjoint (G i)) (x : E) :
    ‖ExteriorFlow.run G t x h‖ = ‖x‖ := by
  induction h with
  | zero => rfl
  | succ n ih =>
    rw [ExteriorFlow.run,ContinuousLinearMap.norm_map_of_mem_unitary
      (ExteriorFlow.phase_unitary _ (hG n (by omega)) _)]
    exact ih (fun i hi => hG i (by omega))

theorem prefix_norm (hH : ∀ i < h, IsSelfAdjoint (H i)) (ψ : States k l g r) :
    ‖measured H t h (seed dual D ψ) 1‖ = ‖ψ‖ := by
  have he : ‖measured H t h (seed dual D ψ) 1‖^2 = ‖ψ‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,← isometric_seed dual D]
    apply sum_congr rfl
    intro z _
    exact congrArg (· ^ 2) (run_norm t h H hH (seed dual D ψ z))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def prefixIsometry (hH : ∀ i < h, IsSelfAdjoint (H i)) :
    States k l g r →ₗᵢ[ℂ] FockUnitary.Multi (Fin D.n) (W k l g r) where
  toLinearMap := measuredAction dual D H t h 1
  norm_map' ψ := prefix_norm dual D H t h hH ψ

theorem reference_unit {I : Type*} (hH : ∀ i < h, IsSelfAdjoint (H i))
    (x : I → States k l g r) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    HasSum (fun i => ‖measured H t h (seed dual D (x i)) 1‖^2) 1 := by
  simpa only [prefix_norm dual D H t h hH] using hx

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Adjoint
section

/-! The physical generators and all nested products are closed under taking adjoints. -/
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

variable (k l g r : ℕ) (dual : Bool)

theorem data_adjoint (w : Bool) :
    (dataWord k l g r dual w)ᴴ = dataWord k l g r dual w := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,data_entry,data_entry,onData_star,star_smul,
    star_inv₀,star_natCast,HaarPulse.collective_star]

theorem field_adjoint (q : Bool) :
    (fieldWord k l g r q)ᴴ = fieldWord k l g r q := by
  apply Matrix.ext
  intro i j
  by_cases h : i.2.1 = j.2.1
  · rw [Matrix.conjTranspose_apply,fieldWord,Matrix.of_apply,Matrix.of_apply,if_pos h,if_pos h.symm]
    exact (fibersAux_star (H:=States k l g r) (block q false j i)).trans
      (congrArg (fibersAux _) (block_star q false j i h.symm).symm)
  · simp [fieldWord,h,Ne.symm h]

theorem num_adjoint (N : Numerical g r) :
    (num N k l)ᴴ = num N.dagger k l := by
  apply Matrix.ext
  intro i j
  simp [num,HaarAction.num,Numerical.dagger_matrix,star_smul]

variable {k l g r dual}

theorem pin_adjoint (X : Word k l g r) :
    ((generators k l g r dual).pin X)ᴴ = (generators k l g r dual).pin Xᴴ := by
  rw [pin_eq,pin_eq]
  apply Matrix.ext
  intro i j
  by_cases h : i.2.1 = j.2.1
  · simp [pinchWord,h]
  · simp [pinchWord,h,Ne.symm h]

theorem adjoint_product {X : Word k l g r}
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) :
    ExteriorFlow.Product (generators k l g r dual) d u Xᴴ := by
  induction h with
  | empty => rw [Matrix.conjTranspose_one]; exact .empty
  | numerical N =>
    change ExteriorFlow.Product _ _ _ (num N k l)ᴴ
    rw [num_adjoint]
    exact .numerical _
  | data w =>
    change ExteriorFlow.Product _ _ _ (dataWord k l g r dual w)ᴴ
    rw [data_adjoint]
    exact .data w
  | aux q =>
    change ExteriorFlow.Product _ _ _ (fieldWord k l g r q)ᴴ
    rw [field_adjoint]
    exact .aux q
  | @mul d u e v _ _ _ _ hx hy =>
    rw [Matrix.conjTranspose_mul,add_comm d e,add_comm u v]
    exact hy.mul hx
  | pinch _ h ih =>
    rw [pin_adjoint]
    exact ih.pinch h

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar All
section

/-! Initial moments for arbitrary spectator coordinates, including infinite square-summable families. -/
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

variable (dual : Bool) (D : Design (g*r)) (X : Word k l g r)

def evaluateLinear : States k l g r →ₗ[ℂ] Total k l g r D where
  toFun ψ := evaluate dual D ψ X
  map_add' ψ φ := by
    apply PiLp.ext
    intro ij
    exact map_add (measuredAction dual D (fun _ => 0) (fun _ => 0) 0 (X ij.1 ij.2)) ψ φ
  map_smul' z ψ := by
    apply PiLp.ext
    intro ij
    exact map_smul (measuredAction dual D (fun _ => 0) (fun _ => 0) 0 (X ij.1 ij.2)) z ψ

variable {dual D X} [NeZero g] [NeZero r]

theorem reference_bound {I : Type*} (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : HasSum (fun i => ‖ψ i‖ ^ 2) 1) :
    (Summable fun i => ‖evaluate dual D (ψ i) X‖ ^ 2) ∧
    (∑' i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  let K := 2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u)
  have hK : 0 ≤ K := by unfold K; positivity
  have hunit (v : States k l g r) (hv : ‖v‖ = 1) :
      ‖evaluate dual D v X‖ ≤ Real.sqrt K :=
    (Real.le_sqrt (norm_nonneg _) hK).mpr (h_one h hR hd hk hl v hv)
  obtain ⟨hs,hb⟩ := spectator (E:=States k l g r) (V:=Total k l g r D)
    (M:=Real.sqrt K) (evaluateLinear dual D X) (fun y => evaluate dual D y X)
    (fun _ => rfl) hunit ψ hψ
  exact ⟨hs,(Real.sqrt_le_sqrt_iff hK).mp hb⟩

theorem finite_reference_bound {I : Type*} [Fintype I]
    (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    (∑ i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  simpa only [tsum_fintype] using
    (reference_bound h hR hd hk hl ψ (hψ ▸ hasSum_fintype (fun i => ‖ψ i‖^2))).2

end FourierSchur.ExteriorHaar

end
end

-- Pulse Slot Sparse Cap
section

/-! Add all the physical scratch errors on one register in implementation order. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

variable {g r n : ℕ}
open HaarFinalParam HaarQuadrature

theorem reference_budget [NeZero r] (hg : ∃ e : ℕ, g = 2^e)
    (hk : k ≤ K) (hl : l ≤ K) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : works hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (e : n ≤ M) (A : W k l g r → Space n) (C : Fin g → Circuit M)
    (hC : ∀ j v, ‖defect (C j) e (A v)
      (A (guardedBlock k l (chosen r hg dual y) b t j v))‖ ≤
        groupCost hr hb hw U hg j dual y hk hl t v) (v : W k l g r) :
    let op := chosen r hg dual y
    ‖defect ((List.finRange g).flatMap C) e (A v) (A (groupedPulse k l op b t v))‖ ≤
      g * groupBudget k l op b q τ δ v := by
  intro op
  let T := guardedBlock k l op b t
  refine sweep_all e A C T (guardedBlock_commute op b t t) v _ ?_
  intro i l u
  have H := budget_sq hg hk hl hr hb hw U hu dual y ht hδ i l v
  have he := hC i u
  exact he.trans ((sq_le_sq₀ ((norm_nonneg _).trans he)
    (groupBudget_nonneg op b q τ hδ v)).mp H)

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Signal Rows
section

/-! # The explicit list preserves the faithful row relation of a digital pulse -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model PulseSlot PulseCompact
open BitCircuit (width)
variable {K k m b w κ τ N M : ℕ}

theorem nonempty (r κ τ : ℕ) : 1 ≤ width (Signals r κ τ) := by
  rw [PulseGrid.signal_width]
  omega

theorem row_room (e : PulseSlot.rowWidth k m b w κ τ ≤ M) : width (Signals (2^w) κ τ) ≤ M :=
  (Nat.le_add_right _ _).trans e

def sheltered (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) :=
  protect (nonempty (2^w) κ τ) (row_room e) V

theorem row_protection (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) :
    protectedRow (signalWire e) V (sheltered e V) :=
  exact_protection (nonempty (2^w) κ τ) (row_room e) V

theorem faithful_action (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) :
    (sheltered e V).length = V.length + 2*width (Signals (2^w) κ τ) ∧
    protectedRow (signalWire e) V (sheltered e V) ∧
    faithful hr hb h U (e.trans (Nat.le_add_right _ _)) (sheltered e V) := by
  have hp := row_protection e V
  refine ⟨protect_length _ _ _,hp,fun x y hx hy he => ?_⟩
  exact (copied_start e V _ hp x y he (cap_letters w) (by positivity)).trans
    (hf x y hx hy he)

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Slot Sparse Modes
section

/-! In the sparse regime r = 1. One address holds the four coordinates
of one oscillator group. Keep all four digits, including dormant ones. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseSlot.Sparse
open Model BitCircuit RoutingRecord HaarDynamics PulseCoordinate
open PulseSparse PulseSparsePlace ShearGatesDigits LabelRankBits
open scoped Classical
variable {p κ τ : ℕ}

def modeMap (p κ : ℕ) : Cells p 0 κ ≃ Modes p (4*κ) where
  toFun z := modeWords (fun i => toWord ((toMod κ).symm (z i)))
  invFun x i := toMod κ (digit (unfuse (x i.1.2.1) (i.1.1,i.2)))
  left_inv z := by
    funext i
    rcases i with ⟨⟨a,t,h,j⟩,b⟩
    have hh : h = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    have hj : j = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    subst h j
    simp only [modeWords,unfuse_fuse]
    exact (toMod κ).apply_symm_apply _
  right_inv x := by
    funext a
    change fuse (fun i => toWord ((toMod κ).symm
      (toMod κ (digit (unfuse (x a) (i.1,i.2)))))) = x a
    simp only [RingEquiv.symm_apply_apply]
    exact fuse_unfuse _

theorem signal_match (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Cells p 0 κ) :
    signal (header dual y v) (modeMap p κ z a) = signals (w:=0) a dual y v z := by
  simp only [signal,modeMap,Equiv.coe_fn_mk,modeWords,unfuse_fuse]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> apply Prod.ext <;> funext i j
  all_goals
    have hi : i = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    have hj : j = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    subst i j
    rfl

theorem axis_read (z : Cells p 0 κ) (a : Word p) (i : Bool × Bool) :
    toMod κ (digit (unfuse (modeMap p κ z a) i)) = z (axis a i) := by
  simp only [modeMap,Equiv.coe_fn_mk,modeWords,unfuse_fuse]
  exact (toMod κ).apply_symm_apply _

end FourierSchur.PulseSlot.Sparse

end
end
