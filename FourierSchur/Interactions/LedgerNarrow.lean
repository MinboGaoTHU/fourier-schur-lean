import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.Foundations.ErrorBounds
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.Uniformity.GeneratedCircuits
set_option Elab.async true

-- Interaction Layer Ledger Narrow
section

/-! Carry the physical pulse bills through the narrow transport,
including the chronological phase script. Layout and the stage price
are required on the actual digital rows built by the compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ} (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
  (stage : I → Stage k d) (extra : I → O k d → Prop)

theorem decorate (hL : 4 ≤ L) {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Checked P X L p r A C y := by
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
      (∀ y ∈ ys, Checked P X L p r A C y) ∧ ∀ j, total ys j = T j := by
  obtain ⟨ts,hr,he⟩ := bundle xs _ T ht
  obtain ⟨ys,hy,hz,hv⟩ := decorate (X:=X) P stage extra hL hr
  refine ⟨ys,hy,hv,?_⟩
  intro j
  specialize he j
  rw [← hz,List.map_map] at he
  exact he

end FourierSchur.InteractionLayerPrice.Pulses

namespace FourierSchur.InteractionLayerPrice.Pulses
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧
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
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => QueryNarrow.chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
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

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (_hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (∀ x j, QueryNarrow.Supported w (v x j)) →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (peak M D G) (Real.exp (-A*L)) := by
  have hk' := (Nat.cast_le.mpr hkM).trans hM
  have hd' := (Nat.cast_le.mpr hB.scale).trans hD
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hB.letters.trans_le hB.scale
  have hd (j : J) := QueryPulseThreshold.data (k := k) (d := d) (w := w)
    (by linarith : 1 ≤ A+6) hC hL h₁
    (by exact_mod_cast hkM.trans hMD)
    (Nat.cast_le.mpr hB.scale) (Nat.cast_le.mpr hw)
    hD hk' (hh j).1 (hh j).2.1 (hh j).2.2
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hp := precision hL hM hd' (hB.letters.trans_le hB.scale) hδ
  obtain ⟨ys,hn,ha,hv,he,hr⟩ := narrow_prepare (X:=X) P hk hB.letters
    (by exact_mod_cast hB.letters.trans_le hB.scale : 0 < (D:ℝ)) h
    (fun j => (hd j).1) (hd j₀).2
  refine ⟨ys,hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd'),ha,
    fun y hy => Checked.valid P (hv y hy),he,?_⟩
  intro b f hb hf hi v hv' hw'
  have z := sequence P hB hp hv hi v hv' (hr v hw')
  simp only [he] at z
  have hn' := hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd')
  have hu : ys.length * (L^pulseDegree (A+6) C r * price M b G 0 f) ≤
      M * L^(pulseDegree (A+6) C r + 4*t + 18) := by
    refine (Nat.mul_le_mul hn' (gate_cost hL hM ht hb hG (Nat.zero_le _) hf)).trans ?_
    rw [show pulseDegree (A+6) C r + 4*t + 18 = (pulseDegree (A+6) C r + 4*t + 12) + 6
      by omega,pow_add]
    exact le_of_eq (by ring)
  refine z.mono hu ?_ le_rfl ?_
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (show capBill M * G ≤ price M b G 0 f by
        unfold price QueryPhysical.fee
        rw [add_zero,mul_one]
        omega))) hu
  · simpa using call_tolerance hn' A

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsSession (WellFormed Layers)
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      ((∀ q ∈ l, QuerySegmentsSession.Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (QueryNarrow.domain w) l v →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18))) (peak M D G)
            (l.length * Real.exp (-A*L))) := by
  have build (q : Query) (hq : q ∈ l) :
      ∃ zs : Layers J k d w L r A, WellFormed P X D L r A zs ∧
        (QuerySegmentsSession.Priced P X M D L r t A zs → ∀ v : X → J → Full k d, normalized P v →
        QueryNarrow.domain w q v →
        Paid lib (fun x => pack P (v x)) (fun x => pack P
          (fun j => op k d (family k d (branch h q j).parameter) (v x j)))
          (M * L^(pulseDegree (A+6) 1 r + 4*t + 18))
          (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)) (peak M D G) (Real.exp (-A*L))) := by
    obtain ⟨zs,hn,ha,hv,_,hw'⟩ := narrow_query (X := X) P hA le_rfl hL hk hkM
      (by simpa using hM) hMD hw (by simpa using hD)
      (fun j => (branch h q j).parameter) (scaled hh (hl q hq)) hB hδ ht hG hR
    refine ⟨zs,⟨hn,ha,hv⟩,?_⟩
    rintro ⟨b,f,hb,hf,hi⟩ v hv hw
    exact hw' hb hf hi v hv hw
  choose! ys hy using build
  refine ⟨ys,fun q hq => (hy q hq).1,?_⟩
  intro hp v hv hd
  exact InteractionLayerPrice.program P h (family k d) hP l
    (domain := fun q x => normalized P x ∧ QueryNarrow.domain w q x)
    (fun _ _ _ => family_unitary k d _)
    (fun q hq v hv' => (hy q hq).2 (hp q hq) v hv'.1 hv'.2)
    v (ready_norm P h (fun q hq j => (scaled hh (hl q hq) j).2.1) hv hd)

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsSession (WellFormed Layers)
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_basis (hP : RealEncoding P) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {M D G R t : ℕ} {δ : ℝ} {lib : Library},
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r (A+4)),
      l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ l, QuerySegmentsSession.Priced P X M D L r t (A+4) (ys q)) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Paid lib (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (peak M D G) (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hc⟩ := QuerySegmentsTargets.realize_program
    (J := J) (X := X) (k := k) (d := d) (n := n) (A := A+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L hL hl M D G R t δ lib hk hkM hM hMD hw hD h hh hb hδ ht hG hR
  have h4 := (QueryPulseThreshold.base hL).1
  obtain ⟨l,hlp,hi,hn,hacc⟩ := hc L (by omega)
  have hn' : l.length ≤ L^3 := by
    have h₁ := hn.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at h₁
    exact_mod_cast h₁
  obtain ⟨ys,hy,hr⟩ := narrow_run (X := X) P
    (by linarith : 0 ≤ A+4) hL hk hkM hM hMD hw hD h hh hb hδ ht hG hR hP l hi
  refine ⟨l,ys,hn',hi,hy,?_⟩
  intro hp x hx hd
  have hv : normalized P (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  have hready : Ready h (family k d) (QueryNarrow.domain w) l (fun i => data (fun _ => 0) (x i)) := by
    obtain ⟨u,p,rfl⟩ := hlp
    exact QueryNarrow.all_queries h (fun j => ⟨(hh j).1,(hh j).2.1⟩) u p x hd
  have h₁ := hr hp _ hv hready
  have h₂ := hacc ((Nat.cast_le.mpr hkM).trans hM) ((Nat.cast_le.mpr hb.scale).trans hD)
    h (fun j => ⟨(hh j).1,(hh j).2.1⟩) P x hx
  refine (h₁.trans (Paid.ordinary h₂)).mono ?_ ?_ le_rfl ?_
  · rw [add_zero]
    refine (Nat.mul_le_mul_right _ hn').trans ?_
    rw [show pulseDegree (A+4+6) 1 r + 4*t + 21 = (pulseDegree (A+4+6) 1 r + 4*t + 18)+3
      by omega,pow_add]
    exact le_of_eq (by ring)
  · rw [add_zero]
    refine (Nat.mul_le_mul_right _ hn').trans ?_
    rw [show pulseDegree (A+4+6) 1 r + 4*t + 21 = (pulseDegree (A+4+6) 1 r + 4*t + 18)+3
      by omega,pow_add]
    exact le_of_eq (by ring)
  · have hu := QueryPulse.call_tolerance hn' (A+1)
    rw [show A+1+((3:ℕ):ℝ) = A+4 by norm_num; ring] at hu
    linarith [QueryPulse.three_errors h4 A, Real.exp_pos (-(A+1)*(L:ℝ))]

end FourierSchur.InteractionLayerPrice.Pulses
end

end

-- Interaction Layer Length Session
section

/-! One prescribed phase script in every positive length sector.
The threshold and pulse precision are chosen once. The input index
may include all length sectors and arbitrary coherent references. -/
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

def tag (_ : Unit) : Model.Bits 0 := fun _ => false

theorem tag_injective : Function.Injective tag := fun _ _ _ => Subsingleton.elim _ _

def carrier (k d : ℕ) := embed d (source k) tag_injective

def bill (M L r t : ℕ) (A : ℝ) (l : List Query) :=
  l.length * (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 18))

variable [Nonempty (Fin d)]

def start (x : QuerySegmentsTargets.Coeff Unit k d) :=
  pack (carrier k d) (data (fun _ => 0) x)

def stop (l : List Query) (x : QuerySegmentsTargets.Coeff Unit k d) :=
  pack (carrier k d) (fun j => op k d (PhaseLogCalls.run (family k d) l)
    (data (fun _ => 0) x j))

theorem sector_session (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Query → Layers Unit k d w L r (A+4),
      (∀ q ∈ program n p (-1), WellFormed (carrier k d) X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ program n p (-1), QuerySegmentsSession.Priced (carrier k d) X M D L r t (A+4) (ys q)) →
        ∀ x : X → QuerySegmentsTargets.Coeff Unit k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1)))
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  obtain ⟨ys,hy,he⟩ := narrow_run (X:=X) (carrier k d)
    (by linarith : 0 ≤ A+4) hl hk hkM hM hMD hw hD (fun _ => h) (fun _ => hh)
    hb hδ ht hG hR (real_encoding d (source k) tag_injective) _ hi
  refine ⟨ys,hy,?_⟩
  intro hp x hx hv
  have hnorm : QuerySegmentsFlags.normalized (carrier k d) (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  exact he hp _ hnorm
    (QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩) n p x hv)

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Evolve Recover
section

/-! Recover each original letter from the scan key, the idle register,
and a reverse query to the selected bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot box placeAt)
open QueryScan (Input len pair pair_mem)
variable {M m d : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i l : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx
theorem recover_active (hj : 0 < g.j) (hc : g.j = (item rs a).I.card)
    (hk : (z i).1 = key e m (rs.get a)) (hK : len z i ≤ g.K)
    (h : (z l).1 = (z i).1) (p : Fin g.K) (hp : QueryScan.pos z l = p.val) :
    let c := slotChart e z g hj i (item rs a).I hc x
    let u := (lane g.K).symm ((z l).2,p)
    (c.take x u).val + (decodeKey (2*M) d (z l).1).2.1.toNat = (x (e l)).val := by
  intro c u
  obtain ⟨v,hv⟩ := covered z i hK l h
  have hm := address_spec z i (K:=g.K) v
  rw [hv] at hm
  have hu : u = v.val := by
    apply (lane g.K).injective
    rw [show lane g.K u = ((z l).2,p) from (lane g.K).apply_symm_apply _]
    exact Prod.ext hm.2.1 (Fin.ext (hp.symm.trans hm.2.2))
  have he := slot_digit hl hs hx hk hj hc v
  rw [hv] at he
  have h₀ := (decode_owner hl hs hx (h.trans hk)).2.1
  rw [hu,show (c.take x v.val).val = _ from he]
  rw [← h,h₀]
  exact Nat.sub_add_cancel (window_bound m (x (e l))).1

theorem recover_site (hz : ∀ k, len z k ≤ M) (l : Fin (2*M)) (h : (z l).1 ≠ idle d l) :
    let K := box z l
    let j := (decodeKey (2*M) d (z l).1).2.2.toNat - (decodeKey (2*M) d (z l).1).2.1.toNat
    let b := (InteractionLayerRoute.address z l).2
    let g : Slot := ⟨K,j,b⟩
    let c := (z l).2
    ∃ hj : 0 < j, ∃ hp : QueryScan.pos z l < K, ∃ a : Fin rs.length, ∃ i,
    ∃ hc : j = (item rs a).I.card, InteractionLayerRoute.owner z g i ∧
      (z i).1 = key e m (rs.get a) ∧
      ((slotChart e z g hj i (item rs a).I hc x).take x ((lane K).symm (c,⟨_,hp⟩))).val +
        (decodeKey (2*M) d (z l).1).2.1.toNat = (x (e l)).val := by
  intro K j b g c
  have hh : ∃ r ∈ rs, Hit e (x ∘ e) l r := by
    by_contra hn
    apply h
    rw [← show encode e rs m (x ∘ e) = z from hx]
    exact encode_idle e _ l hl hn
  obtain ⟨r,hr,hh⟩ := hh
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hr
  have hk := encode_live e _ l hl hs hr hh
  rw [show encode e rs m (x ∘ e) = z from hx] at hk
  have hc : j = (item rs a).I.card := (decode_owner hl hs hx hk).2.2.2
  have hj : 0 < j := by
    rw [hc]
    exact lt_of_lt_of_le (by decide : 0 < 2) (hl.cells _ hr).1
  have hp : QueryScan.pos z l < K :=
    (QueryCapacityPack.pos_lt z l).trans_le (InteractionLayerRoute.allotted hz l).2.1
  have hi : InteractionLayerRoute.owner z g (pair z l) :=
    (InteractionLayerRoute.get_owner hz (fun _ => j) l).1
  have hk' := (pair_mem z l).trans hk
  refine ⟨hj,hp,a,pair z l,hc,hi,hk',?_⟩
  exact recover_active (g:=g) hl hs hx hj hc hk' (InteractionLayerRoute.owner_size hz hi).2.1
    (pair_mem z l).symm ⟨_,hp⟩ rfl

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Strip
section

/-! Extract the active flag and the two endpoints directly from the
encoded key. The local digit and the row tests use these fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

abbrev Keys (n d : ℕ) := QueryScan.Input n (keyBits n d)

def parts (d : ℕ) (z : Keys n d) (i : Fin n) := fields (decodeKey n d (z i).1)

def notices (d j : ℕ) (neg : Fin n → Bool) (z : Keys n d) : Letters n 2 :=
  fun i => switch (fitsCard j (parts d z i),neg i)

def shifts (z : Keys n d) (x : Fin n → Fin d) : Letters n (bits d) :=
  fun i => down (x i) (parts d z i).2.1

theorem parts_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1) :
    From z (fun x => parts d (z x)) 0 := by
  apply From.wires
  intro i
  have h := (fields_from n d).restrict (fun x => decodeKey n d (z x i).1)
  simp only [hv] at h
  exact ((From.self z).get i).fst.trans h

theorem notices_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1)
    (neg : Fin n → Bool) (j : ℕ) :
    From z (fun x => notices d j neg (z x)) (n*(testCost d+2)) := by
  apply From.tab
  intro i
  have h := ((parts_from hv).get i).map (fitsCard_cost j d)
  exact ((h.pair (LabelRankBits.const z (neg i))).map switch_cost).weaken (by omega)

theorem shifts_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1)
    (v : X → Fin n → Fin d) :
    From (fun x => (z x,v x)) (fun x => shifts (z x) (v x)) (n*downFee d) := by
  apply From.tab
  intro i
  let h := From.self (fun x => (z x,v x))
  exact (((h.snd.get i).pair ((h.fst.trans (parts_from hv)).get i).snd.fst).map
    (down_cost d)).weaken (by omega)

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx
theorem range_parts (l : Fin (2*M)) :
    (parts d z l).2.1.toNat ≤ (x (e l)).val ∧
      (parts d z l).2.1.toNat ≤ (parts d z l).2.2.toNat := by
  unfold parts fields
  by_cases h : ∃ r ∈ rs, Hit e (x ∘ e) l r
  · obtain ⟨r,hr,hi⟩ := h
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hr
    have he := encode_live e _ l hl hs hr hi
    rw [show encode e rs m (x ∘ e) = z from hx] at he
    have hb := decode_owner hl hs hx he
    obtain ⟨h₁,h₂,_⟩ := window_bound m (x (e l))
    exact ⟨hb.2.1.le.trans h₁,hb.2.1.le.trans ((h₁.trans h₂.le).trans hb.2.2.1.ge)⟩
  · have he := encode_idle e _ l hl h
    rw [show encode e rs m (x ∘ e) = z from hx] at he
    simp [he,InteractionLayerEvolve.decode_idle]

theorem notices_live (hz : ∀ i, len z i ≤ M) (hi : owner z g i) (hj : g.j ≤ d) :
    fitsCard g.j (parts d z i) = true ↔ ∃ a, assigned e rs m z g a :=
  (fitsCard_true hj (range_parts hl hs hx i).2).trans
    (InteractionLayerEvolve.assigned_iff hl hs hx hz hi).symm

theorem shift_value (l : Fin (2*M)) :
    (shifts z (x ∘ e) l).val = (x (e l)).val - (decodeKey (2*M) d (z l).1).2.1.toNat :=
  down_val _ _ (range_parts hl hs hx l).1

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lane Cost
section

/-! Explicit fan-in-two gate budgets for both sorted joins at a scale.
The cost includes the address scan, the selected arm and every pad bit. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ}

def headFee (M w N : ℕ) := 2 + searchFee M w N (width (Index (2*M)))

theorem heads_from (M w K N : ℕ) :
    From (fun z : Input (2*M) w => z) (fun z => heads z K N) (headFee M w N) := by
  let f := fun z : Input (2*M) w => z
  let g := fun z : Input (2*M) w => (z,serial M)
  have h : From f g 2 := (From.self f).pair (LabelRankBits.const f (serial M))
  exact h.trans ((search_from M w K _ N).restrict g)

abbrev Shelf (M N b : ℕ) := Marks (2*M) × (Fin N → Head M) × Letters (2*M) b

def rosterFee (M K N : ℕ) := 2*M*2 + N*K*(2+2)

theorem roster_from (M K N b : ℕ) (c : Bool) :
    From (fun u : Shelf M N b => u) (fun u => roster u.1 u.2.1 K c u.2.2)
      (rosterFee M K N) := by
  let f := fun u : Shelf M N b => u
  let h := From.self f
  unfold rosterFee roster
  apply From.pair
  · apply From.tab
    intro k
    let t := h.fst.get k
    have a := (LabelRankBits.const f true).pair (t.fst.map (addr_cost _))
    have p := a.pair (t.snd.snd.fst.pair t.snd.fst)
    exact (p.map (addr_cost _)).pair (h.snd.snd.get k)
  · apply From.tab
    intro k
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm k
    exact ((h.snd.fst.get a.1).pair ((LabelRankBits.const f (idx (2*M) a.2.val)).pair
      (LabelRankBits.const f c))).map (addr_cost _)

def readFee (M w K N b : ℕ) :=
  (2*M * QueryScan.rate (2*M) w + headFee M w N) + rosterFee M K N +
    LabelRankJoin.cost (width (Pick M)) b (2*M) (N*K)

theorem readRows_from (M w K N b : ℕ) (c : Bool) :
    From (fun a : Base M w b => a) (fun a => readRows a.1 K N c a.2) (readFee M w K N b) := by
  let f := fun a : Base M w b => a
  let g := fun a : Base M w b => (marks a.1,heads a.1 K N,a.2)
  let h := From.self f
  have hm := h.fst.trans ((QueryScan.compile (2*M) w).restrict Prod.fst)
  have hh := h.fst.trans ((heads_from M w K N).restrict Prod.fst)
  have ht : From f g (2*M * QueryScan.rate (2*M) w + headFee M w N) :=
    (hm.pair (hh.pair h.snd)).weaken (by omega)
  have hs := ht.trans ((roster_from M K N b c).restrict g)
  exact hs.trans ((lookup_cost _ _ _ _).restrict
    (fun a : Base M w b => roster (marks a.1) (heads a.1 K N) K c a.2))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Layout
section

/-! Coherent implementation of a complete rotation, in the original
site-word encoding, with the routing and both copies of the branch
register charged. Different branches may carry different clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model QueryPhysical QueryCapacity BitCircuit
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rects zoneSpace rotationKey rotation_bound frame_reach_clock Copies)
open QueryCapacityPack (embed Sector Seq)
open ElementaryFixed (quant)
open SchurControl (store)
variable {M d q n D w r b : ℕ} {X J : Type} [Fintype J]
  {P Q : Fin q → Finset (Sites M)} {c : Bool} {τ : J → Bits n}
  (e : Fin (2*M) ≃ Sites M) (p : ℕ) (blank : Fin d) (t : J → ℝ)

def turnFee (p M d n : ℕ) :=
  tagFee (2*M) d n + (768 + 3 * (n + width (Seq (2*M) d) + span p n (table M {d})))

theorem turn_load (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hτ : Function.Injective τ) (encoded : Copies τ (fun j => code (quant p (t j))))
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => rotating p (t j) e P Q blank (τ j) (v x j)))
      (turnFee p M d n) := by
  refine (duplicate e hτ v).trans ?_
  apply keep (u:=fun x j => line e (τ j) (v x j)) τ
  exact frame_reach_clock p (fun a : X × J => fun _ => t a.2) (rotationKey e P Q) e blank
    (fun _ => false) (rotation_bound e he) (fun a => τ a.2) (fun a => v a.1 a.2)
    (fun _ => encoded.restrict Prod.snd)

def cost (p M d n b : ℕ) := turnFee p M d n + width (QueryPhysical.Raw (2*M) b)

include blank in
theorem turn_layout (b : ℕ) (hr : d ≤ r) (ht : ∀ j, |t j| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (hτ : Function.Injective τ)
    (encoded : Copies τ (fun j => code (quant p (t j))))
    (u : X → J → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    QuerySegmentsBank.Layout p M r D b (cost p M d n b)
      (fun x => embed d e hτ (WithLp.toLp 2 (fun j => QueryFlow.embed e _ (u x j))))
      (fun x => embed d e hτ (WithLp.toLp 2 (fun j =>
        total P Q d D (t j) (QueryFlow.embed e _ (u x j))))) := by
  let v (x : X) (j : J) := QueryFlow.embed e _ (u x j)
  let v' (x : X) (j : J) := total P Q d D (t j) (v x j)
  have hj : ∀ k ∈ ({d} : Finset ℕ), 0 < k ∧ k ≤ r := by
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    exact ⟨Nat.zero_lt_of_lt blank.isLt,hr⟩
  refine InteractionLayerLayout.of_schedule (by simp : ({d} : Finset ℕ).card ≤ 2) hj
    (turn_load e p blank t he hτ encoded v) (turn_load e p blank t he hτ encoded v') ?_
  refine InteractionLayerShare.schedule
    (x:=fun x j => rotating p (t j) e P Q blank (τ j) (v x j))
    (y:=fun x j => rotating p (t j) e P Q blank (τ j) (v' x j)) hτ ?_
  exact turn_schedule e p blank (fun a : X × J => t a.2) (fun a => ht a.2)
    hD h he hw (fun a => τ a.2) (fun a => u a.1 a.2)

def stamped (p : ℕ) (t : J → ℝ) (τ : J → Bits n) (j : J) :=
  NandCompiler.join (τ j) (code (quant p (t j)))

omit [Fintype J] in
theorem stamped_injective (hτ : Function.Injective τ) : Function.Injective (stamped p t τ) := by
  intro i j he
  apply hτ
  funext a
  exact (NandCompiler.join_left (τ i) (code (quant p (t i))) a).symm.trans
    ((congrFun he _).trans (NandCompiler.join_left (τ j) (code (quant p (t j))) a))

include blank in
theorem turn_clock (b : ℕ) (hr : d ≤ r) (ht : ∀ j, |t j| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (hτ : Function.Injective τ)
    (u : X → J → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    QuerySegmentsBank.Layout p M r D b (cost p M d (n+width (ElementaryFixed.W p)) b)
      (fun x => embed d e (stamped_injective p t hτ)
        (WithLp.toLp 2 (fun j => QueryFlow.embed e _ (u x j))))
      (fun x => embed d e (stamped_injective p t hτ) (WithLp.toLp 2 (fun j =>
        total P Q d D (t j) (QueryFlow.embed e _ (u x j))))) :=
  turn_layout e p blank t b hr ht hD h he hw (stamped_injective p t hτ)
    (Copies.snd τ (fun j => code (quant p (t j)))) u

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Share Lens
section

/-! An arbitrary family of rotations, one per coherent branch. The
partition, occupied groups, time, side and site chart can all change
between branches. Only the physical slot layout is shared. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rotationKey rects chosen run rotStep full rotation_bound
  idle_arms turn_fits rotStep_hit rotation_pulse separated rotStep_idle rotStep_empty
  partial_run rotation_run rota zoneSpace Outside)
open InteractionLayerRoute (fullFrame fullBits rows lens full_fiber Packet indicator selectWord
  owner owner_size rotating span SlotBits table_nodup table_mem split_sum split_weight
  split_packed idle_good freq_idle idle_act total sweep table_map)
open NandCompiler (ket zeros)
variable {M d q n D w r p K j a : ℕ} {X : Type}
  {P Q : Fin q → Finset (Sites M)} {c : Bool}

open QuerySegmentsLayer (Full)
open QueryNarrow (localWord)
open InteractionLayerEvolve (rotation_arms)

def guarded (w : ℕ) (e : Fin (2*M) ≃ Sites M) (P Q : Fin q → Finset (Sites M))
    (v : Full M d) : Prop :=
  ∀ i, v ∈ localWord e (P i) d w ∧ v ∈ localWord e (Q i) d w

theorem guard_good (e : Fin (2*M) ≃ Sites M) (blank : Fin d)
    (h : Pulse (rects P Q d)) {i : Fin (2*M)} {l : Fin q} (hl : e i ∈ P l ∪ Q l)
    (hk : QueryScan.len (rotationKey e P Q) i ≤ K) (y : Sites M → Fin d) (hw : w ≤ D)
    {v : Full M d} (hv : guarded w e P Q v) :
    (selectWord (rotationKey e P Q) i K (fun _ => false)
      ((full (rotationKey e P Q) i e K blank y).slice v)).good D := by
  obtain ⟨hl',hr'⟩ := hv l
  obtain ⟨v,hmem,rfl⟩ := hl'
  have hy := rotation_arms e (separated h blank) h.1 hl y
  have hm : Finset.univ.map (Function.Embedding.refl (Fin d)) = Finset.univ := by simp
  have hQ : v ∈ TransportBlocks.localSpace ((Q l).map e.symm.toEmbedding) d w := by
    apply (QueryNarrow.image_iff e).mp
    exact hr'
  exact hy.good hm hk (h.1 l) blank false hw (v:=v) hmem hQ

abbrev turnSlots (M d : ℕ) := InteractionLayerRoute.table M {d}

theorem rotation_at
    (f : Model.Layout (span p n (turnSlots M d)) (wiresCount p K d) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u t, rows p u t (turnSlots M d) = pack f (rest u t) (u ⟨K,d,j⟩))
    (hr : ∀ u v t, (∀ g ∈ turnSlots M d, g ≠ ⟨K,d,j⟩ → u g = v g) → rest u t = rest v t)
    (e : Fin (2*M) ≃ Sites M) (blank : Fin d) (t : ℝ) (ht : |t| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (tag : Bits n) (v : Full M d) (hv : guarded w e P Q v)
    (k : Bits a) :
    idealStep p K d D (split f (rotating p t e P Q blank tag v) k)
      (split f (rotating p t e P Q blank tag (rotStep e P Q ⟨K,d,j⟩ D t v)) k) := by
  let z := rotationKey e P Q
  let g : InteractionLayerRoute.Slot := ⟨K,d,j⟩
  let s : Bool → ℝ := fun _ => t
  let neg : Fin (2*M) → Bool := fun _ => false
  change idealStep p K d D (split f (fullFrame p s z e blank neg tag v) k)
    (split f (fullFrame p s z e blank neg tag (rotStep e P Q g D t v)) k)
  by_cases ho : ∃ i, owner z g i
  · obtain ⟨i,hi⟩ := ho
    have hz := rotation_bound e he
    have hk : QueryScan.len z i ≤ K := (owner_size hz hi).2.1
    have hw' (y : Sites M → Fin d) :
        (selectWord z i K neg ((full z i e K blank y).slice v)).good D := by
      by_cases hl : ∃ a, e i ∈ P a ∪ Q a
      · obtain ⟨a,ha⟩ := hl
        exact guard_good e blank h ha hk y hw hv
      exact idle_good hD (freq_idle (idle_arms hl y)) _
    have hy (y : Sites M → Fin d) : (full z i e K blank y).slice (rotStep e P Q g D t v) =
        InteractionLayerLayout.act D (InteractionLayerRoute.timeCtrl p s z i K neg) (s (neg i))
          ((full z i e K blank y).slice v) := by
      by_cases hl : ∃ a, e i ∈ P a ∪ Q a
      · obtain ⟨a,ha⟩ := hl
        rw [rotStep_hit (separated h blank) he hi ha]
        exact rotation_pulse h he ha hk blank y (ElementaryFixed.quant p t) D t v
      rw [rotStep_idle he hi hl]
      exact (idle_act (D:=D) (freq_idle (idle_arms hl y)).2 (ElementaryFixed.quant p t)
        t ((full z i e K blank y).slice v)).symm
    rw [full_fiber p s e blank neg tag f rest hm hr hz hi,
        full_fiber p s e blank neg tag f rest hm hr hz hi]
    simp only [z] at hy
    simp only [hy]
    exact Packet.ideal p s (fun _ => ht)
      (fun y : Outside z i e K blank => selectWord z i K neg ((full z i e K blank y.val).slice v))
      (fun y => hw' y.val) (fun y => indicator k (rest (fullBits p s z e blank neg y.val) tag))
  · rw [rotStep_empty ho]
    let b y := fullBits p s z e blank neg y
    have hb (y : Sites M → Fin d) : b y ⟨K,d,j⟩ = zeros (wiresCount p K d) := by
      rw [show b y = fullBits p s z e blank neg y from rfl,fullBits,dif_neg ho]
    have hf : split f (fullFrame p s z e blank neg tag v) k =
        (∑ y, v y * indicator k (rest (b y) tag)) • ket (zeros (wiresCount p K d)) := by
      rw [fullFrame,split_sum,Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [split_weight,hm,split_packed,smul_smul]
      exact congrArg (fun bits => (v y * indicator k (rest (b y) tag)) • ket bits) (hb y)
    rw [hf]
    exact InteractionLayerLayout.idle_ideal _ _ _ (Nat.zero_lt_of_lt blank.isLt) _

theorem rotations (p : ℕ) (e : X → Fin (2*M) ≃ Sites M) (blank : Fin d)
    (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1) (hD : 0 < D)
    {q w : X → ℕ} {c : X → Bool} {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x l, P x l ∪ Q x l ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X → Bits n)
    (v : X → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (run Prod.fst (rects (P x) (Q x) d) D (t x) U (v x))) :
    Schedule p D (requests M {d})
      (fun x => rotating p (t x) (e x) (P x) (Q x) blank (tag x) (v x))
      (fun x => rotating p (t x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (t x) (v x))) := by
  let out (l : List InteractionLayerRoute.Slot) (x : X) :=
    rotating p (t x) (e x) (P x) (Q x) blank (tag x) (rota (e x) (P x) (Q x) D (t x) (v x) l)
  have hend : out (turnSlots M d) =
      (fun x => rotating p (t x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (t x) (v x))) := by
    funext x
    exact congrArg (rotating p (t x) (e x) (P x) (Q x) blank (tag x))
      (rotation_run (h x) (he x) (e x) blank D (t x) (v x))
  rw [← hend,← table_map]
  refine sweep (turnSlots M d) out ?_
  intro a g r ha
  have hg : g ∈ turnSlots M d := ha ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hn' : (a ++ g :: r).Nodup := by rw [ha]; exact table_nodup M {d}
  have hn : a.Nodup := (List.nodup_append.mp hn').1
  have hj (k : InteractionLayerRoute.Slot) (hk : k ∈ a) : k.j = d :=
    Finset.mem_singleton.mp (table_mem.mp (show k ∈ turnSlots M d by
      rw [← ha]
      exact List.mem_append.mpr (Or.inl hk))).2.1
  rcases g with ⟨K,j,l⟩
  have hj' : j = d := Finset.mem_singleton.mp (table_mem.mp hg).2.1
  subst j
  let g : InteractionLayerRoute.Slot := ⟨K,d,l⟩
  obtain ⟨a',f,rest,hm,hr⟩ := lens p n (table_nodup M {d}) hg
  refine ⟨a',f,?_⟩
  intro x k
  have hp : rota (e x) (P x) (Q x) D (t x) (v x) (a++[g]) =
      rotStep (e x) (P x) (Q x) g D (t x) (rota (e x) (P x) (Q x) D (t x) (v x) a) := by
    rw [rota,List.foldl_append]
    rfl
  have hpartial := partial_run (h x) (he x) (e x) D (t x) (v x) hn hj
  simp only [g] at hp
  simp only [out,hp,hpartial]
  exact rotation_at f rest hm hr (e x) blank (t x) (ht x) hD (h x) (he x) (hw x) (tag x)
    _ (hv x (chosen (e x) (P x) (Q x) a)) k

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Evolve Mixture
section

/-! A single cut slot on the whole, generally entangled, fiber of the
retained key. Each term of the sum is a genuine physical packet. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate InteractionLayerRoute QueryPhysical
open Model (Bits split)
open Control (pack)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
open NandCompiler (ket zeros)
open ElementaryFixed (quant)
open BitCircuit (code width)
variable {M m d w n h D : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {sizes : Finset ℕ}

abbrev cutWidth (n M d : ℕ) :=
  n + width (Input (2*M) (keyBits (2*M) d) × (Fin (2*M) → Fin (d+1)))

def fiberFrame (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (o : S → Bool)
    (rs : Layer S d) (m : ℕ) (sizes : Finset ℕ) (z : Input (2*M) (keyBits (2*M) d))
    (tag : Bits n) (v : Sector S d) :=
  ∑ x : {x // fiber e rs m z x}, v x.val • ket
    (rows p (cutBits p s e o rs m z x.val) (cutTag e z x.val tag) (table M sizes))

variable (p : ℕ) (s : Bool → ℝ) (tag : Bits n)
  (f : Model.Layout (span p (cutWidth n M d) (table M sizes)) (g.width p) h)
  (rest : SlotBits p → Bits (cutWidth n M d) → Bits h)
  (hproj : ∀ u t, rows p u t (table M sizes) = pack f (rest u t) (u g))
  (hsame : ∀ u v t, (∀ q ∈ table M sizes, q ≠ g → u q = v q) → rest u t = rest v t)
  (hsize : ∀ q ∈ table M sizes, 0 < q.j)
  (hz : ∀ k, len z k ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)
  (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
  (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)

include hproj hsame hsize hz hl hs hr hi hk in
theorem split_fiber (y : S → Fin d) (v : Sector S d) (k : Bits h) :
    split f (fiberFrame p s e o rs m sizes z tag v) k =
      ∑ x : (slotChart e z g hj i (item rs a).I hc y).Kept (fiber e rs m z),
        indicator k (rest (cutBits p s e o rs m z x.val) (cutTag e z x.val tag)) •
        Packet.before p s ⟨signBit o rs a, mask z i g.K false, mask z i g.K true,
          (slotChart e z g hj i (item rs a).I hc x.val).slice v⟩ := by
  rw [fiberFrame,fiber_expand ⟨0,hj⟩ hl hs (List.get_mem _ _) hk
    (dictionary_map _ hc) y g.K v
      (fun w => ket (rows p (cutBits p s e o rs m z w) (cutTag e z w tag) (table M sizes))),
    split_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [split_sum,Packet.before,InteractionLayerLayout.section_state,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  let c := slotChart e z g hj i (item rs a).I hc x.val
  by_cases hu : c.Padded u
  · have he (q : Slot) (hq : q ∈ table M sizes) :=
      cut_unchanged p s x.val hz hl hs hr hj hi hk hc u (hsize q hq)
    rw [split_weight,hproj]
    erw [tag_unchanged x.val hj hk hc u tag,
      hsame _ (cutBits p s e o rs m z x.val) (cutTag e z x.val tag)
        he,cut_replaced p s x.val hz hl hs hr hj hi hk hc u hu,
      split_packed,smul_comm]
    rfl
  · have hzero : c.slice v u = 0 := by rw [Chart.slice_apply,if_neg hu]
    simp only [c,slotChart] at hzero ⊢
    simp only [hzero,zero_smul,map_zero,PiLp.zero_apply,smul_zero]

include hproj in
theorem split_spare (hj : 0 < g.j) (hn : ¬∃ a, assigned e rs m z g a) (o : S → Bool)
    (v : Sector S d) (k : Bits h) (D : ℕ) :
    let r := split f (fiberFrame p s e o rs m sizes z tag v) k
    Mixture p g.K g.j D s r r := by
  dsimp only
  rw [fiberFrame,split_sum]
  refine Mixture.sum fun x => ?_
  rw [split_weight,hproj,cutBits_empty _ _ _ _ _ hj hn,split_packed,smul_smul,
    ← spare_before]
  exact spare_mixture _ _ _ _ _ _

include hproj hsame hsize hz hl hs hr in
theorem cut_mixture (hj : 0 < g.j) {L : List Slot} (hn : g ∉ L)
    (y : S → Fin d) (t : ℝ) (hw : w ≤ D) (u : QueryFlow.Sector (sector e rs w))
    (k : Bits h) :
    let v (P : List Slot) := run o (item rs) D t (prior e rs m z P) (QueryFlow.embed e _ u)
    Mixture p g.K g.j D (clocks t)
      (split f (fiberFrame p (clocks t) e o rs m sizes z tag (v L)) k)
      (split f (fiberFrame p (clocks t) e o rs m sizes z tag (v (L ++ [g]))) k) := by
  intro v
  by_cases h : ∃ a, assigned e rs m z g a
  · obtain ⟨a,hc,i,hi,hk⟩ := h
    have he := split_fiber p (clocks t) tag f rest hproj hsame hsize hz hl hs hr hj hi hk hc y
    rw [he,he]
    let C := slotChart e z g hj i (item rs a).I hc
    let I := (C y).Kept (fiber e rs m z)
    let packet : I → Packet g.K g.j := fun x =>
      ⟨signBit o rs a,mask z i g.K false,mask z i g.K true,(C x.val).slice (v L)⟩
    let w : I → ℂ := fun x => indicator k
      (rest (cutBits p (clocks t) e o rs m z x.val) (cutTag e z x.val tag))
    refine ⟨I,inferInstance,packet,w,?_,rfl,?_⟩
    · intro x
      exact cut_step_good hz hl hs hr hj hi hk hc x.property.1 L t hw u
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hE : (C x.val).slice (v (L ++ [g])) =
          InteractionLayerLayout.act D ((packet x).ctrl p (clocks t)) (clocks t (packet x).neg)
            ((C x.val).slice (v L)) :=
        cut_step_live hz hl hs hr hj hi hk hc x.property.1 hn D p t (QueryFlow.embed e _ u)
      change w x • Packet.before p (clocks t)
        ⟨signBit o rs a,mask z i g.K false,mask z i g.K true,(C x.val).slice (v (L ++ [g]))⟩ = _
      rw [hE]
      rfl
  · have he : v (L ++ [g]) = v L := by simp only [v,prior_idle h]
    rw [he]
    exact split_spare _ _ _ _ _ hproj hj h o _ k D

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Walk
section

/-! The iteration count is charged only to gates. It does not multiply
the workspace for the two predicates, the cyclic action, or growth. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits)
open SmallLayer (calls)
open SmallCycleControl (wires)
open SmallGrowth (costLayer)
variable {k n L : ℕ}

theorem round_charge {w g u v a z : ℕ}
    (r : ℕ) (hw : 1 ≤ w) (hg : g ≤ 70000000000000*w)
    (hu : u ≤ w) (hv : v ≤ 2*w) (ha : a ≤ 2000000000000000*w)
    (hz : z ≤ 50*w) :
    (2*r+1)*(g+u+(1+v))+r*a+z ≤ (r+1)*(3000000000000000*w) := by
  have h : g+u+(1+v) ≤ 80000000000000*w := by omega
  have h' := Nat.mul_le_mul_left (2*r+1) h
  have h'' := Nat.mul_le_mul_left r ha
  linarith only [hz,h',h'',Nat.zero_le w,Nat.zero_le (r*w)]

theorem stage_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    costLayer k L L + wires k ≤ (calls k + 1)*(3000000000000000*work n L) := by
  have hn : 1 ≤ n := by omega
  have hm := basics hn h
  have hb := core hk h
  have hz : wires k ≤ 50*work n L :=
    (hb.2.2.trans (Nat.mul_le_mul_left _ hm.2.2.1)).trans_eq (Nat.mul_assoc 25 2 _).symm
  have he := round_charge (calls k) (hn.trans hm.2.2.2.2)
    hb.2.1 (pulse_cost hk h) (digit_cost hk h) (reflection_gates hk h) hz
  exact he

def charge (n L : ℕ) : ℝ := 12000000000000000 * Real.sqrt n * (work n L : ℝ)

theorem charge_nonneg (n L : ℕ) : 0 ≤ charge n L := by unfold charge; positivity

theorem layer_le (hk : k+1 ≤ n) (h : bits n ≤ L) :
    ((costLayer k L L + wires k : ℕ) : ℝ) ≤ charge n L := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hh := Real.one_le_sqrt.mpr hn
  have hr : Real.sqrt (k+1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hs : (calls k:ℝ)+1 ≤ 4*Real.sqrt n := by
    linarith only [SmallDigits.calls_le k,hh,hr]
  have ht : ((costLayer k L L + wires k : ℕ) : ℝ) ≤
      ((calls k:ℝ)+1)*(3000000000000000*(work n L:ℝ)) := by
    exact_mod_cast stage_cost hk h
  refine ht.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  unfold charge
  ring

end FourierSchur.SmallCost

end
end

-- Row Recursion Erase
section

/-! Algorithm 5.2, line 6. Clean up the redundant full clock after the
residual stream has been put back in order. The relation on clocks is
deduced on support, without assuming a rectangular input for Insert. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionInsert
open Model BitCircuit RoutingCircuit AppendInsert
open AppendRoute (Reg stream residual)
open RowRecursion (lowerClock)
open RowRecursionSplit (readPrice read_length)
open RowRecursionLength (price count total)
open RowCut (Words)
open Finset (univ)
open NandCompiler (ket)
variable {M r d h w v : ℕ} {t : ℝ}

def clocksOK (i : Stage M r d) : Prop :=
  i.2.1.val + (univ.filter fun j => 0 < record i.1 false j).card = i.1.1.val

theorem clocks_on_support (ψ : Words (Source M r d h w)) (i : Stage M r d)
    (he : preGood M w r d h v t ψ i ≠ 0) : clocksOK i := by
  rw [preGood,project_at] at he
  split at he
  · obtain ⟨x,hx⟩ := witness_of_ne he
    rw [before,copies_entry] at hx
    split at hx
    next hk =>
      have hu : i.2.1 = (restrict r d h x).1 := by
        by_contra hu
        apply hx
        exact Matrix.blockDiagonal'_apply_ne _ _ _ hu
      unfold clocksOK
      rw [hk,hu]
      exact total x false
    next => contradiction
  · contradiction

def merged (i : Stage M r d) := (lowerClock i.1, residual M i.2.2)

def ready (i : Stage M r d) := (residual M i.2.2,lowerReg i.1)

abbrev Stable (M r d : ℕ) := {i : Stage M r d // clocksOK i}

theorem restore (hc : r+d ≤ 2*M) :
    From (fun i : Stable M r d => ready i.val) (fun i => merged i.val)
      (readPrice M + price M) := by
  let a := fun i : Stable M r d => ready i.val
  let m := fun i : Stable M r d => i.val.2.1
  let b := fun i : Stable M r d => (m i, a i)
  have s := From.self a
  have z : From (fun i : Stable M r d => (a i).1.1) m (readPrice M) :=
    read_length (fun i j => stream_positive i.val.2.2 (Nat.le_of_lt_succ i.val.2.1.isLt) hc false j)
  have f : From a b (readPrice M) := by
    simpa only [Nat.zero_add,Nat.add_zero] using! (s.fst.fst.trans z).pair s
  have u := From.self b
  have k : From b (fun i => i.val.1.1) (price M) :=
    count u.fst u.snd.snd.fst (fun i => i.property)
  exact f.trans ((k.pair u.snd.snd).pair u.snd.fst)

def erasePrice (M : ℕ) := 192*(0+(readPrice M+price M)) +
  3*(width ((Fin (M+1) × Bus M) × Bus M) + width (Bus M × Bus M))

theorem erase_exact (hc : r+d ≤ 2*M) :
    Reach (fun i : Stable M r d => ket (code (merged i.val)))
      (fun i => ket (inputBits i.val)) (erasePrice M) := by
  have s := From.self (fun i : Stable M r d => merged i.val)
  have f : From (fun i : Stable M r d => merged i.val) (fun i => ready i.val) 0 :=
    s.snd.pair s.fst.snd
  exact Reach.of_from f (restore hc)

theorem erase_on_support (hc : r+d ≤ 2*M) (h w v : ℕ) (t : ℝ) :
    Reach (fun ψ : Words (Source M r d h w) =>
        ∑ i, preGood M w r d h v t ψ i • ket (code (merged i)))
      (fun ψ => loadInput (preGood M w r d h v t ψ)) (erasePrice M) := by
  obtain ⟨N,hx,hy,ha,hb,c,hc',e⟩ := erase_exact hc
  refine ⟨N,hx,hy,ha,hb,c,hc',?_⟩
  intro ψ
  simp only [loadInput,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : preGood M w r d h v t ψ i = 0
  · rw [he,zero_smul,zero_smul]
  · exact congrArg (fun y => preGood M w r d h v t ψ i • y)
      (e ⟨i, clocks_on_support ψ i he⟩)

end FourierSchur.RowRecursionInsert

end
end

-- Row Recursion Exit
section

/-! Algorithm 5.2 on the physical row-extension ports. Both endpoint
norms are computed independently of the approximate circuit. Regrouping
repeated column indices preserves interference, including cancellation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model RectShift AppendInsert NandCompiler
open RowCut (Words)
variable {M r d h w : ℕ} {G δ : ℝ}

theorem entry_norm (hd : 2 ≤ d) (hsize : r+d ≤ 2*M)
    (ψ : Words (Source M r d h w)) :
    ‖entry (by omega) ψ‖ = ‖ψ‖ := by
  obtain ⟨N,hx,hy,_,_,c,_,he⟩ :=
    RowRecursionLength.extension_entry (by omega) hsize h w
  have e := congrArg norm (he ψ)
  rw [(run c).norm_map,(ReachPad hx).norm_map,(ReachPad hy).norm_map,
    start_norm hd hsize zero_lt_one] at e
  exact e

/-- With no rows left to append, the entry is the full output prefixed
by a zero path register. Removing this prefix preserves the norm. -/
theorem exit_norm (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (ψ : Words (Source M r d h w)) :
    ‖∑ x, ψ x • RectEncoder.output (by omega : 1 ≤ r+(d+h)) (AppendPort.label x)‖ =
      ‖ψ‖ := by
  have hi := entry_norm (r:=r) (d:=d+h) (h:=0) (w:=w) (by omega) hsize ψ
  have eq : entry (r:=r) (d:=d+h) (h:=0) (w:=w) (by omega) ψ =
      front (zeros (BitCircuit.width (Bus M)))
        (∑ x, ψ x • RectEncoder.output (by omega : 1 ≤ r+(d+h)) (AppendPort.label x)) := by
    rw [entry,RectMiddle.front_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hl : AppendPort.lower r (d+h) 0 x = zeros (BitCircuit.width (Bus M)) :=
      RowHalving.empty_lower r (d+h) 0 x
    have hr : restrict r (d+h) 0 x = x := RowHalving.restrict_weaken r (d+h) 0 x
    rw [hl,hr,RectMiddle.front_smul]
  rw [eq,front,LinearIsometry.norm_map] at hi
  exact hi

theorem grouped {I X : Type} [Fintype I] [Fintype X] {n : ℕ}
    (f : I → X) (a : I → ℂ) (x : X → Space n) :
    let ψ : Words X := WithLp.toLp 2 (fun j => ∑ i, if j = f i then a i else 0)
    ∑ j, ψ j • x j = ∑ i, a i • x (f i) :=
  RectShift.group f a x

/-- The same circuit realizes the extension on arbitrary finite linear
combinations, with no additional gates or change in relative error. -/
theorem extension_of_step {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu)
      (fun ψ => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)) G δ) :
    AppendPort.Extension M r d h w hu hs G δ := by
  let src := fun x : Source M r d h w => front (AppendPort.lower r d h x)
    (RectEncoder.output hu (AppendPort.label (restrict r d h x)))
  let dst := fun x : Source M r d h w => RectEncoder.output hs (AppendPort.label x)
  have hi (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • src x‖ = ‖ψ‖ :=
    entry_norm hd (by omega) ψ
  have ho (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • dst x‖ = ‖ψ‖ :=
    exit_norm hd hsize ψ
  change Move src dst G δ
  obtain ⟨N,hx,hy,c,hg,hc⟩ := he
  refine ⟨?_,N,hx,hy,c,hg,?_⟩
  · intro I _ f a
    rw [← grouped f a src,← grouped f a dst,hi,ho]
  · intro I _ f a
    rw [← grouped f a src,← grouped f a dst,hi]
    exact hc _

end FourierSchur.RowRecursion

end
end

-- Row Recursion Guard
section

/-! One physical control for lines 5–7, with arbitrary stopped input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler Control ShuffleLift BitCircuit
open RowRecursionBoundary (branches packed zero_control)
open RowCut (Words)
open AppendInsert (Source)

variable {M r d h w v N m : ℕ} {t G δ : ℝ}

def Guarded (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (y : Words (Source M r d h w) → Space m)
    (G δ : ℝ) : Prop :=
  ∃ K, ∃ hx : region M d ≤ K, ∃ hy : m ≤ K, ∃ c : Circuit (K+1),
    let hp : flagged M d ≤ K+1 := by unfold flagged; unfold region at hx; omega
    (c.length:ℝ) ≤ G ∧
    (∀ ψ, ‖run c (ReachPad hp (ideal hd t v ψ)) -
      ReachPad (hy.trans (Nat.le_add_right K 1)) (y ψ)‖ ≤ δ * ‖ψ‖) ∧
    (∀ u : Words (Upper M r d),
        run c (ReachPad hp (liftWords (fun i => branchBits hd i true) u)) =
          slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) u)))

theorem guard_suffix (hd : 1 ≤ d) {y : Words (Source M r d h w) → Space m}
    (s : Step (fun ψ => ‖ψ‖) (packed hd t v) y G δ) :
    Guarded hd t v y (1+22*G) δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := s
  obtain ⟨a,ha,ea⟩ := positioned hd hx r
  obtain ⟨u,hu,eu⟩ := zero_control c
  refine ⟨N,hx,hy,a++u,?_,?_,?_⟩
  · rw [append_cost,Nat.cast_add]
    exact add_le_add (by exact_mod_cast ha)
      (le_trans (b:=22*(c.length:ℝ)) (by exact_mod_cast hu)
        (mul_le_mul_of_nonneg_left hc (by norm_num)))
  · intro ψ
    have h₀ (z : Space N) : slot (flat N 1) (fun _ => false) z = branches z 0 :=
      by rw [branches,map_zero,add_zero]
    rw [run_append,ideal,ea,h₀,eu,empty_last,
      ← ReachPad_comp hy (Nat.le_add_right N 1),← map_sub,LinearIsometry.norm_map]
    exact he ψ
  · intro z
    have h₁ (x : Space N) : slot (flat N 1) (fun _ => true) x = branches 0 x :=
      by rw [branches,map_zero,zero_add]
    rw [run_append,ea,h₁,eu,map_zero]

theorem Guarded.step {hd : 1 ≤ d} {y : Words (Source M r d h w) → Space m}
    (s : Guarded hd t v y G δ) :
    Step (fun ψ => ‖ψ‖) (ideal hd t v) y G δ := by
  obtain ⟨N,hx,hy,c,hc,he,_⟩ := s
  exact ⟨N+1,by change flagged M d ≤ N+1; unfold flagged; unfold region at hx; omega,
    hy.trans (Nat.le_add_right N 1),c,hc,he⟩

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Iso
section

/-! The source and destination families at step 6 are isometric on the
entire live subspace independently of the implementation of the child
encoder or of the Hecke transformation. This includes repeated masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler BitCircuit CutWidthProjection AppendInsert
open RowRecursion (liftWords lift_norm same_mask)
open RowRecursionTail (bits bits_inj)
open RowCut (Words)
open CutLaw (act act_apply)
variable {M r c v d h w : ℕ} {t : ℝ}

def address (i : Live M r c v) :=
  NandCompiler.join (code (tag i.val)) (RectEncoder.input (AppendPort.resize (res i) (bound i)))

theorem address_inj (hs : r+c ≤ 2*M) :
    Function.Injective (address (M:=M) (r:=r) (c:=c) (v:=v)) := by
  rintro ⟨⟨k,⟨m,a,b⟩,x⟩,hx⟩ ⟨⟨l,⟨n,e,f⟩,y⟩,hy⟩ eq
  rw [address,address,Fisher.join_eq] at eq
  have ht := BitCircuit.Encoding.inj eq.1
  have hk : k = l := congrArg Prod.fst ht
  subst l
  have hq := RectEncoder.injective eq.2
  have hm : m = n := Fin.ext (congrArg (fun z => z.val.1.val) hq)
  subst n
  have ha : a = e := same_mask (j:=m) (Nat.le_of_lt_succ k.isLt) hs
    (congrArg (fun z => z.2.1) ht)
  have hb : b = f := same_mask (j:=m) (Nat.le_of_lt_succ k.isLt) hs
    (congrArg (fun z => z.2.2) ht)
  subst e
  subst f
  rcases x with ⟨⟨s,hsx⟩,p⟩
  rcases y with ⟨⟨s',hsy⟩,q⟩
  have he := congrArg Subtype.val hq
  simp only [AppendPort.resize,res] at he
  have hh := eq_of_heq (Sigma.mk.inj he).2
  have he' : s = s' := (Sigma.mk.inj hh).1
  subst s'
  have hep : p = q := eq_of_heq (Sigma.mk.inj hh).2
  subst q
  rfl

theorem input_norm (hs : r+c ≤ 2*M) (α : Words (Live M r c v)) :
    ‖∑ i, α i • input i‖ = ‖α‖ :=
  lift_norm address (address_inj hs) α

def extend (α : Words (Live M r c v)) : Words (Outputs M r c) :=
  WithLp.toLp 2 (fun i => if hi : postWidth i ≤ v then α ⟨i,hi⟩ else 0)

theorem extend_norm (α : Words (Live M r c v)) : ‖extend α‖ = ‖α‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,← Fintype.sum_subtype_add_sum_subtype (fun i => postWidth i ≤ v)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Outputs M r c // ¬postWidth i ≤ v})),add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : extend α i.val = α i := dif_pos i.property
    rw [h]
  · intro i _
    have h : extend α i.val = 0 := dif_neg i.property
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem output_sum (hc : 1 ≤ c) (t : ℝ) (α : Words (Live M r c v)) :
    liftWords (bits hc) (act (encoder M r c t) (extend α)) = ∑ i, α i • output hc t i := by
  simp only [liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => postWidth i ≤ v)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Outputs M r c // ¬postWidth i ≤ v})),add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : extend α i.val = α i := dif_pos i.property
    rw [← live_column,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h,mul_comm (encoder M r c t j i.val),mul_smul]
  · intro i _
    have h : extend α i.val = 0 := dif_neg i.property
    simp only [h,mul_zero,zero_smul,Finset.sum_const_zero]

theorem output_norm (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (α : Words (Live M r c v)) :
    ‖∑ i, α i • output (by omega) t i‖ = ‖α‖ := by
  rw [← output_sum (by omega) t α,lift_norm _ (bits_inj hc hs),iso_norm _ (encoder_iso ht ..),extend_norm]

theorem start_norm (hs : r+(d+h) ≤ 2*M) (v : ℕ) (t : ℝ) (ψ : Words (Source M r d h w)) :
    ‖start t v ψ‖ = ‖postGood M w r d h v t ψ‖ := by
  let α : Words (Live M r (d+h) v) := WithLp.toLp 2
    (fun i => postGood M w r d h v t ψ i.val)
  have he : extend α = postGood M w r d h v t ψ := by
    apply PiLp.ext
    intro i
    by_cases hi : postWidth i ≤ v
    · exact dif_pos hi
    · have hz : postGood M w r d h v t ψ i = 0 := by rw [postGood,project_at,if_neg hi]
      exact (dif_neg hi).trans hz.symm
  exact (input_norm hs α).trans ((extend_norm α).symm.trans (congrArg norm he))

theorem grouped {I X : Type} [Fintype I] [Fintype X] {n m : ℕ}
    (x : X → Space n) (y : X → Space m)
    (h : ∀ α : Words X, ‖∑ i, α i • x i‖ = ‖∑ i, α i • y i‖)
    (f : I → X) (a : I → ℂ) :
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
  rw [← RectShift.group f a x,← RectShift.group f a y]
  exact h (WithLp.toLp 2 (fun j => ∑ i, if j = f i then a i else 0))

/-- Grouping permits repeated inputs and cancellation, irrespective of
the implementation of E. -/
theorem isometry (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    {I : Type} [Fintype I] (f : I → Live M r c v) (a : I → ℂ) :
    ‖∑ i, a i • input (f i)‖ = ‖∑ i, a i • output (by omega) t (f i)‖ := by
  exact grouped input (output (by omega) t)
    (fun α => (input_norm hs α).trans (output_norm hc hs ht α).symm) f a

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Trans Bridge
section

/-! Convert a circuit on the promised permutation subspace into a circuit
on arbitrary rectangular labels. The inverse Fourier transform supplies
the complete unit sphere, including entanglement of different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift GateBounds
open RectEncoder (Label input output)
open InitLaunch (Domain)
open YoungForm (young)
open FourierCode (code)
open RowHalving (permutation)
variable {M d v : ℕ} {g δ : ℝ}

def extend (a : Label M d v → ℂ) (p : Pairs M) : ℂ :=
  if h : Tableaux.height p.2.1 ≤ d ∧ Tableaux.width p.2.1 ≤ v then a ⟨p,h⟩ else 0

theorem extend_at (a : Label M d v → ℂ) (q : Label M d v) : extend a q.val = a q := by
  rw [extend,dif_pos q.property]

theorem extend_sum (a : Label M d v → ℂ) :
    ∑ p, ‖extend a p‖^2 = ∑ q, ‖a q‖^2 := by
  symm
  refine Fintype.sum_of_injective (fun q : Label M d v => q.val)
    Subtype.val_injective _ _ ?_ (fun q => by rw [extend_at])
  intro p hp
  rw [extend,dif_neg (fun h => hp ⟨⟨p,h⟩,rfl⟩)]
  simp

def realize (a : UnitVec (Label M d v)) : Domain M d v := by
  have hn : ‖WithLp.toLp 2 (Coherent.inverse (extend a.val))‖ = 1 := by
    rw [← Coherent.qft_norm,Coherent.qft_inverse,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      PiLp.norm_sq_eq_of_L2]
    exact (extend_sum a.val).trans (a.property.trans (one_pow _).symm)
  refine ⟨⟨Coherent.inverse (extend a.val),hn⟩,?_⟩
  intro p hp
  change qft young (Coherent.inverse (extend a.val)) p = 0
  rw [Coherent.qft_inverse,extend,dif_neg]
  omega

theorem realize_eq (a : UnitVec (Label M d v)) : coeff (realize a) = a.val := by
  funext q
  change qft young (Coherent.inverse (extend a.val)) q.val = a.val q
  rw [Coherent.qft_inverse,extend_at]

theorem input_norm (a : Label M d v → ℂ) :
    ‖∑ q, a q • ket (input q)‖^2 = ∑ q, ‖a q‖^2 := by
  let e : Label M d v ↪ Bits (code M).wires := ⟨input,RectEncoder.injective⟩
  rw [← SchurCode.load_norm_sq e a,SignPost.load_eq]
  rfl

theorem output_norm (hd : 2 ≤ d) (a : Label M d v → ℂ) :
    ‖∑ q, a q • output (by omega : 1 ≤ d) q‖^2 = ∑ q, ‖a q‖^2 := by
  let x := WithLp.toLp 2 a
  have hx : ‖x‖^2 = ∑ q, ‖a q‖^2 := PiLp.norm_sq_eq_of_L2 _ x
  by_cases hz : ‖x‖ = 0
  · have e : a = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hz)
    simp [e]
  let z := (‖x‖:ℂ)⁻¹
  have hn : ‖z‖ = ‖x‖⁻¹ := by simp [z]
  have hp : ∑ q, ‖z * a q‖^2 = 1 := by
    simp only [norm_mul,mul_pow,← Finset.mul_sum]
    rw [← hx,hn,← mul_pow,inv_mul_cancel₀ hz,one_pow]
  let b : UnitVec (Label M d v) := ⟨fun q => z * a q,hp⟩
  have e := RowHalving.target_norm hd (realize b)
  rw [permutation_eq hd,realize_eq] at e
  simp only [b,mul_smul,← Finset.smul_sum,norm_smul,hn] at e
  have ee := congrArg (fun y : ℝ => ‖x‖ * y) e
  rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul,mul_one] at ee
  rw [ee,hx]

theorem of_domain (hd : 2 ≤ d)
    (h : Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ) :
    Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ := by
  apply RectShift.normalized input_norm (output_norm hd)
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  refine ⟨N,hx,hy,c,hc,fun a => ?_⟩
  have e := he (realize a)
  rw [fourier_eq,permutation_eq hd,realize_eq] at e
  exact e

end FourierSchur.RecursionNodeTrans

end
end

-- Recursion Node Trans Root
section

/-! The final root conversion. An encoder for the root rectangle and a
single V of that size give the narrow Fourier transform and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model RectShift NandCompiler
open GateBounds (Pairs Images load qft narrow)
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
open YoungForm (young)
variable {M v : ℕ} {g G δ ε : ℝ}

theorem all_height (p : Pairs M) : Tableaux.height p.2.1 ≤ M := by
  simpa only [SignPostSwap.flip,Transpose.width_eq] using
    GateBounds.all_width (SignPostSwap.flip p)

theorem root (hm : 2 ≤ M)
    (enc : Move (fun q : Label M M v => ket (input q)) (output (by omega : 1 ≤ M)) g δ)
    (a : RoutedBoth (fun x : Domain M M v => InitWires.src x.val) (permutation hm) G ε) :
    (narrow Main.data M v).both (G+g) (ε+δ) := by
  have r : Routed (fun x : Domain M M v => InitWires.src x.val) (permutation hm) G ε := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := a
    exact ⟨N,hx,hy,c,hc,fun x => (he x).1⟩
  obtain ⟨k,C,hC,he⟩ := (r.trans (child hm enc).symm).extract
  apply GateBounds.reverse
  refine ⟨k,C,hC,?_⟩
  rintro _ _ ⟨x,hx,rfl,rfl⟩ hn
  change ‖load (FourierCode.code M).input x‖ = 1 at hn
  rw [Coherent.load_norm] at hn
  have hs : InitPromise.support M v (⟨x,hn⟩ : InitLayout.Input M) := by
    intro p hp
    exact hx p (not_le.mpr (hp.resolve_left (not_lt.mpr (all_height p))))
  exact he ⟨⟨x,hn⟩,hs⟩

theorem root_capped (hm : 2 ≤ M) (hv : 1 ≤ v)
    (enc : Encoder M M v (by omega) g δ)
    (a : RoutedBoth (fun x : Domain M M v => InitWires.src x.val) (permutation hm) G ε) :
    (narrow Main.data M v).both (G+g) (ε+δ) := by
  unfold Encoder cap at enc
  rw [min_eq_left (Nat.le_mul_of_pos_right M hv)] at enc
  exact root hm enc a

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Scale
section

/-! Algorithm 5.3, Appendix D.4. Both rectangles used at the terminal
inverse extension fit the original capacity. Their widths are exactly
the cut width, even when the ceiling is active. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width rows boundary child retained)
variable {L M r v : ℕ} {A C : ℝ}

structure Input (L M r v : ℕ) : Prop where
  scale : 2 ≤ L
  large : (L^5)^2 ≤ 4*r
  narrow : v ≤ 3*r
  site : r ≤ M
  area : M ≤ r*v

abbrev base (L r : ℕ) := r + delta L r
abbrev rect (L M r v : ℕ) := 3 * delta L r * width M r v

theorem data (h : Input L M r v) :
    32 ≤ L^5 ∧ L^5 ≤ r ∧ 2 ≤ r ∧ 2 ≤ M ∧ 1 ≤ v ∧ 1 ≤ delta L r ∧
    8 * delta L r ≤ r ∧ r < base L r ∧ base L r ≤ 2*r := by
  have hl : 32 ≤ L^5 := Nat.pow_le_pow_left h.scale 5
  have hs : L^5 ≤ r := by nlinarith only [h.large,hl]
  have hd := Encoding.up_pos (by omega : 0 < r) (by omega : 0 < L^5)
  have hm := h.site
  have hv : 1 ≤ v := by
    by_contra! hv
    have hh := h.area
    rw [show v = 0 by omega, mul_zero] at hh
    omega
  have hc := (Encoding.boundary (v:=v) (by omega : 16 ≤ L^5) hs hm).1
  unfold base delta
  exact ⟨hl,hs,by omega,by omega,hv,hd,hc,by omega,by omega⟩

theorem extension (h : Input L M r v) :
    RowRecursionPrice.Input L M r (base L r) v :=
  ⟨h.scale,h.large,(data h).2.2.2.2.2.2.2.1, (data h).2.2.2.2.2.2.2.2,h.narrow,h.site,
    h.area.trans (Nat.mul_le_mul_right v (Nat.le_add_right _ _))⟩

theorem cut (h : Input L M r v) :
    retained L r + 2*delta L r = r ∧
    retained L r + (2*delta L r + delta L r) = base L r ∧
    rows L r (base L r) = 3*delta L r ∧
    1 ≤ width M r v ∧ width M r v ≤ v := by
  obtain ⟨_,_,_,hd,_,hs,_⟩ := RowRecursionPrice.cut_ok (extension h)
  obtain ⟨hv,hv',_⟩ := RowRecursionPrice.width_ok (extension h)
  unfold base at *
  exact ⟨hd,by omega,by omega,hv,hv'⟩

theorem areas (h : Input L M r v) :
    1 ≤ boundary L M r v ∧ 1 ≤ rect L M r v ∧
    L^5 * boundary L M r v ≤ 12*M ∧ L^5 * rect L M r v ≤ 18*M ∧
    boundary L M r v ≤ M ∧ rect L M r v ≤ M ∧
    child L M r (base L r) v = rect L M r v := by
  obtain ⟨h1,h2,h3⟩ := RowRecursionPrice.boundary_ok (extension h)
  obtain ⟨hc,hb,_,_,_,hd,_⟩ := data h
  obtain ⟨_,_,he,hv,_⟩ := cut h
  have hw : L^5 * rect L M r v ≤ 18*M :=
    (Encoding.boundary (v:=v) (by omega : 16 ≤ L^5) hb h.site).2
  have hm : rect L M r v ≤ M := by
    have := Nat.mul_le_mul_right (rect L M r v) hc
    omega
  refine ⟨h1,Nat.mul_pos (by omega : 0 < 3*delta L r) hv,h2,hw,h3,hm,?_⟩
  rw [child,he]
  exact min_eq_right hm

/-- The three calls in the inverse child and the three in the boundary
encoder are all charged, with the original width-v Fourier promise. -/
def fourier (L M r v : ℕ) :=
  List.replicate 3 (rect L M r v,v) ++ List.replicate 3 (boundary L M r v,v)

theorem six (h : Input L M r v) :
    (fourier L M r v).length = 6 ∧
    (∀ a ∈ fourier L M r v, 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 = v) ∧
    L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M := by
  obtain ⟨hb,hr,h₁,h₂,h₃,h₄,_⟩ := areas h
  refine ⟨rfl,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
      exact ⟨hr,h₄,rfl⟩
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
      exact ⟨hb,h₃,rfl⟩
  · change L^5 * (rect L M r v + (rect L M r v + (rect L M r v +
        (boundary L M r v + (boundary L M r v + (boundary L M r v + 0)))))) ≤ _
    simp only [add_zero,mul_add]
    omega

theorem terminal_scale (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L)) :
    (M:ℝ) ≤ Real.exp (C*L) ∧
    ((base L r * v:ℕ):ℝ) ≤ Real.exp ((C+1)*L) ∧
    r ≤ base L r + v := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := data h
  refine ⟨(Nat.cast_le.mpr h.area).trans ha,?_,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  have hp : base L r * v ≤ 2*(r*v) :=
    (Nat.mul_le_mul_right _ he).trans_eq (mul_assoc ..)
  exact (Nat.cast_le.mpr hp).trans (QueryPulseThreshold.doubled
    (le_trans (by decide) h.scale) ha)

end FourierSchur.RowHalvingScale

end
end

-- Pulse Coordinate Cell
section

/-! # Appendix H.1: varying a group matrix within one grid cell
One selected oscillator contributes to a forward entry. The conjugate
uses the same cell. There is no sum over the number of groups in the
resulting perturbation estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse HaarQuadrature FockFields Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r : ℕ}

def forward (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) : ℂ :=
  ∑ m : Mode g r, if letterIndex i = src m ∧ letterIndex j = dst m then scalar p u m else 0

theorem coord_forward (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) :
    coord p u i j = forward p u i j + star (forward p u j i) := by
  rw [coord,Matrix.of_apply,forward,forward,star_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  simp only [apply_ite star,star_zero,and_comm]

theorem forward_one (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) :
    forward p u i j =
      if blockOK false false (i.1,j.1) ∧ i.2.1 = j.2.1 then
        p.phase * axisEntry u false (mode p.array false j.2.1 i.2.2 j.2.2) else 0 := by
  let m : Mode g r := mode p.array false j.2.1 i.2.2 j.2.2
  rw [forward,sum_eq_single_of_mem m (mem_univ _)]
  · have h := HaarExpand.hit false p.array i j m
    have hm : m.1 = p.array := rfl
    simp only [Bool.false_eq_true,if_false,hm,and_true,show mode p.array false j.2.1
      i.2.2 j.2.2 = m from rfl] at h
    rw [scalar,HaarPulse.select,if_pos hm,if_congr h rfl rfl]
  · intro n _ hn
    split
    next h =>
      have he : n.1 ≠ p.array := by
        intro he
        exact hn ((HaarExpand.hit false p.array i j n).mp ⟨h,he⟩).2
      simp [scalar,HaarPulse.select,he]
    · rfl

theorem axis_dist (u v : Point g r) {δ : ℝ} (hu : ∀ m, |u m - v m| ≤ δ)
    (m : Mode g r) :
    ‖axisEntry u false m - axisEntry v false m‖ ≤ ‖normFactor r‖ * (2*δ) := by
  rw [axisEntry,axisEntry,← mul_sub,add_sub_add_comm,← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [phase,Bool.false_eq_true,if_false,Complex.norm_I,one_mul,two_mul]
  exact add_le_add (hu _) (hu _)

theorem forward_dist (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1)
    (u v : Point g r) {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ m, |u m - v m| ≤ δ)
    (i j : Alphabet g r) :
    ‖forward p u i j - forward p v i j‖ ≤ ‖normFactor r‖ * (2*δ) := by
  rw [forward_one,forward_one]
  split
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (axis_dist u v hu _)
  · rw [sub_zero,norm_zero]
    positivity

theorem block_dist (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (u v : Point g r) {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ m, |u m - v m| ≤ δ) :
    ‖block p a u - block p a v‖ ≤ (2*r : ℕ) * (2*(‖normFactor r‖ * (2*δ))) := by
  have h := RoundedTaylor.entry_error (block p a u - block p a v)
    (show 0 ≤ 2*(‖normFactor r‖ * (2*δ)) by positivity)
  rw [Fintype.card_fin] at h
  apply h
  intro i j
  rw [Matrix.sub_apply,block,block,Matrix.submatrix_apply,Matrix.submatrix_apply,
    coord_forward,coord_forward,add_sub_add_comm,two_mul (‖normFactor r‖ * (2*δ))]
  refine (norm_add_le _ _).trans (add_le_add (forward_dist p hp u v hδ hu _ _) ?_)
  rw [← star_sub,norm_star]
  exact forward_dist p hp u v hδ hu _ _

variable {N : ℕ} [NeZero N]

def midpoint (z : Axis g r → ZMod N) : Point g r := fun i => Grid.center (z i)

def box (z : Axis g r → ZMod N) : Set (Point g r) :=
  {u | ∀ i, u i ∈ Grid.cell (Grid.spacing N) (Grid.signed (z i))}

omit [NeZero N] in
theorem midpoint_dist (z : Axis g r → ZMod N) {u : Point g r} (hu : u ∈ box z) (m : Axis g r) :
    |midpoint z m - u m| ≤ Grid.spacing N / 2 := by
  obtain ⟨h₁,h₂⟩ := hu m
  rw [midpoint,Grid.center,abs_le]
  constructor <;> linarith

theorem box_error (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (z : Axis g r → ZMod N) {u : Point g r} (hu : u ∈ box z) :
    ‖block p a (midpoint z) - block p a u‖ ≤ 2 * Real.sqrt (2*(r:ℝ)) * Grid.spacing N := by
  have hs := Grid.spacing_pos N
  refine (block_dist p hp a (midpoint z) u (half_pos hs).le (midpoint_dist z hu)).trans_eq ?_
  rw [normFactor,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  let R := 2*(r:ℝ)
  have he : R * (Real.sqrt R)⁻¹ = Real.sqrt R := by
    rw [← div_eq_mul_inv,Real.div_sqrt]
  change R * (2*((Real.sqrt R)⁻¹ * (2*(Grid.spacing N/2)))) = 2 * Real.sqrt R * Grid.spacing N
  conv_rhs => rw [← he]
  ring

end FourierSchur.PulseCoordinate

end
end

-- Interaction Layer Ledger Budget
section

/-! Aggregate a rectangular grid of pulses at the actual call precision.
The first ledger pays for ordinary gates, routing and the workspace.
The second pays only squared device dimensions. Neither sums over lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPulseThreshold QuerySegmentsBank QueryPhysical QueryPulse

variable {A δ : ℝ} {L M r t G g d D : ℕ}

def steps (L r : ℕ) (A : ℝ) := L^pulseDegree (A+6) 1 r

def priceBound (M L r t : ℕ) (A : ℝ) := M * L^(pulseDegree (A+6) 1 r + 4*t + 18)

theorem frame_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) :
    L^6*(steps L r A*(g+g)) + L^6*(steps L r A*capBill M)*G ≤
      priceBound M L r t A := by
  have hb := gate_cost hL (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L)) ht
    (Nat.zero_le _) hG (Nat.zero_le _) hg
  have hh : g+g+capBill M*G ≤ price M 0 G 0 g := by
    unfold price QueryPhysical.fee
    rw [add_zero,mul_one]
    omega
  calc
    _ = L^6*(steps L r A*(g+g+capBill M*G)) := by ring
    _ ≤ L^6 * (M * L^(pulseDegree (A+6) 1 r + 4*t + 12)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hh).trans hb)
    _ = priceBound M L r t A := by
      rw [priceBound,show pulseDegree (A+6) 1 r + 4*t + 18 =
        pulseDegree (A+6) 1 r + 4*t + 12 + 6 by omega,pow_add _ _ 6]
      ring

theorem frame_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*capBill M):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by
  have hh := precision hL (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))
    (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L)) hD hδ
  have ht : (steps L r A:ℝ)*accuracy (callBits L (A+6) 1 r) M d D δ ≤ Real.exp (-(A+6+1)*L) :=
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
      (call_tolerance (L:=L) (d:=pulseDegree (A+6) 1 r) le_rfl (A+6+1))
  have hu : ((L^6:ℕ):ℝ) * Real.exp (-(A+6)*L) ≤ Real.exp (-A*L) := by
    simpa only [Nat.cast_ofNat] using (call_tolerance (L:=L) (d:=6) le_rfl A)
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← mul_add]
  unfold accuracy at ht
  apply le_trans _ hu
  exact mul_le_mul_of_nonneg_left (by linarith [three_errors (base hL).1 (A+6)])
    (Nat.cast_nonneg _)

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Tick
section

/-! A rectangular timing grid for unequal word lengths. A column consists
of signed, digitized pulses and idle branches. The common clock is
independent of the input amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Path (R : E → E → Prop) : ℕ → E → E → Prop
  | 0, x, y => x = y
  | a+1, x, y => ∃ u, R x u ∧ Path R a u y

theorem Path.stationary {R : E → E → Prop} (h : ∀ x, R x x) (n : ℕ) (x : E) :
    Path R n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨x,h x,ih⟩

theorem Path.pad {R : E → E → Prop} (h : ∀ x, R x x)
    {x y : E} (u : Path R m x y) (hm : m ≤ n) : Path R n x y := by
  induction n, hm using Nat.le_induction with
  | base => exact u
  | succ _ _ ih => exact ⟨x,h x,ih⟩

theorem Path.together {V : I → Type} {R : ∀ i, V i → V i → Prop} {x y : ∀ i, V i}
    (h : ∀ i, Path (R i) n (x i) (y i)) :
    Path (fun u v : ∀ i, V i => ∀ i, R i (u i) (v i)) n x y := by
  induction n generalizing x with
  | zero => exact funext h
  | succ n ih =>
    simp only [Path] at h
    choose z hz he using h
    exact ⟨z,hz,ih he⟩

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Allowed D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by
  rcases h with rfl|⟨s,_,hi,ha,i,t,_,u,rfl,rfl⟩
  · rfl
  · rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (pulses s.H hi ha).norm i _ _

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by
  refine ⟨x,Path.stationary (R:=Tick (k:=k) (d:=d) (X:=X) D w m) (fun _ => Or.inl rfl) n x,?_,fun _ => rfl⟩
  intro a
  rw [sub_self,norm_zero]
  positivity

theorem tick_script (s : Stage k d) (hs : Allowed D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by
  induction z generalizing u with
  | nil => rfl
  | cons b z ih =>
    obtain ⟨i,t⟩ := b
    simp only [decode,List.map_cons] at hz
    have ht : |val t| ≤ 1 := hz _ List.mem_cons_self
    have h := ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))
      (fun a => (pulses s.H hi ha).P i (val t) (u a))
    simp only [decode,List.map_cons,evolve,mul_one,Module.End.mul_apply,List.length_cons]
    exact ⟨_,.inr ⟨s,hs,hi,ha,i,t,ht,u,rfl,rfl⟩,h⟩

theorem actual_row (s : Stage k d) (hs : Allowed D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by
  obtain ⟨hu,hi,ha,z,_,hl,_,ht,_,he⟩ := hw
  let j := QuerySegmentsLayer.bits L p r A C
  have hq : decode (encode false j z) = quantize j z := decode_encode false j z ht
  have hh : (encode false j z).length ≤ L^exponent p r A C := by
    simpa only [encode,Bool.false_eq_true,if_false,List.length_map,exponent] using hl
  choose u e using hv
  have ev : v = fun a => embed (source k) (s.T w) (u a) := (funext e).symm
  rw [ev]
  have h := tick_script s hs hi ha (encode false j z) (by rw [hq];exact ht) u
  rw [hq] at h
  refine ⟨_,Path.pad (R:=Tick (k:=k) (d:=d) (X:=X) D w j) (fun _ => Or.inl rfl) h hh,?_,?_⟩
  · intro a
    rw [LinearIsometry.norm_map]
    exact (he (u a)).1
  · exact fun _ => ContinuousLinearMap.norm_map_of_mem_unitary hu _

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Length Box
section

/-! Exact adapters for the coherent length clock and the sector carrier
used by QuerySegmentsSession. Both copies of the lengths survive. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RoutingCircuit
open PrefixCoordinates (β Sites)
open QuerySegmentsRotation (source)
open QuerySegmentsTargets (Reg)
open RectRegisters (A)
open AlphabetMask (Pair)
open SmallCycleControl (off registers tagged)
open SchurControl (store)
open SmallCapacity (Approx)
open PhaseLogCalls (Query)
variable {M k d : ℕ} {X : Type} {δ : ℝ} {G : ℕ}

def box (hd : 1 ≤ d) (x : Amps M d) (k : Fin (M+1)) : Space (A M d+A M d) :=
  ∑ u, x k u • ket (code (port hd k u))

theorem port_code (hd : 1 ≤ d) (k : Fin (M+1)) (u : Pair k.val d) :
    code (port hd k u) = addresses hd (M:=M) ⟨k,u⟩ := by
  rw [port,HodgeLift.code_prod,pad_code,pad_code]
  rfl

def tagFee (M d : ℕ) := 192*2+3*((A M d+A M d)+(registers M+(A M d+A M d)))

theorem tag_block (hd : 1 ≤ d) :
    Reach (fun i : Block M d => ket (addresses hd i))
      (fun i => tagged (off i.1) (ket (addresses hd i))) (tagFee M d) := by
  let u := fun i : Block M d => port hd i.1 i.2
  let v := fun i : Block M d => ((i.1,false),u i)
  have h := From.self u
  have f : From u v 2 := (h.fst.fst.pair (LabelRankBits.const u false)).pair h
  have b : From v u 0 := (From.self v).snd
  have t := Reach.of_from f b
  have e (i : Block M d) : code (v i) = join (off i.1) (addresses hd i) := by
    rw [show v i = ((i.1,false),port hd i.1 i.2) from rfl,HodgeLift.code_prod,port_code]
    rfl
  simp only [e,u,port_code] at t
  simp only [tagged,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  exact t

theorem tag_all (hd : 1 ≤ d) :
    Reach (load (M:=M) hd) (fun x => store off (box hd x)) (tagFee M d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,e⟩ := tag_block (M:=M) hd
  refine ⟨N,hx,hy,h₁,h₂,c,hc,?_⟩
  intro x
  simp only [load,map_sum,map_smul,e]
  simp only [Fintype.sum_sigma,store,box,map_sum,map_smul,port_code,tagged]

def small (k : ℕ) (x : Pair k d → ℂ) :=
  ∑ u, x u • ket (code (seq k u))

theorem small_carrier (v : Unit → Reg k d) (x : Pair k d → ℂ)
    (h : ∀ u, v () u = x (β k d u)) :
    QueryPulse.pack (carrier k d) v = small k x := by
  change (∑ i : Unit × (Sites k → Fin d), v i.1 i.2 • ket
    (QueryCapacityPack.label (source k) tag i)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_unique]
  refine Fintype.sum_equiv (β k d) _ _ fun i => ?_
  change v () i • ket _ = _
  rw [h,seq,HodgeLift.code_prod,Equiv.symm_apply_apply]
  rfl

theorem adapt_box (hd : 1 ≤ d) (k : Fin (M+1)) (x : X → Amps M d) :
    Reach (fun i => box hd (x i) k) (fun i => small k.val (x i k)) (adaptFee M d k.val) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,e⟩ := adapt hd k
  exact ⟨N,hx,hy,h₁,h₂,c,hc,fun i => by simp only [box,small,map_sum,map_smul,e]⟩

theorem box_action (hd : 1 ≤ d) (k : Fin (M+1)) (x y : X → Amps M d)
    (hc : QueryPhysical.TwoWay (fun i => small k.val (x i k))
      (fun i => small k.val (y i k)) G δ) :
    Approx (fun i => box hd (x i) k) (fun i => box hd (y i) k)
      ((adaptFee M d k.val:ℝ)+G+adaptFee M d k.val) δ := by
  obtain ⟨a,_,c,hc,_,he⟩ := hc
  exact Approx.surround (adapt_box hd k x) (adapt_box hd k y).symm
    ⟨a,c,by exact_mod_cast hc,fun i => (he i).1⟩

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Route Panel
section

/-! A branch-dependent cut is described by four fields per site. The
address of the group, activity bit, arm and sign are supplied together.
The interval test and local alphabet selection use the input word. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

abbrev Instruction (n : ℕ) := Fin (n+1) × Bool × Bool × Bool

abbrev Panel (n : ℕ) := Fin n → Instruction n

def panel (e : Fin n ≃ S) (o : S → Bool) (rs : Layer S d) : Panel n :=
  fun i => (index e (arms rs (e i)),live rs (e i),side rs (e i),signAt o rs (e i))

def chooseKey (d : ℕ) (i : Fin n) (u : Instruction n × QueryKey.Reg (bits d)) :=
  selectKey (d:=d) i u.1.1 u.1.2.1 u.1.2.2.1 u.2

theorem chooseKey_cost (d : ℕ) (i : Fin n) :
    HasCost (chooseKey d i) (choiceFee n d) := by
  let w := bits d
  let T := Instruction n × QueryKey.Reg w
  have r := HasCost.snd (Instruction n) (QueryKey.Reg w)
  have l := HasCost.fst (Instruction n) (QueryKey.Reg w)
  have s := (HasCost.snd _ _).comp l
  have data := (HasCost.snd _ _).comp r
  have lo := (HasCost.fst _ _).comp data
  have hi := (HasCost.snd _ _).comp data
  have next := (BitArithmetic.add w).comp (lo.pair (HasCost.const T (1 : BitVec w)))
  have wide := (unsigned w).comp (hi.pair next)
  have test := BitArithmetic.gate (· && ·) ((HasCost.fst _ _).comp s) wide
  have valid := ((HasCost.const T true).pair ((HasCost.fst _ _).comp l)).pair data
  have invalid := HasCost.const T (((false,i.castSucc),0,0) : Raw n d)
  have sel := (RoutingCircuit.select (Raw n d)).comp (test.pair (valid.pair invalid))
  have h := sel.pair ((HasCost.fst _ _).comp ((HasCost.snd _ _).comp s))
  have hw : width (Raw n d) = keyBits n d := rfl
  exact h.mono (by rw [hw,choiceFee]; unfold w; omega)

variable {A X : Type} [Encoding A] {f : X → A}
  {rs : X → Layer S d} {o : S → Bool} {e : Fin n ≃ S}

theorem panel_keys (hp : From f (fun a => panel e o (rs a)) 0)
    {x : X → S → Fin d} (hx : From f (fun a => x a ∘ e) 0) (m : ℕ) :
    From f (fun a => encode e (rs a) m (x a ∘ e)) (n * QueryKey.rate n d m) := by
  apply From.tab
  intro i
  have h := ((hp.get i).pair ((hx.get i).map (registers_cost d m))).map (chooseKey_cost d i)
  have he := (RectMark.addr_cost _).comp (HasCost.fst (Raw n d) Bool)
  exact (h.map (he.pair (HasCost.snd (Raw n d) Bool))).weaken
    (by unfold QueryKey.rate; omega)

theorem panel_sign (hp : From f (fun a => panel e o (rs a)) 0) :
    From f (fun a => signAt o (rs a) ∘ e) 0 :=
  From.wires fun i => (hp.get i).snd.snd.snd

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Dynamic
section

/-! Routing a full-alphabet turn with a branch-dependent key. One sorted
join transports the encoded time. Two more joins simultaneously return
all letters and both masks, including the zero-time spare slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit RoutingRecord
open QueryPhysical (Controls wiresCount)
open QueryScan (Input len freq)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters entry)
open InteractionLayerRoute (owner search search_hit search_miss readRows readRows_hit readRows_miss
  mask fullBits fullBits_hit)
open InteractionLayerEvolve (lane word full_word control)
open InteractionLayerLayout (off firstWord idle_code)
open ElementaryFixed (W quant)
open RectMark (addr digits)
open NandCompiler (zeros)
variable {S A : Type} [Encoding A] {M w K N p d : ℕ}

abbrev Letter (A : Type) [Encoding A] := Word (width A)
abbrev Packet (p K d : ℕ) := Controls p K × Tableaux.Word (K+K) d
abbrev Buffer (N p K d : ℕ) :=
  (Fin N → Bool × Letter (W p)) ×
    (Fin (N*K) → Bool × Letter (Fin d)) × (Fin (N*K) → Bool × Letter (Fin d))

def buffer (z : Input (2*M) w) (t : W p) (x : Tableaux.Word (2*M) d)
    (K N : ℕ) : Buffer N p K d :=
  (search z K N (fun _ => addr t),
    readRows z K N false (fun i => addr (x i)),
    readRows z K N true (fun i => addr (x i)))

def cell (r : Buffer N p K d) (a : Fin N) (c : Bool) (j : Fin K) :=
  (if c then r.2.2 else r.2.1) (finProdFinEquiv (a,j))

def sheet (r : Buffer N p K d) (a : Fin N) :=
  ((r.1 a).2, (fun j => (cell r a false j).1), (fun j => (cell r a true j).1),
    fun l : Fin (K+K) => (cell r a (lane K l).1 (lane K l).2).2)

def fields (q : Packet p K d) :=
  (addr q.1.1,q.1.2.2.1,q.1.2.2.2,fun l => addr (q.2 l))

theorem blank_addr {a : A} (ha : code a = zeros (width A)) : addr a = 0 := by
  apply (digits (width A)).injective
  rw [addr,Equiv.apply_symm_apply,ha]
  funext i
  change false = code (0 : Word (width A)) (Fin.cast (SortedJoin.width_word _).symm i)
  rw [SortedJoin.code_word]
  simp

theorem clock_zero (p : ℕ) : addr (0 : W p) = 0 := by
  apply blank_addr
  funext i
  change (0 : BitVec (2*p+4)).getLsbD i.val = false
  simp

theorem digit_zero (hd : 1 ≤ d) : addr (⟨0,hd⟩ : Fin d) = 0 := by
  apply blank_addr
  funext i
  rw [LabelRankBits.code_fin]
  simp [zeros]

variable (hd : 1 ≤ d) (z : Input (2*M) w) (t : W p)
  (e : Fin (2*M) ≃ S) (x : S → Fin d)

def packet (K j : ℕ) : Packet p K d :=
  if h : ∃ i, owner z ⟨K,d,j⟩ i then
    (control z h.choose K t false, word z h.choose e K ⟨0,hd⟩ x)
  else (off p K,firstWord K hd)

theorem packet_sign (K j : ℕ) : (packet hd z t e x K j).1.2.1 = false := by
  unfold packet
  split <;> rfl

theorem packet_code (p : ℕ) (hz : ∀ i, len z i ≤ M) (s : ℝ) (K j : ℕ) :
    fullBits p (fun _ => s) z e ⟨0,hd⟩ (fun _ => false) x ⟨K,d,j⟩ =
      code (packet hd z (quant p s) e x K j) := by
  unfold packet
  split
  · rename_i h
    exact fullBits_hit _ _ _ _ _ _ hz h.choose_spec
  · rename_i hn
    rw [fullBits,dif_neg hn,idle_code]

theorem field_letter (K : ℕ) (i : Fin (2*M)) (a : Fin (K+K)) :
    (entry z (fun l => addr (x (e l))) i (lane K a).1 (lane K a).2.val).2 =
      addr (word z i e K ⟨0,hd⟩ x a) := by
  rw [full_word]
  by_cases h : a ∈ InteractionLayerEvolve.active z i K
  · rw [dif_pos h,entry,dif_pos (Finset.mem_filter.mp h).2]
    rfl
  · have hn : ¬ (lane K a).2.val < freq z i (lane K a).1 :=
      fun ht => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    rw [dif_neg h,entry,dif_neg hn,digit_zero]

theorem sheet_exact (hz : ∀ i, len z i ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) :
    sheet (buffer z t (x ∘ e) K N) a = fields (packet hd z t e x K a.val) := by
  unfold packet
  split
  · rename_i h
    have hc (c : Bool) (j : Fin K) :
        cell (buffer z t (x ∘ e) K N) a c j =
          entry z (fun k => addr (x (e k))) h.choose c j.val := by
      cases c <;> exact readRows_hit hz hk a ha h.choose_spec j _ _
    have hm (c : Bool) :
        (fun j => (cell (buffer z t (x ∘ e) K N) a c j).1) = mask z h.choose K c := by
      funext j
      rw [hc]
      unfold entry mask
      split <;> rename_i hq <;> simp [hq]
    refine Prod.ext ?_ (Prod.ext (hm false) (Prod.ext (hm true) ?_))
    · exact congrArg Prod.snd (search_hit hz hk (fun _ => addr t) a ha h.choose_spec)
    · exact funext fun l => (congrArg Prod.snd (hc (lane K l).1 (lane K l).2)).trans
        (field_letter hd z e x K h.choose l)
  · rename_i h
    have hc (c : Bool) (j : Fin K) : cell (buffer z t (x ∘ e) K N) a c j = (false,0) := by
      cases c <;> exact readRows_miss hz hk a ha h j _ _
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (congrArg Prod.snd (search_miss hz hk (fun _ => addr t) a ha h)).trans (clock_zero p).symm
    · exact funext fun j => congrArg Prod.fst (hc false j)
    · exact funext fun j => congrArg Prod.fst (hc true j)
    · exact funext fun l => (congrArg Prod.snd (hc (lane K l).1 (lane K l).2)).trans
        (digit_zero hd).symm

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Back
section

/-! The inverse sorted join. It depends only on the retained scan key
and the current slot letters. A change of letter values needs no change
of circuit and no copy of the input word. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks pair pair_mem pair_eq_iff)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ} {z : Input (2*M) w}

theorem heads_eq (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) (k : Fin (2*M)) :
    heads z K N a = (true,addr (row (marks z) k)) ↔
      address z k = (K,a.val) := by
  have he := (address_iff hz (pair z k) k).mpr (pair_mem z k)
  constructor
  · intro h
    by_cases h₁ : ∃ i, owner z ⟨K,0,a.val⟩ i
    · obtain ⟨i,hi⟩ := h₁
      rw [heads_hit hz hk _ ha hi] at h
      have hp := addr_inj (congrArg Prod.snd h)
      exact ((address_iff hz _ _).mpr ((row_iff z _ _).mp hp)).symm.trans hi.2
    · have hm : heads z K N a = (false,0) := search_miss hz hk _ _ ha h₁
      rw [hm] at h
      have hf : false = true := congrArg Prod.fst h
      contradiction
  · intro h
    have hi : owner z ⟨K,0,a.val⟩ (pair z k) :=
      ⟨(pair_eq_iff z _ _).mpr (pair_mem z k),he.trans h⟩
    rw [heads_hit hz hk _ ha hi,(row_iff z _ _).mpr (pair_mem z k)]

def reverseTable (m : Marks (2*M)) (h : Fin N → Head M) (K : ℕ) (c : Bool)
    (y : Letters (N*K) b) : Source (width (Pick M)) b (N*K) (2*M) :=
  (fun u =>
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm u
    (pick (h a.1) a.2.val c,y u),sourceTag m)

def collectRows (z : Input (2*M) w) (K N : ℕ) (c : Bool) (y : Letters (N*K) b) :=
  lookup (reverseTable (marks z) (heads z K N) K c y)

theorem reverse_match (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b) (c : Bool) (a : Fin N) (p : Fin K)
    (l : Fin (2*M)) :
    let r := reverseTable (marks z) (heads z K N) K c y
    (r.1 (finProdFinEquiv (a,p))).1 = r.2 l ↔
      address z l = (K,a.val) ∧ QueryScan.pos z l = p.val ∧ (z l).2 = c := by
  have hp : p.val ≤ 2*(2*M) := by have := (bucket_spec hk).1; omega
  have he : idx (2*M) p.val = pos (marks z) l ↔ QueryScan.pos z l = p.val := by
    rw [Fin.ext_iff,idx_val _ hp,pos_val,eq_comm]
  simp only [reverseTable,Equiv.symm_apply_apply,pick,sourceTag,addr_inj.eq_iff,
    Prod.mk.injEq,heads_eq hz hk a (a.isLt.trans_le hN),he]
  exact and_congr_right (fun _ => and_congr_right (fun _ => eq_comm))

theorem collect_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b)
    {c : Bool} {a : Fin N} {p : Fin K} {l : Fin (2*M)}
    (ha : address z l = (K,a.val)) (hp : QueryScan.pos z l = p.val) (hc : (z l).2 = c) :
    collectRows z K N c y l = (true,y (finProdFinEquiv (a,p))) := by
  let r := reverseTable (marks z) (heads z K N) K c y
  rcases spec r l with ⟨_,hn⟩ | ⟨u,hu,he⟩
  · exact (hn _ ((reverse_match hz hk hN y c a p l).mpr ⟨ha,hp,hc⟩)).elim
  obtain ⟨⟨a',p'⟩,rfl⟩ := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).surjective u
  obtain ⟨ha',hp',_⟩ := (reverse_match hz hk hN y c a' p' l).mp hu
  have ea : a = a' := Fin.ext (congrArg Prod.snd (ha.symm.trans ha'))
  have ep : p = p' := Fin.ext (hp.symm.trans hp')
  rw [ea,ep]
  exact he

theorem collect_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b) {c : Bool} {l : Fin (2*M)}
    (h : box z l ≠ K ∨ (z l).2 ≠ c) : collectRows z K N c y l = (false,0) := by
  let r := reverseTable (marks z) (heads z K N) K c y
  rcases spec r l with ⟨he,_⟩ | ⟨u,hu,_⟩
  · exact he
  obtain ⟨⟨a,p⟩,rfl⟩ := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).surjective u
  obtain ⟨ha,_,hc⟩ := (reverse_match hz hk hN y c a p l).mp hu
  exact (h.elim (fun hn => hn (congrArg Prod.fst ha)) (fun hn => hn hc)).elim

theorem restore_letters (hz : ∀ l, QueryScan.len z l ≤ M)
    (x : Letters (2*M) b) (l : Fin (2*M)) :
    let K := box z l
    let c := (z l).2
    let N := 4*M/K
    collectRows z K N c (fun u => (readRows z K N c x u).2) l = (true,x l) := by
  let K := box z l
  let N := 4*M/K
  let c := (z l).2
  obtain ⟨hk,hk',ha⟩ := allotted hz l
  let a : Fin N := ⟨_,ha⟩
  let p : Fin K := ⟨_,(pos_lt z l).trans_le hk'⟩
  let i := pair z l
  have hi : owner z ⟨K,0,a.val⟩ i := (get_owner hz (fun _ => 0) l).1
  have hr : row (marks z) l = row (marks z) i := (row_iff z _ _).mpr (pair_mem z l).symm
  have he : entry z x i c p.val = (true,x l) :=
    (read_eq z x i l c hr).symm.trans (read_hit (valid z) x rfl rfl rfl)
  change collectRows z K N c (fun u => (readRows z K N c x u).2) l = _
  rw [collect_hit (a:=a) (p:=p) hz hk le_rfl _ rfl rfl rfl,readRows_hit hz hk a ha hi,he]

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Pickup
section

/-! One batch of three sorted joins loads the headers and the two
lists of letters at a fixed capacity and alphabet size. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def receive {b : ℕ} (N K : ℕ) (h : Fin N → Cell 2) (l r : Fin (N*K) → Cell b)
    (a : Fin N) : Patch K b :=
  (h a,(fun q => l (finProdFinEquiv (a,q))),fun q => r (finProdFinEquiv (a,q)))

def scanned (K N j : ℕ) (neg : Fin (2*M) → Bool)
    (z : Keys (2*M) d) (x : Fin (2*M) → Fin d) :=
  receive N K (search z K N (notices d j neg z))
    (readRows z K N false (shifts z x)) (readRows z K N true (shifts z x))

def fromSite {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) : Patch K b :=
  ((true,switch (true,neg)),(fun q => entry z v i false q.val),fun q => entry z v i true q.val)

theorem fromSite_field {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (neg : Bool) (q : Fin (K+K)) :
    field (fromSite z v i K neg) q = entry z v i (lane K q).1 (lane K q).2.val := by
  unfold field fromSite
  cases he : (lane K q).1 <;> rfl

theorem entry_mask {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (c : Bool) :
    (fun q : Fin K => (entry z v i c q.val).1) = mask z i K c := by
  funext q
  unfold mask entry
  split <;> simp_all

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

variable (hz : ∀ i, len z i ≤ M) (hr : Regular o rs)
  (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K) (hj : j ≤ d)

include hl hs hx hz hr hk hq hj in
theorem scanned_hit (hi : owner z ⟨K,j,q.val⟩ i) (ha : (z i).1 = key e m (rs.get a))
    (hc : j = (item rs a).I.card) :
    scanned K N j (signAt o rs ∘ e) z (x ∘ e) q =
      fromSite z (shifts z (x ∘ e)) i K (signBit o rs a) := by
  have hh : fitsCard j (parts d z i) = true :=
    (notices_live hl hs hx hz hi hj).mpr ⟨a,hc,i,hi,ha⟩
  unfold scanned receive fromSite
  rw [search_hit hz hk _ q hq hi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [notices,hh,Function.comp_apply,InteractionLayerEvolve.signAt_key hl hs hx ha hr]
  · exact funext fun u => readRows_hit hz hk q hq hi u false _
  · exact funext fun u => readRows_hit hz hk q hq hi u true _

include hl hs hx hz hk hq hj in
theorem scanned_empty (hn : ¬ ∃ a, assigned e rs m z ⟨K,j,q.val⟩ a)
    (neg : Fin (2*M) → Bool) :
    enable (scanned K N j neg z (x ∘ e) q).1 = false := by
  change enable (search z K N (notices d j neg z) q) = false
  by_cases h : ∃ i, owner z ⟨K,j,q.val⟩ i
  · obtain ⟨l,hi⟩ := h
    have hh : fitsCard j (parts d z l) = false :=
      Bool.eq_false_iff.mpr (fun he => hn ((notices_live hl hs hx hz hi hj).mp he))
    rw [search_hit hz hk _ q hq hi,enable]
    simp only [notices,hh,Equiv.symm_apply_apply,Bool.true_and]
  rw [search_miss hz hk _ q hq h]
  rfl

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Width Wired
section

/-! The original layer contract, including the sign of the clock in a rotation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsLayer
open QueryFlow QueryPulse InteractionLayerRoute ElementaryFixed PrefixCoordinates
open InteractionLayerWire (scaled wired_iff operator)
open InteractionLayerEvolve (Copies)
variable {X J : Type} [Fintype J]
    {k d w m a D : ℕ} {τ : J → Bits a}

theorem wired_reads (hτ : Function.Injective τ) (p b : ℕ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (y : Layer J k d w m)
    (reads : ∀ i t, Tables y.z i t → Copies τ (fun j => BitCircuit.code (quant p (-val (t j)))))
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) hτ) X p k D b (InteractionLayerRoute.cost p k d a b) y := by
  rcases y with ⟨s,T,unit,inv,self,z⟩
  obtain ⟨c,G,hg,hr⟩ := ht
  change s = turn c G at hg
  subst s
  apply (wired_iff _ _).mpr
  intro i t hi ht u _
  obtain ⟨P,Q,hp,he,hglobal⟩ := hr i

  let v : J → ℝ := fun j => -val (t j)
  have hv : ∀ j, |v j| ≤ 1 := fun j => by simpa only [v,abs_neg] using ht j
  have hc : Copies τ (fun j => BitCircuit.code (quant p (v j))) := reads i t hi
  have hu := turn_layout (source k) p blank v b (le_refl d) hv hD
    (P := P) (Q := Q) hp he hw hτ hc u
  simp only [operator,turn,hglobal,scaled]
  exact hu

theorem wired_turn (hτ : Function.Injective τ) (p b l : ℕ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (y : Layer J k d w m) (hl : ∀ j, (y.z j).length ≤ l)
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) (retains hτ p l y.z)) X p k D b
      (InteractionLayerRoute.cost p k d (a + BitCircuit.width (Fin l → W p)) b) y :=
  wired_reads (retains hτ p l y.z) p b blank hD hw y (clock_read p y.z hl) ht

theorem wired_constant [Subsingleton J] (hτ : Function.Injective τ) (p b : ℕ)
    (blank : Fin d) (hD : 0 < D) (hw : w ≤ D) (y : Layer J k d w m)
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) hτ) X p k D b
      (InteractionLayerRoute.cost p k d a b) y := by
  refine wired_reads hτ p b blank hD hw y ?_ ht
  intro i t _ a
  cases isEmpty_or_nonempty J with
  | inl hem => exact .inr ⟨false,fun j => (hem.false j).elim⟩
  | inr hn =>
    obtain ⟨j⟩ := hn
    exact .inr ⟨BitCircuit.code (quant p (-val (t j))) a,fun i => by rw [Subsingleton.elim i j]⟩

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Evolve Bank
section

/-! Summing over the actual dynamic scan keys yields one physical step on
arbitrary inputs in the parent sector, with a single placement across
all keys, control values, and spectator assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate QuerySegmentsParents
open InteractionLayerRoute QueryPhysical
open Model (Bits)
open QueryCapacityPack (Sector)
open PrefixCoordinates (Sites)
open NandCompiler (ket)
variable {M m d w n D : ℕ} {e : Fin (2*M) ≃ Sites M}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem cut_bound (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hs : Static rs)
    (hr : Regular Prod.fst rs) (x : Sites M → Fin d) (i : Fin (2*M)) :
    QueryScan.len (encode e rs m (x ∘ e)) i ≤ M := by
  refine QueryCapacityPack.occupied_bound e x hl hs ?_ i
  intro r h
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp h
  have ht := tone_eq (lhs rs) (rhs rs) Prod.fst (fun l => (hr.solid l).1) (fun l => (hr.solid l).2)
  exact ⟨_,_,ht (QuerySegmentsParents.left _ _ a),ht (QuerySegmentsParents.right _ _ a)⟩

def cutRow (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (tag : Bits n) (x : Sites M → Fin d) :=
  let z := encode e rs m (x ∘ e)
  rows p (cutBits p s e Prod.fst rs m z x) (cutTag e z x tag) (table M sizes)

def cutFrame (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (tag : Bits n) (v : Sector (Sites M) d) :=
  ∑ x, v x • ket (cutRow p s e rs m sizes tag x)

def sweepFrame (p : ℕ) (D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) (L : List Slot) :=
  ∑ x, (run Prod.fst (item rs) D t (prior e rs m (encode e rs m (x ∘ e)) L) v) x •
    ket (cutRow p (clocks t) e rs m sizes tag x)

theorem sweep_fibers (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) (L : List Slot) :
    sweepFrame p D t e rs m sizes tag v L =
      ∑ z : QueryScan.Input (2*M) (keyBits (2*M) d), fiberFrame p (clocks t) e Prod.fst rs m
        sizes z tag (run Prod.fst (item rs) D t (prior e rs m z L) v) := by
  rw [sweepFrame,← Fintype.sum_fiberwise (fun x : Sites M → Fin d => encode e rs m (x ∘ e))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [fiberFrame]
  refine Finset.sum_bij (fun x _ => (⟨x.val,x.property⟩ : {x // fiber e rs m z x}))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · exact fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h)
  · exact fun x _ => ⟨⟨x.val,x.property⟩,mem_univ _,rfl⟩
  · intro x _
    have he : encode e rs m (x.val ∘ e) = z := x.property
    simp only [cutRow,he]

theorem sweep_start (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) :
    sweepFrame p D t e rs m sizes tag v [] = cutFrame p (clocks t) e rs m sizes tag v := by
  have he (z) : prior e rs m z [] = ∅ := by simp [prior]
  simp only [sweepFrame,cutFrame,he,run_empty]
  rfl

theorem sweep_end (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
    (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes) (tag : Bits n) (v : Sector (Sites M) d) :
    sweepFrame p D t e rs m sizes tag v (table M sizes) =
      cutFrame p (clocks t) e rs m sizes tag (run Prod.fst (item rs) D t univ v) := by
  rw [sweepFrame,cutFrame]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prior_all (cut_bound e hl hs hr x) hl hs hr hj x rfl]

variable {X : Type} (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hw : w ≤ D) (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

include hl hs hr hsize hw ht in
theorem sweep_step {L : List Slot} {g : Slot} (hg : g ∈ table M sizes) (hn : g ∉ L) :
    let y (P : List Slot) (x : X) :=
      sweepFrame p D (t x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Step p g.K g.j D (y L) (y (L ++ [g])) := by
  intro y
  obtain ⟨h,f,rest,hp,hr'⟩ := lens p (cutWidth n M d) (table_nodup M sizes) hg
  have hj : ∀ q ∈ table M sizes, 0 < q.j :=
    fun q hq => hsize _ (table_mem.mp hq).2.1
  refine ⟨h,f,?_⟩
  intro x k
  dsimp only [y]
  rw [sweep_fibers,sweep_fibers,split_sum,split_sum]
  refine Mixture.ideal (s:=clocks (t x)) (fun b => ?_) (Mixture.sum ?_)
  · cases b <;> simpa [clocks] using ht x
  intro z
  by_cases h : ∃ v, fiber e rs m z v
  · obtain ⟨v,hv⟩ := h
    have hz : ∀ i, QueryScan.len z i ≤ M := by
      rw [← show encode e rs m (v ∘ e) = z from hv]
      exact cut_bound e hl hs hr v
    exact cut_mixture p (tag x) f rest hp hr' hj hz hl hs hr (hj g hg) hn v (t x) hw (u x) k
  · let _ : IsEmpty {v // fiber e rs m z v} := ⟨fun v => h ⟨v.val,v.property⟩⟩
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,?_,?_⟩ <;>
      simp [fiberFrame,PiLp.zero_apply]

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost All
section

/-! Concatenating layers adds their gate counts. Each child runs with
a single untouched prefix digit in front of its own wires. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits)
open SmallCycleControl (registers)
open SmallDigits (space cost)
variable {k n L : ℕ}

theorem cost_prefix (hk : k+1 ≤ n) (h : bits n ≤ L) :
    (cost L L (k+1) : ℝ) ≤ k * charge n L := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,Nat.cast_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (layer_le hk h)

theorem width_prefix (hk : k+1 ≤ n) (h : bits n ≤ L) :
    space L L (k+1) ≤ k * (bits n+1) + 4000000000000*memory n L := by
  induction k with
  | zero => rw [space];exact Nat.zero_le _
  | succ k ih =>
    have hr : registers (k+1) ≤ bits n+1 := Nat.add_le_add_right (bits_le hk) 1
    rw [space,Nat.succ_mul]
    refine max_le ?_ ((stage_space hk h).trans (Nat.le_add_left _ _))
    exact (Nat.add_le_add hr (ih (by omega))).trans_eq (by ac_rfl)

def gates (n L : ℕ) : ℝ :=
  12000000000000000 * (n:ℝ)^2 * Real.sqrt n * (poly L:ℝ)

theorem total (hn : 1 ≤ n) (h : bits n ≤ L) :
    space L L n ≤ 4000000000001 * memory n L ∧
      (cost L L n:ℝ) ≤ gates n L := by
  cases n with
  | zero => omega
  | succ k =>
    constructor
    · have h₁ := width_prefix (k:=k) (n:=k+1) le_rfl h
      have h₂ : k*(bits (k+1)+1) ≤ memory (k+1) L :=
        (Nat.mul_le_mul_right _ (show k ≤ k+1 by omega)).trans (Nat.le_add_right _ _)
      omega
    · have h₁ := cost_prefix (k:=k) (n:=k+1) le_rfl h
      have h₂ := mul_le_mul_of_nonneg_right
        (show (k:ℝ) ≤ (↑(k+1:ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
        (charge_nonneg (k+1) L)
      refine h₁.trans (h₂.trans_eq ?_)
      unfold charge work gates
      rw [Nat.cast_mul]
      ring

end FourierSchur.SmallCost

end
end

-- Row Recursion Costs
section

/-! Ordinary gate costs of Algorithm 5.2. Express the clock, split,
capacity change and clock erasure in units of the Insert routing price.
The bounds exclude Hecke and Fourier calls. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionCosts
open AppendRoute (fee size size_le Reg)
open AppendInsert (Bus)
open BitCircuit (width width_product width_function)
variable {M N d : ℕ} {B L : ℝ}

theorem erase_le (hm : 1 ≤ M) : RowRecursionInsert.erasePrice M ≤ fee M := by
  let b := Nat.clog 2 (M+1) + 1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hs : size M ≤ b := size_le M
  have hw : Nat.clog 2 (M+1) < b := Nat.lt_succ_self _
  have hc : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have hk := Nat.le_mul_of_pos_left (b^3) hm
  have ht := Nat.mul_le_mul_left M (hs.trans hc)
  have hr : RowRecursionSplit.readPrice M ≤ 20*(M*b^3) := by
    have hg : 4*size M + 7 + 2 + Nat.clog 2 (M+1)*3 ≤ 16*b^3 := by omega
    have h := Nat.mul_le_mul_left M hg
    rw [Nat.mul_left_comm M 16] at h
    unfold RowRecursionSplit.readPrice
    omega
  have hp : RowRecursionLength.price M ≤ 49*(M*b^3) := by
    have h := Nat.mul_le_mul_left M (Nat.pow_le_pow_right hb (by decide : 2 ≤ 3))
    unfold RowRecursionLength.price
    rw [Nat.mul_left_comm M 40]
    change Nat.clog 2 (M+1)*2 + 40*(M*b^2) + (7*Nat.clog 2 (M+1)+9) ≤ _
    omega
  simp only [RowRecursionInsert.erasePrice, Bus, Reg, width_product, width_function,
    Fintype.card_fin]
  change 192*(0+(RowRecursionSplit.readPrice M+RowRecursionLength.price M)) +
    3*((Nat.clog 2 (M+1)+(M*size M+M*size M)+(M*size M+M*size M)) +
      ((M*size M+M*size M)+(M*size M+M*size M))) ≤ 15000000*M*b^3
  rw [Nat.mul_assoc 15000000]
  omega

theorem length_le (M : ℕ) : RowRecursionLength.cost M ≤ fee M := by
  unfold RowRecursionLength.cost fee
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

theorem split_le (M : ℕ) : RowRecursion.splitPrice M ≤ 3 * fee M := by
  have h : 5000*M*(Nat.clog 2 (M+1)+1) ≤ fee M :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 5000 ≤ 15000000))
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold RowRecursion.splitPrice
  omega

/-- Only the Rect decoder is resized. Its two tagged word registers
have capacity N after the inverse Hecke transform at capacity M. -/
theorem boundary_le (hm : 1 ≤ M) (hn : N ≤ M) (hd : d ≤ 2*M) :
    RowRecursionBoundary.price M N d ≤ fee M := by
  let b := Nat.clog 2 (M+1) + 1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hc : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have hd' : Nat.clog 2 d ≤ b :=
    (Nat.clog_mono_right 2 (by omega : d ≤ 2*M+1)).trans (size_le M)
  have hw : Nat.clog 2 (M+1) < b := Nat.lt_succ_self _
  have hw' := Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1)
  have hk := Nat.le_mul_of_pos_left (b^3) hm
  have hM := Nat.le_mul_of_pos_right M (show 0 < b^3 by positivity)
  have hu := Nat.mul_le_mul_left M (hd'.trans hc)
  have hv := Nat.mul_le_mul hn (hd'.trans hc)
  unfold RowRecursionBoundary.price RowRecursionBoundary.fee RectRegisters.A
  rw [ShuffleCost.word_width M d,ShuffleCost.word_width N d]
  change 192 * _ + 3 * ((Nat.clog 2 (M+1) + M*Nat.clog 2 d +
    (Nat.clog 2 (M+1) + M*Nat.clog 2 d)) + (Nat.clog 2 (N+1) + N*Nat.clog 2 d +
    (Nat.clog 2 (N+1) + N*Nat.clog 2 d))) ≤ 15000000*M*b^3
  rw [Nat.mul_assoc 15000000]
  omega

theorem bits_le (hL : 1 ≤ L) (hm : (M:ℝ) ≤ Real.exp (B*L)) :
    (Nat.clog 2 (M+1) : ℝ) + 1 ≤ (2*|B|+3)*L := by
  have he : (M:ℝ) ≤ Real.exp (|B| * L) :=
    hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)))
  have h := InitCapacity.binary hL (abs_nonneg B) he
  have hw : Nat.clog 2 (M+1) ≤ Nat.clog 2 M + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) M
    have : 0 < (2:ℕ)^(Nat.clog 2 M) := by positivity
    omega
  have hc : (Nat.clog 2 (M+1) : ℝ) ≤ (Nat.clog 2 M : ℝ)+1 := by exact_mod_cast hw
  linarith only [hL,h,hc]

theorem fee_poly (hL : 1 ≤ L) (hm : (M:ℝ) ≤ Real.exp (B*L)) :
    (fee M : ℝ) ≤ 15000000*(2*|B|+3)^3*M*L^3 := by
  unfold fee
  push_cast
  calc
    _ ≤ 15000000*(M:ℝ)*((2*|B|+3)*L)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (bits_le hL hm) _) (by positivity)
    _ = _ := by ring

/-- Keep the two basis changes and the three Fourier invocations visible.
Only the physical overhead outside those calls and Rect is simplified. -/
theorem front_le {v : ℕ} (hm : 1 ≤ M) (hn : d*v ≤ M) (hd : d ≤ 2*M)
    (G H g C L : ℝ) (c : ℕ) :
    RowRecursion.frontPrice M d v G H g C L c ≤
      G + 22*(H + (3*g + C*(d*v:ℕ)*L^c)) + 27*(fee M:ℝ) := by
  have hf : (1:ℝ) ≤ fee M := by
    exact_mod_cast (show 0 < fee M by unfold fee; positivity)
  have hl : (RowRecursionLength.cost M:ℝ) ≤ fee M := by exact_mod_cast length_le M
  have hs : (RowRecursion.splitPrice M:ℝ) ≤ 3*(fee M:ℝ) := by exact_mod_cast split_le M
  have hb : (RowRecursionBoundary.price M (d*v) d:ℝ) ≤ fee M := by
    exact_mod_cast boundary_le hm hn hd
  unfold RowRecursion.frontPrice
  linarith only [hf,hl,hs,hb]

end FourierSchur.RowRecursionCosts

end
end

-- Row Recursion Join
section

/-! Algorithm 5.2, exact insertion between the physical variable-capacity
boundary decoder and the physical child encoder. No width projection is
performed by the circuit. All identities below hold on superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionInsert
open AppendInsert Model BitCircuit
open NandCompiler (ket)
open RowCut (Words)
open AppendRoute (fee)
open CutWidthProjection (Outputs length_le)
open RowRecursionChild (cap)
variable {M r d h w v c : ℕ} {t : ℝ}

theorem unpack_first (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (hv : d*v ≤ M) :
    Reach (fun i : RowRecursionBoundary.Live M r d v =>
        ket (NandCompiler.join (RowRecursionBoundary.tag i)
          (RowRecursionBoundary.path (RowRecursionBoundary.res i))))
      (fun i => ket (code (merged i.val))) (RowRecursionPath.fee M (d*v) d + 2*fee M) := by
  have f := RowRecursionPath.tagged hd (by omega) hv
    (RowRecursionBoundary.res (r:=r))
    (fun i => length_le (RowRecursionBoundary.res i).2.val (RowRecursionBoundary.res i).2.property)
    RowRecursionBoundary.tag
  have g := (RowRecursionMerge.stage hd hs).reindex
    (fun i : RowRecursionBoundary.Live M r d v => i.val)
  exact f.trans g

theorem pack_last (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (v : ℕ) :
    Reach (fun i : RowRecursionChild.Live M r c v => ket (outputBits i.val))
      RowRecursionChild.input (2*fee M + RowRecursionPath.fee M (cap M c v) c) := by
  have f := (RowRecursionMerge.merge hc hs).symm.reindex
    (fun i : RowRecursionChild.Live M r c v => i.val)
  have g := RowRecursionPath.unpack hc (by omega) (show cap M c v ≤ M from min_le_left _ _)
    (RowRecursionChild.res (r:=r)) RowRecursionChild.bound
    (fun i => code (RowRecursionChild.tag i.val))
  exact f.trans g

theorem before_insert (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (hv : d*v ≤ M)
    (h w : ℕ) (t : ℝ) :
    Reach (RowRecursionBoundary.decoded (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (fun ψ => ∑ i, preGood M w r d h v t ψ i • ket (code (merged i)))
      (RowRecursionPath.fee M (d*v) d + 2*fee M) := by
  obtain ⟨N,hx,hy,ha,hb,a,ga,e⟩ := unpack_first hd hs hv
  refine ⟨N,hx,hy,ha,hb,a,ga,?_⟩
  intro ψ
  dsimp only
  have hz (i : Stage M r d) (hi : ¬ preWidth i ≤ v) :
      preGood M w r d h v t ψ i = 0 := by rw [preGood,project_at,if_neg hi]
  rw [RowRecursionBoundary.decoded,
    ← Fintype.sum_subtype_add_sum_subtype (fun i : Stage M r d => preWidth i ≤ v)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Stage M r d // ¬preWidth i ≤ v})),
    add_zero]
  · simp only [map_sum,map_smul,e]
  · intro i _
    rw [hz _ i.property,zero_smul]

theorem after_insert (hd : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (w v : ℕ) (t : ℝ) :
    Reach (fun ψ : Words (Source M r d h w) => loadOutput (postGood M w r d h v t ψ))
      (RowRecursionChild.start t v) (2*fee M + RowRecursionPath.fee M (cap M (d+h) v) (d+h)) := by
  obtain ⟨N,hx,hy,ha,hb,a,ga,e⟩ := pack_last hd hs v
  refine ⟨N,hx,hy,ha,hb,a,ga,?_⟩
  intro ψ
  dsimp only
  have hz (i : Outputs M r (d+h)) (hi : ¬ postWidth i ≤ v) :
      postGood M w r d h v t ψ i = 0 := by rw [postGood,project_at,if_neg hi]
  rw [loadOutput,← Fintype.sum_subtype_add_sum_subtype (fun i => postWidth i ≤ v)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Outputs M r (d+h) // ¬postWidth i ≤ v})),
    add_zero]
  · simp only [RowRecursionChild.start,map_sum,map_smul,e]
  · intro i _
    rw [hz _ i.property,zero_smul]

def price (M d h v : ℕ) :=
  RowRecursionPath.fee M (d*v) d + 2*fee M + erasePrice M + fee M +
    (2*fee M + RowRecursionPath.fee M (cap M (d+h) v) (d+h))

theorem insert (hd : 2 ≤ d) (hs : r+(d+h) ≤ 2*M) (hv : d*v ≤ M)
    (ht : 1 < t) (w : ℕ) :
    Reach (RowRecursionBoundary.decoded (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (RowRecursionChild.start t v) (price M d h v) := by
  have hc : r+d ≤ 2*M := by omega
  have f := (before_insert hd hc hv h w t).trans (erase_on_support hc h w v t)
  have g := (projected_reach (by omega) hs (by omega) ht w).reindex
    (fun ψ : Words (Source M r d h w) => ((· ≤ v),ψ))
  exact (f.trans g).trans (after_insert (by omega) hs w v t)

end FourierSchur.RowRecursionInsert

end
end

-- Row Recursion Child Audit
section

/-! Exact projection accounting on the physical ports of Algorithm 5.2.
The loss is measured against the coherent good-width comparison state,
which may discard more than the overflow flag alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open AppendInsert
open RowRecursion (tested ideal pass_on_good flag_inj lift_distance)
open RowRecursionTail (state)
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
variable {M r v d h w Δ : ℕ} {t A C L : ℝ}

theorem project_split {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : Y → Prop) (B : Matrix Y X ℂ) (ψ : Words X) :
    ‖act (project P B) ψ‖ ^ 2 + ‖act B ψ - act (project P B) ψ‖ ^ 2 = ‖act B ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖act (project P B) ψ i‖ ^ 2 + ‖act B ψ i - act (project P B) ψ i‖ ^ 2 = _
  rw [project_at]
  by_cases hi : P i <;> simp [hi]

theorem tested_distance (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ =
      ‖act (before M w r d h t) ψ - preGood M w r d h v t ψ‖ := by
  rw [tested,ideal,← pass_on_good,lift_distance _ (flag_inj hd hs _),
    ← pre_words ht,← map_sub,iso_norm _ (upperEncoder_iso ht ..)]

/-- The child-input norm accounts for exactly the retained mass in the
proof. This identity is independent of all approximate subroutines. -/
theorem live_mass (hd : 2 ≤ d) (hs : r+(d+h) ≤ 2*M) (ht : 1 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖start t v ψ‖ ^ 2 + ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ ^ 2 =
    ‖ψ‖ ^ 2 := by
  have ht' := zero_lt_one.trans ht
  rw [start_norm hs,postGood,matched_norm ht (by omega) (fun i => i ≤ v),
    tested_distance hd (by omega) ht']
  have hq := project_split (fun i => preWidth i ≤ v) (before M w r d h t) ψ
  rw [before_norm ht'] at hq
  exact hq

/-- The two physical comparison errors share a single exponential budget. -/
theorem joint_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ +
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  have ht := parameter_gt hL hΔ
  have ht' := zero_lt_one.trans ht
  dsimp only
  rw [tested_distance (by omega) (by omega) ht',finish_distance (by omega) hs ht']
  exact (source_error ht hΔ hu hs ψ).trans (mul_le_mul_of_nonneg_right
    ((accuracy hL hΔ (by omega : Δ ≤ M)).trans (exponential hL hC hA)) (norm_nonneg _))

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Trans Step
section

/-! Algorithm 5.1, lines 11–12. Convert the transposed child using
its inverse permutation encoder, the permutation sign and the forward
permutation encoder of the original rectangle. Each V hypothesis uses
the full unit sphere of its own promised support. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
variable {M m d v : ℕ} {g G H δ ε η : ℝ}

def price (M : ℕ) (g G H : ℝ) :=
  g + G + H + ↑(SignPost.cost M + SignSort.preCost M)

theorem route (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Move (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) g δ)
    (a : RoutedBoth (fun x : Domain M v d => InitWires.src x.val) (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain M d v => InitWires.src x.val) (permutation hd) H η) :
    Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) (price M g G H) (δ+ε+η) := by
  have ea : Routed (fun x : Domain M d v => permutation hv (twist x))
      (fun x => InitWires.src (twist x).val) G ε := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := a
    exact ⟨N,hy,hx,dagger c,by rw [dagger_cost]; exact hc,fun x => (he (twist x)).2⟩
  have eb : Routed (fun x : Domain M d v => InitWires.src x.val) (permutation hd) H η := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := b
    exact ⟨N,hx,hy,c,hc,fun x => (he x).1⟩
  have ec : Routed (fun x : Domain M d v => fourier (twist x))
      (fun x => permutation hv (twist x)) g δ := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := child hv enc
    exact ⟨N,hx,hy,c,hc,fun x => he (twist x)⟩
  have e := ((((on_fourier M d v).close.routed.trans ec).trans ea).trans
    (on_images M d v).close.routed).trans eb
  exact e.mono (by unfold price; rw [Nat.cast_add]; linarith) (by simp)

theorem convert (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Move (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) g δ)
    (a : RoutedBoth (fun x : Domain M v d => InitWires.src x.val) (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain M d v => InitWires.src x.val) (permutation hd) H η) :
    Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d))
      (price M g G H) (δ+ε+η) :=
  of_domain hd (route hd hv enc a b)

theorem capped (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Encoder m v d (by omega) g δ)
    (a : RoutedBoth (fun x : Domain (cap m v d) v d => InitWires.src x.val)
      (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain (cap m d v) d v => InitWires.src x.val)
      (permutation hd) H η) :
    Encoder m d v (by omega) (price (cap m d v) g G H) (δ+ε+η) := by
  unfold Encoder cap at *
  rw [Nat.mul_comm v d] at a enc
  exact convert hd hv enc a b

theorem price_le (M : ℕ) (g G H : ℝ) :
    price M g G H ≤ g + G + H + 200000000 * ((M:ℝ)+1) * ((Nat.clog 2 (M+1):ℝ)+1)^3 := by
  unfold price
  exact add_le_add le_rfl (by exact_mod_cast charge M)

end FourierSchur.RecursionNodeTrans

end
end

-- Recursion Node Orient Perm
section

/-! Algorithm 5.1. A permutation site contains the actual V implementation
in both directions. The inverse site also reserves the signed transposition
and the permutation sign. At the root this extra reserve is unused. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
variable {m W r v : ℕ} {inv : Bool} {g : Site → ℝ} {B E δ : ℝ}

def signCost (M : ℕ) : ℝ := ↑(SignPost.cost M + SignSort.preCost M)

theorem signCost_nonneg (M : ℕ) : 0 ≤ signCost M := by
  unfold signCost
  positivity

def Perm (m : ℕ) : Site → ℝ → ℝ → Prop
  | .perm r v inv, G, ε =>
    ∃ hr : 2 ≤ r, ∃ b : ℝ,
      RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) b ε ∧ b + (if inv then signCost (cap m r v) else 0) ≤ G
  | _, _, _ => False

theorem perm_of_routed (hr : 2 ≤ r)
    (h : RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) B δ) :
    Perm m (.perm r v inv) (B + (if inv then signCost (cap m r v) else 0)) δ :=
  ⟨hr,B,h,le_rfl⟩

theorem finish (hm : 1 ≤ m) (hw : 1 ≤ W) (enc : Encoder m m W hm B E)
    (h : Perm m (.perm m W true) (g (.perm m W true)) δ) :
    (GateBounds.narrow Main.data m W).both (B + g (.perm m W true)) (E + δ) := by
  obtain ⟨hr,b,hb,hg⟩ := h
  have hc : cap m m W = m := min_eq_left (Nat.le_mul_of_pos_right _ hw)
  rw [hc] at hb
  have hh : b ≤ g (.perm m W true) :=
    le_trans (le_add_of_nonneg_right (signCost_nonneg _)) hg
  obtain ⟨a,C,hC,he⟩ := RecursionNodeTrans.root_capped hr hw enc hb
  rw [add_comm E]
  exact ⟨a,C,hC.trans ((add_le_add hh (le_refl B)).trans_eq (add_comm _ _)),he⟩

end FourierSchur.RecursionNode

end
end
