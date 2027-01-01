import FourierSchur.Interactions.LayoutReady
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Hecke.InitialState
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.SchurTransform.TrimmingCircuit

-- Query Narrow Both
section

/-! The two-sided width bound enters the rotation part and supplies all
the parent bounds at the beginning of the alphabet part. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset PrefixCoordinates QuerySegmentsRotation QuerySegmentsLayer QuerySegmentsRows
open WordCasimir TransportLevel QueryFlow QueryCapacity QueryCutLevelRows
variable {k d w : ℕ}

def Both (w : ℕ) (v : Full k d) :=
  ∀ b, v ∈ localWord (source k) (zone k b) d w

theorem original {v : Full k d} (hv : Supported w v) : Both w v := by
  obtain ⟨u,rfl⟩ := physical_surjective (source k) d v
  intro b
  exact (image_iff _).mpr (arm_bound (source k) b hv)

theorem complementary (e : Fin (2*k) ≃ Sites k) (b : Bool) :
    (arm e b)ᶜ = arm e (!b) := by
  ext i
  rw [mem_compl,mem_arm,mem_arm]
  cases (e i).1 <;> cases b <;> decide

theorem pair_both (b : Bool) {v : Full k d} :
    v ∈ image (source k) (pairSpace (arm (source k) b) d w) ↔ Both w v := by
  obtain ⟨u,rfl⟩ := physical_surjective (source k) d v
  rw [image_iff,pairSpace,complementary,Submodule.mem_inf]
  constructor
  · intro h c
    apply (image_iff _).mpr
    rcases show c = b ∨ c = !b from by cases b <;> cases c <;> decide with rfl|rfl
    · exact h.1
    · exact h.2
  · exact fun h => ⟨(image_iff _).mp (h b),(image_iff _).mp (h (!b))⟩

theorem guard_initial {v : Full k d} (hv : Both w v) {rows : List (List (Tile k d))}
    (hc : ∀ xs ∈ rows, Cuts xs) :
    Guard (source k) w rows v := by
  intro xs hx B hB
  have h := solid (hc xs hx).1 hB
  have hs : ∃ b, B ⊆ zone k b := by
    rcases B.eq_empty_or_nonempty with e|⟨i,hi⟩
    · exact ⟨false,by simp [e]⟩
    · exact ⟨i.1,fun j hj => mem_filter.mpr ⟨mem_univ _,h j hj i hi⟩⟩
  obtain ⟨b,hb⟩ := hs
  exact descendant hb (hv b)

theorem pair_sector (b : Bool) {v : Full k d} (hv : Both w v) :
    ∃ u : Sector (pairSpace (arm (source k) b) d w),
      embed (source k) (pairSpace (arm (source k) b) d w) u = v := by
  obtain ⟨u,hu,rfl⟩ := (pair_both b).mpr hv
  exact ⟨chart _ ⟨u,hu⟩,by rw [embed_eq,coord_chart]⟩

end FourierSchur.QueryNarrow

end
end

-- Query Segments Theorem
section

/-!
# Lemma 6.1 at the digital pulse interface

The phase script, the rows of every query and the digital angle tables
are all fixed before the coefficient vectors are supplied. The retained
index ranges over a finite control and any finite reference system.
-/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem basis (hP : RealEncoding P) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {M D G R t : ℕ} {δ : ℝ} {lib : Library},
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r (A+4)),
      l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ l, Priced P X M D L r t (A+4) (ys q)) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        Ready h (family k d) (Admissible ys) l (fun i => data (fun _ => 0) (x i)) →
        TwoWay (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hc⟩ := QuerySegmentsTargets.realize
    (J := J) (X := X) (k := k) (d := d) (n := n) (A := A+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L hL hl M D G R t δ lib hk hkM hM hMD hw hD h hh hb hδ ht hG hR
  have h4 := (QueryPulseThreshold.base hL).1
  obtain ⟨l,hi,hn,hacc⟩ := hc L (by omega)
  have hn' : l.length ≤ L^3 := by
    have h₁ := hn.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at h₁
    exact_mod_cast h₁
  obtain ⟨ys,hy,hr⟩ := QuerySegmentsSession.run (X := X) P
    (by linarith : 0 ≤ A+4) hL hk hkM hM hMD hw hD h hh hb hδ ht hG hR hP l hi
  refine ⟨l,ys,hn',hi,hy,?_⟩
  intro hp x hx hd
  have hv : normalized P (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  have h₁ := QuerySegmentsBank.two_way (hr hp _ hv hd)
  have h₂ := hacc ((Nat.cast_le.mpr hkM).trans hM) ((Nat.cast_le.mpr hb.scale).trans hD)
    h (fun j => ⟨(hh j).1,(hh j).2.1⟩) P x hx
  refine both ((h₁.trans h₂).mono ?_ ?_)
  · rw [add_zero]
    refine (Nat.mul_le_mul_right _ hn').trans ?_
    rw [show pulseDegree (A+4+6) 1 r + 4*t + 21 = (pulseDegree (A+4+6) 1 r + 4*t + 18)+3
      by omega,pow_add]
    exact le_of_eq (by ring)
  · have hu := QueryPulse.call_tolerance hn' (A+1)
    rw [show A+1+((3:ℕ):ℝ) = A+4 by norm_num; ring] at hu
    linarith [QueryPulse.three_errors h4 A, Real.exp_pos (-(A+1)*(L:ℝ))]

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Price
section

/-! The two explicit packing budgets for a routed pulse in §6.1.
Both estimates are uniform over all stages of one query. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open QueryPulseThreshold (base threshold digits callBits)
open QueryCapacityPack (layerFee)
open QuerySegmentsSession (Priced Layers)
open QuerySegmentsLayer (Full Wired)
variable {M d L r t k w f z n : ℕ} {A : ℝ}

def payload (d : ℕ) := QueryCapacityPack.bits (Nat.clog 2 d)
def extra (M : ℕ) := BitCircuit.width (QueryPhysical.Raw (2*M) 0)

theorem extra_eq (M : ℕ) : extra M = 6*M*Nat.clog 2 (4*M+1) := by
  simp only [extra, QueryPhysical.Raw,CapacityInput.Record,BitCircuit.width_function,
    BitCircuit.width_product,Fintype.card_fin,CapacityCircuit.word_width]
  change 2*M*(Nat.clog 2 (2*(2*M)+1) + (Nat.clog 2 (2*(2*M)+1) +
    (Nat.clog 2 (2*(2*M)+1)+0))) = _
  rw [show 2*(2*M)=4*M by omega]
  ring

theorem extra_bound (hL : threshold A 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L) :
    extra M ≤ M*L^4 := by
  have hl := (base hL).1
  have h := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2
  have hh : Nat.clog 2 (4*M+1) ≤ L^2+1 := by
    have hb := (Nat.le_pow_clog (by decide : 1 < 2) (2*(2*M))).trans
      (Nat.pow_le_pow_right (by decide) h)
    have hp : 1 ≤ 2^(L^2) := Nat.one_le_pow _ _ (by decide)
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have hz : 6*(Nat.clog 2 (4*M+1)) ≤ L^4 := by
    have hl' := Nat.pow_le_pow_left hl 2
    nlinarith
  rw [extra_eq,Nat.mul_comm 6,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hz

theorem packed_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    payload d ≤ L^3 ∧ layerFee (2*M) d ≤ M*L^34 := by
  have hl := (base hL).1
  have ha := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2
  have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hq := Nat.clog_mono_right 2 (by omega : 2*M+1 ≤ 2*(2*M))
  have hs : QueryKey.size (2*M) d ≤ 3*L^2 := by
    unfold QueryKey.size
    have := Nat.pow_le_pow_left hl 2
    omega
  constructor
  · rw [payload,QueryCapacityPack.bits_eq,pow_succ]
    exact (by omega : 1+Nat.clog 2 d+(1+Nat.clog 2 d) ≤ L^2*4).trans
      (Nat.mul_le_mul_left _ hl)
  · have hc : 16200000000000000 ≤ L^28 :=
      (by decide : 16200000000000000 ≤ 4^28).trans (Nat.pow_le_pow_left hl _)
    unfold layerFee
    calc
      _ ≤ 2*M*(300000000000000*(3*L^2)^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
      _ = M * (16200000000000000 * L^6) := by ring
      _ ≤ M * (L^28 * L^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
      _ = M * L^34 := by rw [← pow_add]

theorem merge (hL : 2 ≤ L) {a b i j : ℕ} (ha : a ≤ M*L^i) (hb : b ≤ M*L^j)
    (hi : i < t) (hj : j < t) : a+b ≤ M*L^t := by
  have hu : max i j + 1 ≤ t := by omega
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < L) (le_max_left i j)
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < L) (le_max_right i j)
  refine (Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ h₁))
    (hb.trans (Nat.mul_le_mul_left _ h₂))).trans ?_
  rw [← Nat.mul_two,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hL).trans
    (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hu))

variable {J X : Type} [Fintype J]
    {P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n}
    {D : ℕ} {ys : Layers J k d w L r A}

theorem packed (hL : threshold (A+6) 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hf : f ≤ M*L^z) (ht : 34 < t) (hz : z < t)
    (hy : ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D (payload d) (layerFee (2*M) d + f) y) :
    Priced P X M D L r t A ys := by
  obtain ⟨hp,hb⟩ := packed_bound hL hM hm hd
  have hl := (base hL).1
  exact ⟨_,_,hp.trans (Nat.pow_le_pow_right (by omega) (by omega)),merge (by omega) hb hf ht hz,hy⟩

theorem bare (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (hf : f ≤ M*L^z) (ht : 4 < t) (hz : z < t)
    (hy : ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D 0 (f + extra M) y) :
    Priced P X M D L r t A ys := by
  have hl := (base hL).1
  exact ⟨0,_,Nat.zero_le _,merge (by omega) hf (extra_bound hL hm) hz ht,hy⟩

end FourierSchur.InteractionLayerPrice

end
end

-- Row Recursion Price Tables
section

/-! Extract a static table directly from allowed rotation and cut stages.
Use the physical alphabet on rotation layers and all occupied interval
sizes on a cut layer. Repeat the row once per digital pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open QuerySegmentsRows QuerySegmentsLayer QuerySegmentsSession PhaseLogCalls
variable {k d w N r D n : ℕ} {A : ℝ} {J X : Type} {c : Change}

def cutSizes (xs : List (Tile k d)) : Finset ℕ := (xs.map (fun x => x.1.I.card)).toFinset

theorem cut_sizes {xs : List (Tile k c.alphabet)} (h : QueryCutLevelRows.Cuts xs) :
    RowOK c (cutSizes xs) := by
  obtain ⟨B,hb,hs⟩ := h.sizes
  obtain ⟨m,_,hm⟩ := h.2.1
  constructor
  · refine le_trans (Finset.card_le_card ?_) hb
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact hs x hx
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (hm.cells x hx).1,
      by simpa using Finset.card_le_univ x.1.I⟩

def Covers (D : ℕ) (s : Stage k d) (a : Finset ℕ) : Prop :=
  (∃ b H, s = turn b H ∧ a = {d}) ∨
  ∃ xs, s = cut D xs ∧ a = cutSizes xs

theorem stage_sizes {s : Stage k c.alphabet} (hd : 0 < c.alphabet) (h : Allowed D s) :
    ∃ a, Covers D s a ∧ RowOK c a := by
  rcases h with ⟨b,H,rfl,_⟩ | ⟨xs,rfl,hx⟩
  · refine ⟨{c.alphabet},Or.inl ⟨b,H,rfl,rfl⟩,by simp,?_⟩
    simpa using hd
  · exact ⟨_,Or.inr ⟨xs,rfl,rfl⟩,cut_sizes hx⟩

def layerDegree (A : ℝ) (r : ℕ) := QuerySegmentsLayer.exponent 2 r (A+6) (1+1)

variable [Fintype J]

/-- The table for one query includes its complete sequence of layers, with
one size row for each pulse. Its length is independent of the branch. -/
theorem query_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (hd : 0 < c.alphabet) (ys : Layers J k c.alphabet w N r A)
    (h : WellFormed P X D N r A ys) :
    ∃ rows : Table, List.Forall₂ (fun y a => Covers D y.s a ∧ RowOK c a) ys rows ∧
      ∀ j : J, TableOK (N^(6+layerDegree A r)) c
        (ys.zipWith (fun y a => List.replicate (y.z j).length a) rows).flatten := by
  obtain ⟨hL,ha,hv⟩ := h
  suffices hh : ∃ rows : Table, List.Forall₂ (fun y a => Covers D y.s a ∧ RowOK c a) ys rows ∧
      ∀ j : J, TableOK (ys.length*N^layerDegree A r) c
        (ys.zipWith (fun y a => List.replicate (y.z j).length a) rows).flatten by
    obtain ⟨t,h₁,h₂⟩ := hh
    exact ⟨t,h₁,fun j => ⟨(h₂ j).1.trans ((Nat.mul_le_mul_right _ hL).trans_eq
      (pow_add _ _ _).symm),(h₂ j).2⟩⟩
  clear hL
  induction ys with
  | nil => exact ⟨[],.nil,fun _ => by simp [TableOK]⟩
  | cons y ys ih =>
    obtain ⟨a,he,ho⟩ := stage_sizes hd (ha y List.mem_cons_self)
    obtain ⟨t,ht,hh⟩ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    refine ⟨a::t,.cons ⟨he,ho⟩ ht,?_⟩
    intro j
    simp only [List.zipWith_cons_cons,List.flatten_cons]
    constructor
    · rw [List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul,
        Nat.add_comm (_ * _)]
      exact Nat.add_le_add (((hv y List.mem_cons_self).1 j).2.1) (hh j).1
    · intro b hb
      rcases List.mem_append.mp hb with h₁ | h₂
      · exact (List.mem_replicate.mp h₁).2.symm ▸ ho
      · exact (hh j).2 b h₂

/-- Validity fixes the generator pattern and hence the requested size
table across all coherent time branches. -/
theorem same_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (ys : Layers J k c.alphabet w N r A) (h : WellFormed P X D N r A ys)
    (rows : Table) (i j : J) :
    ys.zipWith (fun y a => List.replicate (y.z i).length a) rows =
      ys.zipWith (fun y a => List.replicate (y.z j).length a) rows := by
  obtain ⟨hl,ha,hv⟩ := h
  clear hl ha
  induction ys generalizing rows with
  | nil => rfl
  | cons y ys ih =>
    cases rows with
    | nil => rfl
    | cons a rows =>
      have hy := (hv y List.mem_cons_self).1
      have he := congrArg List.length (((hy i).1).trans (hy j).1.symm)
      simp only [List.length_map] at he
      simp only [List.zipWith_cons_cons,he,ih rows (fun z hz => hv z (List.mem_cons_of_mem _ hz))]

theorem script_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (hd : 0 < c.alphabet) (l : List Query) (hl : l.length ≤ N^3)
    (ys : Query → Layers J k c.alphabet w N r A)
    (h : ∀ q ∈ l, WellFormed P X D N r A (ys q)) :
    ∃ rows : Query → Table,
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers D y.s a ∧ RowOK c a) (ys q) (rows q)) ∧
      ∀ j : J, TableOK (N^(3+(6+layerDegree A r))) c
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten) := by
  choose! rows hr ht using fun q hq => query_table P hd (ys q) (h q hq)
  refine ⟨rows,hr,?_⟩
  intro j
  let tab := fun q => ((ys q).zipWith
    (fun y a => List.replicate (y.z j).length a) (rows q)).flatten
  have ht' : ∀ q ∈ l, TableOK (N^(6+layerDegree A r)) c (tab q) := fun q hq => ht q hq j
  clear h ht hr
  constructor
  · change (l.flatMap tab).length ≤ _
    refine le_trans (b := l.length*N^(6+layerDegree A r)) ?_
      ((Nat.mul_le_mul_right _ hl).trans_eq (pow_add _ _ _).symm)
    clear hl
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
      exact Nat.add_le_add (ht' q List.mem_cons_self).1
        (ih (fun a ha => ht' a (List.mem_cons_of_mem _ ha)))
  · intro a ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    exact (ht' q hq).2 a ha

end FourierSchur.RowRecursionPrice

end
end

-- Interaction Layer Evolve Pulse
section

/-! Evolution on an occupied, padded physical slot. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerEvolve.Chart
open NormedSpace (exp)
open Finset QueryPrecision MixedConnection
open QueryCapacityPack (Sector)

theorem transport_slice {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (P : E →L[ℂ] F) (B : E →L[ℂ] E) (C : F →L[ℂ] F)
    (h : ∀ u, C (P u) = P (B u)) (v : E) :
    exp C (P v) = P (exp B v) := by
  let e := (ContinuousLinearMap.apply ℂ E v : (E →L[ℂ] E) →L[ℂ] E)
  let f := (ContinuousLinearMap.apply ℂ F (P v) : (F →L[ℂ] F) →L[ℂ] F)
  let g := P.comp e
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

variable {S : Type} [Fintype S] [DecidableEq S] {n d j : ℕ} {c : Chart S n d j}
  {o : S → Bool} {A B : Finset S} {L R : Finset (Fin n)} {a b : Bool}

theorem read_evolution (hL : c.Side A L) (hR : c.Side B R)
    (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    {I : Finset (Fin d)} (hI : univ.map c.alphabet = I) (D t : ℝ) (v : Sector S d) :
    c.slice (evolution (coupling o A B I) D t v) =
      evolution (interaction j L R (a ^^ b)) D (if a ^^ b then -t else t) (c.slice v) := by
  rw [← hI,evolution,evolution,ModeDecomposition.rotation,ModeDecomposition.rotation]
  symm
  refine transport_slice c.slice _ _ ?_ v
  intro u
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,read_coupling hL hR ha hb]
  cases h : a ^^ b <;> simp [neg_div,neg_smul]

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Evolve Batch
section

/-! A batched pulse may be evaluated in any order of its disjoint
rectangles. At a given coefficient, rectangles with no occupied sites
act trivially, even if other coefficients use those rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset MixedConnection QueryPrecision
open QueryCapacity (Pulse Rect)
open QueryCapacityPack (Sector)
variable {S ι : Type} [Fintype S] [DecidableEq S] {d : ℕ}
  {p : ι → Rect S (Fin d)} (o : S → Bool)

def H (p : ι → Rect S (Fin d)) (i : ι) := coupling o (p i).A (p i).B (p i).I
def run (p : ι → Rect S (Fin d)) (D t : ℝ) (U : Finset ι) :=
  evolution (∑ i ∈ U, H o p i) D t

theorem separate (h : Pulse p) {i l : ι} (hne : i ≠ l) :
    Commute (H o p i) (H o p l) := by
  unfold H coupling SiteConnection.omega
  refine Commute.sum_left _ _ _ fun u hu => Commute.sum_left _ _ _ fun v hv =>
    Commute.sum_right _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb => ?_
  exact TwistTree.separate o (Or.symm (h.2 hne)) hu hv ha hb

theorem run_union (h : Pulse p) (D t : ℝ) {U V : Finset ι} (hu : Disjoint U V) :
    run o p D t (U ∪ V) = run o p D t U * run o p D t V := by
  rw [run,Finset.sum_union hu,evolution]
  exact TwistSites.rot_sum (Commute.sum_left _ _ _ fun i hi =>
    Commute.sum_right _ _ _ fun l hl => separate o h (i:=i) (l:=l) (fun e => disjoint_left.mp hu hi (e.symm ▸ hl))) _

theorem run_insert (h : Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = evolution (H o p i) D t * run o p D t U := by
  rw [run,Finset.sum_insert hi,evolution]
  exact TwistSites.rot_sum (Commute.sum_right _ _ _ fun l hl =>
    separate o h (i:=i) (l:=l) (fun e => hi (e.symm ▸ hl))) _

theorem run_empty (D t : ℝ) :
    run o p D t ∅ = 1 := by
  simp [run,evolution,ModeDecomposition.rotation,NormedSpace.exp_zero]

theorem vacant {i : ι} (x : S → Fin d) (h : ∀ s ∈ (p i).A, x s ∉ (p i).I) (v : Sector S d) :
    H o p i v x = 0 := by
  simp only [H,coupling,SiteConnection.omega,_root_.sum_apply,WithLp.ofLp_sum,
    Finset.sum_apply,mul_apply_eq_comp]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [block,_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hu : x s ≠ a := fun he => h _ hs (he.symm ▸ ha)
  have hv : x s ≠ b := fun he => h _ hs (he.symm ▸ hb)
  cases he : o s <;> simp [oriented,he,Collective.dual,letter_apply,hu,hv]

theorem omit_vacant [Fintype ι] (h : Pulse p) (D t : ℝ) (U : Finset ι)
    (x : S → Fin d) (he : ∀ i ∉ U, ∀ s ∈ (p i).A, x s ∉ (p i).I) (v : Sector S d) :
    run o p D t univ v x = run o p D t U v x := by
  let V := univ \ U
  have hd : Disjoint V U := sdiff_disjoint
  have hu : V ∪ U = univ := sdiff_union_of_subset (subset_univ U)
  rw [← hu,run_union o h D t hd,mul_apply_eq_comp]
  let π := PiLp.proj 2 (𝕜:=ℂ) (fun _ : S → Fin d => ℂ) x
  let z := (↑(-t / D) : ℂ) * Complex.I
  have hz (u : Sector S d) : π ((z • ∑ i ∈ V, H o p i) u) = 0 * π u := by
    have heq : (∑ i ∈ V, H o p i) u x = 0 := by
      rw [_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => vacant o x (he i (mem_sdiff.mp hi).2) u
    rw [_root_.smul_apply,map_smul,zero_mul]
    exact (congrArg (z • ·) heq).trans (smul_zero _)
  exact (InteractionLayerWire.coordinate _ _ _ hz (run o p D t U v)).trans
    (by rw [Complex.exp_zero,one_mul]; rfl)

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Growth Circuit
section

/-! The coherently controlled address preparation and the exact growth
map together implement the branching isometry on the actual path wires. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model BitCircuit SmallFourier
open SmallValid (Label)
open SmallCornersBits (cap)
open SmallColumn (labelSpace labelCost)
open Tableaux (FourierLabel)
open scoped Classical
variable {k n : ℕ}

theorem grow_amplitudes (hk : 0 < k) (hn : mapRoom k ≤ n)
    (hi : width (Input k) ≤ n) (ho : width (Label (k+1)) ≤ n) :
    ∃ c : Circuit n, c.length ≤ mapCost k ∧ ∀ z : FourierLabel k → ℂ,
      run c (ReachPad hi (intermediate z)) = ReachPad ho (SmallYoung.input (branch z)) := by
  obtain ⟨c,hc,ec⟩ := basis hk hn hi ho
  refine ⟨c,hc,fun z => ?_⟩
  rw [expand,assemble]
  simp only [map_sum,map_smul,ec]

def room (k L : ℕ) := max (width (Input k)+labelSpace k L) (mapRoom k)
def cost (k L : ℕ) := labelCost k L + mapCost k

theorem fits {L : ℕ} (hn : room k L ≤ n) :
    width (Label k) ≤ n ∧ width (Input k) ≤ n ∧ width (Label (k+1)) ≤ n := by
  have h := le_trans (le_max_left _ _) hn
  have h' := le_trans (le_max_right _ _) hn
  unfold mapRoom at h'
  have hi : width (Input k) = width (Label k) + width (Slot k) := rfl
  omega

theorem circuit (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) (hn : room k L ≤ n)
    (hi : width (Label k) ≤ n) (ho : width (Label (k+1)) ≤ n) :
    ∃ c : Circuit n, c.length ≤ cost k L ∧ ∀ z : FourierLabel k → ℂ,
      ‖run c (ReachPad hi (SmallYoung.input z)) -
        ReachPad ho (SmallYoung.input (branch z))‖ ≤ loss k L * ‖SmallYoung.input z‖ := by
  obtain ⟨a,ha,ea⟩ := initial hk L h (n:=n) ((le_max_left _ _).trans hn) hi (fits hn).2.1
  obtain ⟨b,hb,eb⟩ := grow_amplitudes hk ((le_max_right _ _).trans hn) (fits hn).2.1 ho
  refine ⟨a++b,by rw [List.length_append]; exact Nat.add_le_add ha hb,fun z => ?_⟩
  rw [run_append,← eb,← map_sub,LinearIsometryEquiv.norm_map,SmallYoung.input_norm]
  exact ea z

end FourierSchur.SmallGrowth

end
end

-- Small Growth Size
section

/-! Space consumed by the partial bijection on valid growth labels. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit SmallCornersBits
open SmallValid (Label Path bits blocks)
open SmallRows (storeSize opSize scale)
open LabelConversion (digits)
open scoped Classical

theorem slot_width (k : ℕ) : width (Slot k) ≤ digits k :=
  Nat.clog_mono_right 2 (SmallRows.cap_k k)

theorem cell_width (k : ℕ) : width (CellPos k) = digits k + digits k := rfl

theorem cell_store (k : ℕ) : width (CellPos k) ≤ 2 * storeSize k := by
  have h := SmallRows.linear_count (show 1 ≤ scale k by unfold scale;omega)
  rw [one_mul] at h
  rw [cell_width]
  omega

theorem path_width (k : ℕ) : width (Path k) = k * (bits k + bits k) := rfl

theorem path_store (k : ℕ) : width (Path k) ≤ 2 * storeSize k := by
  have h : k ≤ scale k := (Nat.le_succ k).trans (SmallRows.k_scale k)
  have hh := Nat.mul_le_mul h (Nat.le_succ (bits k))
  rw [path_width]
  unfold storeSize
  linarith only [hh]

theorem pair_width (k : ℕ) :
    width (Label k) ≤ 4*storeSize k ∧ width (Label (k+1)) ≤ 4*storeSize k := by
  have h := path_store k
  have h' : width (Path (k+1)) ≤ 2*storeSize k := by
    change (k+1)*(digits k + digits k) ≤ _
    linarith only [SmallRows.linear_count (SmallRows.k_scale k)]
  change width (Path k) + width (Path k) ≤ _ ∧
    width (Path (k+1)) + width (Path (k+1)) ≤ _
  constructor <;> omega

theorem io_width (k : ℕ) :
    width (Input k) ≤ 5*storeSize k ∧ width (Middle k) ≤ 6*storeSize k := by
  have h := SmallRows.linear_count (show 1 ≤ scale k by unfold scale;omega)
  rw [one_mul] at h
  have hh := (pair_width k).1
  have ha := slot_width k
  have hc := cell_store k
  change width (Label k)+width (Slot k) ≤ _ ∧ width (Label k)+width (CellPos k) ≤ _
  omega

theorem path_prices (k : ℕ) :
    attachPrice k ≤ 4*storeSize k ∧ cutPrice k ≤ 32*storeSize k := by
  have h := Nat.mul_le_mul ((Nat.le_succ k).trans (SmallRows.k_scale k))
    (Nat.le_refl (bits k+1))
  have h' : k * (bits k+1) ≤ storeSize k := h
  change _ ∧ k*((7*bits k+9)+(7*bits k+9)) ≤ _
  unfold attachPrice
  constructor
  · linarith only [SmallRows.linear_count (SmallRows.k_scale k)]
  · linarith only [h',Nat.zero_le (k*bits k),Nat.zero_le k]

theorem slot_prices (k : ℕ) :
    fetchPrice k ≤ 30*storeSize k ∧ locatePrice k ≤ 30*storeSize k := by
  have h := SmallRows.small_count (SmallRows.cap_scale k)
  have h' := Nat.mul_le_mul_left (cap k) (slot_width k)
  have e : width (Item k) = 1 + (digits k + digits k) := rfl
  rw [fetchPrice,locatePrice,cell_width,e]
  constructor <;> linarith only [h.trans (SmallRows.room_scale k),h',
    SmallRows.linear_count h,SmallRows.unit_store k]

end FourierSchur.SmallGrowth

end
end

-- Small Uniform Drop TM
section

/-! # The binary-input machine for moving the entire tableau bank -/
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

def pullTape (T : FourierTables) (t n p : ℕ) :=
  (List.range n).flatMap fun i => recordTwo i (t+i) (T.S ⟨p⟩)

theorem pull_stream (T : FourierTables) (ht : 0 < t) (p : ℕ) (hj : j ≤ n) :
    Stream p (pull t n j hj) (pullTape T t j p) := by
  induction j with
  | zero => exact Stream.empty _ _
  | succ j ih =>
    rw [pull,switchWires,dif_neg (different ht _)]
    simp only [pullTape,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    apply Stream.append (ih (Nat.le_of_succ_le hj))
    exact Stream.single (describe_two _ _ (different ht _) _ _ (T.asw ⟨p⟩))

theorem pull_fast (T : FourierTables) :
    Fast (fun q : ℕ × Ix × Ix => pullTape T q.1 q.2.1.val q.2.2.val) := by
  have h := fast_id (α:=ℕ × Ix × Ix)
  apply SmallEraseTM.fast_range (Small.of_fast h.snd.fst)
    (fun q i => recordTwo i (q.1+i) (T.S q.2.2))
  have hl := fast_id (α:=(ℕ × Ix × Ix) × Ix)
  have hi := (Small.of_fast hl.snd).binary
  exact fast_recordTwo hi (nat_add.comp (hl.fst.fst.pair hi)) (T.fs.comp hl.fst.snd.snd)

theorem binary_k {w : ℕ → ℕ} (C : ∀ k, Circuit (w k)) :
    Writes (charge parameters C) (query parameters) (fun q => code q.1) := by
  have hn : Poly (fun s : Tape => code (TMParse.number s)) := TMParse.number_fast
  have h := hn.apply (query_bound parameters C)
  simpa only [query_eq,TMParse.number_unsigned] using h

theorem unary_budget {w : ℕ → ℕ} (C : ∀ k, Circuit (w k)) {f : ℕ → ℕ} (hf : Fast f)
    (h : ∀ k, f k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (Ix.mk (f q.1))) := by
  have hn : Writes (charge parameters C) (query parameters) (fun q => unsigned (f q.1)) :=
    (fast_unsigned.comp hf).apply (u:=fun q : ℕ × ℕ => q.1) (binary_k C)
  apply EffectiveLibraryArithmetic.decode (n:=fun q : ℕ × ℕ => f q.1) hn X
  intro q
  rw [eval_X,EffectiveLibraryTime.charge]
  exact (h q.1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem uniform_shift {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) (ht : ∀ k, 0 < a k) :
    Uniform parameters (fun k => a k+b k) (fun k => shift (a k) (b k)) := by
  let C := fun k => shift (a k) (b k)
  obtain ⟨T⟩ := fourier_tables
  have hk := binary_k C
  have hw := (fast_unsigned.comp (nat_add.comp (ha.pair hb))).apply (u:=Prod.fst) hk
  have hi := ha.apply (u:=Prod.fst) hk
  have hn := unary_budget C hb (fun k => (pull_length (ht k) le_rfl).symm.le)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=input) (parse C)
  have hu := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => Ix.mk (b q.1))
    (g:=fun q => Ix.mk q.2) hn hp
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => a q.1)
    (g:=fun q => (Ix.mk (b q.1),Ix.mk q.2)) hi hu
  have hout := (pull_fast T).apply (u:=fun q : ℕ × ℕ => (a q.1,Ix.mk (b q.1),Ix.mk q.2)) hx
  apply (uniform_iff parameters C).mpr
  refine ⟨_,hw.append hout,?_⟩
  intro q
  obtain ⟨ts,h,he⟩ := pull_stream (n:=b q.1) T (ht q.1) q.2 le_rfl
  exact ⟨ts,h,congrArg (fun x => unsigned (a q.1+b q.1) ++ x) he⟩

theorem registers_fast : Fast registers :=
  nat_add.comp (bits_small.binary.pair (fast_const 1))

theorem after_fast : Fast after := by
  have hk := nat_add.comp ((fast_id (α:=ℕ)).pair (fast_const 1))
  rw [funext table_width]
  exact nat_mul.comp ((nat_mul.comp ((fast_const 4).pair hk)).pair bits_small.binary)

theorem uniform_drop : Uniform parameters wires drop :=
  uniform_shift registers_fast after_fast (fun k => by unfold registers; omega)

theorem uniform_drop_inverse : Uniform parameters wires (fun k => dagger (drop k)) :=
  TMAdjoint.uniform_dagger uniform_drop

end FourierSchur.SmallUniform

end
end

-- Row Recursion Boundary Control
section

/-! Algorithm 5.2, line 5. A physical zero-controlled decoder on both
branches of the overflow test, with the adjoint of the very same circuit.
The flag-one component is arbitrary and is bypassed without any error. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionBoundary
open Model NandCompiler RectShift CutWidthProjection ShuffleLift Control
open AppendPort (column Change)
open GateBounds (narrow)
variable {X : Type} {n m N d v a M : ℕ} {g δ : ℝ}

def branches (x z : Space N) : Space (N+1) :=
  slot (flat N 1) (fun _ => false) x + slot (flat N 1) (fun _ => true) z

theorem zero_control (c : Circuit N) :
    ∃ D : Circuit (N+1), D.length ≤ 22*c.length ∧
      ∀ x z, run D (branches x z) = branches (run c x) z := by
  obtain ⟨D,hD,h⟩ := controlled_circuit c false
  refine ⟨D,hD,?_⟩
  intro x z
  apply (split (flat N 1)).injective
  apply PiLp.ext
  intro b
  rw [h]
  have hb : b = (fun _ => b 0) := funext fun i => congrArg b (Subsingleton.elim i 0)
  have neq : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun e => Bool.false_ne_true (congrFun e 0)
  by_cases hp : b 0 = false
  · have hf : b = fun _ => false := hb.trans (by rw [hp])
    rw [if_pos hp,hf]
    simp [branches,slot_block,neq]
  · have ht : b = fun _ => true := hb.trans (by rw [Bool.eq_true_of_not_eq_false hp])
    rw [if_neg hp,ht]
    simp [branches,slot_block,Ne.symm neq]

theorem branch_error (x y z : Space N) : ‖branches x z - branches y z‖ = ‖x-y‖ := by
  rw [branches, branches, add_sub_add_right_eq_sub, ← map_sub, LinearIsometry.norm_map]

/-- The flag is the final wire, following the common padded work space.
All positions of the stopped branch are retained, even in a superposition
with a live decoder input and arbitrary mask registers. -/
def Controlled (x : X → Space n) (y : X → Space m) (G ε : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit (N+1),
    (c.length:ℝ) ≤ G ∧ ((dagger c).length:ℝ) ≤ G ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (b : I → ℂ) (z : Space N),
      let u := ∑ i, b i • x (f i)
      let v := ∑ i, b i • y (f i)
      let U := branches (ReachPad hn u) z
      let V := branches (ReachPad hm v) z
      ‖run c U - V‖ ≤ ε * ‖u‖ ∧ ‖run (dagger c) V - U‖ ≤ ε * ‖v‖

theorem controlled {x : X → Space n} {y : X → Space m} (h : Move x y g δ) :
    Controlled x y (22*g) δ := by
  obtain ⟨N,hn,hm,c,hc,e⟩ := h.circuit
  obtain ⟨D,hD,r⟩ := zero_control c
  have hcost : (D.length:ℝ) ≤ 22*g := by
    refine le_trans (b:=22*(c.length:ℝ)) ?_ (mul_le_mul_of_nonneg_left hc (by norm_num))
    exact_mod_cast hD
  refine ⟨N,hn,hm,D,hcost,by rw [dagger_cost]; exact hcost,?_⟩
  intro I _ f b z
  dsimp only
  constructor
  · rw [r,branch_error]
    exact e f b
  · rw [run_dagger,← (run D).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev,r,branch_error,← h.iso]
    exact e f b

/-- A single zero-controlled circuit, including work and retained masks,
for all allowed columns and a completely unrestricted stopped branch. -/
theorem line_five (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change (d*v) d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {X : Type} {a : ℕ} (e : X → Inputs M d v) (z : X → Bits a),
      Controlled (fun i => front (z i) (column hd t (e i)))
        (fun i => ket (join (z i) (path (e i))))
        (22*(price M (d*v) d + G + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := decode A B hA
  refine ⟨C,c,?_⟩
  intro M d v w L g t G δ hd hv hvw hL hN hδ hc hf X a e z
  exact controlled (masked hd e z (add_nonneg hδ (Real.exp_pos _).le)
    (h hd hv hvw hL hN hc hf))

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Child Pack
section

/-! Algorithm 5.2, step 6. Restore the word capacity M by an exact
reversible circuit before the Hecke change. The recursive encoder is only
called at its own capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler BitCircuit RectShift CutWidthProjection AppendInsert
open RowRecursionBoundary (price repack Basis fstWord sndWord)
open AppendPort (Change label column resize)
open RowCut (Words)
variable {M N r c v d h w : ℕ} {g G δ ε t : ℝ}

def fit (q : Inputs M c v) (hq : q.1.val ≤ N) : Inputs N c v :=
  ⟨⟨q.1.val,Nat.lt_succ_of_le hq⟩, q.2⟩

theorem fits (q : Inputs M c v) : q.1.val ≤ cap M c v :=
  le_min (Nat.le_of_lt_succ q.1.isLt) (length_le q.2.val q.2.property)

/-- Repack both output words coherently, including all padding and the
two encoded lengths. The source and target capacities may coincide. -/
theorem repack_columns (M v : ℕ) (hc : 1 ≤ c) (t : ℝ)
    (hn : ∀ q : Inputs M c v, q.1.val ≤ N) :
    Move (column (M:=M) (v:=v) hc t) (fun q => column hc t (fit q (hn q)))
      (price M N c) 0 := by
  have hm (i : Basis M c v) : i.1.1.val ≤ M := Nat.le_of_lt_succ i.1.1.isLt
  have hn' (i : Basis M c v) : i.1.1.val ≤ N := hn i.1
  have h := exact_move (repack hc (fstWord (M:=M) (v:=v)) sndWord hm hm hn' hn')
  have y := h.superpose (J:=fun q : Inputs M c v => AlphabetMask.Pair q.1.val c)
    (fun q z => ⟨q,z⟩) (fun q z => HeckeFactor.encode q.1.val c t z q.2.val)
  simp only [Fintype.sum_prod_type] at y
  exact y

theorem restore (M v : ℕ) (hc : 1 ≤ c) :
    Move (fun q : Inputs M c v => RectEncoder.output hc (resize q (fits q)))
      (fun q => RectEncoder.output hc (label q)) (price M (cap M c v) c) 0 := by
  have a := (repack_columns M v hc 1 fits).symm
  rw [AppendPort.column_one (M:=M) (v:=v) hc,
    AppendPort.column_one (M:=cap M c v) (v:=v) hc] at a
  exact a

theorem insert_child (hc : 1 ≤ c) (he : Encoder M c v hc g δ) (ht : Change M c v hc t G ε) :
    Move (fun q : Inputs M c v => ket (RectEncoder.input (resize q (fits q))))
      (column hc t) (g + price M (cap M c v) c + G) (δ+ε) := by
  unfold Encoder at he
  unfold Change at ht
  have a := he.reindex (fun q : Inputs M c v => resize q (fits q))
  simpa only [add_zero] using (a.trans (restore M v hc)).trans ht

/-- The index into the recursive call need not determine either mask.
The tagged Move is valid simultaneously for all spectator data. -/
theorem masked (hc : 1 ≤ c) (hδ : 0 ≤ δ+ε)
    (he : Encoder M c v hc g δ) (ht : Change M c v hc t G ε) :
    Move (input (M:=M) (r:=r) (c:=c) (v:=v)) (output hc t)
      (g + price M (cap M c v) c + G) (δ+ε) := by
  have a := (insert_child hc he ht).reindex (res (r:=r))
  have b := a.left hδ (fun i => code (tag i.val))
  simp only [front_ket] at b
  exact b

theorem superpose (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    Move (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (encoded hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) := by
  exact (masked (r:=r) hc hδ he ht).superpose
    (J:=fun _ : Words (Source M r d h w) => Live M r (d+h) v)
    (fun _ i => i) (fun ψ i => postGood M w r d h v t ψ i.val)

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Resize Calls
section

/-! The two recursive rectangular calls in the extension schedule.
The width of the supplied encoder is evaluated at the current node M,
while its capacity can be evaluated at the fixed root m. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace FourierSchur.RecursionNodeResize
open RowRecursionChild (Encoder cap)
open RowRecursionPrice (Input rows width child)
variable {L m M u s w : ℕ} {g δ : ℝ}

theorem upper (hm : M = min m (s*w)) (p : Input L M u s w)
    {hu : 1 ≤ u} :
    Encoder M u w hu g δ ↔ Encoder m u w hu g δ :=
  rebase hm (Nat.mul_le_mul_right _ p.extend.le)

theorem supplied_cap (hm : M = min m (s*w)) (p : Input L M u s w) :
    child L M u s w = min m (rows L u s * width M u w) :=
  child_cap hm (RowRecursionPrice.child_ok p).2.2.2.2.2

theorem supplied (hm : M = min m (s*w)) (p : Input L M u s w)
    {hp : 1 ≤ rows L u s} :
    Encoder M (rows L u s) (width M u w) hp g δ ↔
    Encoder m (rows L u s) (width M u w) hp g δ :=
  rebase hm (RowRecursionPrice.child_ok p).2.2.2.2.2

theorem supply (hm : M = min m (s*w)) (p : Input L M u s w)
    {hp : 1 ≤ rows L u s}
    (hx : Encoder m (rows L u s) (width M u w) hp g δ) :
    ∀ hp' : 1 ≤ rows L u s, Encoder M (rows L u s) (width M u w) hp' g δ :=
  fun _ => (supplied hm p).mpr hx

end FourierSchur.RecursionNodeResize

end
end

-- Row Recursion Merge
section

/-! Algorithm 5.2. Encode the two decoded paths in the exact layout used
by AppendInsert, and conversely recover the masks and the upper clock.
The result is uniform over all sizes and residual shapes at fixed capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionMerge
open AppendRoute BitCircuit RoutingCircuit Model NandCompiler
open RowRecursionSplit (marks unitPrice readPrice)
open CutWidthProjection (Outputs)
variable {M r d : ℕ}

def tag (y : Outputs M r d) :=
  (y.1,marks M d y.2.1.2.1,marks M d y.2.1.2.2)

def decoded (y : Outputs M r d) := (tag y,paths M y.2.2)

def middle (y : Outputs M r d) := (y.1,shifted false y,shifted true y)

def packed (y : Outputs M r d) := residual M y.2

def packPrice (M : ℕ) := 2 * charge M + 2 * (M*unitPrice M)

def openPrice (M : ℕ) := readPrice M + 2 * (M*unitPrice M) + 4 * charge M

theorem pack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (decoded (M:=M) (r:=r) (d:=d)) packed (packPrice M) := by
  have s := From.self (decoded (M:=M) (r:=r) (d:=d))
  have a := (s.snd.fst.pair s.fst.snd.fst).trans (AppendRoute.forward hm (aligned hn false))
  have b := (s.snd.snd.pair s.fst.snd.snd).trans (AppendRoute.forward hm (aligned hn true))
  have f : From (decoded (M:=M) (r:=r) (d:=d)) middle (2*charge M) := by
    simpa only [Nat.zero_add,two_mul] using! s.fst.fst.pair (a.pair b)
  have u := From.self (middle (M:=M) (r:=r) (d:=d))
  have c := (u.fst.pair u.snd.fst).trans (unrotate hn false)
  have e := (u.fst.pair u.snd.snd).trans (unrotate hn true)
  have g : From (middle (M:=M) (r:=r) (d:=d)) packed (2*(M*unitPrice M)) := by
    simpa only [Nat.zero_add,two_mul] using! c.pair e
  exact f.trans g

theorem unpack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (packed (M:=M) (r:=r) (d:=d)) decoded (openPrice M) := by
  let timed := fun y : Outputs M r d => (y.1,packed y)
  have s := From.self (packed (M:=M) (r:=r) (d:=d))
  have f : From (packed (M:=M) (r:=r) (d:=d)) timed (readPrice M) := by
    simpa only [Nat.zero_add,Nat.add_zero] using!
      (s.fst.trans (length_of_raw hn false)).pair s
  have u := From.self timed
  have a := (u.fst.pair u.snd.fst).trans (rotate hn false)
  have b := (u.fst.pair u.snd.snd).trans (rotate hn true)
  have g : From timed middle (2*(M*unitPrice M)) := by
    simpa only [Nat.zero_add,two_mul] using! u.fst.pair (a.pair b)
  have v := From.self (middle (M:=M) (r:=r) (d:=d))
  have ml := v.snd.fst.trans (backward_lo hm (aligned hn false))
  have mr := v.snd.snd.trans (backward_lo hm (aligned hn true))
  have pl := v.snd.fst.trans (backward_hi hm (aligned hn false))
  have pr := v.snd.snd.trans (backward_hi hm (aligned hn true))
  have e : From (middle (M:=M) (r:=r) (d:=d)) decoded (4*charge M) := by
    rw [show 4*charge M = 0+(0+charge M + (0+charge M)) + (0+charge M + (0+charge M)) by omega]
    exact (v.fst.pair (ml.pair mr)).pair (pl.pair pr)
  exact (f.trans g).trans e

theorem bill (hm : 0 < M) (hn : r+d ≤ 2*M) :
    192 * (packPrice M + openPrice M) +
      3 * (8 * Nat.clog 2 (M+1) + 16 * (M*size M)) ≤ 2 * fee M := by
  have h := RowRecursionSplit.bill hm hn
  unfold RowRecursionSplit.forwardPrice RowRecursionSplit.inversePrice at h
  unfold packPrice openPrice
  omega

theorem merge (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun y : Outputs M r d =>
      ket (join (code (tag y)) (code (paths M y.2.2))))
      (fun y => ket (code (residual M y.2))) (2 * fee M) := by
  have hm : 0 < M := by omega
  have a := Reach.of_from (pack hm hn) (unpack hm hn)
  simp only [decoded,packed,HodgeLift.code_prod] at a
  refine a.mono ?_
  apply le_trans _ (bill hm hn)
  simp only [Reg,width_product,width_function,Fintype.card_fin]
  change 192 * _ + 3 * ((Nat.clog 2 (M+1) + (M*size M + M*size M) +
    (M*size M + M*size M)) + (M*size M + M*size M)) ≤ _
  omega

open AppendInsert (Stage Bus)
open RowRecursion (lowerClock)

def stageIn (i : Stage M r d) :=
  ((lowerClock i.1,tag i.2),paths M i.2.2.2)

def stageOut (i : Stage M r d) :=
  (lowerClock i.1,residual M i.2.2)

theorem stage_pack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (stageIn (M:=M) (r:=r) (d:=d)) stageOut (packPrice M) := by
  have s := From.self (stageIn (M:=M) (r:=r) (d:=d))
  have p := (s.fst.snd.pair s.snd).trans ((pack hm hn).restrict (fun i : Stage M r d => i.2))
  simpa only [Nat.zero_add] using! s.fst.fst.pair p

theorem stage_unpack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (stageOut (M:=M) (r:=r) (d:=d)) stageIn (openPrice M) := by
  let temp := fun i : Stage M r d => (lowerClock i.1,decoded i.2)
  have s := From.self (stageOut (M:=M) (r:=r) (d:=d))
  have p := s.snd.trans ((unpack hm hn).restrict (fun i : Stage M r d => i.2))
  have f : From (stageOut (M:=M) (r:=r) (d:=d)) temp (openPrice M) := by
    simpa only [Nat.zero_add] using! s.fst.pair p
  have u := From.self temp
  have g : From temp stageIn 0 := (u.fst.pair u.snd.fst).pair u.snd.snd
  exact f.trans g

/-- This input layout keeps the full clock and sparse paths in front
of the upper clock and two masks. The output retains the full clock. -/
theorem stage (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Stage M r d =>
      ket (join (code (lowerClock i.1,tag i.2)) (code (paths M i.2.2.2))))
      (fun i => ket (code (lowerClock i.1,residual M i.2.2))) (2 * fee M) := by
  have hm : 0 < M := by omega
  have a := Reach.of_from (stage_pack hm hn) (stage_unpack hm hn)
  simp only [stageIn,stageOut,HodgeLift.code_prod] at a ⊢
  refine a.mono ?_
  apply le_trans _ (bill hm hn)
  simp only [Bus,Reg,width_product,width_function,Fintype.card_fin]
  change 192 * _ + 3 *
    (((Nat.clog 2 (M+1) + (M*size M + M*size M) +
        (Nat.clog 2 (M+1) + (M*size M + M*size M))) + (M*size M + M*size M)) +
      ((Nat.clog 2 (M+1) + (M*size M + M*size M)) + (M*size M + M*size M))) ≤ _
  omega

end FourierSchur.RowRecursionMerge

end
end

-- Row Recursion State
section

/-! Algorithm 5.2. Physical flags on complete superpositions of split upper
words, including the two retained masks and sparse lower paths. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model BitCircuit NandCompiler
open RectRegisters (A)
open RowCut (Words)
variable {M r d n b : ℕ}

def rawBits (hd : 1 ≤ d) (i : Upper M r d) :=
  join (code (clocks i)) (wires hd (contents i))

def branchBits (hd : 1 ≤ d) (i : Upper M r d) (f : Bool) :=
  join (code (clocks i)) (join (wires hd (contents i)) (code f))

def flagBits (hd : 1 ≤ d) (b : ℕ) (i : Upper M r d) :=
  branchBits hd i (overflow b (lengthField i) (lengthField i))

theorem wire_inj (hd : 2 ≤ d) :
    Function.Injective (wires (M:=M) (d:=d) (by omega)) := by
  intro i j h
  simp only [wires,RectOne.variableWord,dif_pos hd,Fisher.join_eq] at h
  exact Prod.ext (RectFJ.word_injective hd h.1) (RectFJ.word_injective hd h.2)

theorem branch_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (f : Upper M r d → Bool) :
    Function.Injective (fun i => branchBits (d:=d) (by omega) i (f i)) := by
  intro i j h
  simp only [branchBits,Fisher.join_eq] at h
  exact unpack_inj hc (Prod.ext (BitCircuit.Encoding.inj h.1) (wire_inj hd h.2.1))

def liftWords {I : Type} [Fintype I] (e : I → Bits n) (ψ : Words I) : Space n :=
  ∑ i, ψ i • ket (e i)

theorem lift_distance {I : Type} [Fintype I] (e : I → Bits n)
    (he : Function.Injective e) (ψ φ : Words I) :
    ‖liftWords e ψ - liftWords e φ‖ = ‖ψ - φ‖ := by
  let E : I ↪ Bits n := ⟨e,he⟩
  have hh : liftWords e ψ - liftWords e φ = GateBounds.load E (ψ-φ).ofLp := by
    rw [liftWords,liftWords,← Finset.sum_sub_distrib,GateBounds.load]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    ext z
    by_cases hz : z = e i <;> simp [ket,E,hz]
  rw [hh,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),SchurCode.load_norm_sq,
    PiLp.norm_sq_eq_of_L2]

theorem flag_reach (M r b : ℕ) (hd : 1 ≤ d) :
    Reach (liftWords (rawBits (M:=M) (r:=r) hd))
      (liftWords (flagBits hd b)) (price M (CosetCode.n M d)) := by
  have ha := ((mark_words M b hd).reindex (fun i : Upper M r d => contents i)).left
    (fun i => code (clocks i))
  have h : Reach (fun i : Upper M r d => ket (rawBits hd i))
      (fun i => ket (flagBits hd b i)) (price M (CosetCode.n M d)) := by
    have f (i : Upper M r d) := RectShift.front_ket (code (clocks i)) (wires hd (contents i))
    have g (i : Upper M r d) := RectShift.front_ket (code (clocks i)) (tagged hd b (contents i))
    unfold RectShift.front at f g
    simp only [f,g] at ha
    exact ha
  obtain ⟨N,hx,hy,hw,hw',c,hc,he⟩ := h
  refine ⟨N,hx,hy,hw,hw',c,hc,?_⟩
  intro ψ
  simp only [liftWords,map_sum,map_smul,he]

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Write
section

/-! Reconstruct all four coordinates and the length field. Inactive
records are set to zero, even though the rank scan includes padding. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit RoutingCircuit CutWidthProjection
open AppendRoute (Digit Reg path paths size)
open RowRecursionSplit (unitPrice moveDigit readPrice)
open RectWire (Packet pkt)
variable {M N d v : ℕ}

def registers (i : Item M N d v) :=
  (clock i, compact i, ordinals (compact i).1, ordinals (compact i).2)

def scanFee (M : ℕ) := readPrice M + (rankFee M + rankFee M)

theorem scan (hc : d ≤ 2*M) :
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) registers (scanFee M) := by
  have f := From.self (compact (M:=M) (N:=N) (d:=d) (v:=v))
  have a := f.fst.trans (rank_from (fun i : Item M N d v => (compact i).1))
  have b := f.snd.trans (rank_from (fun i : Item M N d v => (compact i).2))
  simpa only [Nat.zero_add] using! (recover_clock hc).pair (f.pair (a.pair b))

theorem write_row (hN : N ≤ M) (hc : d ≤ 2*M) (b : Bool) (j : Fin N) :
    From (registers (M:=M) (N:=N) (d:=d) (v:=v))
      (fun i => field i j (rowIndex b)) (unitPrice M) := by
  let a := registers (M:=M) (N:=N) (d:=d) (v:=v)
  let u := Fin.castLE hN j
  have h := From.self a
  have x : From a (fun i => path M i.val.2.val b u) 0 := by
    cases b
    · exact h.snd.fst.fst.get u
    · exact h.snd.fst.snd.get u
  have he (i : Item M N d v) (hi : u.val < (clock i).val) :
      (path M i.val.2.val b u).val+0 = (field i j (rowIndex b)).val+1 := by
    rw [row_field i b j hi,path_at hc i.val.2.val b u hi,Nat.add_zero]
    rfl
  exact moveDigit (by omega) (Nat.succ_pos _) (by omega) h.fst x (LabelRankBits.const a true)
    u 0 1 0 1 (fun i hi _ => he i hi) (fun i hi _ => he i hi)
    (fun i hi => congrArg Fin.val (field_pad i j hi _))

theorem write_col (hN : N ≤ M) (hc : d ≤ 2*M) (b : Bool) (j : Fin N) :
    From (registers (M:=M) (N:=N) (d:=d) (v:=v))
      (fun i => field i j (colIndex b)) (unitPrice M) := by
  let a := registers (M:=M) (N:=N) (d:=d) (v:=v)
  let u := Fin.castLE hN j
  have h := From.self a
  have x : From a (fun i => ordinals (path M i.val.2.val b) u) 0 := by
    cases b
    · exact h.snd.snd.fst.get u
    · exact h.snd.snd.snd.get u
  have he (i : Item M N d v) (hi : u.val < (clock i).val) :
      (ordinals (path M i.val.2.val b) u).val+0 = (field i j (colIndex b)).val+0 := by
    rw [col_field i b j hi]
    exact ordinals_path hc (Nat.le_of_lt_succ i.val.1.isLt) i.val.2.val b ⟨j.val,hi⟩
  exact moveDigit (by omega) (Nat.succ_pos _) (by omega) h.fst x (LabelRankBits.const a true)
    u 0 0 0 0 (fun i hi _ => he i hi) (fun i hi _ => he i hi)
    (fun i hi => congrArg Fin.val (field_pad i j hi _))

def writeFee (M N : ℕ) := scanFee M + (N*4+1)*(castCost N + unitPrice M)

theorem rebuild (hN : N ≤ M) (hc : d ≤ 2*M) :
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) frame (writeFee M N) := by
  suffices hf : From (registers (M:=M) (N:=N) (d:=d) (v:=v))
      (fun i => (frame i).data) ((N*4+1)*(castCost N + unitPrice M)) from
    (scan hc).trans (hf.map (LabelConversion.pack_cost_zero _ _))
  apply From.tab
  intro k
  cases k using Fin.cases with
  | zero =>
    have h := From.self (registers (M:=M) (N:=N) (d:=d) (v:=v))
    apply From.weaken (s:=castCost N) _ (Nat.le_add_right ..)
    exact cast_clock h.fst (fun i => rfl)
  | succ k =>
    obtain ⟨⟨j,z⟩,rfl⟩ := finProdFinEquiv.surjective k
    apply From.weaken (s:=unitPrice M) _ (Nat.le_add_left ..)
    fin_cases z
    · exact write_row hN hc false j
    · exact write_col hN hc false j
    · exact write_row hN hc true j
    · exact write_col hN hc true j

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Bounds
section

/-! Bounds needed for comparing a binary register against a scaled cell
amplitude. They hold before the final rounding step. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory DiscreteGaussianArithmetic
open scoped Real

theorem prefactor_fourth (c : ℕ) :
    prefactor c ^ 4 = 2 / (2:ℝ)^(2*c) := by
  unfold prefactor
  rw [show 4 = 2*2 by decide, pow_mul,div_pow,Real.sq_sqrt (spacing_pos _).le,
    Real.sq_sqrt (Real.sqrt_nonneg _), div_pow,Real.sq_sqrt Real.pi_pos.le,
    spacing, Real.sq_sqrt (by positivity)]
  push_cast
  field_simp

theorem truncated_le (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    ‖truncated c q x‖ ≤ (3/2) / √(√π) := by
  have ht : tolerance (c+4+2) ≤ 1/8 := by
    rw [tolerance, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hg : ‖gaussian x‖ ≤ 1 / √(√π) := by
    rw [gaussian, envelope, norm_div, Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) (by positivity)
  have he := shifted_relative c hq hx
  have hm := norm_sub_norm_le (truncated c q x) (gaussian x)
  rw [norm_sub_rev] at hm
  calc
    _ ≤ 3/2 * ‖gaussian x‖ := by
      linarith only [he,hm,mul_le_mul_of_nonneg_right ht (norm_nonneg (gaussian x)),
        norm_nonneg (gaussian x)]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
      ring

theorem shape_bound (c : ℕ) (hc : 2 ≤ c) (t : ℤ) (ht : Within c t) :
    |(shape c (theta c)).eval (t:ℝ)| ≤ 3/2 := by
  let h := spacing (2^(2*c))
  have hh : 0 < h := spacing_pos _
  have hp : 0 < prefactor c := div_pos (Real.sqrt_pos.mpr hh) (by positivity)
  have hi := norm_setIntegral_le_of_norm_le_const (f:=truncated c (theta c))
    (s:=cell h t) (μ:=volume) measure_Ioc_lt_top
    (fun _ hx => truncated_le c (safe_theta c) (inside hc hx ht))
  rw [show volume.real (cell h t) = h from interval_volume _ hh] at hi
  have he := congrArg norm (cell_integral c (safe_theta c) t)
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hh),abs_mul,abs_of_pos hp] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← he]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (√h)⁻¹)).trans_eq ?_
  change (√h)⁻¹ * (3/2 / √(√π) * h) = √h / √(√π) * (3/2)
  field_simp
  rw [Real.sq_sqrt hh.le]

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Global
section

/-! Squared error over the whole signed grid. The integer cutoff and the
rational Taylor coefficients are used at the same precision as the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory Finset GridAverages Model
open DiscreteGaussianArithmetic
open scoped Real

def coefficient (c : ℕ) (t : ℤ) : ℝ :=
  if Within c t then (shape c (theta c)).eval (t:ℝ) else 0

def vector (c : ℕ) := BinaryQFT.encode (2*c)
  (fun j => ((prefactor c * coefficient c (Grid.signed j) : ℝ):ℂ))

def piece (c : ℕ) (t : ℤ) (x : ℝ) : ℂ :=
  if Within c t then truncated c (theta c) x else 0

theorem piece_cont (c : ℕ) (t : ℤ) : Continuous (piece c t) := by
  unfold piece
  by_cases ht : Within c t
  · simp only [if_pos ht]
    exact (linePolynomial (c+4)).continuous.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  · simp only [if_neg ht]
    exact continuous_const

theorem piece_integral (c : ℕ) (t : ℤ) :
    (√(spacing (2^(2*c))):ℂ)⁻¹ *
      (∫ x in cell (spacing (2^(2*c))) t, piece c t x) =
      ((prefactor c * coefficient c t : ℝ):ℂ) := by
  unfold piece coefficient
  by_cases ht : Within c t
  · simp only [if_pos ht]
    exact cell_integral c (safe_theta c) t
  · simp [ht]

theorem pointwise (c : ℕ) (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) :
    ‖gaussian x - piece c t x‖^2 ≤ majorant (c+4) gaussian reference x := by
  unfold piece majorant
  split
  · rename_i hi
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (reference_pos _).le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (shifted_relative c (safe_theta c) (inside hc hx hi)) _
  · rename_i hi
    rw [sub_zero]
    exact le_add_of_nonneg_of_le (by positivity) (outside_real (c+4) x (outside hc hx hi))

theorem cell_error (c : ℕ) (hc : 2 ≤ c) (t : ℤ) :
    ‖encode (spacing (2^(2*c))) gaussian t -
      ((prefactor c * coefficient c t:ℝ):ℂ)‖^2 ≤
      ∫ x in cell (spacing (2^(2*c))) t, majorant (c+4) gaussian reference x := by
  rw [← piece_integral,encode,Complex.real_smul,Complex.ofReal_inv]
  have hh := spacing_pos (2^(2*c))
  exact cell_average_error measurableSet_Ioc measure_Ioc_lt_top.ne (Real.sqrt_pos.mpr hh)
    ((interval_volume _ hh).trans (Real.sq_sqrt hh.le).symm)
    (GaussianDeficit.continuous_gaussian.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((piece_cont c t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (line_budget (c+4)).1.integrableOn (fun _ hx => pointwise c hc hx)

theorem global_error (c : ℕ) (hc : 2 ≤ c) :
    ‖vector c - signedState (2*c)‖ ≤ tolerance (c+4) := by
  let h := spacing (2^(2*c))
  let J (i : Bits (2*c)) := signed (BinaryQFT.label (2*c) i)
  have hd : Pairwise (Function.onFun Disjoint (fun i => cell h (J i))) := by
    intro i j hij
    apply cells_disjoint (spacing_pos _)
    intro he
    apply hij
    apply (BinaryQFT.label (2*c)).injective
    simpa only [J,signed_cast] using congrArg (fun z : ℤ => (z : ZMod (2^(2*c)))) he
  obtain ⟨hi,hb⟩ := line_budget (c+4)
  rw [norm_sub_rev, ← sq_le_sq₀ (norm_nonneg _) (tolerance_pos _).le,
    EuclideanSpace.norm_sq_eq]
  refine le_trans ?_ ((sum_cells (fun _ => measurableSet_Ioc) hd hi
    (majorant_nonneg _ gaussian (fun x => (reference_pos x).le))).trans hb)
  exact sum_le_sum (fun i _ => cell_error c hc (J i))

theorem padded_error (c a : ℕ) (hc : 2 ≤ c) :
    ‖clean (2*c) a (vector c) - clean (2*c) a (signedState (2*c))‖ ≤ tolerance (c+4) := by
  rw [← map_sub,LinearIsometry.norm_map]
  exact global_error c hc

end FourierSchur.DiscreteGaussianError

end
end

-- Half Physical
section

/-! Place all physical paired-word states on the same Fourier coefficient
domain. Remove the initial masks and recover the clean word registers. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.HalfPhysical
open Model NandCompiler HalfRoute HalfOverlap
open InitLaunch (Domain prepared)
open InitPromise (coeff)
open InitCoherent (Inputs)
open RectRegisters (A)
open GateBounds (load)
variable {M j r v d b : ℕ}

def state (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r v) :
    Space (A M d+A M d) :=
  load (enc M d hd) (image M hr t *ᵥ coeff r x.val)

def wide (hj : 2 ≤ j) (hr : r ≤ j) (h : j ≤ d) (t : ℝ) (x : Domain M r v) :
    Space (A M d+A M d) :=
  load (enc M d (hj.trans h)) (expanded M hr h t *ᵥ coeff r x.val)

theorem prepared_sum (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) :
    prepared hd hr x = ∑ z : Ix M d, (image M hr 1 *ᵥ coeff r x.val) z •
      ket (InitMasks.enc M d hd (HalfFrames.plain z)) := by
  rw [prepared,InitCompiled.embed,SignPost.load_eq,Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sum_type]
  simp [InitPromise.clean,image,Coherent.block_action,InitFlag.clean,HalfFrames.plain]

theorem unpack (hm : 2 ≤ M) (hd : 2 ≤ d) (hr : r ≤ d) (hb : d+M ≤ 2^b) :
    Reach (fun x : Domain M r v => prepared hd hr x)
      (state hd hr 1) (200000*M*(b+1)) := by
  have f := (HalfFrames.clear hm hd hb).reindex
    (fun z : Σ _ : Domain M r v, Ix M d => z.2)
  have h := @Reach.sum (Domain M r v) _ _ _ (fun _ => Ix M d) (fun _ => inferInstance)
    _ _ f (fun x z => (image M hr 1 *ᵥ coeff r x.val) z)
  rw [show (@prepared M r v d hd hr) = _ from funext (fun x => prepared_sum hd hr x)]
  unfold state
  simp only [SignPost.load_eq]
  exact h

theorem shrink_exact (hm : 2 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j) (h : j ≤ d)
    (hb : d+M ≤ 2^b) (t : ℝ) :
    Reach (fun x : Domain M r v => wide hj hr h t x)
      (state hj hr t) (200000*M*(b+1)) := by
  have f := (shrink M hj h).reindex (fun z : Σ _ : Domain M r v, Ix M j => z.2)
  have e := @Reach.sum (Domain M r v) _ _ _ (fun _ => Ix M j) (fun _ => inferInstance)
    _ _ f (fun x z => (image M hr t *ᵥ coeff r x.val) z)
  unfold state
  simp only [wide,SignPost.load_eq,expanded_sum]
  exact e.mono (charge hm hj h hb)

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Turn
section

/-! Exact invariance under the simultaneous rotations, for all control
values. The rescaled poles are sums of the fixed-width generators. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace FourierSchur.QueryNarrow
open QueryCapacity QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites TransportLevel
open QuerySegmentsRotation (source)
open QuerySegmentsLayer QuerySegmentsRows

variable {k d w L p r : ℕ} {D C A h : ℝ}

def Keeps (w : ℕ) (W : O k d) := ∀ v : Full k d, Both w v → Both w (W v)

theorem rotation_keeps (hD : 0 < D) {n m : ℕ} {b : Bool} {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^m) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j))
    {W : O k d}
    (hw : ConnectionCommute.Phi (∑ i, pole Prod.fst (before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W) :
    Keeps w W := by
  have hzone : ∀ i ∈ zone k b, ∀ j ∈ zone k b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hH,hX,hY,_⟩ := QueryRotation.global_routed (source k) (b := Prod.fst)
    hD hzone d h hl hu he hp
  let T := pairSpace (arm (source k) b) d w
  have hc (j : Fin (m+1)) :
      Commute (QueryFlow.global (source k) (H j)) (image (source k) T).starProjection :=
    reduces _ (fixed_invariant (hH j)) (hH j).1
  rw [hX,hY] at hw
  intro v hv
  apply (pair_both b).mp
  refine stable (hw.invariant ?_ ?_) ((pair_both b).mpr hv)
  · apply Commute.smul_left
    exact Commute.sum_left _ _ _ (fun i _ => (hc i.succ).smul_left _)
  · exact ((hc 0).smul_left _).smul_left _

def IsTurn (s : Stage k d) :=
  ∃ b H, s = turn b H

theorem rotate (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (QueryCapacity.Row (Sites k)))
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧
      (∀ s ∈ ss, Allowed D s ∧ IsTurn s) ∧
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
    obtain ⟨H,_,hR,hH⟩ := QuerySegmentsRotation.arm hk hd hD z.b hn h₁ h₂ h₃
    obtain ⟨ss,he,ha,hb⟩ := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine ⟨turn (k := k) (d := d) z.b H :: ss,by simp [he],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · exact ⟨.inl ⟨_,_,he,hR⟩,⟨_,_,he⟩⟩
      · exact ha s he
    intro h w L p r A C ls hx hc hl
    cases hl with
    | @cons _ fs _ ls hf hl =>
      obtain ⟨Ws,hw,he⟩ := hb hx hc hl
      refine ⟨fs.reverse.prod :: Ws,.cons ⟨⟨hf.2.2.2.2.1,hH hx hc.1 hf.2.2⟩,
        rotation_keeps hD hn h₁ h₂ h₃ hf.2.2⟩ hw,?_⟩
      simp [he]

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Price Session
section

/-! Per-pulse physical schedules give a single budget for all the
digital tables. Zero-time occurrences require no library requests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QuerySegmentsBank QuerySegmentsLayer QueryFlow QuerySegmentsRotation
open QueryPulse (Tables RegisterWord)
open QueryPulseThreshold (threshold callBits)
open QuerySegmentsSession (Layers Priced)
open ElementaryFixed (W val)
open QueryPhysical (Schedule)
open QueryCapacity (requests)
variable {J X : Type} {n k d m w p M D f r L z t : ℕ} {A : ℝ}
  {x y : X → Space n}

def Plan (p M d D f : ℕ) (x y : X → Space n) : Prop :=
  ∃ (u : ℕ) (s : Finset ℕ) (a b : X → Space u), s.card ≤ 2 ∧
    (∀ j ∈ s, 0 < j ∧ j ≤ d) ∧ Reach x a f ∧ Reach y b f ∧
    Schedule p D (requests M s) a b

theorem Plan.layout (h : Plan p M d D f x y) :
    QuerySegmentsBank.Layout p M d D 0 (f + extra M) x y := by
  obtain ⟨u,s,a,b,hs,hj,hx,hy,hq⟩ := h
  exact InteractionLayerLayout.of_schedule hs hj hx hy hq

theorem Plan.free (h : Reach x y f) : Plan p M d D f x y := by
  refine ⟨n,∅,x,x,by simp,by simp,(Reach.refl x).mono (Nat.zero_le _),h.symm,?_⟩
  simp [requests,Schedule]

variable [Fintype J]
    {P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n}

def Active (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (X : Type) (p M D f : ℕ) (y : Layer J k d w m) : Prop :=
  ∀ (i : Fin y.s.q) (τ : J → W m), Tables y.z i τ →
    (∀ j, |val (τ j)| ≤ 1) → (∃ j, val (τ j) ≠ 0) →
    ∀ v : X → J → Sector (y.s.T w),
      (∀ x, ‖input (embed (source k) (y.s.T w)) P (v x)‖ ≤ 1) →
      Plan p M d D f
        (fun x => input (embed (source k) (y.s.T w)) P (v x))
        (fun x => input (embed (source k) (y.s.T w)) P
          (fun j => (pulses y.s.H y.inv y.self).P i (val (τ j)) (v x j)))

theorem Active.wired {y : Layer J k d w m} (h : Active P X p M D f y) :
    Wired P X p M D 0 (f + extra M) y := by
  intro i τ ht hu v hv
  by_cases hne : ∃ j, val (τ j) ≠ 0
  · exact (h i τ ht hu hne v hv).layout
  push Not at hne
  apply Plan.layout
  apply Plan.free
  have eq : (fun x j => (pulses y.s.H y.inv y.self).P i (val (τ j)) (v x j)) = v := by
    funext x j
    rw [hne,(pulses y.s.H y.inv y.self).zero]
    rfl
  have h₁ := congrArg (fun u => fun x => input (embed (source k) (y.s.T w)) P (u x)) eq
  dsimp only at h₁
  rw [h₁]
  exact (Reach.refl _).mono (Nat.zero_le _)

theorem session {ys : Layers J k d w L r A}
    (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (ht : 4 < t) (hz : z < t)
    (h : ∀ y ∈ ys, Active P X (callBits L (A+6) 1 r) M D (M*L^z) y) :
    Priced P X M D L r t A ys :=
  bare hL hm le_rfl ht hz (fun y hy => (h y hy).wired)

theorem zero_time (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (X : Type) {ys : Layers J k d w L r A}
    (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (ht : 4 < t) (h : ∀ y ∈ ys, ∀ j : J, ∀ a ∈ y.z j, val a.2 = 0) :
    Priced P X M D L r t A ys := by
  apply session hL hm ht ht
  rintro y hy i τ ⟨u,hτ⟩ _ ⟨j,hj⟩
  exact (hj (h y hy j (i,τ j) (List.mem_of_getElem? (hτ j)))).elim

end FourierSchur.InteractionLayerPrice

end
end

-- Interaction Layer Evolve Axis
section

/-! The coordinates of an actual capacity slot. Occupied lanes are exactly
the first freq entries on each side and use the stable scan ranks. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset
open QueryScan (Input len freq)
open QueryCapacityPack (nth nth_spec strand mem_strand rank_bound strand_rank rank_inj)
open InteractionLayerRoute (mask)
open QueryPhysical (Controls left right)
variable {S : Type} {M K w p d j : ℕ}

def lane (K : ℕ) : Fin (K+K) ≃ Bool × Fin K where
  toFun a := Sum.elim (fun i => (false,i)) (fun i => (true,i)) (finSumFinEquiv.symm a)
  invFun a := finSumFinEquiv (if a.1 then Sum.inr a.2 else Sum.inl a.2)
  left_inv a := by
    obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ Fin (K+K)).surjective a
    simp only [Equiv.symm_apply_apply]
    cases a <;> rfl
  right_inv a := by
    simp only [Equiv.symm_apply_apply]
    rcases a with ⟨_|_,i⟩ <;> rfl

variable (z : Input (2*M) w) (i : Fin (2*M))

def active (K : ℕ) :=
  univ.filter fun a : Fin (K+K) => ((lane K a).2).val < freq z i (lane K a).1

def control (K : ℕ) (t : ElementaryFixed.W p) (neg : Bool) : Controls p K :=
  (t,neg,mask z i K false,mask z i K true)

theorem left_iff (t : ElementaryFixed.W p) (neg : Bool) (a : Fin (K+K)) :
    a ∈ left (control z i K t neg) ↔ a ∈ active z i K ∧ (lane K a).1 = false := by
  rw [left,mem_image,active,mem_filter]
  constructor
  · rintro ⟨b,h,rfl⟩
    have he : lane K (b.castAdd K) = (false,b) :=
      (lane K).apply_symm_apply (false,b)
    rw [he]
    exact ⟨⟨mem_univ _,of_decide_eq_true (mem_filter.mp h).2⟩,rfl⟩
  · rintro ⟨⟨_,h⟩,e⟩
    rw [e] at h
    refine ⟨(lane K a).2,mem_filter.mpr ⟨mem_univ _,decide_eq_true h⟩,?_⟩
    change (lane K).symm (false,(lane K a).2) = a
    rw [← e,Prod.mk.eta,Equiv.symm_apply_apply]

theorem right_iff (t : ElementaryFixed.W p) (neg : Bool) (a : Fin (K+K)) :
    a ∈ right (control z i K t neg) ↔ a ∈ active z i K ∧ (lane K a).1 = true := by
  rw [right,mem_image,active,mem_filter]
  constructor
  · rintro ⟨b,h,rfl⟩
    have he : lane K (Fin.natAdd K b) = (true,b) :=
      (lane K).apply_symm_apply (true,b)
    rw [he]
    exact ⟨⟨mem_univ _,of_decide_eq_true (mem_filter.mp h).2⟩,rfl⟩
  · rintro ⟨⟨_,h⟩,e⟩
    rw [e] at h
    refine ⟨(lane K a).2,mem_filter.mpr ⟨mem_univ _,decide_eq_true h⟩,?_⟩
    change (lane K).symm (true,(lane K a).2) = a
    rw [← e,Prod.mk.eta,Equiv.symm_apply_apply]

def address (a : ↥(active z i K)) :=
  nth z i (lane K a.val).1 (lane K a.val).2.val (mem_filter.mp a.property).2

theorem address_spec (a : ↥(active z i K)) :
    (z (address z i a)).1 = (z i).1 ∧ (z (address z i a)).2 = (lane K a.val).1 ∧
      QueryScan.pos z (address z i a) = (lane K a.val).2.val :=
  nth_spec z i _ _ _

theorem address_injective : Function.Injective (address (K:=K) z i) := by
  intro a b h
  obtain ⟨_,ha,hp⟩ := address_spec z i a
  obtain ⟨_,hb,hq⟩ := address_spec z i b
  rw [h] at ha hp
  exact Subtype.ext ((lane K).injective (Prod.ext (ha.symm.trans hb) (Fin.ext (hp.symm.trans hq))))

def axis (e : Fin (2*M) ≃ S) (K : ℕ) : ↥(active z i K) ↪ S :=
  ⟨fun a => e (address z i a),e.injective.comp (address_injective z i)⟩

theorem covered (h : len z i ≤ K) (s : Fin (2*M)) (hs : (z s).1 = (z i).1) :
    ∃ a : ↥(active z i K), address z i a = s := by
  have hm := (mem_strand z i s (z s).2).mpr ⟨hs,rfl⟩
  have hp : QueryScan.pos z s < freq z i (z s).2 := by
    rw [← strand_rank z hm]
    exact rank_bound hm
  have hu : QueryScan.pos z s < K := by
    unfold len at h
    cases he : (z s).2 <;> rw [he] at hp <;> omega
  let p : Fin K := ⟨_,hu⟩
  let b := (lane K).symm ((z s).2,p)
  have he : lane K b = ((z s).2,p) := (lane K).apply_symm_apply _
  have hb : b ∈ active z i K := mem_filter.mpr ⟨mem_univ _,by rw [he];exact hp⟩
  let a := (⟨b,hb⟩ : ↥(active z i K))
  refine ⟨a,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := address_spec z i a
  change (z (address z i a)).2 = (lane K b).1 at h₂
  change QueryScan.pos z (address z i a) = (lane K b).2.val at h₃
  rw [he] at h₂ h₃
  have ha := (mem_strand z i _ (z s).2).mpr ⟨h₁,h₂⟩
  exact rank_inj ha hm (by rw [strand_rank z ha,strand_rank z hm]; exact h₃)

def chart (e : Fin (2*M) ≃ S) (K : ℕ) (α : Fin j ↪ Fin d) (x : S → Fin d) (u : Fin j) :
    Chart S (K+K) d j :=
  ⟨active z i K,axis z i e K,α,x,u⟩

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Stable
section

/-! A single rotation residue preserves the two zone bounds before summing a layer. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryFlow QueryRotation WordCasimir TransportLevel TransportBracket
open TransportWords QueryCapacity QueryPrecision MixedConnection
attribute [local irreducible] QueryFlow.coord QueryFlow.chart QueryFlow.embed
    QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d w : ℕ} (e : Fin k ≃ S)

theorem transfer {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (P : E →ₗᵢ[ℂ] F) (B : E →L[ℂ] E) (C : F →L[ℂ] F)
    (h : ∀ u, C (P u) = P (B u)) (v : E) :
    ∃ y, NormedSpace.exp C (P v) = P y :=
  ⟨_,Chart.transport_slice P.toContinuousLinearMap B C h v⟩

theorem keep (T : Submodule ℂ (V k d)) (H : Module.End ℂ (V k d))
    (h : Preserves T H) (D t : ℝ) (u : QueryFlow.Sector T) :
    ∃ u' : QueryFlow.Sector T, evolution (QueryFlow.global e H) D t (embed e T u) =
      embed e T u' := by
  let _ := QueryFlow.complete T
  let a := ((-t/D : ℝ) : ℂ)
  refine transfer (embed e T) (a • skewOp H h)
    ((a * Complex.I) • QueryFlow.global e H) ?_ u
  intro v
  change ((a * Complex.I) • QueryFlow.global e H) (embed e T v) =
    embed e T ((a • skewOp H h) v)
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,embed_eq,embed_eq,
    global_apply,coord_skew,map_smul,mul_smul]

def zoneSpace (e : Fin k ≃ S) (Z : Finset S) (d w : ℕ) :=
  pairSpace (Z.map e.symm.toEmbedding) d w

theorem preserve_zone {P Q Z : Finset S} {o : S → Bool}
    (hd : Disjoint P Q) (he : P ∪ Q ⊆ Z) (ho : ∀ i ∈ Z, ∀ l ∈ Z, o i = o l)
    (D t : ℝ) (u : QueryFlow.Sector (zoneSpace e Z d w)) :
    ∃ u' : QueryFlow.Sector (zoneSpace e Z d w),
      evolution (coupling o P Q univ) D t (embed e _ u) = embed e _ u' := by
  let X := P.map e.symm.toEmbedding
  let Y := Q.map e.symm.toEmbedding
  let J := Z.map e.symm.toEmbedding
  have hX (i : Fin k) : i ∈ X ↔ e i ∈ P := by simp [X,mem_map_equiv]
  have hY (i : Fin k) : i ∈ Y ↔ e i ∈ Q := by simp [Y,mem_map_equiv]
  have hJ (i : Fin k) : i ∈ J ↔ e i ∈ Z := by simp [J,mem_map_equiv]
  have h₁ (i : Fin k) : flag X i * flag Y i = 0 := by
    by_cases h : i ∈ X
    · have hn : i ∉ Y := fun hm => disjoint_left.mp hd ((hX i).mp h) ((hY i).mp hm)
      simp [flag,hn]
    · simp [flag,h]
  have h₂ (i : Fin k) (hi : flag X i ≠ 0) : i ∈ J :=
    (hJ i).mpr (he (mem_union_left _ ((hX i).mp (by simpa [flag] using hi))))
  have h₃ (i : Fin k) (hi : flag Y i ≠ 0) : i ∈ J :=
    (hJ i).mpr (he (mem_union_right _ ((hY i).mp (by simpa [flag] using hi))))
  rw [coupling_global e]
  apply keep
  intro v hv
  have h := Reassociate.pair_width (s := J) (v := v) (w := w) (w' := w) (o ∘ e) 1
    (flag X) (flag Y) h₁
    (fun i hi l hl => ho _ ((hJ i).mp hi) _ ((hJ l).mp hl)) h₂ h₃ hv.1 hv.2
  simp only [ham,one_mul,one_smul] at h
  exact h

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Growth Control
section

/-! Lift the branching operation to superpositions over the coset digit.
The input and output paths have different binary widths. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model GridFlagAux BitCircuit Control SchurControl ShuffleLift
open SmallCycleControl (off off_injective wires registers)
open SmallLayer (Vec before src branched)
open SmallValid (Label)
open SmallCornersBits (cap)
open scoped Classical
variable {m n N k t : ℕ}

theorem carry_bound {I : Type} [Fintype I] (r : I → Bits t) (hr : Function.Injective r)
    (h : n ≤ N) (g : m ≤ N) (x : I → Space n) (y : I → Space m)
    (c : Circuit N) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, ‖run c (ReachPad h (x i)) - ReachPad g (y i)‖ ≤ δ * ‖x i‖) :
    ‖run (carry t c) (ReachPad (Nat.add_le_add_left h t) (store r x)) -
       ReachPad (Nat.add_le_add_left g t) (store r y)‖ ≤ δ * ‖store r x‖ := by
  have h₁ (b : Bits t) (v : Space n) :
      ReachPad (Nat.add_le_add_left h t) (slot (turn (flat t n)) b v) =
        slot (turn (flat t N)) b (ReachPad h v) := Reach.pad_front h b v
  have h₂ (b : Bits t) (v : Space m) :
      ReachPad (Nat.add_le_add_left g t) (slot (turn (flat t m)) b v) =
        slot (turn (flat t N)) b (ReachPad g v) := Reach.pad_front g b v
  have e : run (carry t c) (ReachPad (Nat.add_le_add_left h t) (store r x)) -
       ReachPad (Nat.add_le_add_left g t) (store r y) =
       store r (fun i => run c (ReachPad h (x i)) - ReachPad g (y i)) := by
    simp only [carry,store,map_sum,h₁,h₂,slot_run,map_sub,Finset.sum_sub_distrib]
  rw [e,← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)),energy r hr,
    mul_pow,energy r hr,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq
    (mul_pow _ _ _)

theorem controlled (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) (hn : room k L ≤ n)
    (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n) :
    ∃ b : Circuit (registers k+n), b.length ≤ cost k L ∧ ∀ x : Vec (k+1),
      ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ loss k L * ‖x‖ := by
  obtain ⟨hi,_,ho⟩ := fits hn
  obtain ⟨c,hc,ec⟩ := circuit hk L h hn hi ho
  refine ⟨carry (registers k) c,(SchurControl.length _ _).trans_le hc,fun x => ?_⟩
  have e := carry_bound off (off_injective k) hi ho
    (fun d => SmallYoung.input (SmallFourier.source x d))
    (fun d => SmallYoung.input (SmallFourier.branch (SmallFourier.source x d)))
    c (loss_nonneg k L) (fun d => ec _)
  have hx' : ‖store off (fun d => SmallYoung.input (SmallFourier.source x d))‖ = ‖x‖ :=
    (SmallLayer.first k).norm_map x
  rw [hx'] at e
  exact e

end FourierSchur.SmallGrowth

end
end

-- Small Growth Map Size
section

/-! Charging the two table reads and both reversible evaluations. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit SmallCornersBits
open SmallValid (Label Path)
open SmallRows (storeSize opSize)
variable {k : ℕ}

theorem table_bounds (k : ℕ) :
    tableSpace k ≤ 12000000000*storeSize k ∧ tableCost k ≤ 5000000000000*opSize k := by
  obtain ⟨a,b⟩ := SmallRows.bounds k
  have h := (SmallRows.op_ge k).1.trans (SmallRows.op_ge k).2
  have g := path_store k
  unfold tableSpace tableCost
  constructor <;> omega

theorem via_bounds {B C : Type} [Encoding B] [Encoding C] {H : ℕ}
    (hb : width B ≤ 2*storeSize k) (hc : width C ≤ 2*storeSize k)
    (hd : H ≤ 30*storeSize k) :
    viaSpace k B H ≤ 13000000000*storeSize k ∧
      viaCost k B C H ≤ 11000000000000*opSize k := by
  have h := (SmallRows.op_ge k).1.trans (SmallRows.op_ge k).2
  obtain ⟨u,v⟩ := table_bounds k
  have h' := (pair_width k).1
  have ht := SmallRows.data_size k
  unfold viaSpace viaCost
  rw [width_product]
  constructor <;> omega

theorem address_store (k : ℕ) : width (Slot k) ≤ 2 * storeSize k := by
  have h := SmallRows.linear_count (show 1 ≤ SmallRows.scale k by unfold SmallRows.scale;omega)
  rw [one_mul] at h
  exact (slot_width k).trans (h.trans (by omega))

theorem combine {s o a b c d p q u v y z : ℕ}
    (h : s ≤ o) (ha : a ≤ 4*s) (hb : b ≤ 4*s)
    (hc : c ≤ 5*s) (hd : d ≤ 6*s) (hp : p ≤ 4*s) (hq : q ≤ 32*s)
    (hu : u ≤ 13000000000*s) (hv : v ≤ 11000000000000*o)
    (hy : y ≤ 13000000000*s) (hz : z ≤ 11000000000000*o) :
    c+b+max (d+(max 0 u+16*(p+p))) (d+(16*(q+q)+max 0 y)) ≤ 14000000000*s ∧
    2*(a+v)+(192*(p+p)+b)+(c+b)+(2*(192*(q+q)+d)+(a+z)) ≤ 60000000000000*o := by
  omega

theorem map_bounds (k : ℕ) :
    mapRoom k ≤ 14000000000*storeSize k ∧ mapCost k ≤ 60000000000000*opSize k := by
  have h := (SmallRows.op_ge k).1.trans (SmallRows.op_ge k).2
  obtain ⟨a,b⟩ := pair_width k
  obtain ⟨c,d⟩ := io_width k
  obtain ⟨p,q⟩ := path_prices k
  obtain ⟨u,v⟩ := via_bounds (address_store k) (cell_store k) (slot_prices k).1
  obtain ⟨y,z⟩ := via_bounds (cell_store k) (address_store k) (slot_prices k).2
  have he := combine h a b c d p q u v y z
  unfold mapRoom mapCost forwardSpace forwardCost inverseSpace inverseCost
  exact he

end FourierSchur.SmallGrowth

end
end

-- Small Uniform Carry
section

/-! # Shifting all child addresses and reusing the same clean work bank -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

variable {w a u : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

theorem width_writes (hC : Uniform parameters w C) :
    Writes (charge parameters C) (query parameters) (fun q => code (w q.1)) := by
  obtain ⟨y,hy,h⟩ := (uniform_iff _ _).mp hC
  have ht := TMParse.number_fast.apply (u:=y) hy
  apply TMList.writes_congr ht
  intro q
  obtain ⟨ts,_,he⟩ := h q
  rw [he,TMParse.number_unsigned]

theorem carry_uniform (hC : Uniform parameters w C) (ha : Fast a) :
    Uniform parameters (fun k => a k + w k) (fun k => SchurControl.carry (a k) (C k)) := by
  have hv := ha.apply (u:=Prod.fst) (binary_k C)
  have hp := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => a q.1) (g:=fun q => w q.1)
    hv (width_writes hC)
  have hu := (fast_unsigned.comp nat_add).apply (u:=fun q : ℕ × ℕ => (a q.1,w q.1)) hp
  exact uniform_place (u:=fun k => a k+w k) (a:=a) hC (fun k => turn (flat (a k) (w k)))
    a Nat.add nat_add (fun _ _ => rfl) hu hv

def widenLayout (h : n ≤ N) : Layout N n (N-n) :=
  (flat n (N-n)).trans (finCongr (Nat.add_sub_of_le h))

def widen (h : n ≤ N) (c : Circuit n) : Circuit N := place (widenLayout h) c

theorem widen_length (h : n ≤ N) (c : Circuit n) : (widen h c).length = c.length :=
  place_length _ _

theorem widen_run (h : n ≤ N) (c : Circuit n) (v : Space n) :
    run (widen h c) (ReachPad h v) = ReachPad h (run c v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : ∀ (d : ℕ) (hd : n+d = n+a),
      run (place ((flat n d).trans (finCongr hd)) c) (ReachPad h v) = ReachPad h (run c v) := by
    intro d hd
    obtain rfl := Nat.add_left_cancel hd
    rw [ReachPad_add]
    exact CountLayout.active (flat n d) c v
  exact he _ _

theorem widen_uniform (hC : Uniform parameters w C) (hu : Fast u) (h : ∀ i, w i ≤ u i) :
    Uniform parameters u (fun i => widen (h i) (C i)) := by
  have hx := hu.apply (u:=Prod.fst) (binary_k C)
  have hy := fast_unsigned.apply (u:=fun q : ℕ × ℕ => u q.1) hx
  exact uniform_place (u:=u) (a:=fun k => u k-w k) hC (fun i => widenLayout (h i))
    u (fun _ j => j) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl) hy hx

theorem full_drop (hu : Fast u) (h : ∀ k, SmallCycleControl.wires k ≤ u k) :
    Uniform parameters u (fun k => widen (h k) (drop k)) ∧
    Uniform parameters u (fun k => dagger (widen (h k) (drop k))) ∧
    ∀ k, (widen (h k) (drop k)).length = after k ∧
      ∀ x : Vec (k+1), run (widen (h k) (drop k)) (ReachPad (h k) (goal k x)) =
        ReachPad ((Nat.le_add_left _ _).trans (h k)) (fourier (k+1) x) := by
  have hd := widen_uniform uniform_drop hu h
  refine ⟨hd,TMAdjoint.uniform_dagger hd,?_⟩
  intro k
  rw [widen_length,drop_length]
  refine ⟨rfl,?_⟩
  intro x
  rw [widen_run,drop_run,ReachPad_comp]

theorem carry_erase :
    Uniform parameters (fun k => SmallCycleControl.registers (k+1)+SmallCycleControl.wires k)
      (fun k => SchurControl.carry (SmallCycleControl.registers (k+1)) (erase k)) :=
  carry_uniform uniform_erase (registers_fast.comp
    (nat_add.comp ((fast_id (α:=ℕ)).pair (fast_const 1))))

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Length State
section

/-! Coherent variable-length columns at the AppendPort interface.
The direct sum keeps both copies of the binary length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler Matrix
open HeckeEncoding (Labels)
open HeckeFactor (encode encode_iso)
open AlphabetMask (Pair)
open CutWidthProjection (Input Inputs)
open AppendPort (column)
open RowRecursion (wires wire_inj)
open RectRegisters (A)
variable {M d w : ℕ} {t : ℝ}

abbrev Block (M d : ℕ) := Σ k : Fin (M+1), Pair k.val d
abbrev Amps (M d : ℕ) := ∀ k : Fin (M+1), Pair k.val d → ℂ
abbrev Coeff (M d : ℕ) := ∀ k : Fin (M+1), Labels k.val d → ℂ

def addresses (hd : 1 ≤ d) (x : Block M d) :=
  wires hd (M:=M) (⟨x.1,x.2.1⟩,⟨x.1,x.2.2⟩)

theorem address_injective (hd : 2 ≤ d) :
    Function.Injective (addresses (M:=M) (d:=d) (by omega)) := by
  rintro ⟨k,x,y⟩ ⟨l,u,v⟩ he
  have h := wire_inj hd he
  have hk : k = l := congrArg (fun z => z.1.1) h
  subst l
  have h1 : x = u := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
  have h2 : y = v := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
  subst u
  subst v
  rfl

def load (hd : 1 ≤ d) (z : Amps M d) : Space (A M d+A M d) :=
  ∑ j : Block M d, z j.1 j.2 • ket (addresses hd j)

theorem load_sq (hd : 2 ≤ d) (z : Amps M d) :
    ‖load (by omega) z‖^2 = ∑ k, ∑ j, ‖z k j‖^2 := by
  rw [load,ShuffleLift.norm_basis _ (address_injective hd),EuclideanSpace.norm_sq_eq,
    Fintype.sum_sigma]

theorem load_dist (hd : 2 ≤ d) (x y : Amps M d) :
    ‖load (by omega) x - load (by omega) y‖^2 =
      ∑ k, ∑ j, ‖x k j - y k j‖^2 := by
  have e : load (by omega) x - load (by omega) y = load (by omega) (x-y) := by
    simp only [load,← Finset.sum_sub_distrib,← sub_smul,Pi.sub_apply]
  rw [e,load_sq hd]
  rfl

def extend (x : Inputs M d w → ℂ) : Coeff M d :=
  fun k p => if h : Tableaux.width p.1.val ≤ w then x ⟨k,p,h⟩ else 0

theorem extend_sq (x : Inputs M d w → ℂ) :
    ∑ k, ∑ p, ‖extend x k p‖^2 = ∑ q, ‖x q‖^2 := by
  rw [Fintype.sum_sigma (f:=fun q : Inputs M d w => ‖x q‖^2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro p hp
    have hw : ¬ Tableaux.width p.1.val ≤ w := fun h => hp ⟨⟨p,h⟩,rfl⟩
    simp [extend,hw]
  · intro p
    simp only [extend,dif_pos p.property]

def encoded (t : ℝ) (x : Coeff M d) : Amps M d :=
  fun k => encode k.val d t *ᵥ x k

theorem encoded_sq (ht : 0 < t) (x : Coeff M d) :
    ∑ k, ∑ u, ‖encoded t x k u‖^2 = ∑ k, ∑ p, ‖x k p‖^2 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (fun z : ℝ => z^2)
    (Orthogonality.norm_mulVec _ (encode_iso k.val d ht) (x k))
  simp only [EuclideanSpace.norm_sq_eq] at h
  exact h

theorem collection {n : ℕ} (x : Inputs M d w → ℂ) (k : Fin (M+1))
    (B : Matrix (Pair k.val d) (Labels k.val d) ℂ) (z : Pair k.val d → Space n) :
    ∑ q : Input k.val d w, x ⟨k,q⟩ • (∑ u, ∑ v, B (u,v) q.val • z (u,v)) =
      ∑ j, (B *ᵥ extend x k) j • z j := by
  simp only [Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec,dotProduct,Finset.sum_smul]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro p hp
    have hw : ¬ Tableaux.width p.1.val ≤ w := fun h => hp ⟨⟨p,h⟩,rfl⟩
    simp only [extend,dif_neg hw,mul_zero,zero_smul]
  · intro p
    simp only [extend,dif_pos p.property,mul_comm (x ⟨k,p⟩)]

theorem column_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • column hd t q = load hd (encoded t (extend x)) := by
  rw [load,Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact collection x k (encode k.val d t)
    (fun j => ket (addresses hd (M:=M) ⟨k,j⟩))

theorem column_norm (hd : 2 ≤ d) (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • column (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by
  rw [column_sum,load_sq hd,encoded_sq ht,extend_sq]

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Stage
section

/-! Match the projected upper encoder with the actual mask registers
used by the length test. No measurement of the retained data is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionBoundary
open Model BitCircuit NandCompiler RectShift CutWidthProjection
open AppendInsert RowRecursion Matrix
open CutLaw (act act_apply)
open RowCut (Words)
open AppendPort (column)
variable {M r d v w h n : ℕ} {t g δ : ℝ}

theorem block_column {I : Type} [Fintype I] [DecidableEq I] {U V : I → Type}
    [∀ i, Fintype (U i)] (B : ∀ i, Matrix (U i) (V i) ℂ)
    (i : I) (z : V i) (e : (Σ i, U i) → Space n) :
    ∑ j, blockDiagonal' B j ⟨i,z⟩ • e j = ∑ u, B i u z • e ⟨i,u⟩ := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro j _ hj
    simp only [blockDiagonal'_apply_ne _ _ _ hj,zero_smul,Finset.sum_const_zero]
  · simp

abbrev Live (M r d v : ℕ) := {i : Stage M r d // preWidth i ≤ v}

def res (i : Live M r d v) : Inputs M d v :=
  ⟨⟨i.val.2.2.1.1.val,lt_of_le_of_lt
    (Nat.le_of_lt_succ i.val.2.2.1.1.isLt) i.val.2.1.isLt⟩,i.val.2.2.2,i.property⟩

def tag (i : Live M r d v) : Bits (width (TagReg M)) :=
  code ((lowerClock i.val.1,i.val.2.1,RowRecursionSplit.marks M d i.val.2.2.1.2.1,
    RowRecursionSplit.marks M d i.val.2.2.1.2.2) : TagReg M)

theorem live_column (hd : 1 ≤ d) (i : Live M r d v) :
    ∑ j, upperEncoder M r d t j i.val • ket (rawBits hd j) =
      front (tag i) (column hd t (res i)) := by
  rcases i with ⟨⟨a,k,z,p⟩,hp⟩
  unfold upperEncoder encoder HeckeFactor.residual
  rw [block_column,block_column,block_column,Fintype.sum_prod_type]
  simp only [column,front,map_sum,map_smul]
  have hk := @front_ket
  unfold front at hk
  simp only [hk]
  rfl

def packed (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (rawBits hd) (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem unpack (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    packed hd t v ψ = ∑ i : Live M r d v,
      preGood M w r d h v t ψ i.val • front (tag i) (column hd t (res i)) := by
  simp only [packed,liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => preWidth i ≤ v)]
  have hz (i : Stage M r d) (hi : ¬preWidth i ≤ v) : preGood M w r d h v t ψ i = 0 := by
    by_contra he
    exact hi (length_test ψ i he).1
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Stage M r d // ¬preWidth i ≤ v})),add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← live_column,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (upperEncoder M r d t j i.val),mul_smul]
  · intro i _
    simp only [hz _ i.property,mul_zero,zero_smul,Finset.sum_const_zero]

def decoded (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val • ket (NandCompiler.join (tag i) (path (res i)))

theorem projected (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (hc : Move (column hd t) (fun q : Inputs M d v => ket (path q)) g δ) :
    Move (packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v)
      (decoded t v) g δ := by
  have z := masked hd (res (r:=r)) tag hδ hc
  have y := z.superpose (J:=fun _ : Words (Source M r d h w) => Live M r d v)
    (fun _ i => i) (fun ψ i => preGood M w r d h v t ψ i.val)
  rw [show packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v = _ from funext (unpack hd t v)]
  exact y

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Split Pair
section

/-! Algorithm 5.2. Split a pair on the same register layout as the
overflow circuit, retaining the sparse lower records on both paths. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionSplit
open AlphabetMask AppendRoute BitCircuit RoutingCircuit NandCompiler Model
open RowRecursion (Upper lowerClock clocks rawBits liftWords)
variable {M r d : ℕ}

def leftInput (i : Upper M r d) : Input M r d :=
  ⟨i.2.1, i.2.2.1.1, i.2.2.1.2.1, i.2.2.2.1⟩

def rightInput (i : Upper M r d) : Input M r d :=
  ⟨i.2.1, i.2.2.1.1, i.2.2.1.2.2, i.2.2.2.2⟩

def pairSource (hd : 2 ≤ d) (i : Upper M r d) :=
  (lowerClock i.1,source hd (leftInput i),source hd (rightInput i))

def pairTarget (hd : 2 ≤ d) (i : Upper M r d) :=
  (clocks i,(target hd (leftInput i)).2,(target hd (rightInput i)).2)

def mergedBits (hu : 1 ≤ r+d) (i : Upper M r d) :=
  let words := mergePair (low r d) i.2.2
  join (code (lowerClock i.1))
    (join (RectOne.variableWord hu i.2.1 words.1) (RectOne.variableWord hu i.2.1 words.2))

theorem pair_source_code (hd : 2 ≤ d) (i : Upper M r d) :
    code (pairSource hd i) = mergedBits (by omega) i := by
  unfold pairSource
  rw [HodgeLift.code_prod,HodgeLift.code_prod (source hd (leftInput i)),
    source_code,source_code]
  rfl

theorem pair_target_code (hd : 2 ≤ d) (i : Upper M r d) :
    code (pairTarget hd i) = rawBits (d:=d) (by omega) i := by
  simp only [pairTarget,rawBits,RowRecursion.wires,RowRecursion.contents,RectOne.variableWord,
    dif_pos hd,target,HodgeLift.code_prod,SchurFront.variableWord]
  rfl

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
include hd hn in
theorem pair_forward :
    From (pairSource (M:=M) (r:=r) hd) (pairTarget hd) (forwardPrice M + forwardPrice M) := by
  have s := From.self (pairSource (M:=M) (r:=r) hd)
  have u := s.snd.fst.trans ((forward hd hn).restrict leftInput)
  have v := s.snd.snd.trans ((forward hd hn).restrict rightInput)
  let mid := fun i : Upper M r d =>
    (lowerClock i.1,target hd (leftInput i),target hd (rightInput i))
  have f : From (pairSource (M:=M) (r:=r) hd) mid (forwardPrice M + forwardPrice M) := by
    simpa only [Nat.zero_add] using! s.fst.pair (u.pair v)
  have a := From.self mid
  have b := a.snd.fst
  have c := a.snd.snd
  have m := a.fst.pair (b.fst.fst.pair (b.fst.snd.pair c.fst.snd))
  have g : From mid (pairTarget hd) 0 := m.pair (b.snd.pair c.snd)
  exact f.trans g

include hd hn in
theorem pair_backward :
    From (pairTarget (M:=M) (r:=r) hd) (pairSource hd) (inversePrice M + inversePrice M) := by
  have s := From.self (pairTarget (M:=M) (r:=r) hd)
  have u := (s.fst.snd.fst.pair s.fst.snd.snd.fst).pair s.snd.fst
  have v := (s.fst.snd.fst.pair s.fst.snd.snd.snd).pair s.snd.snd
  have f := u.trans ((backward hd hn).restrict leftInput)
  have g := v.trans ((backward hd hn).restrict rightInput)
  simpa only [Nat.zero_add] using! s.fst.fst.pair (f.pair g)

include hd hn in
theorem split_pair :
    Reach (fun i : Upper M r d => ket (mergedBits (by omega) i))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (2 * fee M) := by
  have p := Reach.of_from (pair_forward hd hn) (pair_backward hd hn)
  simp only [pair_source_code,pair_target_code] at p
  refine p.mono ?_
  have h := bill (by omega) hn
  simp only [RowRecursion.TagReg,AppendInsert.Bus,Reg,Tableaux.Word,width_product,
    width_function,Fintype.card_fin]
  change 192 * _ + 3 * ((Nat.clog 2 (M+1) + (M*size M + M*size M) +
    ((Nat.clog 2 (M+1) + M*Nat.clog 2 (r+d)) + (Nat.clog 2 (M+1) + M*Nat.clog 2 (r+d)))) +
    ((Nat.clog 2 (M+1) + (M*size M + M*size M) + (Nat.clog 2 (M+1) + (M*size M + M*size M))) +
    ((Nat.clog 2 (M+1) + M*Nat.clog 2 d) + (Nat.clog 2 (M+1) + M*Nat.clog 2 d)))) ≤ _
  omega

include hd hn in
theorem split_superposition :
    Reach (liftWords (mergedBits (M:=M) (r:=r) (d:=d) (by omega)))
      (liftWords (rawBits (d:=d) (by omega))) (2 * fee M) := by
  obtain ⟨N,hx,hy,hw,hw',c,hc,he⟩ := split_pair hd hn
  refine ⟨N,hx,hy,hw,hw',c,hc,?_⟩
  intro ψ
  simp only [liftWords,map_sum,map_smul,he]

end FourierSchur.RowRecursionSplit

end
end

-- Row Recursion Test
section

/-! Algorithm 5.2, line 4 on the full coherent input to the boundary decoder.
Passing the length test does not guarantee width. We compare with a state
projected in tableau coordinates and only then encoded in the word basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open AppendInsert
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
variable {M r d h w v Δ : ℕ} {t A C L : ℝ}

theorem lift_norm {I : Type} [Fintype I] {n : ℕ} (e : I → Model.Bits n)
    (he : Function.Injective e) (ψ : Words I) :
    ‖liftWords e ψ‖ = ‖ψ‖ := by
  have hz : liftWords e 0 = 0 := by simp [liftWords]
  simpa only [hz,sub_zero] using lift_distance e he ψ 0

theorem flag_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (b : ℕ) :
    Function.Injective (flagBits (M:=M) (r:=r) (d:=d) (by omega) b) :=
  branch_inj hd hc _

theorem pass_on_good (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    let z := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    liftWords (flagBits hd (d*v)) z =
      liftWords (fun i => branchBits hd i false) z := by
  dsimp only
  unfold liftWords
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : act (upperEncoder M r d t) (preGood M w r d h v t ψ) i = 0
  · rw [he,zero_smul,zero_smul]
  · have hq := good_pass ψ i he
    have hp : overflow (d*v) (lengthField i) (lengthField i) = false :=
      (pass_spec ..).mpr ⟨hq,hq⟩
    rw [flagBits,hp]

/-- Select exactly the flagged coefficients, including the equality edge. -/
theorem spill_eq (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) (i : Upper M r d) :
    spill M r d h w v t ψ i =
      if overflow (d*v) (lengthField i) (lengthField i) then
        act (upperWords M w r d h t) ψ i else 0 := by
  simp only [spill,project_at,overflow_spec,max_self,lengthField]

def input (hd : 1 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (rawBits hd) (act (upperWords M w r d h t) ψ)

def tested (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (flagBits hd (d*v)) (act (upperWords M w r d h t) ψ)

def ideal (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (fun i => branchBits hd i false)
    (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem exact_test (hd : 1 ≤ d) (hm : 1 ≤ M) (hdm : d ≤ 2*M) (r h w v : ℕ) (t : ℝ) :
    Reach (input (M:=M) (r:=r) (h:=h) (w:=w) hd t) (tested hd t v)
      (5000 * M * (Nat.clog 2 (M+1) + 1)) :=
  ((flag_reach M r (d*v) hd).reindex (fun ψ => act (upperWords M w r d h t) ψ)).mono
    (price_bound hm hdm)

theorem tested_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖tested hd t v ψ - ideal hd t v ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  dsimp only [tested,ideal]
  rw [← pass_on_good, lift_distance _ (flag_inj (by omega) (by omega) _)]
  have hq := word_error (parameter_gt hL hΔ) hΔ hu hs ψ
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans (hq.trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((accuracy hL hΔ (by omega : Δ ≤ M)).trans (exponential hL hC hA)) (norm_nonneg _)

theorem bypass_norm (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let v := cutoff M (r+2*Δ) w
    ‖liftWords (flagBits (d:=2*Δ) (by omega) (2*Δ*v))
       (spill M r (2*Δ) h w v (parameter L Δ) ψ)‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  dsimp only
  rw [lift_norm _ (flag_inj (by omega) (by omega) _)]
  exact spill_bound hL hC hA hΔ hu hs ψ

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path
section

/-! Physical conversion between the rectangular tableau packet and the
two compact one-based row streams used by the insertion circuit.
Both directions include the length clock and the padding in the cost. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit NandCompiler RoutingCircuit CutWidthProjection
open AppendRoute (Reg paths)
open RectWire (Packet)
open RectShift (Move exact_move)
variable {M N d v a : ℕ} {X : Type}

def fee (M N _d : ℕ) :=
  192*(readFee M+writeFee M N) + 3*(width (Packet N)+width (Reg M × Reg M))

def clockFee (M N _d : ℕ) :=
  192*(castCost M+readFee M+writeFee M N) +
    3*(width (Packet N)+width (Fin (M+1) × Reg M × Reg M))

theorem frame_code (i : Item M N d v) :
    code (frame i) = RectEncoder.input (AppendPort.resize i.val i.property) :=
  RectWire.pkt_code _

theorem pack (v : ℕ) (_hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M) :
    Reach (fun i : Item M N d v => ket (RectEncoder.input (AppendPort.resize i.val i.property)))
      (fun i => ket (code (paths M i.val.2.val))) (fee M N d) := by
  have h := Reach.of_from (extract (N:=N) (v:=v) hc) (rebuild hN hc)
  simp only [frame_code] at h
  exact h

theorem pack_clock (v : ℕ) (_hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M) :
    Reach (fun i : Item M N d v => ket (RectEncoder.input (AppendPort.resize i.val i.property)))
      (fun i => ket (code (i.val.1,paths M i.val.2.val))) (clockFee M N d) := by
  have s := From.self (frame (M:=M) (N:=N) (d:=d) (v:=v))
  have k : From (frame (M:=M) (N:=N) (d:=d) (v:=v)) clock (castCost M) :=
    cast_clock ((s.map (LabelConversion.unpack_cost_zero _ _)).get 0) (fun _ => rfl)
  let f := fun i : Item M N d v => (clock i,compact i)
  have r : From f frame (writeFee M N) := by
    simpa only [Nat.zero_add] using (From.self f).snd.trans (rebuild hN hc)
  have h := Reach.of_from (k.pair (extract hc)) r
  simp only [frame_code] at h
  exact h

/-- The unchanged high registers may include all clocks, both masks and
the lower paths, or just the post-insertion mask register. -/
theorem tagged (hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M)
    (q : X → Inputs M d v) (h : ∀ i, (q i).1.val ≤ N) (z : X → Bits a) :
    Reach (fun i => ket (join (z i) (RectEncoder.input (AppendPort.resize (q i) (h i)))))
      (fun i => ket (join (z i) (code (paths M (q i).2.val)))) (fee M N d) := by
  have t := ((pack v hd hc hN).reindex (fun i => ⟨q i,h i⟩)).left z
  have hk := @RectShift.front_ket
  unfold RectShift.front at hk
  simp only [hk] at t
  exact t

theorem unpack (hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M)
    (q : X → Inputs M d v) (h : ∀ i, (q i).1.val ≤ N) (z : X → Bits a) :
    Reach (fun i => ket (join (z i) (code (paths M (q i).2.val))))
      (fun i => ket (join (z i) (RectEncoder.input (AppendPort.resize (q i) (h i)))))
      (fee M N d) :=
  (tagged hd hc hN q h z).symm

end FourierSchur.RowRecursionPath

end
end

-- Half Physical Loss
section

/-! The contraction estimate on the actual expanding and shrinking
registers. Keep the entire failed amplitude in the norm bound. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.HalfPhysical
open Model HalfRoute HalfOverlap
open InitLaunch (Domain)
open InitPromise (coeff)
open InitDecay (parameter)
open GateBounds (load)
variable {M j r v B b : ℕ} {L A C : ℝ}

theorem difference {I : Type} [Fintype I] {n : ℕ} (u : I ↪ Bits n) (x y : I → ℂ) :
    load u x - load u y = load u (x-y) := by
  rw [sub_eq_iff_eq_add,← Physical.load_add,sub_add_cancel]

theorem loss_norm (hj : 2 ≤ j) (hb : 1 ≤ B) (hr : r + Encoding.up r B ≤ j)
    (hl : 0 < L) (x : Domain M r v) :
    ‖state (show 2 ≤ 2*j by omega) (show r ≤ 2*j by omega) (parameter B j L) x -
      wide hj (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter B j L) x‖ ≤
      Real.sqrt (2 * (M * Real.exp (-2*Real.pi*L^2))) := by
  let D := image M (show r ≤ 2*j by omega) (parameter B j L) -
    expanded M (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter B j L)
  have h := D.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (coeff r x.val))
  rw [InitPromise.norm x.property,mul_one] at h
  have t : ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (M * Real.exp (-2*Real.pi*L^2)) := HalfOverlap.loss M hb (by omega) hr hl
  rw [state,wide,difference,Coherent.load_norm,← Matrix.sub_mulVec]
  exact h.trans (Real.le_sqrt_of_sq_le t)

theorem shrink_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        state (show 2 ≤ 2*j by omega) (show r ≤ 2*j by omega) (parameter B j L) x)
      (state hj (show r ≤ j by omega) (parameter B j L)) (200000*M*(b+1))
      (Real.exp (-A*L)) := by
  have he := Close.of_norm (fun x : Domain M r v =>
    (loss_norm hj hb hr (show 0 < L by linarith) x).trans (HalfParams.loss ha hc hl hM))
  have hq := shrink_exact (v:=v) hm hj (show r ≤ j by omega) (show j ≤ 2*j by omega)
    hw (parameter B j L)
  simpa only [zero_add,add_zero] using he.trans hq.close

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Sequence
section

/-! Passing through an arbitrary prefix of balancing moves and through the
entire timed cut schedule. Physical state vectors may be entangled across arms. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsAncestry QueryCutLevelRows
open QuerySegmentsRotation (source)
open PrefixCoordinates

variable {J X : Type} {k d w m : ℕ} {D : ℝ}
  {ss : List (Stage k d)} {rows : List (List (Tile k d))}
  {ys zs : List (Layer J k d w m)} {v : X → J → Full k d}

theorem turns (hs : List.Forall₂ (BuiltOn id (fun _ => Keeps w)) ss ys)
    (ha : ∀ s ∈ ss, IsTurn s)
    (hv : ∀ x j, Both w (v x j))
    (hz : ∀ f : X → J → Full k d, (∀ x j, Both w (f x j)) → Width zs f) :
    Width (ys++zs) v := by
  induction hs generalizing v with
  | nil => exact hz _ hv
  | @cons s y ss ys h _ ih =>
    rw [List.cons_append,Width]
    obtain ⟨b,H,rfl⟩ := ha s (by simp)
    constructor
    · intro x j
      rw [h.1]
      exact pair_sector b (hv x j)
    · exact ih (fun s hs => ha s (List.mem_cons_of_mem _ hs)) (fun x j => h.2 j _ (hv x j))

theorem cuts (hs : List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows ys)
    (hc : ∀ xs ∈ rows, Cuts xs) (hl : Later rows)
    (hv : ∀ x j, Guard (source k) w rows (v x j)) :
    Width ys v := by
  induction hs generalizing v with
  | nil => trivial
  | @cons xs y rows ys h _ ih =>
    rw [Width]
    constructor
    · intro x j
      rw [h.1]
      exact guard_sector (hv x j)
    · exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (List.pairwise_cons.mp hl).2
        (fun x j => guard_step (hc xs (by simp)).1 hl (h.2 j) (hv x j))

theorem chain (ht : List.Forall₂ (BuiltOn id (fun _ => Keeps w)) ss ys)
    (ha : ∀ s ∈ ss, IsTurn s)
    (hs : List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows zs)
    (hc : ∀ xs ∈ rows, Cuts xs) (hl : Later rows)
    (hv : ∀ x j, Supported w (v x j)) :
    Width (ys++zs) v := by
  refine turns ht ha (fun x j => original (hv x j)) ?_
  intro f hf
  exact cuts hs hc hl (fun x j => guard_initial (hf x j) hc)

end FourierSchur.QueryNarrow

end
end
