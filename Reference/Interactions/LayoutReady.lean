import Reference.RowOperations.RowCutBound
import Reference.TensorPowers.ControlledTransform
import Reference.Fourier.BinaryTransform
import Reference.SchurTransform.RefinementCircuit
import Reference.Synthesis.UniformSynthesis
import Reference.RepresentationTheory.SchurEncoding
import Reference.Discretization.GridCutoffKernel
import Reference.RowOperations.LastRow
import Reference.RowOperations.RowRecursionSplitLength
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.TwistFlatChart
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.Synthesis.DenseLibrary
import Reference.Interactions.PhaseLogCalls

-- Interaction Layer Layout Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reach u (fun i => clean a m (u i)) m := by sorry

def charge (p M r b f : ℕ) := f + wiresCount p M r + width (Raw (2*M) b)

theorem active_layout {u v : X → Space a} (hM : 0 < M) (hs : sizes.card ≤ 2)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) (hx : Reach x u f) (hy : Reach y v f)
    (hz : Schedule p D q u v) (hq : q.Sublist (requests M sizes)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b f) x y := by sorry

theorem one_layout {u v : X → Space a} (hM : 0 < M) (hk : K ∈ buckets M)
    (hj : 0 < j) (hr : j ≤ r) (hx : Reach x u f) (hy : Reach y v f)
    (hz : Step p K j D u v) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b f) x y := by sorry

theorem pulse_layout {τ : J → Bits t} (hτ : Function.Injective τ)
    (hM : 0 < M) (hk : K ∈ buckets M) (hj : 0 < j) (hr : j ≤ r)
    {c : J → Controls p K} (hc : From (fun a => FisherParallel.Raw.mk (τ a)) c B)
    (s : J → ℝ) (v : X → J → Words K j) (hs : ∀ a, |s a| ≤ 1)
    (hq : ∀ a, quant p (s a) = (c a).1)
    (hv : ∀ i a, fits D (left (c a)) (v i a) ∧ fits D (right (c a)) (v i a)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b (writeCost t p K j B))
      (fun i => loaded τ (v i))
      (fun i => loaded τ (fun a => act D (c a) (s a) (v i a))) := by sorry

/-- The physical control word is constant across reference labels here.
The labels and the coefficients need not be constant or separable. -/
theorem constant_layout {τ : J → Bits t} (hτ : Function.Injective τ)
    (hM : 0 < M) (hk : K ∈ buckets M) (hj : 0 < j) (hr : j ≤ r)
    (s : ℝ) (hs : |s| ≤ 1) (neg : Bool) (l u : Bits K) (v : X → J → Words K j)
    (p b : ℕ) (hv : ∀ i a, fits D (left (quant p s,neg,l,u)) (v i a) ∧
      fits D (right (quant p s,neg,l,u)) (v i a)) :
    QuerySegmentsBank.Layout p M r D b (charge p M r b (writeCost t p K j 2))
      (fun i => loaded τ (v i))
      (fun i => loaded τ (fun a => act D (quant p s,neg,l,u) s (v i a))) := by sorry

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
      (fun i => QueryCapacityPack.embed j e hτ (WithLp.toLp 2 (w i))) := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Append Insert Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ a : Inputs M (r+d) w, ∃ e, Upper p.2.val a.2.val e := by sorry

def restrict (r d h : ℕ) (p : Source M r d h w) : Inputs M (r+d) w :=
  (restrict_exists r d h p).choose

theorem restrict_spec (p : Source M r d h w) :
    ∃ e, Upper p.2.val (restrict r d h p).2.val e := by sorry

theorem restrict_eq {k : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m (r+d)} {e} (ha : Upper p.val a e) :
    ∃ hm hw, restrict r d h (w:=w) (M:=M) ⟨k,p⟩ = ⟨⟨m,hm⟩,⟨a,hw⟩⟩ := by sorry

def split (r d h : ℕ) (p : Source M r d h w) : Σ _ : Key M, Inputs M (r+d) w :=
  ⟨key (r+d) p,restrict r d h p⟩

theorem split_injective (M r d h w : ℕ) :
    Function.Injective (split (M:=M) (w:=w) r d h) := by sorry

def copies (h : ℕ) (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ) :
    Matrix (Stage M r d) (Source M r d h w) ℂ :=
  (Matrix.blockDiagonal' (fun _ : Key M => A)).submatrix id (split r d h)

theorem copies_entry (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ)
    (i : Stage M r d) (p : Source M r d h w) :
    copies h A i p = if i.1 = key (r+d) p then A i.2 (restrict r d h p) else 0 := by sorry

theorem copies_norm (h : ℕ) (A : Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ) :
    ‖act (copies h A)‖ ≤ ‖act A‖ := by sorry

def before (M w r d h : ℕ) (t : ℝ) : Matrix (Stage M r d) (Source M r d h w) ℂ :=
  copies h (CutLaw.boundedInput M w (r:=r) (d:=d) (fun k => U (low r d) k t))

def after (M w r d h : ℕ) (t : ℝ) : Matrix (Outputs M r (d+h)) (Source M r d h w) ℂ :=
  CutLaw.boundedInput M w (CutLaw.append t r d h)

def join (r d h : ℕ) (y : Outputs M r (d+h)) (i : Stage M r d) : Prop :=
  ∃ (p : Labels y.1.val (r+(d+h))) (a : Labels i.2.1.val (r+d)),
    i.1 = ⟨y.1,marked (r+d) p⟩ ∧ Recorded p y.2 a i.2.2

variable {i i' : Stage M r d} {x y : Outputs M r (d+h)}

theorem join_left (hi : join r d h y i) (hi' : join r d h y i') : i = i' := by sorry

theorem join_right (hi : join r d h x i) (hi' : join r d h y i) : x = y := by sorry

theorem join_width (hd : 0 < d) (hi : join r d h y i) :
    width y.2.2.1.val = width i.2.2.2.1.val := by sorry

theorem before_of_upper {k m : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m.val (r+d)} {e} (ha : Upper p.val a e) (z : Residual m.val r d) :
    before M w r d h t ⟨⟨k,marked (r+d) p.val⟩,⟨m,z⟩⟩ ⟨k,p⟩ = U (low r d) m.val t z a := by sorry

theorem after_apply {k : Fin (M+1)} {p : Input k.val (r+(d+h)) w}
    {a : Labels m (r+d)} {z : Residual m r d} {y : Residual k.val r (d+h)}
    (ht : 1 < t) (hr : Recorded p.val y a z) :
    after M w r d h t ⟨k,y⟩ ⟨k,p⟩ = U (low r d) m t z a := by sorry

theorem after_witness (p : Source M r d h w) (hn : after M w r d h t y p ≠ 0) :
    ∃ i, join r d h y i ∧ after M w r d h t y p = before M w r d h t i p := by sorry

theorem before_witness (ht : 1 < t) (p : Source M r d h w) (hn : before M w r d h t i p ≠ 0) :
    ∃ y, join r d h y i ∧ after M w r d h t y p = before M w r d h t i p := by sorry

theorem join_apply (ht : 1 < t) (hi : join r d h y i) (p : Source M r d h w) :
    after M w r d h t y p = before M w r d h t i p := by sorry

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
    act (project P A) ψ y = if P y then act A ψ y else 0 := by sorry

theorem project_mono (P Q : Y → Prop) (h : ∀ y, P y → Q y) (A : Matrix Y X ℂ) (ψ : Words X) :
    ‖act (project P A) ψ‖ ≤ ‖act (project Q A) ψ‖ := by sorry

theorem project_compl (P : Y → Prop) (A : Matrix Y X ℂ) :
    act A - act (project P A) = act (project (fun y => ¬ P y) A) := by sorry

theorem witness_of_ne {A : Matrix Y X ℂ} {ψ : Words X} {y : Y} (h : act A ψ y ≠ 0) :
    ∃ x, A y x ≠ 0 := by sorry

theorem partial_le (f : Y → Z → Prop)
    (hf : ∀ i z w, f i z → f i w → z = w) (hg : ∀ i j z, f i z → f j z → i = j)
    (x : Words Y) (y : Words Z) (he : ∀ i j, f i j → x i = y j)
    (hn : ∀ j, y j ≠ 0 → ∃ i, f i j) : ‖y‖ ≤ ‖x‖ := by sorry

end Filter

variable {i : Stage M r d} {y : Outputs M r (d+h)}
variable {ψ : Words (Source M r d h w)}

theorem before_support (ht : 1 < t) (hn : act (before M w r d h t) ψ i ≠ 0) :
    ∃! y, join r d h y i := by sorry

theorem after_support (hn : act (after M w r d h t) ψ y ≠ 0) :
    ∃! i, join r d h y i := by sorry

theorem match_source (ht : 1 < t) (hi : join r d h y i) (ψ : Words (Source M r d h w)) :
    act (after M w r d h t) ψ y = act (before M w r d h t) ψ i := by sorry

def preWidth (i : Stage M r d) := width i.2.2.2.1.val
def postWidth (y : Outputs M r c) := width y.2.2.1.val

theorem matched_norm (ht : 1 < t) (hd : 0 < d) (P : ℕ → Prop) (ψ : Words (Source M r d h w)) :
    ‖act (project (fun y => P (postWidth y)) (after M w r d h t)) ψ‖ =
      ‖act (project (fun i => P (preWidth i)) (before M w r d h t)) ψ‖ := by sorry

theorem direct_apply (z : Outputs M r d) (a : Inputs M (r+d) w) (v : ℕ) :
    direct (low r d) M w v t z a =
      if v < postWidth z then
        CutLaw.boundedInput M w (r:=r) (d:=d) (fun k => U (low r d) k t) z a else 0 := by sorry

theorem pre_bad_eq (M w r d h v : ℕ) (t : ℝ) :
    project (fun i => v < preWidth i) (before M w r d h t) =
      copies h (direct (low r d) M w v t) := by sorry

theorem pre_bad_le (M w r d h : ℕ) (t : ℝ) :
    ‖act (project (fun i => cutoff M (r+d) w < preWidth i) (before M w r d h t))‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by sorry

theorem length_le_width (v : ℕ) (t : ℝ) (ψ : Words (Source M r d h w)) :
    ‖act (project (fun i => d*v < i.2.2.1.1.val) (before M w r d h t)) ψ‖ ≤
      ‖act (project (fun i => v < preWidth i) (before M w r d h t)) ψ‖ := by sorry

def preGood (M w r d h v : ℕ) (t : ℝ) :=
  act (project (fun i => preWidth i ≤ v) (before M w r d h t))

def postGood (M w r d h v : ℕ) (t : ℝ) :=
  act (project (fun y => postWidth y ≤ v) (after M w r d h t))

theorem pre_difference (M w r d h v : ℕ) (t : ℝ) :
    act (before M w r d h t) - preGood M w r d h v t =
      act (project (fun i => v < preWidth i) (before M w r d h t)) := by sorry

theorem post_difference (M w r d h v : ℕ) (t : ℝ) :
    CutLaw.inserted M w r d h t - postGood M w r d h v t =
      act (project (fun y => v < postWidth y) (after M w r d h t)) := by sorry

theorem pre_error (M w r d h : ℕ) (t : ℝ) :
    ‖act (before M w r d h t) - preGood M w r d h (cutoff M (r+d) w) t‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by sorry

theorem post_error (ht : 1 < t) (hd : 0 < d) (M w r h : ℕ) :
    ‖CutLaw.inserted M w r d h t - postGood M w r d h (cutoff M (r+d) w) t‖ ≤
      ‖CutWidth.component (low r d) M w t‖ := by sorry

variable {Δ : ℕ}

/-- The two distances needed when a circuit acts exactly on the good
source. Their sum pays for the discarded component on both sides. -/
theorem two_errors (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hh : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    ‖act (before M w r (2*Δ) h t) -
        preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t‖ +
      ‖CutLaw.full M w r (2*Δ) h t -
        postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) := by sorry

theorem source_error (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hh : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖act (before M w r (2*Δ) h t) ψ -
        preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ‖ +
      ‖CutLaw.full M w r (2*Δ) h t ψ -
        postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by sorry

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
    value y b i = a.val := by sorry

theorem value_right {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    value y b i = r + row y.2 b j := by sorry

theorem mask_of_value (hi : value y b i < r) :
    (chosenMask b y.1).val i = Sum.inl ⟨value y b i,hi⟩ := by sorry

theorem right_of_value (hi : r ≤ value y b i) :
    ∃ j, (chosenMask b y.1).val i = Sum.inr j := by sorry

theorem index_of_value {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    j.val = (univ.filter fun a => a < i ∧ r ≤ value y b a).card := by sorry

theorem column_of_value {j : Fin y.1.1.val} (hi : (chosenMask b y.1).val i = Sum.inr j) :
    (Tableaux.col ((turn b y.2).2.1.val.symm j)).val =
      (univ.filter fun a => a < i ∧ value y b a = value y b i).card := by sorry

theorem value_inj {y' : Residual k r c} (h : ∀ b i, value y b i = value y' b i) :
    y = y' := by sorry

theorem residual_injective (hk : k ≤ M) (hc : r+c ≤ 2*M) :
    Function.Injective (fun y : Residual k r c => residual M y) := by sorry

theorem lower_iff {p q : Labels k c} (hk : k ≤ M) (hc : c ≤ 2*M) :
    lower M u p = lower M u q ↔ marked u p = marked u q := by sorry

theorem lower_injective {p q : Labels k c} {a : Labels m u} {e e'}
    (hk : k ≤ M) (hc : c ≤ 2*M) (he : lower M u p = lower M u q)
    (ha : Upper p a e) (ha' : Upper q a e') : p = q := by sorry

theorem stream_positive (y : Residual k r c) (hk : k ≤ M) (hc : r+c ≤ 2*M)
    (b : Bool) (i : Fin M) : 0 < (stream M y b i).val ↔ i.val < k := by sorry

theorem outputs_injective (hc : r+c ≤ 2*M) :
    Function.Injective (fun p : Outputs M r c => residual M p.2) := by sorry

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
    (blockDiagonal' A)ᴴ * blockDiagonal' A = 1 := by sorry

theorem encoder_iso (ht : 0 < t) (M r d : ℕ) :
    (encoder M r d t)ᴴ * encoder M r d t = 1 := by sorry

theorem upperEncoder_iso (ht : 0 < t) (M r d : ℕ) :
    (upperEncoder M r d t)ᴴ * upperEncoder M r d t = 1 := by sorry

theorem split_eq (ht : 0 < t) (M w r d : ℕ) :
    encoder M r d t * CutLaw.boundedInput M w
      (r:=r) (d:=d) (fun k => U (low r d) k t) = splitWords M w r d t := by sorry

theorem upperWords_eq (ht : 0 < t) (M w r d h : ℕ) :
    upperEncoder M r d t * before M w r d h t = upperWords M w r d h t := by sorry

theorem action_mul {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] (A : Matrix Z Y ℂ) (B : Matrix Y X ℂ) (ψ : Words X) :
    act (A * B) ψ = act A (act B ψ) := by sorry

theorem iso_norm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (ha : Aᴴ * A = 1) (ψ : Words X) :
    ‖act A ψ‖ = ‖ψ‖ := by sorry

theorem pre_words (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    act (upperEncoder M r d t) (act (before M w r d h t) ψ) = act (upperWords M w r d h t) ψ := by sorry

theorem post_words (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ) =
      act (splitWords M w r (d+h) t) ψ := by sorry

variable {Δ : ℕ}

theorem word_error (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖act (upperWords M w r (2*Δ) h t) ψ -
        act (upperEncoder M r (2*Δ) t) (preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ +
      ‖act (splitWords M w r (2*Δ+h) t) ψ -
        act (encoder M r (2*Δ+h) t) (postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by sorry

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
    lowerReg (M:=M) ⟨k,marked u p⟩ = lower M u p := by sorry

def inputBits (i : Stage M r d) : Bits (width (Bus M × Bus M)) :=
  code (residual M i.2.2,lowerReg i.1)

def outputBits (y : Outputs M r c) : Bits (width (Bus M)) :=
  code (residual M y.2)

theorem outputBits_inj (hc : r+c ≤ 2*M) : Function.Injective (outputBits (M:=M) (r:=r) (c:=c)) := by sorry

def loadInput (x : Words (Stage M r d)) : Space (width (Bus M × Bus M)) :=
  ∑ i, x i • ket (inputBits i)

def loadOutput (y : Words (Outputs M r c)) : Space (width (Bus M)) :=
  ∑ j, y j • ket (outputBits j)

theorem output_dist (hc : r+c ≤ 2*M) (x y : Words (Outputs M r c)) :
    ‖loadOutput x - loadOutput y‖ = ‖x-y‖ := by sorry

theorem join_run (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) :
    ∃ N, ∃ hx : width (Bus M × Bus M) ≤ N, ∃ hy : width (Bus M) ≤ N,
      N ≤ width (Bus M × Bus M) + fee M ∧ N ≤ width (Bus M) + fee M ∧
      ∃ g : Circuit N, g.length ≤ fee M ∧
        ∀ (i : Stage M r d) (y : Outputs M r (d+h)), join r d h y i →
          run g (ReachPad hx (ket (inputBits i))) = ReachPad hy (ket (outputBits y)) := by sorry

theorem join_superposition {N : ℕ} {hx : width (Bus M × Bus M) ≤ N}
    {hy : width (Bus M) ≤ N} {g : Circuit N}
    (he : ∀ (i : Stage M r d) (y : Outputs M r (d+h)), join r d h y i →
      run g (ReachPad hx (ket (inputBits i))) = ReachPad hy (ket (outputBits y)))
    (x : Words (Stage M r d)) (y : Words (Outputs M r (d+h)))
    (hf : ∀ i, x i ≠ 0 → ∃ j, join r d h j i)
    (hg : ∀ j, y j ≠ 0 → ∃ i, join r d h j i)
    (ha : ∀ i j, join r d h j i → x i = y j) :
    run g (ReachPad hx (loadInput x)) = ReachPad hy (loadOutput y) := by sorry

theorem projected_reach (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (w : ℕ) :
    Reach (fun x : (ℕ → Prop) × Words (Source M r d h w) =>
      loadInput (act (project (fun i => x.1 (preWidth i)) (before M w r d h t)) x.2))
      (fun x => loadOutput (act (project (fun y => x.1 (postWidth y)) (after M w r d h t)) x.2))
      (fee M) := by sorry

theorem reach (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (w v : ℕ) :
    Reach (fun ψ : Words (Source M r d h w) => loadInput (preGood M w r d h v t ψ))
      (fun ψ => loadOutput (postGood M w r d h v t ψ)) (fee M) := by sorry

theorem physical_pre_error (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖loadInput (act (before M w r d h t) ψ) - loadInput (preGood M w r d h v t ψ)‖ =
      ‖act (before M w r d h t) ψ - preGood M w r d h v t ψ‖ := by sorry

variable {Δ : ℕ}

theorem physical_errors (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖loadInput (act (before M w r (2*Δ) h t) ψ) -
        loadInput (preGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ +
      ‖loadOutput (CutLaw.full M w r (2*Δ) h t ψ) -
        loadOutput (postGood M w r (2*Δ) h (cutoff M (r+2*Δ) w) t ψ)‖ ≤
      2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)) * ‖ψ‖ := by sorry

open AppendRoute (paths)

theorem split_rows (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (w : ℕ) :
    Reach (fun p : Source M r d h w => ket (code (paths M p.2.val)))
      (fun p => ket (code (paths M (restrict r d h p).2.val,lowerReg (key (r+d) p)))) (fee M) := by sorry

theorem close (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hc : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    Close (fun x : {ψ : Words (Source M r (2*Δ) h w) // ‖ψ‖ ≤ 1} =>
        loadInput (act (before M w r (2*Δ) h t) x.val))
      (fun x => loadOutput (CutLaw.full M w r (2*Δ) h t x.val)) (fee M)
      (2 * ((CutLaw.polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2))) := by sorry

end FourierSchur.AppendInsert
end

end

-- Init Flat Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reach (fun u => load (InitPacking.enc M d) u) (embed hd) (InitFlatten.budget M d) := by sorry

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitPhysical.budget M b + InitFlatten.budget M d ≤ budget M b := by sorry

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal hd) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by sorry

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired (hm.trans hd)) (budget M b) (3 * (M:ℝ) / Real.sqrt d) := by sorry

/-- The least J of line 2 suffices. Half the requested accuracy is left
for the halving steps and inverse extension. Here r denotes the enlarged
height, so this result applies in particular to r₀ + ⌈r₀/B⌉. -/
theorem first_stage (hm : 2 ≤ M) (hr : 0 < r) (A : ℝ) (hL : 1 ≤ L) :
    ∃ J : ℕ, (∀ j < J, ¬ fits M (precision A L) (size r j)) ∧
      fits M (precision A L) (size r J) ∧ J ≤ cap M (precision A L) ∧
      ∃ hd : M ≤ size r J,
        Close (@src M) (desired (hm.trans hd))
          (budget M (InitSchedule.bits M r (precision A L))) (Real.exp (-A*L)/2) := by sorry

end FourierSchur.InitFlatPhysical

end
end

-- Query Narrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    star (fun i => Wref k d a i p) = fun i => Wref k d a i p := by sorry

theorem mirror_ok {v : U k d} (hv : Supported w v) (b : Bool) :
    Supported w (mirror b v) := by sorry

theorem diagonal {v : U k d} (hv : Supported w v) (T : Mat k d)
    (h : ∀ p : Labels k d, ∃ z : ℂ, T *ᵥ (fun i => Wref k d 0 i p) =
      z • (fun i => Wref k d 0 i p)) : Supported w (op k d T v) := by sorry

theorem signed [Nonempty (Fin d)] {v : U k d} (hv : Supported w v) (i : ℕ)
    {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0) :
    Supported w (op k d (Transport.signedQ i (family k d a)) v) := by sorry

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Width Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Width D ((vec k j).symm fun x => f (a ∘ x)) := by sorry

end FourierSchur.InteractionLayerWidth

end
end

-- Query Narrow Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hx : X.limit F) (hc : ∀ t, Commute (X.wave t) Z) : Commute F Z := by sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : Submodule ℂ E} [T.HasOrthogonalProjection] {W : E →L[ℂ] E}

theorem commutes_of_reduces (hf : ∀ v ∈ T, W v ∈ T) (hb : ∀ v ∈ T, star W v ∈ T) :
    Commute W T.starProjection := by sorry

theorem stable (hc : Commute W T.starProjection) {v : E} (hv : v ∈ T) : W v ∈ T := by sorry

variable {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ} (e : Fin n ≃ S)
  {T₀ : Submodule ℂ (V n d)}

def image (T₀ : Submodule ℂ (V n d)) := T₀.map (physical e)

theorem image_iff {v : V n d} : physical e v ∈ image e T₀ ↔ v ∈ T₀ := by sorry

theorem reduces {H : Module.End ℂ (V n d)}
    (hi : Preserves T₀ H) (ha : TransportAdjoint.Adj H H) :
    Commute (QueryFlow.global e H) (image e T₀).starProjection := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Segments Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (ys.length * tally L p r A C M b G R f) (ys.length * Real.exp (-A*L)) := by sorry

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C (D:ℝ) (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧
      ∀ j, total ys j = op k d (family k d (h j)) := by sorry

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
            (rounds k d * tally L p r A C M b G R f) (rounds k d * Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    exp C (P v) = P (exp B v) := by sorry

variable {J X : Type} {k d w m n p M D b f : ℕ}

def operator (y : Layer J k d w m) (i : Fin y.s.q) :=
  global (source k) (y.s.H i)

theorem ambient (y : Layer J k d w m) (i : Fin y.s.q) (t : ℝ) (u : Sector (y.s.T w)) :
    embed (source k) (y.s.T w) ((pulses y.s.H y.inv y.self).P i t u) =
      rotation (operator y i) t (embed (source k) (y.s.T w) u) := by sorry

theorem scaled {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (a t : ℝ) :
    rotation ((a:ℂ)⁻¹ • H) t = evolution H a (-t) := by sorry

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
            (embed (source k) (y.s.T w) (v x j)))) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Flags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (window n j).1 + (interval n j).card / 2 ≤ j.val := by sorry

theorem flag_spec {xs : Layer (Sites k) d} (hl : Level n xs) (hs : Static xs)
    (s : Sites k) (j : Fin d) :
    flag xs n s j = true ↔ ∃ z ∈ xs, s ∈ z.1.B ∧ j ∈ z.2 := by sorry

def phaseRate (d : ℕ) := 200 * (bits d+1)^3

theorem flag_cost (xs : Layer (Sites k) d) (hn : n ≤ Nat.clog 2 d) (s : Sites k) :
    HasCost (flag xs n s) (phaseRate d) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Tensor Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 3.3. The four Fourier calls leave a cost bounded by
a fixed power of L times the matrix multiplication scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TensorBudget

variable {l a p κ m q : ℕ} {δ K S τ : ℝ}

theorem shuffle_poly (b : ℕ) : MultisetShuffle.polynomial b ≤ 2*SchurBudget.price b := by sorry

theorem quadratic (ha : 2 ≤ a) (hτ : Rank.omega < τ) : (a:ℝ)^2 ≤ (a:ℝ)^τ := by sorry

theorem width (h : Widths l a p κ δ K S) {n : ℕ} (hn : n ≤ 2*a^2) :
    (Nat.clog 2 n:ℝ) ≤ S := by sorry

theorem shuffle (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) (hm : q+1 ≤ m)
    (hq : (SchurBudget.price (ShuffleCost.logBudget l δ):ℝ) ≤ S^q)
    {n : ℕ} (hn : n ≤ 2*a^2) :
    (MultisetShuffle.budget l n δ:ℝ) ≤ 2*((a:ℝ)^τ * S^m) := by sorry

theorem overhead (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) {s : ℕ} (hm : s+1 ≤ m) :
    TensorCall.overhead s l a δ ≤ 404*((a:ℝ)^τ*S^m) := by sorry

theorem shear (h : Widths l a p κ δ K S) (τ : ℝ) (hm : 23 ≤ m) :
    ShearEndBudget.bound K τ a p κ ≤ (a:ℝ)^τ*S^m := by sorry

theorem scaled (h : Widths l a p κ δ K S) (hl : l ≤ a^2) (ha : 2 ≤ a)
    (hτ : Rank.omega < τ) {s : ℕ} (hs : s+1 ≤ m) (hm : 23 ≤ m) (hm' : q+1 ≤ m)
    (hq : (SchurBudget.price (ShuffleCost.logBudget l δ):ℝ) ≤ S^q) :
    total s l a p κ K τ δ ≤ (10^22+413)*((a:ℝ)^τ*S^m) := by sorry

theorem bound {τ : ℝ} (hτ : Rank.omega < τ) (s : ℕ) (A c K R : ℝ) :
    ∃ C : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (l a p κ : ℕ) (L : ℝ), 1 ≤ l → l ≤ a^2 →
      2 ≤ a → 1 ≤ L → (a:ℝ) ≤ Real.exp (c*L) → (p:ℝ) ≤ L^c → (κ:ℝ) ≤ R*L →
      total s l a p κ K τ (Real.exp (-A*L)) ≤ B*(a:ℝ)^τ * L^C := by sorry

end FourierSchur.TensorBudget

end
end

-- Small Capacity Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reach (fun j => ket (off j)) (fun j => ket (flag i j)) (fee k) := by sorry

theorem mark (i : Digit k) (x : X → Digit k → Space m) :
    Reach (fun j => store off (x j)) (fun j => store (flag i) (x j)) (fee k) := by sorry

theorem choose_one (i : Digit k) (c : Circuit N) :
    ∃ d : Circuit (registers k+N), d.length ≤ 22*c.length ∧
    ∀ (j : Digit k) (x : Space N),
      run d (tagged (flag i j) x) = tagged (flag i j) (if j = i then run c x else x) := by sorry

theorem choose_error (i : Digit k) (h : m ≤ N) (c : Circuit N)
    (x y : X → Digit k → Space m) (err : X → ℝ)
    (other : ∀ b j, j ≠ i → x b j = y b j)
    (active : ∀ b, ‖run c (ReachPad h (x b i))-ReachPad h (y b i)‖ ≤ err b) :
    ∃ d : Circuit (registers k+N), d.length ≤ 22*c.length ∧
      ∀ b, ‖run d (ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (x b)))-
        ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (y b))‖ ≤ err b := by sorry

end FourierSchur.SmallCapacity

end
end

-- Small Growth Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem read_slot (a : Data k) (i : Slot k) : fetch (a,i) = cell (a.1 i) := by sorry

theorem find_slot (u : Up s) : locate (book s,cell ((book s).1 (up s u))) = up s u := by sorry

def fetchPrice (k : ℕ) := cap k * ((2+(width (Slot k)*2+2))+0+width (CellPos k)*3)+2
def locatePrice (k : ℕ) := cap k * ((2+(width (Item k)*2+2))+2+width (Slot k)*3)+2

theorem fetch_cost (k : ℕ) : HasCost (@fetch k) (fetchPrice k) := by sorry

theorem locate_cost (k : ℕ) : HasCost (@locate k) (locatePrice k) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Convert Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem up_cast (i : Fin n) : widen i.castSucc = expand i := by sorry

theorem up_succ (i : Fin n) : widen i.succ = plus (expand i,idx n 1) := by sorry

theorem jump_ok (d : Fin (n+1)) (i : Fin n) : jump (d,i) = d.succAbove i := by sorry

theorem lower_ok (hn : 0 < n) (d : Fin (n+1)) (i : Fin n) :
    lower hn (d,d.succAbove i) = i := by sorry

def item (n : ℕ) := 200*(digits n+1)^3

theorem jump_cost (n : ℕ) : HasCost (@jump n) (item n) := by sorry

theorem lower_cost (hn : 0 < n) : HasCost (lower hn) (item n) := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Growth Paths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    contract hk (extend p a) = p := by sorry

theorem both_attach (hk : 0 < k) (x : Label k) (a : CellPos k) :
    both hk (attach x a) = x := by sorry

theorem last_attach (x : Label k) (a : CellPos k) : last (attach x a) = a := by sorry

def attachPrice (k : ℕ) := (k+1)*(digits k * 2 + digits k * 2)
def cutPrice (k : ℕ) := k*((7*Nat.clog 2 k+9)+(7*Nat.clog 2 k+9))

theorem extend_cost (k : ℕ) : HasCost (fun x : Path k × CellPos k => extend x.1 x.2)
    (attachPrice k) := by sorry

theorem contract_cost (hk : 0 < k) : HasCost (contract hk) (cutPrice k) := by sorry

theorem attach_cost (k : ℕ) :
    HasCost (fun p : Label k × CellPos k => attach p.1 p.2) (attachPrice k+attachPrice k) := by sorry

theorem both_cost (hk : 0 < k) : HasCost (both hk) (cutPrice k+cutPrice k) := by sorry

theorem last_cost (k : ℕ) : HasCost (@last k) 0 := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Rows Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    unpackPrice k ≤ 50*blocks k := by sorry

theorem render_bound (k : ℕ) :
    renderPrice k ≤ 100*storeSize k := by sorry

theorem bundle_size (k : ℕ) : width (Bundle k) ≤ 4*storeSize k := by sorry

theorem data_size (k : ℕ) : width (SmallCornersBits.Data k) ≤ 6*storeSize k := by sorry

theorem bounds (k : ℕ) :
    diagramRoom k ≤ 11000000000*storeSize k ∧
    diagramPrice k ≤ 4000000000000*opSize k := by sorry

end FourierSchur.SmallRows

end
end

-- Small Erase TM Fourier Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fourier_tables : Nonempty FourierTables := by sorry

def recordOne (i : ℕ) (A : Numerators 1) : Tape :=
  [Γ'.bra] ++ unsigned 1 ++ unsigned i ++ code A ++ [Γ'.ket]

def recordTwo (i j : ℕ) (A : Numerators 2) : Tape :=
  [Γ'.bra] ++ unsigned 2 ++ (unsigned i ++ unsigned j) ++ code A ++ [Γ'.ket]

theorem describe_one (i : Fin n) (A : Numerators 1) (h : Accurate hadamard A p) :
    Describes p (hGate i) (recordOne i.val A) := by sorry

theorem describe_two (a b : Fin n) (hne : a ≠ b) (U : UnitaryOn 2)
    (A : Numerators 2) (h : Accurate U A p) :
    Describes p (localGate (pair a b hne) (.inr rfl) U) (recordTwo a.val b.val A) := by sorry

def Stream (p : ℕ) (C : Circuit n) (s : Tape) : Prop :=
  ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧ s = ts.flatten

theorem Stream.empty (p n : ℕ) : Stream p ([] : Circuit n) [] := by sorry

theorem Stream.single {g : Gate n} {s : Tape} (h : Describes p g s) :
    Stream p [g] s := by sorry

theorem Stream.append {C D : Circuit n} {s t : Tape} (hc : Stream p C s) (hd : Stream p D t) :
    Stream p (C ++ D) (s ++ t) := by sorry

theorem Stream.cons {g : Gate n} {C : Circuit n} {s t : Tape} (hg : Describes p g s)
    (hc : Stream p C t) : Stream p (g :: C) (s ++ t) := by sorry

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
    Stream p (phaseRow a w ha) ((List.range j).flatMap f) := by sorry

theorem upper_destination (hn : j+1 ≤ n) (w v : Fin (j+1) ↪ Fin n)
    (hw : ∀ i, (w i).val = n-(j+1)+i.val)
    (hv : ∀ i, (v i).val = destination n (n-(j+1)) i.val) (i : Fin j) :
    (upper w v i).val = destination n (n-j) i.val := by sorry

theorem switch_stream (T : FourierTables) (hn : j+1 ≤ n) (a b : Fin n)
    (ha : a.val = n-(j+1)) (hb : b.val = destination n (n-(j+1)) j) :
    Stream p (switchWires a b)
      (if n-(j+1) < j then recordTwo (n-(j+1)) j (T.S ⟨p⟩) else []) := by sorry

theorem compile_stream (T : FourierTables) (hn : j ≤ n)
    (w v : Fin j ↪ Fin n) (hw : ∀ i, (w i).val = n-j+i.val)
    (hv : ∀ i, (v i).val = destination n (n-j) i.val) :
    Stream p (compile w v) ((List.range j).flatMap (rowTape T n p)) := by sorry

theorem transform_stream (T : FourierTables) (n p : ℕ) :
    Stream p (transform n) (transformTape T n p) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∀ i, (shell z).len i ≤ M := by sorry

theorem in_box (z : Input (2*M) w) (i : Fin (2*M)) :
    pair z i ∈ bucket M (shell z).len (box z i) := by sorry

theorem allotted {z : Input (2*M) w} (hz : ∀ i, len z i ≤ M) (i : Fin (2*M)) :
    box z i ∈ buckets M ∧ len z i ≤ box z i ∧
      placeAt z i (box z i) < 4*M/box z i := by sorry

theorem address_iff {z : Input (2*M) w} (hz : ∀ i, len z i ≤ M) (i j : Fin (2*M)) :
    address z i = address z j ↔ (z i).1 = (z j).1 := by sorry

def letter (z : Input (2*M) w) (x : Letters (2*M) b) (i : Fin (2*M))
    (c : Bool) (p : ℕ) := if h : p < freq z i c then x (nth z i c p h) else 0

theorem entry_eq (z : Input (2*M) w) (x : Letters (2*M) b) (i : Fin (2*M))
    (c : Bool) (p : Fin K) :
    entry z x i c p.val = (mask z i K c p,letter z x i c p.val) := by sorry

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
         (mask (key u) i K true p,letter (key u) (digits u) i true p.val)) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Append Insert Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    1 < parameter L Δ := by sorry

theorem parameter_power (L : ℝ) (hd : 1 ≤ Δ) :
    ((parameter L Δ)⁻¹)^Δ = Real.exp (-(Real.pi * L^2)) := by sorry

theorem root_le (hL : 1 ≤ L) (hd : 1 ≤ Δ) :
    1/((Δ:ℝ)+1) ≤ Real.sqrt (1 - (parameter L Δ)⁻¹^2) := by sorry

theorem accuracy (hL : 1 ≤ L) (hd : 1 ≤ Δ) (hM : Δ ≤ M) :
    2 * ((CutLaw.polynomial M:ℝ) * ((parameter L Δ)⁻¹)^Δ /
      Real.sqrt (1-(parameter L Δ)⁻¹^2)) ≤
        840 * (M:ℝ)^5 * Real.exp (-(Real.pi * L^2)) := by sorry

theorem exponential (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) :
    840 * (M:ℝ)^5 * Real.exp (-(Real.pi * L^2)) ≤ Real.exp (-A * L) := by sorry

open RowCut (Words)
open CutLaw (act)

theorem insertion (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    Close (fun x : {ψ : Words (Source M r (2*Δ) h w) // ‖ψ‖ ≤ 1} =>
        loadInput (act (before M w r (2*Δ) h (parameter L Δ)) x.val))
      (fun x => loadOutput (CutLaw.full M w r (2*Δ) h (parameter L Δ) x.val))
      (AppendRoute.fee M) (Real.exp (-A * L)) := by sorry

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
        (Real.exp (-A * L)) := by sorry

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
    (A.submatrix id f)ᴴ * A.submatrix id f = 1 := by sorry

theorem before_iso (ht : 0 < t) (M w r d h : ℕ) :
    (before M w r d h t)ᴴ * before M w r d h t = 1 := by sorry

theorem before_norm (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    ‖act (before M w r d h t) ψ‖ = ‖ψ‖ := by sorry

theorem source_norm (hM : 0 < M) (hc : r+(d+h) ≤ 2*M) (hd : 0 < d)
    (ht : 1 < t) (ψ : Words (Source M r d h w)) :
    ‖loadInput (act (before M w r d h t) ψ)‖ = ‖ψ‖ := by sorry

theorem length_test (ψ : Words (Source M r d h w)) (i : Stage M r d)
    (hi : preGood M w r d h v t ψ i ≠ 0) :
    preWidth i ≤ v ∧ i.2.2.1.1.val ≤ d*v := by sorry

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
            ReachPad hy (loadOutput (postGood M w r d h v t ψ)) := by sorry

end FourierSchur.AppendInsert

end
end

-- Row Recursion Merge Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Aligned (digit M d) (short b y) (mask b y) (shifted b y) := by sorry

theorem live (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) (i : Fin M)
    (hi : i.val < y.1.val) :
    let x := (raw b y i).val
    let z := (shifted b y i).val
    (x ≤ r ∧ d < z ∧ z = x+d) ∨ (r < x ∧ z ≤ d ∧ z+r = x) := by sorry

theorem length_of_raw (hn : r+d ≤ 2*M) (b : Bool) :
    From (raw (M:=M) (r:=r) (d:=d) b) (fun y => y.1) (readPrice M) := by sorry

theorem rotate (hn : r+d ≤ 2*M) (b : Bool) :
    From (fun y : Outputs M r d => (y.1,raw b y)) (shifted b) (M*unitPrice M) := by sorry

theorem unrotate (hn : r+d ≤ 2*M) (b : Bool) :
    From (fun y : Outputs M r d => (y.1,shifted b y)) (raw b) (M*unitPrice M) := by sorry

end FourierSchur.RowRecursionMerge

end
end

-- Init Compiled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reach (@InitFlatPhysical.embed M d hd) (embed hd) (InitMasks.budget M d) := by sorry

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitFlatPhysical.budget M b + InitMasks.budget M d ≤ budget M b := by sorry

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal hd) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by sorry

theorem error (hm : 2 ≤ M) (hd : M ≤ d) (x : Input M) :
    ‖signal (hm.trans hd) x - desired (hm.trans hd) x‖ ≤ 2 * (M:ℝ) / Real.sqrt d := by sorry

theorem circuit (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    ∃ N, ∃ hx : (FourierCode.code M).wires ≤ N,
      ∃ hy : BitCircuit.width (InitMasks.Layout M d) ≤ N,
      N ≤ (FourierCode.code M).wires + budget M b ∧
      N ≤ BitCircuit.width (InitMasks.Layout M d) + budget M b ∧
      ∃ c : Circuit N, c.length ≤ budget M b ∧ ∀ x : Input M,
        ‖run c (ReachPad hx (src x)) - ReachPad hy (signal (hm.trans hd) x)‖ ≤
          M * (2:ℝ)⁻¹ ^ (8*b) ∧
        ‖run c (ReachPad hx (src x)) - ReachPad hy (desired (hm.trans hd) x)‖ ≤
          3 * (M:ℝ) / Real.sqrt d := by sorry

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired (hm.trans hd)) (budget M b) (3*(M:ℝ)/Real.sqrt d) := by sorry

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
      Close (@src M) (desired (hm.trans hd)) c (Real.exp (-A*L)/2) := by sorry

end FourierSchur.InitCompiled

end
end

-- Query Narrow Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    evolve h k d l f x j = op k d (run (family k d) (l.map (scale (-h j)))) (f x j) := by sorry

theorem scaled_mem {a t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 0) (ha : a ∈ Set.Icc (-1:ℝ) 0) :
    -t*a ∈ Set.Icc (-1:ℝ) 0 := by sorry

theorem pair_end (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (i : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0)
    {f : X → J → U k d} (hf : OnBasis w f) :
    OnBasis w (evolve h k d (pair i a) f) := by sorry

theorem pair_ready (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (i : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0)
    {f : X → J → U k d} (hf : OnBasis w f) :
    Ready h (family k d) (domain w) (pair i a) f := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Zone
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

@[simp] theorem mem_arm (a : Fin (2*k)) : a ∈ arm e b ↔ (e a).1 = b := by sorry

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
    (wordEquiv (arm e b)).symm (x,z) (e.symm (b,i)) = z (inside e b i) := by sorry

theorem read_outside (x : Outside (arm e b) d) (z : Word (arm e b).card d) (i : Fin k) :
    (wordEquiv (arm e b)).symm (x,z) (e.symm (!b,i)) = other e b x i := by sorry

theorem read_pair (x : Outside (arm e b) d) (z : Word (arm e b).card d) :
    β k d (((wordEquiv (arm e b)).symm (x,z)) ∘ e.symm) =
      paired b (other e b x) (z ∘ inside e b) := by sorry

theorem arm_bound {v : V (2*k) d} (hv : Supported w (physical e v)) :
    Bound (arm e b) w v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Width Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ((sites u).orderIsoOfFin rfl (pos u i)).val = u i := by sorry

theorem read_sites {v : V m d} {F : Word r j → Word m d} (hb : Bound (sites u) D v)
    (a : Fin j ↪ Fin d) (h : ∀ z i, F z (u i) = a (z i))
    (hrest : ∀ z z' b, b ∉ sites u → F z b = F z' b) (z₀ : Word r j) :
    Width D ((vec r j).symm fun z => vec m d v (F z)) := by sorry

end FourierSchur.InteractionLayerWidth

end
end

-- Query Narrow Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    MixedConnection.block o A i j v ∈ localWord e B d w := by sorry

theorem block_reduces (ha : Solid o A) (hb : B = A ∨ Disjoint B A) (i j : Fin d) (w : ℕ) :
    Commute (MixedConnection.block o A i j) (localWord e B d w).starProjection := by sorry

open QueryCutLevel

def Safe (o : S → Bool) (B : Finset S) (z : Entry S d) : Prop :=
  ∀ A, (A = z.1.A ∨ A = z.1.B) → Solid o A ∧ (B = A ∨ Disjoint B A)

theorem safe_drive {z : Entry S d} (hz : Safe o B z) (h t : ℝ) (w : ℕ) :
    Commute (drive o h t z) (localWord e B d w).starProjection := by sorry

theorem safe_row {rs : Row S d} (hz : ∀ z ∈ rs, Safe o B z) (h t : ℝ) (w : ℕ) :
    Commute (rs.map (drive o h t)).sum (localWord e B d w).starProjection := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Decorate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Valid P X L p r A C y := by sorry

theorem controlled_rows (hL : 4 ≤ L) (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧ ∀ j, total ys j = T j := by sorry

theorem allowed_rows {xs : List I} {ys : List (Layer J k d w m)} {D : ℝ}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Allowed D (stage i)) :
    ∀ y ∈ ys, Allowed D y.s := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Segments Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    v ∈ s.T w := by sorry

theorem allowed_width (hw : k ≤ w) {ys : List (Layer J k d w m)}
    (ha : ∀ y ∈ ys, Allowed D y.s) (v : X → J → Full k d) :
    Width ys v := by sorry

end FourierSchur.QuerySegmentsWidth

end
end
