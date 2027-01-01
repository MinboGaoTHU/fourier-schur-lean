import Reference.Interactions.LayoutReady
import Reference.RowOperations.RowRecursionPathRead
import Reference.RowOperations.RowRecursionSplitLength
import Reference.QueryCircuits.QueryScanSort
import Reference.Interactions.PriceChecked
import Reference.Fourier.CosetCircuits
import Reference.Interactions.CommutatorIdentity
import Reference.CircuitPrimitives.CapacityInput
import Reference.SchurTransform.RefinementCircuit
import Reference.Interactions.QueryCapacity
import Reference.TensorPowers.ControlledTransform
import Reference.Hecke.InitialState
import Reference.MainResults.TransformDefinitions
import Reference.SchurTransform.TrimmingCircuit

-- Query Narrow Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem original {v : Full k d} (hv : Supported w v) : Both w v := by sorry

theorem complementary (e : Fin (2*k) ≃ Sites k) (b : Bool) :
    (arm e b)ᶜ = arm e (!b) := by sorry

theorem pair_both (b : Bool) {v : Full k d} :
    v ∈ image (source k) (pairSpace (arm (source k) b) d w) ↔ Both w v := by sorry

theorem guard_initial {v : Full k d} (hv : Both w v) {rows : List (List (Tile k d))}
    (hc : ∀ xs ∈ rows, Cuts xs) :
    Guard (source k) w rows v := by sorry

theorem pair_sector (b : Bool) {v : Full k d} (hv : Both w v) :
    ∃ u : Sector (pairSpace (arm (source k) b) d w),
      embed (source k) (pairSpace (arm (source k) b) d w) u = v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Segments Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem extra_eq (M : ℕ) : extra M = 6*M*Nat.clog 2 (4*M+1) := by sorry

theorem extra_bound (hL : threshold A 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L) :
    extra M ≤ M*L^4 := by sorry

theorem packed_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    payload d ≤ L^3 ∧ layerFee (2*M) d ≤ M*L^34 := by sorry

theorem merge (hL : 2 ≤ L) {a b i j : ℕ} (ha : a ≤ M*L^i) (hb : b ≤ M*L^j)
    (hi : i < t) (hj : j < t) : a+b ≤ M*L^t := by sorry

variable {J X : Type} [Fintype J]
    {P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n}
    {D : ℕ} {ys : Layers J k d w L r A}

theorem packed (hL : threshold (A+6) 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hf : f ≤ M*L^z) (ht : 34 < t) (hz : z < t)
    (hy : ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D (payload d) (layerFee (2*M) d + f) y) :
    Priced P X M D L r t A ys := by sorry

theorem bare (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (hf : f ≤ M*L^z) (ht : 4 < t) (hz : z < t)
    (hy : ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D 0 (f + extra M) y) :
    Priced P X M D L r t A ys := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Row Recursion Price Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    RowOK c (cutSizes xs) := by sorry

def Covers (D : ℕ) (s : Stage k d) (a : Finset ℕ) : Prop :=
  (∃ b H, s = turn b H ∧ a = {d}) ∨
  ∃ xs, s = cut D xs ∧ a = cutSizes xs

theorem stage_sizes {s : Stage k c.alphabet} (hd : 0 < c.alphabet) (h : Allowed D s) :
    ∃ a, Covers D s a ∧ RowOK c a := by sorry

def layerDegree (A : ℝ) (r : ℕ) := QuerySegmentsLayer.exponent 2 r (A+6) (1+1)

variable [Fintype J]

/-- The table for one query includes its complete sequence of layers, with
one size row for each pulse. Its length is independent of the branch. -/
theorem query_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (hd : 0 < c.alphabet) (ys : Layers J k c.alphabet w N r A)
    (h : WellFormed P X D N r A ys) :
    ∃ rows : Table, List.Forall₂ (fun y a => Covers D y.s a ∧ RowOK c a) ys rows ∧
      ∀ j : J, TableOK (N^(6+layerDegree A r)) c
        (ys.zipWith (fun y a => List.replicate (y.z j).length a) rows).flatten := by sorry

/-- Validity fixes the generator pattern and hence the requested size
table across all coherent time branches. -/
theorem same_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (ys : Layers J k c.alphabet w N r A) (h : WellFormed P X D N r A ys)
    (rows : Table) (i j : J) :
    ys.zipWith (fun y a => List.replicate (y.z i).length a) rows =
      ys.zipWith (fun y a => List.replicate (y.z j).length a) rows := by sorry

theorem script_table (P : PiLp 2 (fun _ : J => Full k c.alphabet) →ₗᵢ[ℂ] Model.Space n)
    (hd : 0 < c.alphabet) (l : List Query) (hl : l.length ≤ N^3)
    (ys : Query → Layers J k c.alphabet w N r A)
    (h : ∀ q ∈ l, WellFormed P X D N r A (ys q)) :
    ∃ rows : Query → Table,
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers D y.s a ∧ RowOK c a) (ys q) (rows q)) ∧
      ∀ j : J, TableOK (N^(3+(6+layerDegree A r))) c
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten) := by sorry

end FourierSchur.RowRecursionPrice

end
end

-- Interaction Layer Evolve Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    exp C (P v) = P (exp B v) := by sorry

variable {S : Type} [Fintype S] [DecidableEq S] {n d j : ℕ} {c : Chart S n d j}
  {o : S → Bool} {A B : Finset S} {L R : Finset (Fin n)} {a b : Bool}

theorem read_evolution (hL : c.Side A L) (hR : c.Side B R)
    (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    {I : Finset (Fin d)} (hI : univ.map c.alphabet = I) (D t : ℝ) (v : Sector S d) :
    c.slice (evolution (coupling o A B I) D t v) =
      evolution (interaction j L R (a ^^ b)) D (if a ^^ b then -t else t) (c.slice v) := by sorry

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Evolve Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Commute (H o p i) (H o p l) := by sorry

theorem run_union (h : Pulse p) (D t : ℝ) {U V : Finset ι} (hu : Disjoint U V) :
    run o p D t (U ∪ V) = run o p D t U * run o p D t V := by sorry

theorem run_insert (h : Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = evolution (H o p i) D t * run o p D t U := by sorry

theorem run_empty (D t : ℝ) :
    run o p D t ∅ = 1 := by sorry

theorem vacant {i : ι} (x : S → Fin d) (h : ∀ s ∈ (p i).A, x s ∉ (p i).I) (v : Sector S d) :
    H o p i v x = 0 := by sorry

theorem omit_vacant [Fintype ι] (h : Pulse p) (D t : ℝ) (U : Finset ι)
    (x : S → Fin d) (he : ∀ i ∉ U, ∀ s ∈ (p i).A, x s ∉ (p i).I) (v : Sector S d) :
    run o p D t univ v x = run o p D t U v x := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Growth Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      run c (ReachPad hi (intermediate z)) = ReachPad ho (SmallYoung.input (branch z)) := by sorry

def room (k L : ℕ) := max (width (Input k)+labelSpace k L) (mapRoom k)
def cost (k L : ℕ) := labelCost k L + mapCost k

theorem fits {L : ℕ} (hn : room k L ≤ n) :
    width (Label k) ≤ n ∧ width (Input k) ≤ n ∧ width (Label (k+1)) ≤ n := by sorry

theorem circuit (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) (hn : room k L ≤ n)
    (hi : width (Label k) ≤ n) (ho : width (Label (k+1)) ≤ n) :
    ∃ c : Circuit n, c.length ≤ cost k L ∧ ∀ z : FourierLabel k → ℂ,
      ‖run c (ReachPad hi (SmallYoung.input z)) -
        ReachPad ho (SmallYoung.input (branch z))‖ ≤ loss k L * ‖SmallYoung.input z‖ := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Growth Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem slot_width (k : ℕ) : width (Slot k) ≤ digits k := by sorry

theorem cell_width (k : ℕ) : width (CellPos k) = digits k + digits k := by sorry

theorem cell_store (k : ℕ) : width (CellPos k) ≤ 2 * storeSize k := by sorry

theorem path_width (k : ℕ) : width (Path k) = k * (bits k + bits k) := by sorry

theorem path_store (k : ℕ) : width (Path k) ≤ 2 * storeSize k := by sorry

theorem pair_width (k : ℕ) :
    width (Label k) ≤ 4*storeSize k ∧ width (Label (k+1)) ≤ 4*storeSize k := by sorry

theorem io_width (k : ℕ) :
    width (Input k) ≤ 5*storeSize k ∧ width (Middle k) ≤ 6*storeSize k := by sorry

theorem path_prices (k : ℕ) :
    attachPrice k ≤ 4*storeSize k ∧ cutPrice k ≤ 32*storeSize k := by sorry

theorem slot_prices (k : ℕ) :
    fetchPrice k ≤ 30*storeSize k ∧ locatePrice k ≤ 30*storeSize k := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Uniform Drop TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stream p (pull t n j hj) (pullTape T t j p) := by sorry

theorem pull_fast (T : FourierTables) :
    Fast (fun q : ℕ × Ix × Ix => pullTape T q.1 q.2.1.val q.2.2.val) := by sorry

theorem binary_k {w : ℕ → ℕ} (C : ∀ k, Circuit (w k)) :
    Writes (charge parameters C) (query parameters) (fun q => code q.1) := by sorry

theorem unary_budget {w : ℕ → ℕ} (C : ∀ k, Circuit (w k)) {f : ℕ → ℕ} (hf : Fast f)
    (h : ∀ k, f k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (Ix.mk (f q.1))) := by sorry

theorem uniform_shift {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) (ht : ∀ k, 0 < a k) :
    Uniform parameters (fun k => a k+b k) (fun k => shift (a k) (b k)) := by sorry

theorem registers_fast : Fast registers := by sorry

theorem after_fast : Fast after := by sorry

theorem uniform_drop : Uniform parameters wires drop := by sorry

theorem uniform_drop_inverse : Uniform parameters wires (fun k => dagger (drop k)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Boundary Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ x z, run D (branches x z) = branches (run c x) z := by sorry

theorem branch_error (x y z : Space N) : ‖branches x z - branches y z‖ = ‖x-y‖ := by sorry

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
    Controlled x y (22*g) δ := by sorry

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
        (δ + Real.exp (-(A*L))) := by sorry

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Child Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fits (q : Inputs M c v) : q.1.val ≤ cap M c v := by sorry

/-- Repack both output words coherently, including all padding and the
two encoded lengths. The source and target capacities may coincide. -/
theorem repack_columns (M v : ℕ) (hc : 1 ≤ c) (t : ℝ)
    (hn : ∀ q : Inputs M c v, q.1.val ≤ N) :
    Move (column (M:=M) (v:=v) hc t) (fun q => column hc t (fit q (hn q)))
      (price M N c) 0 := by sorry

theorem restore (M v : ℕ) (hc : 1 ≤ c) :
    Move (fun q : Inputs M c v => RectEncoder.output hc (resize q (fits q)))
      (fun q => RectEncoder.output hc (label q)) (price M (cap M c v) c) 0 := by sorry

theorem insert_child (hc : 1 ≤ c) (he : Encoder M c v hc g δ) (ht : Change M c v hc t G ε) :
    Move (fun q : Inputs M c v => ket (RectEncoder.input (resize q (fits q))))
      (column hc t) (g + price M (cap M c v) c + G) (δ+ε) := by sorry

/-- The index into the recursive call need not determine either mask.
The tagged Move is valid simultaneously for all spectator data. -/
theorem masked (hc : 1 ≤ c) (hδ : 0 ≤ δ+ε)
    (he : Encoder M c v hc g δ) (ht : Change M c v hc t G ε) :
    Move (input (M:=M) (r:=r) (c:=c) (v:=v)) (output hc t)
      (g + price M (cap M c v) c + G) (δ+ε) := by sorry

theorem superpose (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    Move (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (encoded hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) := by sorry

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Resize Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Encoder M u w hu g δ ↔ Encoder m u w hu g δ := by sorry

theorem supplied_cap (hm : M = min m (s*w)) (p : Input L M u s w) :
    child L M u s w = min m (rows L u s * width M u w) := by sorry

theorem supplied (hm : M = min m (s*w)) (p : Input L M u s w)
    {hp : 1 ≤ rows L u s} :
    Encoder M (rows L u s) (width M u w) hp g δ ↔
    Encoder m (rows L u s) (width M u w) hp g δ := by sorry

theorem supply (hm : M = min m (s*w)) (p : Input L M u s w)
    {hp : 1 ≤ rows L u s}
    (hx : Encoder m (rows L u s) (width M u w) hp g δ) :
    ∀ hp' : 1 ≤ rows L u s, Encoder M (rows L u s) (width M u w) hp' g δ := by sorry

end FourierSchur.RecursionNodeResize

end
end

-- Row Recursion Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (decoded (M:=M) (r:=r) (d:=d)) packed (packPrice M) := by sorry

theorem unpack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (packed (M:=M) (r:=r) (d:=d)) decoded (openPrice M) := by sorry

theorem bill (hm : 0 < M) (hn : r+d ≤ 2*M) :
    192 * (packPrice M + openPrice M) +
      3 * (8 * Nat.clog 2 (M+1) + 16 * (M*size M)) ≤ 2 * fee M := by sorry

theorem merge (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun y : Outputs M r d =>
      ket (join (code (tag y)) (code (paths M y.2.2))))
      (fun y => ket (code (residual M y.2))) (2 * fee M) := by sorry

open AppendInsert (Stage Bus)
open RowRecursion (lowerClock)

def stageIn (i : Stage M r d) :=
  ((lowerClock i.1,tag i.2),paths M i.2.2.2)

def stageOut (i : Stage M r d) :=
  (lowerClock i.1,residual M i.2.2)

theorem stage_pack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (stageIn (M:=M) (r:=r) (d:=d)) stageOut (packPrice M) := by sorry

theorem stage_unpack (hm : 0 < M) (hn : r+d ≤ 2*M) :
    From (stageOut (M:=M) (r:=r) (d:=d)) stageIn (openPrice M) := by sorry

/-- This input layout keeps the full clock and sparse paths in front
of the upper clock and two masks. The output retains the full clock. -/
theorem stage (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Stage M r d =>
      ket (join (code (lowerClock i.1,tag i.2)) (code (paths M i.2.2.2))))
      (fun i => ket (code (lowerClock i.1,residual M i.2.2))) (2 * fee M) := by sorry

end FourierSchur.RowRecursionMerge

end
end

-- Row Recursion State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Function.Injective (wires (M:=M) (d:=d) (by omega)) := by sorry

theorem branch_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (f : Upper M r d → Bool) :
    Function.Injective (fun i => branchBits (d:=d) (by omega) i (f i)) := by sorry

def liftWords {I : Type} [Fintype I] (e : I → Bits n) (ψ : Words I) : Space n :=
  ∑ i, ψ i • ket (e i)

theorem lift_distance {I : Type} [Fintype I] (e : I → Bits n)
    (he : Function.Injective e) (ψ φ : Words I) :
    ‖liftWords e ψ - liftWords e φ‖ = ‖ψ - φ‖ := by sorry

theorem flag_reach (M r b : ℕ) (hd : 1 ≤ d) :
    Reach (liftWords (rawBits (M:=M) (r:=r) hd))
      (liftWords (flagBits hd b)) (price M (CosetCode.n M d)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Write
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) registers (scanFee M) := by sorry

theorem write_row (hN : N ≤ M) (hc : d ≤ 2*M) (b : Bool) (j : Fin N) :
    From (registers (M:=M) (N:=N) (d:=d) (v:=v))
      (fun i => field i j (rowIndex b)) (unitPrice M) := by sorry

theorem write_col (hN : N ≤ M) (hc : d ≤ 2*M) (b : Bool) (j : Fin N) :
    From (registers (M:=M) (N:=N) (d:=d) (v:=v))
      (fun i => field i j (colIndex b)) (unitPrice M) := by sorry

def writeFee (M N : ℕ) := scanFee M + (N*4+1)*(castCost N + unitPrice M)

theorem rebuild (hN : N ≤ M) (hc : d ≤ 2*M) :
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) frame (writeFee M N) := by sorry

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds needed for comparing a binary register against a scaled cell
amplitude. They hold before the final rounding step. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory DiscreteGaussianArithmetic
open scoped Real

theorem prefactor_fourth (c : ℕ) :
    prefactor c ^ 4 = 2 / (2:ℝ)^(2*c) := by sorry

theorem truncated_le (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    ‖truncated c q x‖ ≤ (3/2) / √(√π) := by sorry

theorem shape_bound (c : ℕ) (hc : 2 ≤ c) (t : ℤ) (ht : Within c t) :
    |(shape c (theta c)).eval (t:ℝ)| ≤ 3/2 := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem piece_cont (c : ℕ) (t : ℤ) : Continuous (piece c t) := by sorry

theorem piece_integral (c : ℕ) (t : ℤ) :
    (√(spacing (2^(2*c))):ℂ)⁻¹ *
      (∫ x in cell (spacing (2^(2*c))) t, piece c t x) =
      ((prefactor c * coefficient c t : ℝ):ℂ) := by sorry

theorem pointwise (c : ℕ) (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) :
    ‖gaussian x - piece c t x‖^2 ≤ majorant (c+4) gaussian reference x := by sorry

theorem cell_error (c : ℕ) (hc : 2 ≤ c) (t : ℤ) :
    ‖encode (spacing (2^(2*c))) gaussian t -
      ((prefactor c * coefficient c t:ℝ):ℂ)‖^2 ≤
      ∫ x in cell (spacing (2^(2*c))) t, majorant (c+4) gaussian reference x := by sorry

theorem global_error (c : ℕ) (hc : 2 ≤ c) :
    ‖vector c - signedState (2*c)‖ ≤ tolerance (c+4) := by sorry

theorem padded_error (c a : ℕ) (hc : 2 ≤ c) :
    ‖clean (2*c) a (vector c) - clean (2*c) a (signedState (2*c))‖ ≤ tolerance (c+4) := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Half Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ket (InitMasks.enc M d hd (HalfFrames.plain z)) := by sorry

theorem unpack (hm : 2 ≤ M) (hd : 2 ≤ d) (hr : r ≤ d) (hb : d+M ≤ 2^b) :
    Reach (fun x : Domain M r v => prepared hd hr x)
      (state hd hr 1) (200000*M*(b+1)) := by sorry

theorem shrink_exact (hm : 2 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j) (h : j ≤ d)
    (hb : d+M ≤ 2^b) (t : ℝ) :
    Reach (fun x : Domain M r v => wide hj hr h t x)
      (state hj hr t) (200000*M*(b+1)) := by sorry

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Keeps w W := by sorry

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
          Ws.reverse.prod = ls.flatten.reverse.prod := by sorry

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Price Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    QuerySegmentsBank.Layout p M d D 0 (f + extra M) x y := by sorry

theorem Plan.free (h : Reach x y f) : Plan p M d D f x y := by sorry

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
    Wired P X p M D 0 (f + extra M) y := by sorry

theorem session {ys : Layers J k d w L r A}
    (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (ht : 4 < t) (hz : z < t)
    (h : ∀ y ∈ ys, Active P X (callBits L (A+6) 1 r) M D (M*L^z) y) :
    Priced P X M D L r t A ys := by sorry

theorem zero_time (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (X : Type) {ys : Layers J k d w L r A}
    (hL : threshold (A+6) 1 r ≤ L) (hm : (M:ℝ) ≤ Real.exp L)
    (ht : 4 < t) (h : ∀ y ∈ ys, ∀ j : J, ∀ a ∈ y.z j, val a.2 = 0) :
    Priced P X M D L r t A ys := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Interaction Layer Evolve Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    a ∈ left (control z i K t neg) ↔ a ∈ active z i K ∧ (lane K a).1 = false := by sorry

theorem right_iff (t : ElementaryFixed.W p) (neg : Bool) (a : Fin (K+K)) :
    a ∈ right (control z i K t neg) ↔ a ∈ active z i K ∧ (lane K a).1 = true := by sorry

def address (a : ↥(active z i K)) :=
  nth z i (lane K a.val).1 (lane K a.val).2.val (mem_filter.mp a.property).2

theorem address_spec (a : ↥(active z i K)) :
    (z (address z i a)).1 = (z i).1 ∧ (z (address z i a)).2 = (lane K a.val).1 ∧
      QueryScan.pos z (address z i a) = (lane K a.val).2.val := by sorry

theorem address_injective : Function.Injective (address (K:=K) z i) := by sorry

def axis (e : Fin (2*M) ≃ S) (K : ℕ) : ↥(active z i K) ↪ S :=
  ⟨fun a => e (address z i a),e.injective.comp (address_injective z i)⟩

theorem covered (h : len z i ≤ K) (s : Fin (2*M)) (hs : (z s).1 = (z i).1) :
    ∃ a : ↥(active z i K), address z i a = s := by sorry

def chart (e : Fin (2*M) ≃ S) (K : ℕ) (α : Fin j ↪ Fin d) (x : S → Fin d) (u : Fin j) :
    Chart S (K+K) d j :=
  ⟨active z i K,axis z i e K,α,x,u⟩

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ y, NormedSpace.exp C (P v) = P y := by sorry

theorem keep (T : Submodule ℂ (V k d)) (H : Module.End ℂ (V k d))
    (h : Preserves T H) (D t : ℝ) (u : QueryFlow.Sector T) :
    ∃ u' : QueryFlow.Sector T, evolution (QueryFlow.global e H) D t (embed e T u) =
      embed e T u' := by sorry

def zoneSpace (e : Fin k ≃ S) (Z : Finset S) (d w : ℕ) :=
  pairSpace (Z.map e.symm.toEmbedding) d w

theorem preserve_zone {P Q Z : Finset S} {o : S → Bool}
    (hd : Disjoint P Q) (he : P ∪ Q ⊆ Z) (ho : ∀ i ∈ Z, ∀ l ∈ Z, o i = o l)
    (D t : ℝ) (u : QueryFlow.Sector (zoneSpace e Z d w)) :
    ∃ u' : QueryFlow.Sector (zoneSpace e Z d w),
      evolution (coupling o P Q univ) D t (embed e _ u) = embed e _ u' := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Growth Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
       ReachPad (Nat.add_le_add_left g t) (store r y)‖ ≤ δ * ‖store r x‖ := by sorry

theorem controlled (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) (hn : room k L ≤ n)
    (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n) :
    ∃ b : Circuit (registers k+n), b.length ≤ cost k L ∧ ∀ x : Vec (k+1),
      ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ loss k L * ‖x‖ := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Growth Map Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    tableSpace k ≤ 12000000000*storeSize k ∧ tableCost k ≤ 5000000000000*opSize k := by sorry

theorem via_bounds {B C : Type} [Encoding B] [Encoding C] {H : ℕ}
    (hb : width B ≤ 2*storeSize k) (hc : width C ≤ 2*storeSize k)
    (hd : H ≤ 30*storeSize k) :
    viaSpace k B H ≤ 13000000000*storeSize k ∧
      viaCost k B C H ≤ 11000000000000*opSize k := by sorry

theorem address_store (k : ℕ) : width (Slot k) ≤ 2 * storeSize k := by sorry

theorem combine {s o a b c d p q u v y z : ℕ}
    (h : s ≤ o) (ha : a ≤ 4*s) (hb : b ≤ 4*s)
    (hc : c ≤ 5*s) (hd : d ≤ 6*s) (hp : p ≤ 4*s) (hq : q ≤ 32*s)
    (hu : u ≤ 13000000000*s) (hv : v ≤ 11000000000000*o)
    (hy : y ≤ 13000000000*s) (hz : z ≤ 11000000000000*o) :
    c+b+max (d+(max 0 u+16*(p+p))) (d+(16*(q+q)+max 0 y)) ≤ 14000000000*s ∧
    2*(a+v)+(192*(p+p)+b)+(c+b)+(2*(192*(q+q)+d)+(a+z)) ≤ 60000000000000*o := by sorry

theorem map_bounds (k : ℕ) :
    mapRoom k ≤ 14000000000*storeSize k ∧ mapCost k ≤ 60000000000000*opSize k := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Uniform Carry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Writes (charge parameters C) (query parameters) (fun q => code (w q.1)) := by sorry

theorem carry_uniform (hC : Uniform parameters w C) (ha : Fast a) :
    Uniform parameters (fun k => a k + w k) (fun k => SchurControl.carry (a k) (C k)) := by sorry

def widenLayout (h : n ≤ N) : Layout N n (N-n) :=
  (flat n (N-n)).trans (finCongr (Nat.add_sub_of_le h))

def widen (h : n ≤ N) (c : Circuit n) : Circuit N := place (widenLayout h) c

theorem widen_length (h : n ≤ N) (c : Circuit n) : (widen h c).length = c.length := by sorry

theorem widen_run (h : n ≤ N) (c : Circuit n) (v : Space n) :
    run (widen h c) (ReachPad h v) = ReachPad h (run c v) := by sorry

theorem widen_uniform (hC : Uniform parameters w C) (hu : Fast u) (h : ∀ i, w i ≤ u i) :
    Uniform parameters u (fun i => widen (h i) (C i)) := by sorry

theorem full_drop (hu : Fast u) (h : ∀ k, SmallCycleControl.wires k ≤ u k) :
    Uniform parameters u (fun k => widen (h k) (drop k)) ∧
    Uniform parameters u (fun k => dagger (widen (h k) (drop k))) ∧
    ∀ k, (widen (h k) (drop k)).length = after k ∧
      ∀ x : Vec (k+1), run (widen (h k) (drop k)) (ReachPad (h k) (goal k x)) =
        ReachPad ((Nat.le_add_left _ _).trans (h k)) (fourier (k+1) x) := by sorry

theorem carry_erase :
    Uniform parameters (fun k => SmallCycleControl.registers (k+1)+SmallCycleControl.wires k)
      (fun k => SchurControl.carry (SmallCycleControl.registers (k+1)) (erase k)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Length State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Function.Injective (addresses (M:=M) (d:=d) (by omega)) := by sorry

def load (hd : 1 ≤ d) (z : Amps M d) : Space (A M d+A M d) :=
  ∑ j : Block M d, z j.1 j.2 • ket (addresses hd j)

theorem load_sq (hd : 2 ≤ d) (z : Amps M d) :
    ‖load (by omega) z‖^2 = ∑ k, ∑ j, ‖z k j‖^2 := by sorry

theorem load_dist (hd : 2 ≤ d) (x y : Amps M d) :
    ‖load (by omega) x - load (by omega) y‖^2 =
      ∑ k, ∑ j, ‖x k j - y k j‖^2 := by sorry

def extend (x : Inputs M d w → ℂ) : Coeff M d :=
  fun k p => if h : Tableaux.width p.1.val ≤ w then x ⟨k,p,h⟩ else 0

theorem extend_sq (x : Inputs M d w → ℂ) :
    ∑ k, ∑ p, ‖extend x k p‖^2 = ∑ q, ‖x q‖^2 := by sorry

def encoded (t : ℝ) (x : Coeff M d) : Amps M d :=
  fun k => encode k.val d t *ᵥ x k

theorem encoded_sq (ht : 0 < t) (x : Coeff M d) :
    ∑ k, ∑ u, ‖encoded t x k u‖^2 = ∑ k, ∑ p, ‖x k p‖^2 := by sorry

theorem collection {n : ℕ} (x : Inputs M d w → ℂ) (k : Fin (M+1))
    (B : Matrix (Pair k.val d) (Labels k.val d) ℂ) (z : Pair k.val d → Space n) :
    ∑ q : Input k.val d w, x ⟨k,q⟩ • (∑ u, ∑ v, B (u,v) q.val • z (u,v)) =
      ∑ j, (B *ᵥ extend x k) j • z j := by sorry

theorem column_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • column hd t q = load hd (encoded t (extend x)) := by sorry

theorem column_norm (hd : 2 ≤ d) (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • column (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ j, blockDiagonal' B j ⟨i,z⟩ • e j = ∑ u, B i u z • e ⟨i,u⟩ := by sorry

abbrev Live (M r d v : ℕ) := {i : Stage M r d // preWidth i ≤ v}

def res (i : Live M r d v) : Inputs M d v :=
  ⟨⟨i.val.2.2.1.1.val,lt_of_le_of_lt
    (Nat.le_of_lt_succ i.val.2.2.1.1.isLt) i.val.2.1.isLt⟩,i.val.2.2.2,i.property⟩

def tag (i : Live M r d v) : Bits (width (TagReg M)) :=
  code ((lowerClock i.val.1,i.val.2.1,RowRecursionSplit.marks M d i.val.2.2.1.2.1,
    RowRecursionSplit.marks M d i.val.2.2.1.2.2) : TagReg M)

theorem live_column (hd : 1 ≤ d) (i : Live M r d v) :
    ∑ j, upperEncoder M r d t j i.val • ket (rawBits hd j) =
      front (tag i) (column hd t (res i)) := by sorry

def packed (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (rawBits hd) (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem unpack (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    packed hd t v ψ = ∑ i : Live M r d v,
      preGood M w r d h v t ψ i.val • front (tag i) (column hd t (res i)) := by sorry

def decoded (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val • ket (NandCompiler.join (tag i) (path (res i)))

theorem projected (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (hc : Move (column hd t) (fun q : Inputs M d v => ket (path q)) g δ) :
    Move (packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v)
      (decoded t v) g δ := by sorry

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Split Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (pairSource hd i) = mergedBits (by omega) i := by sorry

theorem pair_target_code (hd : 2 ≤ d) (i : Upper M r d) :
    code (pairTarget hd i) = rawBits (d:=d) (by omega) i := by sorry

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
include hd hn in
theorem pair_forward :
    From (pairSource (M:=M) (r:=r) hd) (pairTarget hd) (forwardPrice M + forwardPrice M) := by sorry

include hd hn in
theorem pair_backward :
    From (pairTarget (M:=M) (r:=r) hd) (pairSource hd) (inversePrice M + inversePrice M) := by sorry

include hd hn in
theorem split_pair :
    Reach (fun i : Upper M r d => ket (mergedBits (by omega) i))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (2 * fee M) := by sorry

include hd hn in
theorem split_superposition :
    Reach (liftWords (mergedBits (M:=M) (r:=r) (d:=d) (by omega)))
      (liftWords (rawBits (d:=d) (by omega))) (2 * fee M) := by sorry

end FourierSchur.RowRecursionSplit

end
end

-- Row Recursion Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖liftWords e ψ‖ = ‖ψ‖ := by sorry

theorem flag_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (b : ℕ) :
    Function.Injective (flagBits (M:=M) (r:=r) (d:=d) (by omega) b) := by sorry

theorem pass_on_good (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    let z := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    liftWords (flagBits hd (d*v)) z =
      liftWords (fun i => branchBits hd i false) z := by sorry

/-- Select exactly the flagged coefficients, including the equality edge. -/
theorem spill_eq (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) (i : Upper M r d) :
    spill M r d h w v t ψ i =
      if overflow (d*v) (lengthField i) (lengthField i) then
        act (upperWords M w r d h t) ψ i else 0 := by sorry

def input (hd : 1 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (rawBits hd) (act (upperWords M w r d h t) ψ)

def tested (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (flagBits hd (d*v)) (act (upperWords M w r d h t) ψ)

def ideal (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (fun i => branchBits hd i false)
    (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem exact_test (hd : 1 ≤ d) (hm : 1 ≤ M) (hdm : d ≤ 2*M) (r h w v : ℕ) (t : ℝ) :
    Reach (input (M:=M) (r:=r) (h:=h) (w:=w) hd t) (tested hd t v)
      (5000 * M * (Nat.clog 2 (M+1) + 1)) := by sorry

theorem tested_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖tested hd t v ψ - ideal hd t v ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

theorem bypass_norm (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let v := cutoff M (r+2*Δ) w
    ‖liftWords (flagBits (d:=2*Δ) (by omega) (2*Δ*v))
       (spill M r (2*Δ) h w v (parameter L Δ) ψ)‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (frame i) = RectEncoder.input (AppendPort.resize i.val i.property) := by sorry

theorem pack (v : ℕ) (_hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M) :
    Reach (fun i : Item M N d v => ket (RectEncoder.input (AppendPort.resize i.val i.property)))
      (fun i => ket (code (paths M i.val.2.val))) (fee M N d) := by sorry

theorem pack_clock (v : ℕ) (_hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M) :
    Reach (fun i : Item M N d v => ket (RectEncoder.input (AppendPort.resize i.val i.property)))
      (fun i => ket (code (i.val.1,paths M i.val.2.val))) (clockFee M N d) := by sorry

/-- The unchanged high registers may include all clocks, both masks and
the lower paths, or just the post-insertion mask register. -/
theorem tagged (hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M)
    (q : X → Inputs M d v) (h : ∀ i, (q i).1.val ≤ N) (z : X → Bits a) :
    Reach (fun i => ket (join (z i) (RectEncoder.input (AppendPort.resize (q i) (h i)))))
      (fun i => ket (join (z i) (code (paths M (q i).2.val)))) (fee M N d) := by sorry

theorem unpack (hd : 2 ≤ d) (hc : d ≤ 2*M) (hN : N ≤ M)
    (q : X → Inputs M d v) (h : ∀ i, (q i).1.val ≤ N) (z : X → Bits a) :
    Reach (fun i => ket (join (z i) (code (paths M (q i).2.val))))
      (fun i => ket (join (z i) (RectEncoder.input (AppendPort.resize (q i) (h i)))))
      (fee M N d) := by sorry

end FourierSchur.RowRecursionPath

end
end

-- Half Physical Loss
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    load u x - load u y = load u (x-y) := by sorry

theorem loss_norm (hj : 2 ≤ j) (hb : 1 ≤ B) (hr : r + Encoding.up r B ≤ j)
    (hl : 0 < L) (x : Domain M r v) :
    ‖state (show 2 ≤ 2*j by omega) (show r ≤ 2*j by omega) (parameter B j L) x -
      wide hj (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter B j L) x‖ ≤
      Real.sqrt (2 * (M * Real.exp (-2*Real.pi*L^2))) := by sorry

theorem shrink_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        state (show 2 ≤ 2*j by omega) (show r ≤ 2*j by omega) (parameter B j L) x)
      (state hj (show r ≤ j by omega) (parameter B j L)) (200000*M*(b+1))
      (Real.exp (-A*L)) := by sorry

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Width (ys++zs) v := by sorry

theorem cuts (hs : List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows ys)
    (hc : ∀ xs ∈ rows, Cuts xs) (hl : Later rows)
    (hv : ∀ x j, Guard (source k) w rows (v x j)) :
    Width ys v := by sorry

theorem chain (ht : List.Forall₂ (BuiltOn id (fun _ => Keeps w)) ss ys)
    (ha : ∀ s ∈ ss, IsTurn s)
    (hs : List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows zs)
    (hc : ∀ xs ∈ rows, Cuts xs) (hl : Later rows)
    (hv : ∀ x j, Supported w (v x j)) :
    Width (ys++zs) v := by sorry

end FourierSchur.QueryNarrow

end
end
