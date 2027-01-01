import Reference.RowOperations.RowCutBound
import Reference.Hecke.PhaseCorrection
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.WidthSubset
import Reference.Encodings.RectCreateRoute
import Reference.Encodings.RectCorner
import Reference.SchurTransform.MultisetShuffles
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.SchurTransform.Padding
import Reference.Interactions.QueryCapacity
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Interactions.AlphabetTransport
import Reference.RowOperations.LastRow
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Interactions.ApproximateDesigns
import Reference.SchurTransform.RefinementCircuit
import Reference.RowOperations.RowsRealize
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.CapacityInput
import Reference.QueryCircuits.QueryKeyCost
import Reference.Hecke.InitialState

-- Row Recursion Split Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The residual length is recovered from the positive compact digits.
No promise on the relation between the two tableau clocks is used. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute AlphabetMask BitCircuit RoutingCircuit LabelRankBits
variable {M r d k m : ℕ}

def readPrice (M : ℕ) := 2 + M*(4*size M+7+2+Nat.clog 2 (M+1)*3)

theorem read_length {X : Type} {x : X → Reg M} {l : X → Fin (M+1)}
    (h : ∀ z i, (0 < x z i) ↔ i.val < (l z).val) :
    From x l (readPrice M) := by sorry

abbrev Input (M r d : ℕ) := Σ k : Fin (M+1), Packed k.val r d
variable (z : Input M r d)

def first (z : Input M r d) := merge (low r d) z.2

def original (z : Input M r d) := whole M z.2.2.1 z.2.2.2

def retained (z : Input M r d) := marks M d z.2.2.1

def small (z : Input M r d) := compact M z.2.2.2

def residualLength (z : Input M r d) : Fin (M+1) :=
  ⟨z.2.1.val,by have := z.2.1.isLt; omega⟩

theorem small_pos (hd : d ≤ 2*M) (j : Fin M) :
    0 < small z j ↔ j.val < (residualLength z).val := by sorry

theorem assemble (hM : 0 < M) (hd : r+d ≤ 2*M) :
    From (fun z : Input M r d => (small z,retained z)) original (charge M) := by sorry

theorem separate (hM : 0 < M) (hd : r+d ≤ 2*M) :
    From (original (M:=M) (r:=r) (d:=d))
      (fun z => (retained z,(residualLength z,small z)))
        (charge M + ((charge M + readPrice M) + charge M)) := by sorry

end FourierSchur.RowRecursionSplit

end
end

-- Init Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Linear capacity times a polynomial in the register width -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InitBill
open BitCircuit InitLayout InitPacking InitUniform InitArray
open InitSuffix (Rows)
open GateBounds (bits)
open Tableaux (Word)
open FisherParallel (Raw)

variable {M d b : ℕ}

def base (M b : ℕ) := M*(b+1)

theorem bits_le (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    bits (d+M) ≤ b ∧ w d ≤ b ∧ bits (M+1) ≤ b ∧ bits M ≤ b ∧ m b ≤ 16*b+1 := by sorry

theorem list_width (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Data M) ≤ 3 * base M b := by sorry

theorem times {c x : ℕ} (M : ℕ) (h : x ≤ c*(b+1)) :
    M*x ≤ c*base M b := by sorry

theorem carrier (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Carrier M d b) ≤ 24 * base M b := by sorry

theorem values (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    width (Values M d) ≤ 4 * base M b := by sorry

theorem array (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitArray.cost M d b ≤ 5000 * base M b := by sorry

theorem row_width {e : ℕ} (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b)
    (he : bits e ≤ b) :
    width (Rows M e) ≤ 4 * base M b := by sorry

theorem suffix (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitSuffix.cost M d ≤ 5000 * base M b := by sorry

theorem words (M d : ℕ) :
    width (Output M d) = width (Data M) + 2*(M*bits (d+M)) + 1 := by sorry

theorem cost_sort (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    CosetCode.sortCost M (d+M) ≤ 2000000 * M * (b+1)^3 := by sorry

theorem raise (M b : ℕ) : base M b ≤ M * (b+1)^3 := by sorry

theorem scatter (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    InitScatter.cost M d ≤ 10^11 * M * (b+1)^3 := by sorry

end FourierSchur.InitBill

end
end

-- Tensor Call Hamiltonian
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 8.1. Retained dyadic Hamiltonians and the physical tensor target -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TensorCall
open Model BitCircuit
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open SchurFront (variableSource)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {l a p d : ℕ} {B δ : ℝ}

/-- Arbitrary joint amplitudes for the matrix, length and word.
Only supported matrices are required to satisfy the Hamiltonian promise. -/
abbrev Input (l a p d : ℕ) :=
  {x : Block a p → Raw l a //
    (∑ h, ∑ k, ∑ y, ‖x h k y‖^2 = 1) ∧
    ∀ h, x h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1}

def exactInput (ha : 2 ≤ a) (x : Input l a p d) := physical ha code x.val

def exactOutput (ha : 2 ≤ a) (x : Input l a p d) :=
  physical ha code (transform (target d) x.val)

def states [NeZero a] (x : Input l a p d) :
    Joint l a (Block a p) (ShearGates.Hamiltonian d) where
  U := target d
  x := x.val
  norm := x.property.1
  promise h hh := ⟨(x.property.2 h hh).1,(x.property.2 h hh).2,rfl⟩
  unitary h hh := promised_unitary (d:=d) (h:=h)
    ⟨(x.property.2 h hh).1,(x.property.2 h hh).2,rfl⟩

theorem exact_norm (ha : 2 ≤ a) (x : Input l a p d) :
    ‖exactInput ha x‖ = 1 ∧ ‖exactOutput ha x‖ = 1 := by sorry

theorem hamiltonian (ha : 2 ≤ a)
    (h : RoutedBoth
      (fun w : Sample l a p d => controlled code (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled code (variableSource ha ∘ w.dst) w.weight) B δ) :
    RoutedBoth (fun x : Input l a p d => exactInput ha x)
      (fun x => exactOutput ha x) B δ := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Call State Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Figure 4. The occupation register with and without an external control -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler BitCircuit Control
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorAction (compress active)
open SchurFront (VariableInput)
open scoped Classical ShearGatesPhysical

variable {l a p d : ℕ} [NeZero l] {B C δ ε : ℝ}

def counts (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ u : ↥(cutoff a l),
    compress (fits t.val) (active ha t) (block x t.val) u •
      ket (join (code (header t.val)) (code (TensorShear.label u)))

theorem encode_state (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a) :
    TensorShear.encode (state ha μ x) = controlled code (counts ha ∘ x) μ := by sorry

theorem middle (d p : ℕ) (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : Routed (encoded (l:=l) ha) (counts ha) B δ)
    (mid : RoutedBoth
      (fun w : Sample l a p d => TensorShear.encode (state ha w.weight w.src))
      (fun w => TensorShear.encode (state ha w.weight w.dst)) C ε) :
    Routed
      (fun w : Sample l a p d => controlled code (encoded ha ∘ w.src) w.weight)
      (fun w => controlled code (encoded ha ∘ w.dst) w.weight)
      (2*B+C) (2*δ+ε) := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Equality of the physically compressed amplitudes
This calculation uses both row shuffles including the padding row.
Only the active rows contribute to the shear occupation vector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorMatch
open TensorBundle (row val put)
open TensorPad (T Pairs tag pad f)
open TensorAction (tagcount)
open TensorCall (rows fits block)
open ShearEndAction (cutoff)
open SchurFront (VariableInput)
open scoped Classical ComplexConjugate
variable {l a : ℕ} [NeZero a] {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem support (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0) :
    ∃ z, pairs ha t z = μ := by sorry

theorem injective (ha : 2 ≤ a) (x y : VariableInput l a) (t : T l a) (μ ν : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0)
    (hν : TensorFiber.compress row val (tag ha t) (f y t) ν ≠ 0)
    (h : occupation ha t μ = occupation ha t ν) : μ = ν := by sorry

theorem weight (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    TensorAction.weight (fits t.val) (TensorAction.active ha t) z =
      ∏ i : Fin a, (Real.sqrt (Nat.multinomial Finset.univ
        (TensorFactor.cnt (tag ha t) (pad t z) i.castSucc)) : ℂ) := by sorry

theorem sum_eq (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (H : ↥(cutoff a l) → E) :
    (∑ μ : Pairs l a, TensorFiber.compress row val (tag ha t) (f x t) μ •
      H (occupation ha t μ)) =
      ∑ u, TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u • H u := by sorry

theorem sum_labels (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (H : LinearOccupationParallel.Labels (a*a) → E) :
    (∑ μ : Pairs l a, TensorFiber.compress row val (tag ha t) (f x t) μ •
      H (TensorRows.flat (TensorRows.counts (t.val.1,rows ha t.val,val ∘ μ.val)))) =
      ∑ u, TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u •
        H (TensorShear.label u) := by sorry

theorem coeff (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (u : ↥(cutoff a l)) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u =
      ∑ μ : Pairs l a, if occupation ha t μ = u then
        TensorFiber.compress row val (tag ha t) (f x t) μ else 0 := by sorry

theorem exact_pair (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (tagcount (fits t.val) (TensorAction.active ha t) z) =
      TensorFiber.compress row val (tag ha t) (f x t) (pairs ha t z) := by sorry

theorem exact_value (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (tagcount (fits t.val) (TensorAction.active ha t) z) =
      TensorAction.weight (fits t.val) (TensorAction.active ha t) z * block x t.val z := by sorry

theorem matched (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : TensorFiber.compress row val (tag ha t) (f x t) μ ≠ 0) :
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)
      (occupation ha t μ) = TensorFiber.compress row val (tag ha t) (f x t) μ := by sorry

theorem norm_pad (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    ‖TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)‖^2 =
      ∑ y, ‖f x t y‖^2 := by sorry

theorem norm (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    ‖TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val)‖^2 =
      ∑ z, ‖block x t.val z‖^2 := by sorry

end FourierSchur.TensorMatch

end
end

-- Tensor Shear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. One coherent Hamiltonian circuit between the two count registers

The tableau wire is an orthogonal reference. The shear acts on all
tableaux at once and does not need to query the shape. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control BitCircuit
open TensorCall (Header)
open TensorPad (T)
open GridFlagAux (turn)
open ShearEndJoint (State operator Realizes)
open ShearGatesTensor (Joint)
open ShearGatesDecode (lift)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearEndEncoder (threshold)
open ShearEndBudget (bound)

variable {a l p κ m : ℕ} [NeZero l] {τ K B ε : ℝ}

theorem norm_encode (ha : 2 ≤ a) (hl : l ≤ a^2) (v : State (T l a) a p l) :
    ‖encode v‖ = ‖v‖ := by sorry

theorem controlled {X : Type} (c : Circuit m) (hc : (c.length:ℝ) ≤ B)
    (x y : X → Joint (T l a) m) (h : ∀ i, ‖lift c (x i) - y i‖ ≤ ε) :
    Routed (fun i => embed (x i)) (fun i => embed (y i)) B ε := by sorry

theorem convert (hτ : Rank.omega < τ) (ha : 2 ≤ a) (hl : l ≤ a^2)
    {P : Block a p → Mat a → Prop} (h : Realizes κ l P (bound K τ a p κ) ε)
    (X : Type) (U : X → Block a p → Mat a) (x : X → State (T l a) a p l)
    (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i r z, x i r z ≠ 0 → P z (U i z)) :
    RoutedBoth (fun i => encode (x i)) (fun i => encode (operator (U i) (x i)))
      (bound (12000 + 13*K) τ a p κ) ε := by sorry

theorem implementation (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l a p κ d : ℕ) [NeZero l] (A c L : ℝ),
      2 ≤ a → 1 ≤ p → l ≤ a^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
      (a:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
      ∀ (X : Type) (U : X → Block a p → Mat a) (x : X → State (T l a) a p l),
        (∀ i, ‖x i‖ = 1) →
        (∀ i r h, x i r h ≠ 0 → ShearGates.Hamiltonian d h (U i h)) →
        RoutedBoth (fun i => encode (x i)) (fun i => encode (operator (U i) (x i)))
          (bound K τ a p κ) (Real.exp (-A*L)) := by sorry

end FourierSchur.TensorShear

end
end

-- Interaction Layer Share
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical list of query slots, with an external length register.
Tagging is linear, and does not require a product state. A zero-length
component executes the same list, with both masks empty at every slot. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
open SchurControl (store)
open SmallCycleControl (off off_injective)
open InteractionLayerLayout (zero_pair idle_ideal)

variable {n t p D K j M : ℕ} {J X : Type} [Fintype J] {τ : J → Bits t}
  {l : List (ℕ × ℕ)} {x y : X → J → Space n}

theorem channel (τ : J → Bits t) (x : J → Space n) (z : Bits t) :
    split (turn (flat t n)) (store τ x) z = ∑ k, if z = τ k then x k else 0 := by sorry

theorem step (hτ : Function.Injective τ)
    (h : Step p K j D (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Step p K j D (fun i => store τ (x i)) (fun i => store τ (y i)) := by sorry

theorem schedule (hτ : Function.Injective τ)
    (h : Schedule p D l (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Schedule p D l (fun i => store τ (x i)) (fun i => store τ (y i)) := by sorry

theorem blank (e : Model.Layout n (wiresCount p K j) t) (D : ℕ) (hj : 0 < j)
    (a : ℂ) (z : Bits t) :
    idealStep p K j D (split e (a • ket (zeros n)) z) (split e (a • ket (zeros n)) z) := by sorry

abbrev Positive (M : ℕ) := {k : Fin (M+1) // 0 < k.val}

def insert (a : X → ℂ) (u : X × Positive M → Space n) (z : X × Fin (M+1)) :=
  if h : 0 < z.2.val then u (z.1,⟨z.2,h⟩) else a z.1 • ket (zeros n)

theorem fill_step {u v : X × Positive M → Space n} (a : X → ℂ)
    (hj : 0 < j) (h : Step p K j D u v) :
    Step p K j D (insert a u) (insert a v) := by sorry

theorem fill {u v : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ q ∈ l, 0 < q.2) (h : Schedule p D l u v) :
    Schedule p D l (insert a u) (insert a v) := by sorry

def restrict (x : X → Fin (M+1) → Space n) (z : X × Positive M) := x z.1 z.2.val

theorem recover {x : X → Fin (M+1) → Space n} {a : X → ℂ}
    (h : ∀ i, x i 0 = a i • ket (zeros n)) :
    insert a (restrict x) = fun z => x z.1 z.2 := by sorry

theorem automatic_zero {x y : X → Fin (M+1) → Space n} (a : X → ℂ)
    (hx : ∀ i, x i 0 = a i • ket (zeros n)) (hy : ∀ i, y i 0 = a i • ket (zeros n))
    (hj : ∀ q ∈ l, 0 < q.2)
    (h : Schedule p D l (restrict x) (restrict y)) :
    Schedule p D l (fun i => store off (x i)) (fun i => store off (y i)) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Query Segments Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The Proposition 7.1 query reduction for an entire regularized layer

Every retained branch runs the same generator list. Only the time registers
vary. The remaining layout obligations concern one physical pulse at a time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open QueryPulse QuerySegments QueryPhysical Model Duhamel ElementaryFixed

variable {J X E U : Type} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {q n L p m r g : ℕ} {A Z : ℝ} {Y : Fin q → End E} (F : Flow Y)
  (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

omit [Nonempty J] in
theorem table (T : J → U →L[ℂ] U)
    (hc : ∀ j, Compiled e F L p m r g A Z (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L p m r A Z),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p m r A Z) ∧
        (z j).length ≤ L^lengthExponent p m r A Z ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ v : J → E, ‖input e P (apply F z v) - pack P (fun j => T j (e (v j)))‖ ≤
         2 * Real.exp (-A*L) * ‖input e P v‖ := by sorry

theorem compile_layer (T : J → U →L[ℂ] U) (hL : 4 ≤ L)
    (hc : ∀ j, Compiled e F L p m r g (A+1) Z (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p m r (A+1) Z) ∧
        (z j).length ≤ L^lengthExponent p m r (A+1) Z ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ {lib : Library} {a M d D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) →
        Fits F e P X a M d D b f z →
        ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
          TwoWay (fun x => input e P (v x)) (fun x => pack P (fun j => T j (e (v x j))))
            (L^lengthExponent p m r (A+1) Z * price M b G R f) (Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsBank

end
end

-- Query Segments Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digital short-pulse approximation for an entire alphabet row of the tree -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.QuerySegmentsAlphabet
open QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents QuerySegmentsCuts
open QuerySegmentsFlow QuerySegments TransportBlocks
open Finset MixedConnection WordCasimir

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A h : ℝ}
    {o : S → Bool} {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}
    (e : Fin k ≃ S) {xs : List (Wire S (Fin d))}

theorem alphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hx : QueryCut.Batch o h E I sizes xs) :
    let T := blocks (lhs xs) (rhs xs) e
    let H := fun i => level (lhs xs) (rhs xs) e o D (interval xs) (child xs o h) (sample i)
    Built e (familySpace T d w) H L p r 4 A C (xs.map Prod.snd).prod := by sorry

end FourierSchur.QuerySegmentsAlphabet

end
end

-- Query Segments Template
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pole estimates and disjoint supports of aligned alphabet cuts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsTemplate
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

open QuerySegmentsFlow QuerySegments TransportBlocks
open QueryCutTemplate (Matches)

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A : ℝ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable (xs : List (Rect S (Fin d) × Finset (Fin d)))

def lhs (i : Fin xs.length) := (xs.get i).1.A
def rhs (i : Fin xs.length) := (xs.get i).1.B
def interval (i : Fin xs.length) := (xs.get i).1.I
def child (i : Fin xs.length) := (xs.get i).2

theorem map_current (o : S → Bool) (h t : ℝ) :
    (xs.map (drive o h t)).sum =
    ∑ i, Connection.residue h (weighted o (lhs xs i) (rhs xs i) (interval xs i) (child xs i) t) := by sorry

variable {xs}

theorem field_estimate (hx : Regular o xs)
    (hh : |h| ≤ 1) {p : ℝ} (hp : volume S (Fin d) ≤ p) (t : ℝ) :
    ‖(xs.map (drive o h t)).sum‖ ≤ p^3 := by sorry

def sector (e : Fin k ≃ S) (xs : List (Rect S (Fin d) × Finset (Fin d))) (w : ℕ) :=
  familySpace (blocks (lhs xs) (rhs xs) e) d w

def bank (e : Fin k ≃ S) (o : S → Bool) (xs : List (Rect S (Fin d) × Finset (Fin d))) (D : ℝ) :=
  fun i => level (lhs xs) (rhs xs) e o D (interval xs) (child xs) (sample i)

variable (e : Fin k ≃ S) {ys : List (Wire S (Fin d))}

theorem alphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hm : List.Forall₂ (Matches o h) xs ys) (hy : QueryCut.Batch o h E I sizes ys) :
    Built e (sector e xs w) (bank e o xs D) L p r 4 A C (ys.map Prod.snd).prod := by sorry

end FourierSchur.QuerySegmentsTemplate

end
end

-- Krovi Overhead
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix J. Translate the native bit-width budget to the
polynomial-alphabet convention of the comparison table. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.Krovi
open GateBounds
variable {n d : ℕ} {ε c : ℝ}

theorem logarithm (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    1 ≤ Real.log (n/ε) ∧
      0 ≤ Real.log (2*n/(ε/2)) ∧ Real.log (2*n/(ε/2)) ≤ 5 * Real.log (n/ε) := by sorry

theorem alphabet (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hd' : (d:ℝ) ≤ (n:ℝ)^c) : (bits d:ℝ) ≤ (2*c+1)*Real.log (n/ε) := by sorry

def factor (c : ℝ) (s : ℕ) := (2*c+1)*5^s

theorem overhead (s : ℕ) (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hd' : (d:ℝ) ≤ (n:ℝ)^c) :
    n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s ≤ factor c s*n*Real.log (n/ε)^(s+1) := by sorry

theorem cubic (s : ℕ) (hc : 0 < c) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hd' : (d:ℝ) ≤ (n:ℝ)^c) :
    n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s ≤ factor c s*(n:ℝ)^3*Real.log (n/ε)^(s+1) := by sorry

end FourierSchur.Krovi

end
end

-- Krovi Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single-call compilation with arbitrary clean workspace inside the
Fourier subroutine. The exterior gates are independent of its implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Control Tableaux GateBounds SchurSlice SchurMiddle

def OneCall (n d : ℕ) (cost ε : ℝ) : Prop :=
  ∀ a : ℕ, ∃ b r, ∃ e : Layout (B n d+b) (S n d+(W n+a)) r,
    ∃ u v : Circuit (B n d+b),
      ((u.length+v.length:ℕ):ℝ) ≤ cost ∧
      ∀ c : Circuit (W n+a), Fourier n a c (ε/6) →
        let result := u ++ place e (place (frame n d a) c) ++ v
        result.length = u.length+c.length+v.length ∧
          CleanImplements result (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
          Accurate n d b result ε

variable {n d k : ℕ} {g ε : ℝ}

theorem compile (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : RefineCode.Prepared n d k (ε/6))
    (hb : ((SchurFront.budget n d (ε/6) + SchurBack.budget n d k : ℕ):ℝ) ≤ g) :
    OneCall n d g ε := by sorry

theorem native :
    ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      OneCall n d (n*(bits d:ℝ)*Real.log (2*n/(ε/2))^s) ε := by sorry

theorem OneCall.mono {g' : ℝ} (h : OneCall n d g ε) (hg : g ≤ g') : OneCall n d g' ε := by sorry

theorem OneCall.use {a : ℕ} {c : Circuit (W n+a)} (h : OneCall n d g ε)
    (hc : Fourier n a c (ε/6)) :
    ∃ b, ∃ result : Circuit (B n d+b),
      (result.length:ℝ) ≤ (c.length:ℝ)+g ∧ Accurate n d b result ε := by sorry

end FourierSchur.Krovi

end
end

-- Main Circuits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two outer conversions in Theorem 1.1 with one common exponent -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainCircuits
open Model GateBounds

theorem overhead :
    ∃ c₀ : ℝ, 43 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (ε : ℝ), 2 ≤ n →
      0 < ε → ε ≤ 1/10 →
      (∀ w g, (narrow Main.data n w).has g (ε/3) →
        (short Main.data n w).both (g+n*Real.log (2*n/ε)^c) (ε/3)) ∧
      (∀ d g, 2 ≤ d → (short Main.data n d).has g (ε/3) →
        (schur Main.data n d).both (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε) := by sorry

end FourierSchur.MainCircuits

end
end

-- Schur Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1 on the full direct sum over lengths -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FourierSchur.SchurCoherent
open Model GateBounds SchurFront
open scoped Classical
variable {n d K : ℕ} [NeZero n] [NeZero d] {ε g : ℝ}

theorem one_call (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : RefineCode.Prepared n (d+n) K ε) (hf : (short Main.data n d).has g ε) :
    RoutedBoth (variableSource hd) (@SchurPadBack.dst n d _ _)
      (↑(wiringBudget n d ε)+g+↑(SchurPadBack.budget n d K)) (ε+ε+ε) := by sorry

theorem lemma_3_1 :
    ∃ c : ℕ, ∀ (n d : ℕ) [NeZero n] [NeZero d] (ε : ℝ), 2 ≤ n → ∀ hd : 2 ≤ d,
      0 < ε → ε ≤ 1/10 → ∀ g : ℝ, (short Main.data n d).has g (ε/3) →
      RoutedBoth (variableSource hd) (@SchurPadBack.dst n d _ _)
        (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε := by sorry

end FourierSchur.SchurCoherent

end
end

-- Small Layer Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Physical oblivious amplification of the Young induction map.
Both predicate registers and the induction workspace are included in
the final norm. The inverse uses the adjoint of exactly the same list. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallCycleControl SmallAmplify SmallErase SmallReflection Model
open scoped Classical
variable {k n p : ℕ} {δ : ℝ}

def aux (k n : ℕ) := 1 + max (firstRoom k n) (goalRoom k n)
def calls (k : ℕ) := rounds (bits k)
def walkCost (k n p g : ℕ) :=
  (2*calls k+1)*(g + k*budget k p + (1+(bits k ^ 2 + bits k))) +
    calls k * ((2*goalCost k n+1)+(2*firstCost k n+1))

theorem walk (hk : 0 < k) (hd : 0 ≤ δ)
    (hx : before k ≤ n) (hy : wires k ≤ n) (hc : wires k + budget k p ≤ n)
    (b : Circuit n)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    ∃ C : Circuit (n+aux k n), C.length ≤ walkCost k n p b.length ∧
      (∀ x, ‖run C (clean n (aux k n) (src hx x)) - clean n (aux k n) (dst hy x)‖ ≤
        8 * calls k * (δ + err k p) * ‖x‖) ∧
      (∀ x, ‖run (dagger C) (clean n (aux k n) (dst hy x)) - clean n (aux k n) (src hx x)‖ ≤
        8 * calls k * (δ + err k p) * ‖x‖) := by sorry

end FourierSchur.SmallLayer

end
end

-- Small Column Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute both corner lists, then prepare the probability amplitudes
controlled by the old path pair, cleaning the lists and their scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallColumn
open Model BitCircuit SmallBatch
open Tableaux (FourierLabel)
open SmallCornersBits (Data cap)
open SmallValid (Label Path label)
open SmallPrepare (digits Addr spread)
open scoped Classical
variable {k : ℕ}

def labelSpace (k L : ℕ) :=
  width (Data k) + max (width (Path k) + (16*0 + SmallRows.diagramRoom k)) (space k L)
def labelCost (k L : ℕ) :=
  2*(2*(192*0+width (Path k))+SmallRows.diagramPrice k)+cost k L
def ideal (x : FourierLabel k) (z : Addr (cap k)) : ℂ :=
  Real.sqrt (spread (SmallProbability.prob x.1) z)

theorem prepare_label (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L) :
    ∃ C : Circuit (width (Label k)+digits (cap k)+labelSpace k L),
      C.length ≤ labelCost k L ∧
        ∃ f : FourierLabel k → Addr (cap k) → ℂ,
          COneCost.Column label f (labelSpace k L) C ∧
          ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (5*(cap k:ℝ)*COneError.scale L)^2 := by sorry

end FourierSchur.SmallColumn

end
end

-- Small Rows Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two query counts are the padded length of one chunk and the
number of corner slots. Neither multiplied by the chunk count requires
a second full-size history of sorting operations. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open SmallValid (bits blocks spanSize)
open SmallCornersBits (cap)
open LabelConversion (digits)
variable {k n : ℕ}

def scale (k : ℕ) := 4*k + 4*(blocks k)^2 + 2
def storeSize (k : ℕ) := scale k * (bits k + 1)

theorem k_scale (k : ℕ) : k+1 ≤ scale k := by sorry

theorem span_scale (k : ℕ) : blocks k * spanSize k ≤ scale k := by sorry

theorem cap_sq (k : ℕ) : cap k ^ 2 ≤ 4*k + 2 := by sorry

theorem cap_scale (k : ℕ) : blocks k * cap k ≤ scale k := by sorry

theorem small_count (hn : blocks k * n ≤ scale k) : n ≤ scale k := by sorry

theorem digits_le (k : ℕ) : digits k ≤ bits k + 1 := by sorry

theorem digit_cube (k : ℕ) : (digits k+1)^3 ≤ 8*blocks k := by sorry

theorem room_scale (k : ℕ) : scale k ≤ storeSize k := by sorry

theorem linear_count {m : ℕ} (hm : m ≤ scale k) : m * digits k ≤ storeSize k := by sorry

theorem unit_store (k : ℕ) : 1 ≤ storeSize k := by sorry

end FourierSchur.SmallRows

end
end

-- Small Erase TM Tilt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Uniform generation of the success-amplitude gate

The parameter k is binary, the retained digit has k+1 possible values,
and p is the requested printing precision. Integer square root computes
the exact round count. For the two off-diagonal entries the printer
uses the positive square root, so it never needs to invert cosine.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary A2TM SmallErase GridAmplification
open SKTwoRotation (lo hi lo_ne_hi bit_cases)
open TMPlaceCore (cat fast_unsigned)
open scoped Classical

variable {α : Type} [Data α] {m p : α → ℕ}

theorem rounds_eq (m : ℕ) : rounds m = Nat.sqrt (2^m-1)+1 := by sorry

theorem fast_rounds (hm : Small m) : Fast (fun i => rounds (m i)) := by sorry

theorem angle_printable (hm : Small m) : Printable (fun i => angle (rounds (m i))) := by sorry

theorem amplitude_printable (hm : Small m) : Printable (fun i => amplitude (m i)) := by sorry

theorem off_printable (hm : Small m) :
    Printable (fun i => Real.sin (Real.arccos (amplitude (m i)))) := by sorry

def table (a b : ℤ) : Numerators 1 :=
  fun i j => (if i 0 then (if j 0 then a else b) else (if j 0 then -b else a),0)

theorem fast_table {a b : α → ℤ} (ha : Fast a) (hb : Fast b) :
    Fast (fun i => table (a i) (b i)) := by sorry

theorem accurate_neg {x : ℝ} {z : ℤ} {q : ℕ} (h : AccurateReal x z q) :
    AccurateReal (-x) (-z) q := by sorry

theorem table_accurate (m q : ℕ) (a b : ℤ)
    (ha : AccurateReal (amplitude m) a q)
    (hb : AccurateReal (Real.sin (Real.arccos (amplitude m))) b q) :
    Accurate (tilt m).U (table a b) q := by sorry

theorem tilt_entries (hm : Small m) (hp : Small p) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate (tilt (m i)).U (A i) (p i) := by sorry

theorem tilt_header (m : ℕ) :
    EffectiveLibraryOutput.heading (tilt m) = [Γ'.bra] ++ unsigned 1 ++ unsigned m := by sorry

theorem tilt_record (hm : Small m) (hp : Small p) :
    ∃ t : α → Tape, Fast t ∧ ∀ i, Describes (p i) (tilt (m i)) (t i) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Query Narrow Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A cut at time i is a child pair at site depth i / depth t.
This is stronger than merely knowing the sizes of the two child sets. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.QuerySegmentsAncestry
open Finset TwistTree TwistSites HilbertConnection MixedConnection QueryCutLevel
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open TwoGroupsSibling (Ordered)
variable {S : Type} [Fintype S] [DecidableEq S] {a : ℕ}

def Timed (s : Site S) (m i : ℕ) (xs : Row S a) :=
  Level (i % m) xs ∧ ∀ z ∈ xs, Path s (i/m) z

omit [Fintype S] in
theorem join {l r : Site S} {m i : ℕ} {xs ys : Row S a}
    (hx : Timed r m i xs) (hy : Timed l m i ys) :
    Level (i % m) (xs++ys) ∧ ∀ z ∈ xs++ys, Path (.node l r) (i/m+1) z := by sorry

theorem schedule_timed [Nonempty (Fin a)] (d : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin a)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid) (hArms : Arms d s)
    (n : ℕ) (hn : height s ≤ n) :
    Track (Timed s (depth t)) (fun _ => True) d s.support univ 0 (plan t n)
      (fun h => eval d h t s) := by sorry

end FourierSchur.QuerySegmentsAncestry

end
end

-- Query Capacity Pack Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Embedding coherent control sectors and site-labelled words -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Model NandCompiler QueryPhysical
variable {n d k t M : ℕ} {S J X : Type} [Fintype S] [DecidableEq S] [Fintype J]

abbrev Sector (S : Type) (d : ℕ) [Fintype S] [DecidableEq S] :=
  EuclideanSpace ℂ (S → Fin d)

def label (e : Fin n ≃ S) (τ : J → Bits t) (i : J × (S → Fin d)) :=
  join (τ i.1) (code (i.2 ∘ e))

omit [Fintype S] [DecidableEq S] [Fintype J] in
theorem label_inj (d : ℕ) (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ) :
    Function.Injective (label (d:=d) e τ) := by sorry

def embed (d : ℕ) (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ) :
    PiLp 2 (fun _ : J => Sector S d) →ₗᵢ[ℂ] Space (t+width (Seq n d)) where
  toFun v := ∑ i : J × (S → Fin d), v i.1 i.2 • ket (label e τ i)
  map_add' := by
    intro v u
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [PiLp.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  norm_map' := by
    intro v
    change ‖∑ i : J × (S → Fin d), v i.1 i.2 • ket (label e τ i)‖ = ‖v‖
    rw [ShuffleLift.norm_basis _ (label_inj d e hτ)]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (v i)).symm

def control (d : ℕ) (S X : Type) (τ : J → Bits t) (_ : X) (i : J × (S → Fin d)) :=
  τ i.1

def stream (d : ℕ) (X J : Type) (e : Fin n ≃ S) (_ : X) (i : J × (S → Fin d)) :=
  i.2 ∘ e

def weights (v : X → PiLp 2 (fun _ : J => Sector S d)) (x : X) (i : J × (S → Fin d)) :=
  v x i.1 i.2

theorem embed_reach (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d) (hk : k ≤ Nat.clog 2 d)
    (v : X → PiLp 2 (fun _ : J => Sector S d)) :
    Reach (fun x => embed d e hτ (v x))
      (packedState (layer e r k (control d S X τ) (stream d X J e)) (weights v)) (layerFee n d) := by sorry

open QuerySegmentsConjugate
open scoped ComplexConjugate

theorem bar_sum {A : Type} [Fintype A] (f : A → Space n) :
    bar (∑ i, f i) = ∑ i, bar (f i) := by sorry

theorem bar_ket (y : Bits n) : bar (ket y) = ket y := by sorry

theorem real_embed (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (v : J → Sector S d) :
    embed d e hτ (WithLp.toLp 2 (fun j => bar (v j))) =
      bar (embed d e hτ (WithLp.toLp 2 v)) := by sorry

theorem real_encoding (d : ℕ) (e : Fin n ≃ PrefixCoordinates.Sites M) {τ : J → Bits t}
    (hτ : Function.Injective τ) :
    QuerySegmentsFlags.RealEncoding (embed d e hτ) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Exterior Power Moment Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I.1 moment estimate. Both displayed coefficient formulas
apply to the same physical register. The cycle bound uses CAR directly
and does not count redundant cuts in logarithmic expansions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r v : ℕ}

def labels (a b : Fin v → Bool) (g : Fin v → G) (x y : Fin v → Fin r) :
    List (Minor.Label G (r+r)) :=
  List.ofFn fun i => (g i,endpoint (b i) (y i),endpoint (a i) (x i))

theorem coefficient_identities (a b : Fin v → Bool) (g : Fin v → G) (x y : Fin v → Fin r) :
    let f := (Fin.natAdd r : Fin r → Fin (r+r))
    let L := labels a b g x y
    let F := inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
      (endpoint (b i) (y i))).prod (ψ G r))
    F = Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 ∧
    Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 =
      Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 := by sorry

theorem determinant_estimate (G : Type) [Fintype G] [DecidableEq G]
    (hr : 0 < r) (a b : Fin v → Bool) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
      ∀ (g : Fin v → G) (x y : Fin v → Fin r),
        let f := (Fin.natAdd r : Fin r → Fin (r+r))
        let L := labels a b g x y
        let value := ∑ z, if ∀ i, g i = g (p z i) ∧ a i = b (p z i) ∧ x i = y (p z i)
          then c z else 0
        inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
          (endpoint (b i) (y i))).prod (ψ G r)) = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 = value := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Exterior Power Wire Init
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Empty-register preparation and its inverse. The circuit budget covers
the actual basis write of the mask, orientation data and all r² letters. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Model NandCompiler HodgeCircuit

def empty (_ : Unit) := ket (zeros 0)

theorem write {n : ℕ} (x : Bits n) : Reach empty (fun _ => ket x) n := by sorry

def registers (r : ℕ) := BitCircuit.width (HodgeMiddle.Side (capacity r) (r+r) r)
def budget (r : ℕ) (δ : ℝ) := registers r + cost (capacity r) (r+r) r δ

variable {r : ℕ} {δ : ℝ}

theorem setup (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close empty (fun _ => encode r (amp r)) (budget r δ) δ := by sorry

theorem reset (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun _ => encode r (amp r)) empty (budget r δ) δ := by sorry

theorem budget_bound (hr : 0 < r) (δ : ℝ) :
    budget r δ ≤
      (capacity r+1)*(Nat.clog 2 (capacity r+1)+1)^3 *
      (100000000000032 + 2*CosetFirst.polynomial (SchurFront.prec (capacity r) (δ/2))) := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert Positions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The iterated operator in (5.7) coincides entrywise with one upper
alphabet cut followed by insertion of all recorded lower steps. -/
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

variable {h : ℕ}

theorem append_witness (h : ℕ) {p : Labels k (r+(d+h))} {y : Residual k r (d+h)}
    (hy : CutLaw.append t r d h k y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Recorded p y a z ∧ CutLaw.append t r d h k y p = U (low r d) m t z a := by sorry

theorem append_restriction (ht : 1 < t) (r d h : ℕ) (p : Labels k (r+(d+h))) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (e : Bool → Fin m → Fin k), Upper p a e ∧
      ∀ z : Residual m r d, U (low r d) m t z a ≠ 0 →
        ∃! y : Residual k r (d+h), Recorded p y a z ∧
          CutLaw.append t r d h k y p = U (low r d) m t z a := by sorry

theorem append_apply (ht : 1 < t) {p : Labels k (r+(d+h))} {y : Residual k r (d+h)}
    {a : Labels m (r+d)} {z : Residual m r d} (hr : Recorded p y a z) :
    CutLaw.append t r d h k y p = U (low r d) m t z a := by sorry

theorem append_support_iff (ht : 1 < t) (p : Labels k (r+(d+h))) (y : Residual k r (d+h)) :
    CutLaw.append t r d h k y p ≠ 0 ↔
      ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
        Recorded p y a z ∧ U (low r d) m t z a ≠ 0 := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Law Iso
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The isometry of the iterated inserted map -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutLaw
open HeckeFactor (U U_spec)
open AlphabetMask (low)
open CutInsert (Family)
open CutWidthProjection (Input)
variable {r d : ℕ} {t : ℝ}

theorem append_iso (ht : 1 < t) (r d h k : ℕ) :
    (append t r d h k)ᴴ * append t r d h k = 1 := by sorry

theorem boundedInput_iso (M w : ℕ) (A : Family r d) (h : ∀ k, (A k)ᴴ * A k = 1) :
    (boundedInput M w A)ᴴ * boundedInput M w A = 1 := by sorry

theorem inserted_iso (ht : 1 < t) (M w r d h : ℕ) :
    (boundedInput M w (append t r d h))ᴴ * boundedInput M w (append t r d h) = 1 := by sorry

end FourierSchur.CutLaw

end
end

-- Row Recursion Split Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, lines 3 and 7, on the padded physical register of a single word.
The input length and residual length are both retained after compaction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AlphabetMask AppendRoute BitCircuit RoutingCircuit NandCompiler Model
open SchurFront (zeroWord)
variable {M r d : ℕ}

def source (hd : 2 ≤ d) (z : Input M r d) :=
  (z.1,zeroWord (show 2 ≤ r+d from hd.trans (Nat.le_add_left _ _)) z.1 (first z))

def target (hd : 2 ≤ d) (z : Input M r d) :=
  ((z.1,retained z),(residualLength z,zeroWord hd (residualLength z) z.2.2.2))

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (z : Input M r d)

include hn in
theorem original_code :
    Coded r d z.1 (source hd z).2 (original z) := by sorry

include hn in
theorem small_code :
    Coded 0 d (residualLength z) (target hd z).2.2 (small z) := by sorry

def forwardPrice (M : ℕ) :=
  M*unitPrice M + (charge M + ((charge M + readPrice M) + charge M)) + M*unitPrice M

def inversePrice (M : ℕ) := M*unitPrice M + charge M + M*unitPrice M

include hn in
theorem forward :
    From (source (M:=M) (r:=r) hd) (target hd) (forwardPrice M) := by sorry

include hn in
theorem backward :
    From (target (M:=M) (r:=r) hd) (source hd) (inversePrice M) := by sorry

end FourierSchur.RowRecursionSplit

end
end

-- Init Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Exact wiring on the two sides of parallel word preparation -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InitWires
open Model BitCircuit NandCompiler InitLayout InitPacking InitArray InitUniform
open GateBounds (load)
open Tableaux (Word)

variable {M d b : ℕ}

def front (M d b : ℕ) := InitConvert.budget M + InitArray.cost M d b

def back (M d b : ℕ) := InitArray.cost M d b + InitSuffix.cost M d + InitScatter.cost M d

def src (a : Input M) : Space (FourierCode.code M).wires :=
  load (FourierCode.code M).input a.val

def before (d b : ℕ) (a : Input M) : Space (width (Carrier M d b)) :=
  ∑ z : Index M, a.val z • ket (join (code (data z)) (code (start d b z.1)))

def after (d b : ℕ) (a : Input M) : Space (width (Carrier M d b)) :=
  ∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
    InitFlag.amplitude z.1.val d • ket (join (code (data z)) (code (dest b z.1 x)))

theorem setup (hm : 2 ≤ M) (d b : ℕ) :
    Reach (@src M) (before d b) (front M d b) := by sorry

theorem relabel (hm : 2 ≤ M) (hd : 2 ≤ d) (b : ℕ) :
    Reach (fun q : Sample M d =>
      ket (join (code (data q.1)) (code (dest b q.1.1 q.2))))
      (fun q => ket (code (frame (addr q)))) (back M d b) := by sorry

theorem finish (hm : 2 ≤ M) (hd : 2 ≤ d) (b : ℕ) :
    Reach (@after M d b) (signal d) (back M d b) := by sorry

theorem bounded (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    front M d b + back M d b ≤ 10^12*M*(b+1)^3 := by sorry

end FourierSchur.InitWires

end
end
