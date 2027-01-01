import Reference.AlphabetCircuits.ScheduleTM
import Reference.PulseGeneration.EdgePhysical
import Reference.SparsePulses.PlaceProgram
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.PulseCircuits.Run
import Reference.CircuitPrimitives.PulseCompactPhysical

-- Pulse Sparse Bridge Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# From dense oscillator errors to a sparse circuit on the two data words

The bound is uniform over arbitrary amplitudes and full dense intermediate
targets. It includes the complete sparse basis preparation and erasure.
This is the row-addressed digital stage of each pulse. The input and
output word-basis changes are separate gates.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth Controls control)
open PulseSlot (Header)
open PulseCompact (gridBits totalWidth defect)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N u t T : ℕ}

def totalRate (p k l K t T u τ n : ℕ) :=
  2*boundaryRate p t (2*u) + t*pulseRate p k l K t T u τ n

theorem sparse_trajectory (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u)
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P ∧
      ∀ (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)),
      ∃ A : ℕ → Kernel p k l (2*u),
        (∀ i, PulseKernel p k l (t*K) hT P dual (y i) (s i) h U (A i)) ∧
        ∃ M, ∃ e : width (Words p k l) ≤ M, ∃ C : Circuit M,
          C.length ≤ K*totalRate p k l K t T u τ U.length ∧
          ∀ (v w : Data p k l) (x : ℕ → Vec p k l (2*u)), x 0 = vacuum (2*u) v →
            x t = vacuum (2*u) w →
            ‖defect C e (raw v) (raw w)‖ ≤ Real.sqrt t * costAlong A x t := by sorry

theorem PulseKernel.reference {hT : 0 < T} {P : Circuit (gridBits 1 1 (2*u))}
    {dual : Bool} {y : PulseChoice} {s : BitVec (τ+2)}
    {h : totalWidth K 1 (2*T) (2*u) τ ≤ N} {U : Circuit N} {A : Kernel p k l (2*u)}
    (ha : PulseKernel p k l m hT P dual y s h U A) : Compared A ∧ Growth K A := by sorry

theorem cost_dense {A : ℕ → Kernel p k l κ} {x : ℕ → Vec p k l κ}
    {δ : ℕ → ℝ} (he : ∀ i < t, gap (A i) (x i) (x (i+1)) ≤ δ i) :
    costAlong A x t ≤ ∑ i ∈ Finset.range t, δ i := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Act
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Nonzero occupations, vacuum and exact reset of the generated sparse Fourier layer

The state entering this layer can be a non-vacuum oscillator.  The
unconditional action statement is on the full row Hilbert space.
Specializing it to the columns of the sparse bridge keeps all digital
occupation labels, including superpositions of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open PulseSparseBridge (column rowChange digitBits)
open PulseSparsePlace (rotate_run signal)
open RoutingRecord (Word)

def physicalPort (k m B p τ : ℕ) :=
  (transport (portMap k m B p τ)).symm

theorem fourRow_action (k m B p τ : ℕ) (q : Bool) (z : Space (rowWidth k m B (p+1) τ)) :
    run (fourRow k m B p τ q) (physicalPort k m B p τ z) =
      physicalPort k m B p τ (run (rotate k m B (p+1) τ (fourier (p+1) q)) z) := by sorry

theorem fourRow_basis (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 (p+1))) :
    run (fourRow k m B p τ q) (physicalPort k m B p τ (withRow c x v)) =
      physicalPort k m B p τ (withRow c x (run (fourier (p+1) q) v)) := by sorry

theorem fourRow_restore (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 (p+1))) :
    run (dagger (fourRow k m B p τ q))
        (physicalPort k m B p τ (withRow c x (run (fourier (p+1) q) v))) =
      physicalPort k m B p τ (withRow c x v) := by sorry

theorem fourRow_occupation (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*(p+1))) (P : Circuit (gridBits 1 1 (p+1))) :
    run (fourRow k m B p τ q)
        (physicalPort k m B p τ (withRow c x (run P (ket (digitBits a))))) =
      physicalPort k m B p τ (run (rowChange k m B τ P q) (ket (code (signal c a,x)))) := by sorry

theorem fourRow_reverse (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*(p+1))) (P : Circuit (gridBits 1 1 (p+1))) :
    run (dagger (fourRow k m B p τ q))
        (physicalPort k m B p τ (withRow c x (column P q a))) =
      physicalPort k m B p τ (withRow c x (run P (ket (digitBits a)))) := by sorry

theorem fourRow_clean (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B) :
    run (dagger (fourRow k m B p τ q))
      (physicalPort k m B p τ
        (withRow c x (run (fourier (p+1) q) (ket (NandCompiler.zeros _))))) =
      physicalPort k m B p τ (ket (code (signal (κ:=p+1) c 0,x))) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single binary machine for all the controlled reads, including their adjoints -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits
open SmallUniform (indexed uniform_range uniform_triple)
open SmallEraseTM (parameters)
open NandCompiler (left right separate left_inj)
open SignalCopy (loc loc_fast)
open GridPrinter (fadd)
variable {s N : ℕ → ℕ} {c r : ∀ x, Fin (s x) → Fin (N x)}

def addr (hs : ∀ x, 1 ≤ s x) (c : ∀ x, Fin (s x) → Fin (N x)) (z : ℕ) :=
  (c z.unpair.1 (loc (hs z.unpair.1) z.unpair.2)).val

def gate (hs : ∀ x, 1 ≤ s x) (c : ∀ x, Fin (s x) → Fin (N x)) (z : ℕ) :=
  left (N z.unpair.1) (s z.unpair.1) (c z.unpair.1 (loc (hs z.unpair.1) z.unpair.2))

def step (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i) (x i : ℕ) :=
  row (h x) (loc (hs x) i)

theorem step_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i)
    (hf : Fast s) (hN : Fast N) (hc : Fast (addr hs c)) (hr : Fast (addr hs r)) :
    Generation.Uniform parameters (fun z => N z.unpair.1+s z.unpair.1)
      (indexed (step hs h)) := by sorry

theorem uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i)
    (hf : Fast s) (hN : Fast N) (hc : Fast (addr hs c)) (hr : Fast (addr hs r)) :
    Generation.Uniform parameters (fun x => N x+s x)
      (fun x => program (hs x) (h x)) := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Pulse Sparse Rotate Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Expanding a product in a noncommutative algebra

Rows are taken in a fixed order. Each address occurs once, but there
is no commutativity assumption on the intervening work-space matrices.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open Finset
variable {I X R : Type} [Fintype I] [Fintype X] [DecidableEq I] [Semiring R]

def swapValue (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun a := (Function.update a.1 i a.2,a.1 i)
  invFun a := (Function.update a.1 i a.2,a.1 i)
  left_inv a := by simp
  right_inv a := by simp

def absent (x : X) (ts : List I) (f : I → X) := ∀ i ∉ ts, f i = x

omit [Fintype I] [Fintype X] in
theorem absent_step (x b : X) (ts : List I) (i : I) (hi : i ∉ ts) (f : I → X) :
    absent x ts (Function.update f i b) ↔ b = x ∧ absent x (i::ts) f := by sorry

omit [Fintype I] [Fintype X] [Semiring R] in
theorem rest_update (ts : List I) (i : I) (hi : i ∉ ts) (F : I → X → R) (f : I → X) (b : X) :
    ts.map (fun j => F j (Function.update f i b j)) = ts.map (fun j => F j (f j)) := by sorry

theorem ordered_sum (x : X) (ts : List I) (hn : ts.Nodup) (F : I → X → R) :
    (ts.map (fun i => ∑ b, F i b)).prod =
      ∑ f : I → X, if absent x ts f then (ts.map (fun i => F i (f i))).prod else 0 := by sorry

theorem ordered_all (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (F : I → X → R) :
    (ts.map (fun i => ∑ b, F i b)).prod =
      ∑ f : I → X, (ts.map (fun i => F i (f i))).prod := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Scalar weights and simultaneous bra and ket sums on a row sweep -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open Finset
open scoped ComplexConjugate
variable {I X J : Type} [Fintype J] [DecidableEq J]

abbrev Square (J : Type) := Matrix J J ℂ

theorem smul_prod (ts : List I) (w : I → ℂ) (F : I → Square J) :
    (ts.map (fun i => w i • F i)).prod = (ts.map w).prod • (ts.map F).prod := by sorry

variable [Fintype I] [DecidableEq I] [Fintype X]

theorem product_expansion (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (w : I → X → ℂ) (F : I → X → Square J) :
    (ts.map (fun i => ∑ b, w i b • F i b)).prod =
      ∑ f : I → X, (∏ i, w i (f i)) • (ts.map (fun i => F i (f i))).prod := by sorry

theorem two_sided (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (a b : I → X → ℂ) (F : I → X → X → Square J) :
    (ts.map (fun i => ∑ z, ∑ w, (a i z * conj (b i w)) • F i z w)).prod =
      ∑ z : I → X, ∑ w : I → X, ((∏ i, a i (z i)) * conj (∏ i, b i (w i))) •
        (ts.map (fun i => F i (z i) (w i))).prod := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact pre- and post-circuits with arbitrary shared scratch -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparsePlace (tailBits rowWidth signal InBasis withRow)
open PulseCompact (gridBits defect)
open PulseRoutePlace (DataRow)
open PulseSlot (Header)
open Control (flat place pack)
open ShuffleLift (slot)
open scoped ComplexConjugate
variable {n M κ k m B τ : ℕ}

def wires (e : n ≤ M) : Layout M n (M-n) :=
  (flat n (M-n)).trans (finCongr (Nat.add_sub_of_le e))

def extend (e : n ≤ M) (C : Circuit n) := place (wires e) C

theorem extend_length (e : n ≤ M) (C : Circuit n) : (extend e C).length = C.length := by sorry

theorem extend_action (e : n ≤ M) (C : Circuit n) (v : Space n) :
    run (extend e C) (ReachPad e v) = ReachPad e (run C v) := by sorry

def rotated (e : n ≤ M) (P : Circuit n) (V : Circuit M) : Circuit M :=
  extend e P ++ V ++ dagger (extend e P)

theorem rotated_length (e : n ≤ M) (P : Circuit n) (V : Circuit M) :
    (rotated e P V).length = 2*P.length + V.length := by sorry

theorem rotated_clean (e : n ≤ M) (P : Circuit n) (V : Circuit M) :
    InBasis P e V (rotated e P V) := by sorry

theorem rotated_entry (e : n ≤ M) (P : Circuit n) (V : Circuit M) (x y : Space M) :
    ⟪y,run (rotated e P V) x⟫_ℂ = ⟪run (extend e P) y,run V (run (extend e P) x)⟫_ℂ := by sorry

theorem slot_tail (e : n ≤ M) (s : Bits (M-n)) (x : Bits n) :
    slot (wires e) s (ket x) = ket (tailBits (Nat.add_sub_of_le e) x s) := by sorry

def amp (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :=
  column P q a (digitBits b)

theorem four_columns (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : Word (4*κ)) :
    column P q a = ∑ b : Word (4*κ), amp P q a b • ket (digitBits b) := by sorry

def rowKet (h : rowWidth k m B κ τ ≤ M) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*κ)) (s : Bits (M-rowWidth k m B κ τ)) :=
  ket (tailBits (Nat.add_sub_of_le h) (code (signal c a,x)) s)

theorem retained_dirty (h : rowWidth k m B κ τ ≤ M) (P : Circuit (gridBits 1 1 κ))
    (q : Bool) (c : Header τ) (x : DataRow 0 k m B) (a : Word (4*κ))
    (s : Bits (M-rowWidth k m B κ τ)) :
    run (extend h (rowChange k m B τ P q)) (rowKet h c x a s) =
      ∑ b : Word (4*κ), amp P q a b • rowKet h c x b s := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact conjugation formula for all active and passive row matrices -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth signal)
open PulseCompact (gridBits)
open PulseRoutePlace (DataRow)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {κ k m B τ M : ℕ}

theorem amp_orthogonal (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    ∑ z, amp P q a z * conj (amp P q b z) = if a = b then 1 else 0 := by sorry

abbrev Scratch (k m B κ τ M : ℕ) := Bits (M-rowWidth k m B κ τ)

def rowMatrix (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : DataRow 0 k m B) (a b : Word (4*κ)) : Square (Scratch k m B κ τ M) :=
  Matrix.of fun s t => ⟪rowKet h c y b t,run V (rowKet h c x a s)⟫_ℂ

theorem row_conjugate (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (x y : DataRow 0 k m B) (a b : Word (4*κ)) :
    rowMatrix h (rotated h (rowChange k m B τ P q) V) c x y a b =
      ∑ z, ∑ w, (amp P q a z * conj (amp P q b w)) • rowMatrix h V c x y z w := by sorry

theorem passive_conjugate {S : Type} [Fintype S] [DecidableEq S]
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    (if a = b then (1 : Square S) else 0) =
    ∑ z : Word (4*κ), ∑ w : Word (4*κ),
      (amp P q a z * conj (amp P q b w)) • (if z = w then (1 : Square S) else 0) := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A sweep is an ordered product of matrices on the shared scratch -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes request occupied)
open PulseSparsePlace (rowWidth signal tailBits)
open PulseRoute (Source mask)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k m K B τ M : ℕ}

def factor (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : Source p 0 k) (i : Word p) (a b : Word (4*κ)) : Square (Scratch k m B κ τ M) :=
  if i ∈ occupied (request K x) then
    rowMatrix h V c (subword m B i x) (subword m B i y) a b
  else if a = b then 1 else 0

def product (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) (ts : List (Word p)) :=
  (ts.map (fun i => factor K h V c x y i (z i) (w i))).prod

theorem product_cons (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) (i : Word p)
    (ts : List (Word p)) :
    product K h V c x y z w (i::ts) =
      factor K h V c x y i (z i) (w i) * product K h V c x y z w ts := by sorry

theorem product_apply (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) (ts : List (Word p))
    (s t : Scratch k m B κ τ M) :
    product K h V c x y z w ts s t =
      if ∀ i ∈ ts, i ∉ occupied (request K x) → z i = w i then
        transfer h V ((ts.filter (fun i => decide (i ∈ occupied (request K x)))).map
          (fun i => (addressPort m B c z x i,addressPort m B c w y i))) s t
      else 0 := by sorry

def dataMatch (K B : ℕ) (x y : Source p 0 k) :=
  mask x = mask y ∧ saved B (request K x) x = saved B (request K x) y

theorem kernel_product (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    rowKernel K h V c z w x y =
      if dataMatch K B x y then
        product K h V c x y z w (List.finRange (2^p)) (zeros _) (zeros _)
      else 0 := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Logical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factorwise conjugation on every logical address, with shared work -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes request occupied)
open PulseSparsePlace (rowWidth)
open PulseCompact (gridBits)
open PulseRoute (Source)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k l m K B τ M : ℕ}

def tensor (P : Circuit (gridBits 1 1 κ)) (q : Bool) (z v : Modes p (4*κ)) :=
  ∏ i, amp P q (z i) (v i)

theorem factor_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (i : Word p) (a b : Word (4*κ)) :
    factor K h (rotated h (rowChange k m B τ P q) V) c x y i a b =
      ∑ u, ∑ v, (amp P q a u * conj (amp P q b v)) • factor K h V c x y i u v := by sorry

theorem product_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    product K h (rotated h (rowChange k m B τ P q) V) c x y z w (List.finRange (2^p)) =
    ∑ u, ∑ v, (tensor P q z u * conj (tensor P q w v)) •
      product K h V c x y u v (List.finRange (2^p)) := by sorry

theorem rowKernel_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    rowKernel K h (rotated h (rowChange k m B τ P q) V) c z w x y =
      ∑ u, ∑ v, (tensor P q z u * conj (tensor P q w v)) * rowKernel K h V c u v x y := by sorry

def Change (P : Circuit (gridBits 1 1 κ)) (q : Bool) (A D : Kernel p k l κ) : Prop :=
  ∀ i j, A i j = ∑ u, ∑ v, (tensor P q i.1 u * conj (tensor P q j.1 v)) * D (u,i.2) (v,j.2)

theorem first_change (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ) :
    Change P q (ordinary p l K h (rotated h (rowChange k m B τ P q) V) c)
      (ordinary p l K h V c) := by sorry

theorem second_change (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ) :
    Change P q (other p k K h (rotated h (rowChange l m B τ P q) V) c)
      (other p k K h V c) := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unitary tensor change on all logical modes and arbitrary attached data -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits)
open scoped ComplexConjugate
variable {p κ k l : ℕ}

theorem tensor_orthogonal (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (z w : Modes p (4*κ)) :
    ∑ v, tensor P q z v * conj (tensor P q w v) = if z = w then 1 else 0 := by sorry

def turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => ∑ u : Modes p (4*κ), x (u,i.2) * tensor P q u i.1

theorem turn_apply (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (i : Dense p k l κ) : turn P q x i = ∑ u, x (u,i.2) * tensor P q u i.1 := by sorry

theorem sum_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (f : Dense p k l κ → ℂ) :
    ∑ i, turn P q x i * f i =
      ∑ i, x i * ∑ u, tensor P q i.1 u * f (u,i.2) := by sorry

theorem sum_turn_conj (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (f : Dense p k l κ → ℂ) :
    ∑ i, conj (turn P q x i) * f i =
      ∑ i, conj (x i) * ∑ u, conj (tensor P q i.1 u) * f (u,i.2) := by sorry

theorem inner_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x y : Vec p k l κ) :
    ⟪turn P q y,turn P q x⟫_ℂ = ⟪y,x⟫_ℂ := by sorry

theorem turn_norm (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ) :
    ‖turn P q x‖ = ‖x‖ := by sorry

theorem turn_vacuum (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : PulseSparseBridge.Data p k l) (i : Dense p k l κ) :
    turn P q (vacuum κ v) i = v i.2 * tensor P q 0 i.1 := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Inner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact defect identity before and after the full oscillator change of basis -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k l m K B τ M : ℕ}

theorem bilinear (A : Kernel p k l κ) (x y : Vec p k l κ) :
    ⟪y,act A x⟫_ℂ = ∑ i, x i * ∑ j, conj (y j) * A i j := by sorry

theorem Change.inner_eq {P : Circuit (gridBits 1 1 κ)} {q : Bool} {A D : Kernel p k l κ}
    (ha : Change P q A D) (x y : Vec p k l κ) :
    ⟪y,act A x⟫_ℂ = ⟪turn P q y,act D (turn P q x)⟫_ℂ := by sorry

theorem Change.gap_eq {P : Circuit (gridBits 1 1 κ)} {q : Bool} {A D : Kernel p k l κ}
    (ha : Change P q A D) (x y : Vec p k l κ) :
    gap A x y = gap D (turn P q x) (turn P q y) := by sorry

theorem first_reference (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (D : Circuit (M+1)) (hd : Controls V D) (x y : Vec p k l κ) :
    gap (ordinary p l K h (rotated h (rowChange k m B τ P q) V) c) x y =
      ‖defect (referenceProgram p l h D) (Nat.le_add_right _ _)
        (amplitudes (before m K B c) (turn P q x))
        (amplitudes (before m K B c) (turn P q y))‖ := by sorry

theorem second_reference (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (D : Circuit (M+1)) (hd : Controls V D) (x y : Vec p k l κ) :
    gap (other p k K h (rotated h (rowChange l m B τ P q) V) c) x y =
      ‖defect (referenceProgram p k h D) (Nat.le_add_right _ _)
        (amplitudes (after m K B c) (turn P q x))
        (amplitudes (after m K B c) (turn P q y))‖ := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Explicit left and right row circuits for each pulse

The caller supplies both digital gates. They may include read-only
coordinate copies or other work registers. Only their actual lengths
and widths enter this construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls localCost)
open PulseSlot (Header header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

def stage (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) : Kernel p k l κ :=
  if y.1 then other p k K g (rotated g (rowChange l m B τ P y.2.2.1) V) (header dual y s)
  else ordinary p l K f (rotated f (rowChange k m B τ P y.2.2.1) U) (header dual y s)

def coordinateStage (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Kernel p k l κ :=
  if y.1 then other p k K g V (header dual y s)
  else ordinary p l K f U (header dual y s)

theorem stage_gap (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (K : ℕ) (x z : Vec p k l κ) :
    gap (stage p K f g U V P dual y s) x z =
      gap (coordinateStage p K f g U V dual y s) (turn P y.2.2.1 x) (turn P y.2.2.1 z) := by sorry

def perStep (p K t T u τ a b : ℕ) :=
  overhead p (Nat.clog 2 K) t T (2*u) τ (2*localCost u + max a b)

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ U.length V.length) := by sorry

theorem physical_path (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ A, ∃ e : width (Basis p (t*K) k l (2*u)) ≤ A, ∃ C : Circuit A,
      C.length ≤ t*(K*perStep p K t T u τ U.length V.length) ∧
      Track 0 K t (fun i => stage p K f g U V P dual (y i) (s i)) e C := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sparse time sequence charged against dense digital reference circuits

The full dense word and oscillator amplitudes can be correlated at every
time. Only the initial and final digits are required to be the vacuum.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

def digitalError (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ) :=
  gap (coordinateStage p K f g U V dual y s) (turn P y.2.2.1 x) (turn P y.2.2.1 z)

theorem digital_first (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ)
    (hy : y.1 = false) (D : Circuit (M+1)) (hd : Controls U D) :
    digitalError K f g U V P dual y s x z =
      ‖defect (referenceProgram p l f D) (Nat.le_add_right _ _)
        (amplitudes (before m K B (header dual y s)) (turn P y.2.2.1 x))
        (amplitudes (before m K B (header dual y s)) (turn P y.2.2.1 z))‖ := by sorry

theorem digital_second (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ)
    (hy : y.1 = true) (D : Circuit (N+1)) (hd : Controls V D) :
    digitalError K f g U V P dual y s x z =
      ‖defect (referenceProgram p k g D) (Nat.le_add_right _ _)
        (amplitudes (after m K B (header dual y s)) (turn P y.2.2.1 x))
        (amplitudes (after m K B (header dual y s)) (turn P y.2.2.1 z))‖ := by sorry

def price (p K t T u τ a b : ℕ) :=
  2*boundaryRate p t (2*u) + t*perStep p K t T u τ a b

theorem schedule (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ A, ∃ e : width (Words p k l) ≤ A, ∃ C : Circuit A,
      C.length ≤ K*price p K t T u τ U.length V.length ∧
      ∀ (v w : PulseSparseBridge.Data p k l) (x : ℕ → Vec p k l (2*u)),
        x 0 = vacuum (2*u) v → x t = vacuum (2*u) w →
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt t * ∑ i ∈ Finset.range t, digitalError K f g U V P dual (y i) (s i)
            (x i) (x (i+1)) := by sorry

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Sample Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual cell coordinates and the logical four-digit words are equivalent -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes fuse unfuse)
open PulseSparsePlace (signal cellDigits cell_fields fields planes lanes)
open PulseCoordinate (Axis)
open PulseCompact (gridCode grid_inj)
open HaarDynamics (PulseChoice)
variable {p κ τ : ℕ}

abbrev Cells (p κ : ℕ) := Axis (2^p) 1 → ZMod (2^κ)
abbrev Cell (κ : ℕ) := Axis 1 1 → ZMod (2^κ)

def axes (p : ℕ) : Word p × Axis 1 1 ≃ Axis (2^p) 1 where
  toFun i := ((i.2.1.1,i.1,i.2.1.2.2.1,i.2.1.2.2.2),i.2.2)
  invFun i := (i.1.2.1,(i.1.1,0,i.1.2.2.1,i.1.2.2.2),i.2)
  left_inv := by
    rintro ⟨a,⟨q,g,i,j⟩,b⟩
    fin_cases g
    rfl
  right_inv _ := rfl

def restrict (z : Cells p κ) (i : Word p) : Cell κ := fun a => z (axes p (i,a))

def digits (z : Cells p κ) : Modes p (4*κ) := fun a => fuse (cellDigits a z)

theorem digits_signal (z : Cells p κ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (s : BitVec (τ+2)) :
    signal (PulseSlot.header dual y s) (digits z i) = PulseSlot.signals (w:=0) i dual y s z := by sorry

theorem digits_cell (z : Cells p κ) (i : Word p) :
    digitBits (digits z i) = gridCode (restrict z i) := by sorry

theorem digits_inj : Function.Injective (digits (p:=p) (κ:=κ)) := by sorry

def cellEquiv (p κ : ℕ) : Cells p κ ≃ Modes p (4*κ) :=
  Equiv.ofBijective digits (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨digits_inj,?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,
      PulseGrid.axes,← pow_mul,← pow_mul]
    congr 1
    ring)

theorem restrict_update (z : Cells p κ) (i : Word p) (a : Axis 1 1) (u : ZMod (2^κ)) :
    restrict (Function.update z (axes p (i,a)) u) i = Function.update (restrict z i) a u := by sorry

theorem restrict_other (z : Cells p κ) (i j : Word p) (a : Axis 1 1) (u : ZMod (2^κ))
    (hne : j ≠ i) : restrict (Function.update z (axes p (i,a)) u) j = restrict z j := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Vector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Isometric conversion from the paper's digital samples to the full mode space -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseSparse (Modes)
open PulseGrid (Digital)
open HaarLoops (States)
variable {p k l κ : ℕ}

def toVec (p k l κ : ℕ) : Digital (2^κ) k l (2^p) 1 →ₗᵢ[ℂ] Vec p k l κ where
  toFun v := WithLp.toLp 2 fun i => (v ((cellEquiv p κ).symm i.1)).val i.2
  map_add' v w := by ext i; rfl
  map_smul' a v := by ext i; rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_equiv (cellEquiv p κ).symm _ _ ?_
    intro z
    exact (EuclideanSpace.norm_sq_eq (v ((cellEquiv p κ).symm z)).val).symm

theorem toVec_apply (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    toVec p k l κ v (digits z,i) = (v z).val i := by sorry

theorem turn_additive (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x y : Vec p k l κ) :
    turn P q (x+y) = turn P q x + turn P q y := by sorry

theorem turn_scalars (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : ℂ) (x : Vec p k l κ) :
    turn P q (a • x) = a • turn P q x := by sorry

def isometry (p k l : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Vec p k l κ →ₗᵢ[ℂ] Vec p k l κ where
  toFun := turn P q
  map_add' := turn_additive P q
  map_smul' := turn_scalars P q
  norm_map' := turn_norm P q

def basis (p k l : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Vec p k l κ ≃ₗᵢ[ℂ] Vec p k l κ :=
  LinearIsometryEquiv.ofSurjective (isometry p k l P q)
    (LinearMap.surjective_of_injective (f:=(isometry p k l P q).toLinearMap)
      (isometry p k l P q).injective)

def fromCells (P : Circuit (gridBits 1 1 κ)) (q : Bool) (p k l : ℕ) :
    Digital (2^κ) k l (2^p) 1 →ₗᵢ[ℂ] Vec p k l κ :=
  (basis p k l P q).symm.toLinearIsometry.comp (toVec p k l κ)

theorem turn_fromCells (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P q (fromCells P q p k l v) = toVec p k l κ v := by sorry

theorem cell_amplitude (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    turn P q (fromCells P q p k l v) (digits z,i) = (v z).val i := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recovering the original letters from a saved overflow word and the
collection of short subwords, with one arbitrary row withheld. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

theorem occupied_at (hk : k ≤ K) (x : Source p 0 k) (i : Fin k) :
    mask x i ∈ occupied (request K x) := by sorry

theorem card_mask {x y : Source p 0 k} (hm : mask x = mask y) (a : Word p) :
    (packed a x).1.card = (packed a y).1.card := by sorry

theorem single_row (q : Requests p m) (hu : PulseRoute.Unique q) (ht : q t = some a)
    (x : Source p 0 k) (B : ℕ) : (bank B q x).2 t = subword m B a x := by sorry

theorem read_subword (x : Source p 0 k) (i : Fin k) (hl : (packed (mask x i) x).1.card ≤ B) :
    ∃ j : Fin B, (position (allGroups p) x i).val = j.val ∧
      (subword m B (mask x i) x).2 j = PulseRoute.body (x i) := by sorry

theorem body_ext {x y : Source p 0 k} (hm : mask x = mask y) (i : Fin k)
    (hb : PulseRoute.body (x i) = PulseRoute.body (y i)) : x i = y i := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Axes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A complete order of all axes, grouped four at a time -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparsePlace (order)
open PulseCoordinate (Axis)
variable {p : ℕ}

def block (i : Word p) := order.map (fun a => axes p (i,a))

def sequence (p : ℕ) := (List.finRange (2^p)).flatMap block

theorem mem_block (i : Word p) (a : Axis (2^p) 1) :
    a ∈ block i ↔ ((axes p).symm a).1 = i := by sorry

theorem block_nodup (i : Word p) : (block i).Nodup := by sorry

theorem sequence_nodup (p : ℕ) : (sequence p).Nodup := by sorry

theorem sequence_mem (p : ℕ) (a : Axis (2^p) 1) : a ∈ sequence p := by sorry

theorem sequence_finset (p : ℕ) : (sequence p).toFinset = Finset.univ := by sorry

theorem sequence_perm (p : ℕ) :
    (sequence p).Perm (Finset.univ : Finset (Axis (2^p) 1)).toList := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two equivalent descriptions of the information outside an active address. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

open PulseSparseBridge (saved)

def fixedOutside (a : Word p) (B : ℕ) (x y : Source p 0 k) : Prop :=
  mask x = mask y ∧ (∀ i, mask x i ≠ a → x i = y i) ∧
    ((packed a x).1.card > B → x = y)

def sameRows (K m B : ℕ) (a : Word p) (x y : Source p 0 k) : Prop :=
  mask x = mask y ∧ saved B (request K x) x = saved B (request K y) y ∧
    ∀ d ∈ occupied (request K x), d ≠ a → subword m B d x = subword m B d y

theorem retrieve_body {x y : Source p 0 k} (hm : mask x = mask y) (i : Fin k)
    (hl : (packed (mask x i) x).1.card ≤ B)
    (he : subword m B (mask x i) x = subword m B (mask x i) y) : x i = y i := by sorry

theorem sameRows.outside {x y : Source p 0 k} (hk : k ≤ K)
    (h : sameRows K m B a x y) : fixedOutside a B x y := by sorry

theorem fixedOutside.rows {x y : Source p 0 k} (hk : k ≤ K)
    (h : fixedOutside a B x y) : sameRows K m B a x y := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample DFT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A global one-axis Fourier step is the corresponding local row step -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCoordinate (Axis)
open PulseCompact (gridBits gridCode)
open PulseGrid (Digital axisDFT axis_eval axisCircuit axis_at gridSequence gridDFTList)
open HaarLoops (States)
open Finset
variable {p k l κ : ℕ}

abbrev Profiles (p κ : ℕ) := Modes p (4*κ) → Word p → Space (gridBits 1 1 κ)

def weight (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ) :=
  ∏ i, a i (gridCode (restrict z i))

theorem weight_at (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ) (i : Word p) :
    weight a z = a i (gridCode (restrict z i)) *
      ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) := by sorry

theorem weight_update (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ)
    (i : Word p) (v : Space (gridBits 1 1 κ)) :
    weight (Function.update a i v) z =
      v (gridCode (restrict z i)) * ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) := by sorry

theorem weight_coord (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ)
    (i : Word p) (e : Axis 1 1) (b : ZMod (2^κ)) :
    weight a (Function.update z (axes p (i,e)) b) =
      a i (gridCode (Function.update (restrict z i) e b)) *
        ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) := by sorry

theorem weight_axis (hκ : 0 < κ) (a : Word p → Space (gridBits 1 1 κ))
    (z : Cells p κ) (i : Word p) (e : Axis 1 1) :
    weight (Function.update a i (run (axisCircuit κ e) (a i))) z =
      ∑ b, Grid.gridDFT (z (axes p (i,e))) b * weight a (Function.update z (axes p (i,e)) b) := by sorry

def Holds (x : Vec p k l κ) (a : Profiles p κ) (v : Digital (2^κ) k l (2^p) 1) :=
  ∀ z i, (v z).val i = ∑ w, x (w,i) * weight (a w) z

def coordinate (i : Words p k l) : States k l (2^p) 1 →ₗ[ℂ] ℂ where
  toFun v := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem axis_value (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ)
    (i : Words p k l) (e : Axis (2^p) 1) :
    (axisDFT (2^κ) _ e v z).val i =
      ∑ b, Grid.gridDFT (z e) b * (v (Function.update z e b)).val i := by sorry

theorem Holds.axis {x : Vec p k l κ} {a : Profiles p κ} {v : Digital (2^κ) k l (2^p) 1}
    (hv : Holds x a v) (hκ : 0 < κ) (i : Word p) (e : Axis 1 1) :
    Holds x (fun w => Function.update (a w) i (run (axisCircuit κ e) (a w i)))
      (axisDFT (2^κ) _ (axes p (i,e)) v) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A one-request comparison table is sufficient. Its idle bits have exactly
the same equality relation as the physical table's inactive data rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

def ticket (t : Fin m) (a : Word p) : Requests p m :=
  fun i => if i = t then some a else none

theorem ticket_self (t : Fin m) (a : Word p) : ticket t a t = some a := by sorry

theorem ticket_unique (t : Fin m) (a : Word p) : PulseRoute.Unique (ticket t a) := by sorry

theorem idle_stored (t : Fin m) (x : Source p 0 k) (i : Fin k) (hi : mask x i ≠ a) (B : ℕ) :
    spill B (ticket t a) x i = PulseRoute.body (x i) := by sorry

theorem ticket_outside (t : Fin m) {x y : Source p 0 k} :
    rest (ticket t a) t B x = rest (ticket t a) t B y ↔ fixedOutside a B x y := by sorry

theorem rows_iff (t : Fin m) (hk : k ≤ K) (x y : Source p 0 k) :
    sameRows K m B a x y ↔ rest (ticket t a) t B x = rest (ticket t a) t B y := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Transform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual positions and momenta at every group, including previously occupied modes -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseSparsePlace (order)
open PulseCoordinate (Axis)
open PulseCompact (gridBits)
open PulseGrid (Digital axisDFT axisCircuit gridSequence gridDFTList)
open HaarLoops (States)
variable {p k l κ : ℕ} {x : Vec p k l κ} {a : Profiles p κ}
  {v : Digital (2^κ) k l (2^p) 1}

theorem Holds.localList (hv : Holds x a v) (hκ : 0 < κ) (i : Word p) (s : List (Axis 1 1)) :
    Holds x (fun w => Function.update (a w) i (run (gridSequence κ s) (a w i)))
      (gridDFTList (2^κ) _ (s.map fun e => axes p (i,e)) v) := by sorry

theorem list_append (s t : List (Axis (2^p) 1)) (v : Digital (2^κ) k l (2^p) 1) :
    gridDFTList (2^κ) _ (s++t) v = gridDFTList (2^κ) _ s (gridDFTList (2^κ) _ t v) := by sorry

theorem Holds.groups (hv : Holds x a v) (hκ : 0 < κ) (ts : List (Word p)) (hn : ts.Nodup) :
    Holds x (fun w j => if j ∈ ts then run (gridSequence κ order) (a w j) else a w j)
      (gridDFTList (2^κ) _ (ts.flatMap block) v) := by sorry

def profiles (P : Circuit (gridBits 1 1 κ)) (q : Bool) : Profiles p κ :=
  fun w i => column P q (w i)

theorem profiles_weight (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (w : Modes p (4*κ)) (z : Cells p κ) :
    weight (profiles P q w) z = PulseSparseRotate.tensor P q w (digits z) := by sorry

theorem holds_iff (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Holds x (profiles P q) v ↔ turn P q x = toVec p k l κ v := by sorry

theorem position_momentum (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (hx : turn P false x = toVec p k l κ v) :
    turn P true x = toVec p k l κ (gridDFTList (2^κ) _ (sequence p) v) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Fit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete spectator of a sparse row includes all four digits at every
other oscillator. The retained copy restores the missing local digits. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal read recover recover_signal)
open PulseSparseBridge (request_eq)
variable {v v' : Source p 0 l} {x x' : Source p 0 k} {z z' : Modes p (4*κ)}

theorem fit_outside (c : Header τ)
    (h : Fits [a] (full m K B c z v x) (full m K B c z' v' x'))
    (hs : signal c (z a) = signal c (z' a)) :
    z = z' ∧ v = v' ∧ sameRows K m B a x x' := by sorry

theorem fit_inside (c : Header τ) (ha : a ∈ occupied (request K x))
    (h : sameRows K m B a x x') :
    Fits [a] (full m K B c z v x) (full m K B c z v x') := by sorry

theorem fit_ticket (t : Fin m) (hk : k ≤ K) (c : Header τ) (ha : a ∈ occupied (request K x)) :
    Fits [a] (full m K B c z v x) (full m K B c z' v' x') ∧ signal c (z a) = signal c (z' a) ↔
      z = z' ∧ (v,rest (ticket t a) t B x) = (v',rest (ticket t a) t B x') := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Full forward and inverse Fourier switches between consecutive pulses -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital gridDFTList switch)
open HaarLoops (States)
variable {p k l κ : ℕ}

abbrev gridTransform (p k l κ : ℕ) :=
  gridDFTList (2^κ) (States k l (2^p) 1) (sequence p)

theorem forward (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P true (fromCells P false p k l v) = toVec p k l κ (gridTransform p k l κ v) := by sorry

theorem backward (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P false (fromCells P true p k l v) =
      toVec p k l κ ((gridTransform p k l κ).symm v) := by sorry

theorem transition (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (q q' : Bool)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P q' (fromCells P q p k l v) =
      toVec p k l κ (switch (gridTransform p k l κ) q q' v) := by sorry

theorem transition_error (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (q q' : Bool)
    (v w : Digital (2^κ) k l (2^p) 1) :
    ‖fromCells P q p k l v - fromCells P q' p k l w‖ =
      ‖switch (gridTransform p k l κ) q q' v - w‖ := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Isolated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical controlled slot has a block diagonal clean compression, with
all its omitted work bits accounted for by the full defect. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal read recover recover_signal)
open PulseSparseBridge (request_eq)
variable {v v' : Source p 0 l} {x x' : Source p 0 k} {z z' : Modes p (4*κ)}

open PulseSparsePlace (Live Controls sweep atSlot)
open PulseSparseBridge (entry entry_tail trace sweep_entry)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros ket)
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def noCross (e : width (S × R) ≤ M) (U : Circuit M) : Prop :=
  ∀ i j : S × R, i.1 ≠ j.1 → entry e U i j = 0

theorem noCross_of_copy (e : width (S × R) ≤ M) (U : Circuit M) (W : Circuit (M+width S))
    (hp : protectedRow (signalWire e) U W) :
    noCross (e.trans (Nat.le_add_right _ _)) W := by sorry

theorem isolated_entry [Fintype (S × R)] (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (e : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (hn : noCross e U) (u w : Live E S V A R m)
    (ha : u.1.1.1 t = true) :
    entry (Nat.le_add_right _ _) (atSlot E S V A R t e D) u w =
    if Fits [t] u w ∧ u.1.2 t = w.1.2 t then
      entry e U (PulseSparsePlace.read t u) (PulseSparsePlace.read t w) else 0 := by sorry

theorem skipped_slot (t : Fin m) (e : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (u : Live E S V A R m) (ha : u.1.1.1 t = false) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (ket (code u))
    run (atSlot E S V A R t e D) v = v := by sorry

variable {N : ℕ}
open PulseCompact (totalWidth)
theorem stable_port (k m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m b 0 κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K (2^widthN (k+m)) 2 1 b κ τ + U.length + 2*width (Signals 1 κ τ) ∧
      faithful (w:=0) (by simpa using hb) hb h U e V ∧ noCross e V := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tensor bound for the actual common four-digit preparation -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits gridCode)
open OriginalAlphabet.VacuumGrid (bank bank_norm bank_at prepError cellAmplitude)
open PulseCoordinate (Axis)
open Finset
variable {p k l κ u : ℕ}

abbrev Osc (p κ : ℕ) := EuclideanSpace ℂ (Modes p (4*κ))

def bundle (p : ℕ) (c : Space (gridBits 1 1 κ)) : Osc p κ :=
  WithLp.toLp 2 fun z => ∏ i, c (digitBits (z i))

theorem bundle_apply (p : ℕ) (c : Space (gridBits 1 1 κ)) (z : Modes p (4*κ)) :
    bundle p c z = ∏ i, c (digitBits (z i)) := by sorry

def bundleWires (p κ : ℕ) : Modes p (4*κ) ≃ Bits (width (Word p → BitVec (gridBits 1 1 κ))) :=
  (Equiv.arrowCongr (Equiv.refl (Word p)) (digitEquiv κ)).trans
    (GridTensorCore.read (GridTensor.array (Word p) (gridBits 1 1 κ))).symm

theorem wire_at (p : ℕ) (c : Space (gridBits 1 1 κ)) (z : Modes p (4*κ)) :
    GridTensor.tensor (fun _ : Word p => c) (bundleWires p κ z) = bundle p c z := by sorry

theorem bundle_difference (p : ℕ) (c d : Space (gridBits 1 1 κ)) :
    ‖bundle p c - bundle p d‖ =
      ‖GridTensor.tensor (fun _ : Word p => c) - GridTensor.tensor (fun _ : Word p => d)‖ := by sorry

theorem bundle_bound (p : ℕ) (c d : Space (gridBits 1 1 κ)) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖bundle p c - bundle p d‖ ≤ 2^p * ‖c-d‖ := by sorry

theorem bundle_bank (z : Cells p κ) :
    bundle p (bank κ 1 1) (digits z) = bank κ (2^p) 1 (gridCode z) := by sorry

theorem prepared (p : ℕ) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) :
    ‖bundle p (column P false 0) - bundle p (bank (2*u) 1 1)‖ ≤ prepError u (2^p) 1 := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact labelling of the two spaces used for the one-row comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)

abbrev SparseInput (p k l κ : ℕ) := PulseSparseSample.Cells p κ × HaarTail.PairWords k l (2^p) 1

def fullLabel (m K b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :=
  full m K (b^2) c (digits i.1) i.2.2 i.2.1

def oldLabel (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :=
  concat (gridCode i.1)
    (tableBits (w:=0) (ticket t a) t b (signal c (digits i.1 a)) i.2.1 i.2.2)

theorem fullLabel_inj (m K b : ℕ) (c : Header τ) :
    Function.Injective (fun i : SparseInput p k l κ => code (fullLabel m K b c i)) := by sorry

theorem oldLabel_inj (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) :
    Function.Injective (oldLabel (k:=k) (l:=l) (κ:=κ) t a b c) := by sorry

def tableIndex (i : SparseInput p k l κ) (x : GridAmplitudes k l p 0 κ) := x i.1 i.2

theorem ticket_sum (t : Fin m) (a : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (s : BitVec (τ+2)) (x : GridAmplitudes k l p 0 κ) :
    ketSum (oldLabel (k:=k) (l:=l) (κ:=κ) t a b (header dual y s))
      (fun i => tableIndex i x) = inputGrid (w:=0) (ticket t a) t b a dual y s x := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial and final Gaussian costs in the physical sample convention -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits)
open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open PulseGrid (Digital encodeBasis)
open OriginalAlphabet.VacuumGrid (bank prepError projection)
open scoped ComplexConjugate
variable {p k l κ u : ℕ}

def attach (b : Osc p κ) (v : PulseSparseBridge.Data p k l) : Vec p k l κ :=
  WithLp.toLp 2 fun i => v i.2 * b i.1

theorem attach_norm (b : Osc p κ) (v : PulseSparseBridge.Data p k l) :
    ‖attach b v‖ = ‖b‖ * ‖v‖ := by sorry

theorem attach_sub (b c : Osc p κ) (v : PulseSparseBridge.Data p k l) :
    attach b v - attach c v = attach (b-c) v := by sorry

theorem initial_attach (κ : ℕ) (q : Bool) (v : States k l (2^p) 1) :
    toVec p k l κ (encodeBasis (2^κ) k l (2^p) 1 q ((family k l (2^p) 1).incl (initial _ _ v))) =
      attach (bundle p (bank κ 1 1)) v.val := by sorry

theorem vacuum_attach (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : PulseSparseBridge.Data p k l) :
    turn P q (vacuum κ v) = attach (bundle p (column P q 0)) v := by sorry

def sample (P : Circuit (gridBits 1 1 κ)) (k l p : ℕ) (q : Bool)
    (v : HaarPulse.Pulse.W k l (2^p) 1) :=
  fromCells P q p k l (encodeBasis (2^κ) k l (2^p) 1 q v)

theorem vacuum_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (v : States k l (2^p) 1) :
    ‖vacuum (2*u) v.val - sample P k l p false ((family k l (2^p) 1).incl (initial _ _ v))‖ ≤
      prepError u (2^p) 1 * ‖v‖ := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Old
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit clean matrix of the one-request routing table. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)

def idleTag (t : Fin m) (a : Word p) (b : ℕ) (i : SparseInput p k l κ) :=
  (i.2.2,rest (w:=0) (k:=k) (ticket t a) t (b^2) i.2.1)

def liveTag (m b : ℕ) (c : Header τ) (a : Word p) (i : SparseInput p k l κ) :=
  addressPort m (b^2) c (digits i.1) i.2.1 a

theorem labels_eq (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :
    oldLabel t a b c i = concat (gridCode i.1)
      (concat (code (idleTag t a b i)) (code (liveTag m b c a i))) := by sorry

def align (t : Fin m) (a : Word p) (b : ℕ) (i j : SparseInput p k l κ) : Prop :=
  i.1 = j.1 ∧ idleTag t a b i = idleTag t a b j

theorem unselected_align (hk : k ≤ K) (t : Fin m) (a : Word p) (b : ℕ)
    (i j : SparseInput p k l κ) (ha : a ∉ occupied (request K i.2.1))
    (he : align t a b i j) : i = j := by sorry

theorem old_entry (t : Fin m) (a : Word p) (c : Header τ)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (i j : SparseInput p k l κ) :
    let r := idleWidth k l p 0 m b t
    let d := gridBits (2^p) 1 κ
    coeff (Nat.add_le_add_left (Nat.add_le_add_left e r) d) (beside d (beside r V))
      (ket (oldLabel t a b c i)) (ket (oldLabel t a b c j)) =
      if align t a b i j then entry e V (liveTag m b c a i) (liveTag m b c a j) else 0 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual word basis circuits on the two encoded word registers -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (wordRegister wordRegister_at routeCircuit route_length route_physical)
open PulseSparse (Modes)
open HaarDynamics (PulseChoice chosen)
open HaarLoops (States)
open HaarTail (routeBasis)
open PulseCompact (gridBits)
variable {p k l κ : ℕ}

abbrev DataState (p k l : ℕ) := PulseSparseBridge.Data p k l
abbrev DataGate (p k l : ℕ) := Circuit (width (Words p k l))

theorem word_bijective (p k l : ℕ) : Function.Bijective (code (A:=Words p k l)) := by sorry

theorem word_surj (p k l : ℕ) : Function.Surjective (wordRegister (Words p k l)) := by sorry

def dataEquiv (p k l : ℕ) : DataState p k l ≃ₗᵢ[ℂ] Space (width (Words p k l)) :=
  LinearIsometryEquiv.ofSurjective (wordRegister _) (word_surj p k l)

def action (U : DataGate p k l) : DataState p k l ≃ₗᵢ[ℂ] DataState p k l :=
  (dataEquiv p k l).trans ((run U).trans (dataEquiv p k l).symm)

theorem action_run (U : DataGate p k l) (v : DataState p k l) :
    run U (raw v) = raw (action U v) := by sorry

def wordGate (p k l : ℕ) (y : PulseChoice) : DataGate p k l :=
  routeCircuit k l (b:=p) (t:=0) rfl rfl y

theorem action_route (p k l : ℕ) (dual : Bool) (y : PulseChoice) (v : States k l (2^p) 1) :
    action (wordGate p k l y) v.val =
      (routeBasis k l (chosen 1 ⟨p,rfl⟩ dual y) v).val := by sorry

theorem wordGate_price {K : ℕ} (hk : k ≤ K) (hl : l ≤ K) (p : ℕ) (y : PulseChoice) :
    (wordGate p k l y).length ≤ K*(p+1) := by sorry

def slice (x : Vec p k l κ) (z : Modes p (4*κ)) : DataState p k l :=
  WithLp.toLp 2 fun i => x (z,i)

def words (U : DataGate p k l) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => action U (slice x i.1) i.2

theorem words_slice (U : DataGate p k l) (x : Vec p k l κ) (z : Modes p (4*κ)) :
    slice (words U x) z = action U (slice x z) := by sorry

theorem slice_ext {x y : Vec p k l κ} (h : ∀ z, slice x z = slice y z) : x = y := by sorry

theorem norm_slices (x : Vec p k l κ) : ‖x‖^2 = ∑ z, ‖slice x z‖^2 := by sorry

theorem words_norm (U : DataGate p k l) (x : Vec p k l κ) : ‖words U x‖ = ‖x‖ := by sorry

theorem words_sub (U : DataGate p k l) (x y : Vec p k l κ) :
    words U x - words U y = words U (x-y) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An active row of the sparse reference and the one-row analytic table
have equal matrix elements, including across distinct grid points. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)

def refAt (l : ℕ) (a : Word p) (e : rowWidth k m b 0 κ τ ≤ M) (D : Circuit (M+1)) :=
  atSlot (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m (b^2)) a e D

def activeAt (K : ℕ) (a : Word p) (i : SparseInput p k l κ) : Prop :=
  a ∈ occupied (request K i.2.1)

theorem active_live {i : SparseInput p k l κ} (ha : activeAt K a i) (c : Header τ) :
    PulseSparsePlace.read a (fullLabel m K b c i) = liveTag m b c a i := by sorry

theorem active_alignment (t : Fin m) (hk : k ≤ K) (a : Word p) (b : ℕ) (c : Header τ)
    (i j : SparseInput p k l κ) (ha : activeAt K a i) :
    Fits [a] (fullLabel m K b c i) (fullLabel m K b c j) ∧
        (fullLabel m K b c i).1.2 a = (fullLabel m K b c j).1.2 a ↔ align t a b i j := by sorry

theorem active_entry (t : Fin m) (hk : k ≤ K) (a : Word p) (c : Header τ)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (D : Circuit (M+1))
    (hd : Controls V D) (hn : noCross e V) (i j : SparseInput p k l κ) (ha : activeAt K a i) :
    entry (Nat.le_add_right _ _) (refAt (k:=k) (m:=m) (b:=b) (τ:=τ) (κ:=κ) l a e D)
      (fullLabel m K b c i) (fullLabel m K b c j) =
      if align t a b i j then entry e V (liveTag m b c a i) (liveTag m b c a j) else 0 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lifting the paired-word change without touching the compressed table -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes support rows)
open PulseCompact (gridBits beside beside_length defect)
open PulseSparsePlace (rowWidth)
open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux (turn)
open Control (flat)
open HaarDynamics (PulseChoice)
variable {p m k l κ M K : ℕ}

def basisGate (m κ : ℕ) (U : DataGate p k l) : Circuit (width (Basis p m k l κ)) :=
  beside (width (PulseSparse.Table p (4*κ) m)) U

def tag (m : ℕ) (z : Modes p (4*κ)) : Space (width (Words p k l)) →ₗᵢ[ℂ] HW p m k l κ :=
  slot (GridFlagAux.turn (flat (width (PulseSparse.Table p (4*κ) m)) (width (Words p k l))))
    (code (rows m z (support z)))

theorem encoded (m : ℕ) (x : Vec p k l κ) :
    encode m x = ∑ z, tag m z (raw (slice x z)) := by sorry

theorem basisGate_action (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    run (basisGate m κ U) (encode m x) = encode m (words U x) := by sorry

theorem basisGate_length (m κ : ℕ) (U : DataGate p k l) :
    (basisGate m κ U).length = U.length := by sorry

theorem slice_project (m : ℕ) (x : Vec p k l κ) (z : Modes p (4*κ)) :
    slice (project m x) z = if (support z).card ≤ m then slice x z else 0 := by sorry

theorem words_project (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    words U (project m x) = project m (words U x) := by sorry

theorem words_tail (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    tail m (words U x) = tail m x := by sorry

theorem slice_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (z : Modes p (4*κ)) :
    slice (PulseSparseRotate.turn P q x) z =
      ∑ w, PulseSparseRotate.tensor P q w z • slice x w := by sorry

theorem words_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (U : DataGate p k l) (x : Vec p k l κ) :
    PulseSparseRotate.turn P q (words U x) = words U (PulseSparseRotate.turn P q x) := by sorry

theorem word_charge {r : ℕ} {A : Kernel p k l κ}
    {e : width (Basis p m k l κ) ≤ M} {C : Circuit M}
    (hc : Represents m K A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (U : DataGate p k l) (x y : Vec p k l κ) :
    ‖defect (rotated e (basisGate m κ U) C) e
      (encode m (project r x)) (encode m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A (words U x) (words U y))^2 := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One controlled address on the full logical mode space is no worse than
the same row with a separate copy of every digit and all idle letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)
open HaarTail

def referenceState (m K b : ℕ) (c : Header τ) (x : GridAmplitudes k l p 0 κ) :=
  ketSum (fun i : SparseInput p k l κ => code (fullLabel m K b c i)) (fun i => tableIndex i x)

theorem slot_compare (t : Fin m) (hk : k ≤ K) (a : Word p) (dual : Bool)
    (y : PulseChoice) (s : BitVec (τ+2)) (e : rowWidth k m b 0 κ τ ≤ M)
    (V : Circuit M) (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (x x' : GridAmplitudes k l p 0 κ)
    (hfix : ∀ z (i : PairWords k l (2^p) 1), (∀ j, mask (w:=0) (k:=k) (p:=p) i.1 j ≠ a) → x' z i = x z i) :
    let f := referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y s)
    let g := inputGrid (k:=k) (l:=l) (w:=0) (κ:=κ) (ticket t a) t b a dual y s
    let r := idleWidth k l p 0 m b t
    let d := gridBits (2^p) 1 κ
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (τ:=τ) (κ:=κ) l a e D) (Nat.le_add_right _ _)
      (f x) (f x')‖ ≤
    ‖defect (beside d (beside r V)) (Nat.add_le_add_left (Nat.add_le_add_left e r) d)
      (g x) (g x')‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Telescoping with real data routing, moving capacity and approximate endpoints

The initial error may already have mass outside the zero-occupation
subspace. The same energy estimate carries this mass through the path.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open Finset
variable {p k l m K κ M N r t : ℕ}

theorem projected_square (x : Vec p k l κ) (v : DataState p k l) (hr : r ≤ m) :
    ‖encode m (vacuum κ v) - encode m (project r x)‖^2 + tail r x ^ 2 =
      ‖vacuum κ v - x‖^2 := by sorry

def accumulated (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (v : DataState p k l) (x : ℕ → Vec p k l κ) (t : ℕ) :=
  ‖vacuum κ v - x 0‖ + ∑ i ∈ range t, gap (A i) (words (R i) (x i)) (words (R i) (x (i+1)))

def Follows (K t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ (v : DataState p k l) (x : ℕ → Vec p k l κ),
    tail (t*K) (x t) ≤ accumulated A R v x t ∧
    ‖defect C e (encode m (vacuum κ v)) (encode m (project (t*K) (x t)))‖^2 ≤
      (t+1:ℝ) * (accumulated A R v x t ^ 2 - tail (t*K) (x t) ^ 2)

theorem follows_base (m K : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l) :
    Follows K 0 A R (le_refl (width (Basis p m k l κ))) [] := by sorry

theorem path (m K t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (n : ℕ → ℕ) (hm : t*K ≤ m) (hc : ∀ i < t, Compiled m K (A i) (n i)) :
    ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
      C.length ≤ ∑ i ∈ range t, (2*(R i).length + n i) ∧ Follows K t A R e C := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On the exact analytic trajectory the idle entries stay fixed for both
orientations. Thus the comparison applies without a circuit promise. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

def sparseLeft (m K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^0)) :=
  referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y (clockWord τ u))
    (wavesLeft (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y v)

theorem ref_stepLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y u
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v := by sorry

def sparseRight (m K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^0)) :=
  referenceState (k:=l) (l:=k) (p:=p) (κ:=κ) m K b (header dual y (clockWord τ u))
    (wavesRight (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y v)

theorem ref_stepRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y u
    ‖defect (refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Removing all oscillator and control registers with both endpoint errors charged -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (finish rowWidth)
open HaarDynamics (PulseChoice)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

theorem Follows.error {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}
    (hc : Follows K t A R e C) (hm : t*K ≤ m)
    (v w : DataState p k l) (x : ℕ → Vec p k l κ) :
    ‖defect C e (encode m (vacuum κ v)) (encode m (vacuum κ w))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t + ‖vacuum κ w - x t‖ := by sorry

theorem finish_path {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Basis p m k l κ) ≤ M} {C : Circuit M}
    (hc : Follows K t A R e C) (hm : t*K ≤ m) :
    ∃ N, ∃ j : width (Words p k l) ≤ N, ∃ W : Circuit N,
      W.length ≤ 2*boundary p m k l κ + C.length ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l κ),
        ‖defect W j (raw v) (raw w)‖ ≤
          Real.sqrt (t+1)*accumulated A R v x t + ‖vacuum κ w - x t‖ := by sorry

def stepPrice (p K t T u τ a b : ℕ) :=
  2*(p+1) + perStep p K t T u τ a b

def allPrice (p K t T u τ a b : ℕ) :=
  2*boundaryRate p t (2*u) + t*stepPrice p K t T u τ a b

theorem circuit (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l (2*u)),
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt (t+1) * (‖vacuum (2*u) v - x 0‖ + ∑ i ∈ range t,
            digitalError K f g U V P dual (y i) (s i)
              (words (wordGate p k l (y i)) (x i)) (words (wordGate p k l (y i)) (x (i+1)))) +
            ‖vacuum (2*u) w - x t‖ := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compare the emitted sparse clock to the ideal unrounded step, including skipped slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

theorem ref_stepLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y sample
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v := by sorry

theorem ref_stepRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y sample
    ‖defect (refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Identification with the wave amplitudes of the actual guarded pulse -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital encodeBasis inBasisCells changeDefect)
open PulseSlot (wavesLeft wavesRight)
open HaarDynamics (PulseChoice chosen)
open HaarPulse.Pulse (W)
open HaarLoops (States)
open HaarTail (routeBasis)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {p k l κ : ℕ}

def wave (κ p k l : ℕ) (y : PulseChoice) (v : W k l (2^p) 1) : Vec p k l κ :=
  words (wordGate p k l y) (toVec p k l κ (encodeBasis (2^κ) k l (2^p) 1 y.2.2.1 v))

theorem toVec_slice (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) :
    slice (toVec p k l κ v) (digits z) = (v z).val := by sorry

theorem wave_at (κ : ℕ) (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1)
    (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) =
      (routeBasis k l (chosen 1 ⟨p,rfl⟩ dual y)
        (encodeBasis (2^κ) k l (2^p) 1 y.2.2.1 v z)).val i := by sorry

theorem wave_left (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) = wavesLeft (w:=0) κ hg dual y v z i := by sorry

theorem wave_right (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) = wavesRight (w:=0) κ hg dual y v z i.swap := by sorry

theorem wave_difference (κ : ℕ) (dual : Bool) (y : PulseChoice) (v w : W k l (2^p) 1) :
    ‖wave κ p k l y v - wave κ p k l y w‖ =
      ‖inBasisCells κ k l (chosen 1 ⟨p,rfl⟩ dual y) v -
        inBasisCells κ k l (chosen 1 ⟨p,rfl⟩ dual y) w‖ := by sorry

theorem wave_change (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (y : PulseChoice)
    (v : W k l (2^p) 1) :
    ‖turn P y.2.2.1 (words (wordGate p k l y) (sample P k l p false v)) -
      wave κ p k l y v‖ =
      ‖changeDefect (2^κ) (sequence p) false y.2.2.1 v‖ := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Square-summable charges over arbitrary reference systems and retained seeds -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (CoherentBound coherent_add coherent_zero)
open Finset
open scoped Real
variable {I E F : Type*} {n : ℕ} {ε δ : ℝ}

theorem dominate [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : I → Fin n → E} {g : I → Fin n → F}
    (h : CoherentBound f ε) (he : ∀ i z, ‖g i z‖ ≤ ‖f i z‖) :
    CoherentBound g ε := by sorry

theorem as_norm [NormedAddCommGroup E] {f : I → Fin n → E}
    (h : CoherentBound f ε) : CoherentBound (fun i z => ‖f i z‖) ε := by sorry

theorem scale {f : I → Fin n → ℝ} (h : CoherentBound f ε) {c : ℝ} (hc : 0 ≤ c) :
    CoherentBound (fun i z => c * f i z) (c*ε) := by sorry

theorem sum_charges (t : ℕ) (f : ℕ → I → Fin n → ℝ) (d : ℕ → ℝ)
    (h : ∀ j < t, CoherentBound (f j) (d j)) :
    CoherentBound (fun i z => ∑ j ∈ range t, f j i z) (∑ j ∈ range t, d j) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A one-step estimate in terms of the digital reference, guard, and grid changes -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital encodeBasis inBasisCells changeDefect)
open PulseSparsePlace (rowWidth control)
open HaarDynamics (PulseChoice chosen)
open HaarPulse.Pulse (W)
variable {p m k l κ K B τ M N : ℕ}

theorem gap_triangle {A : Kernel p k l κ} (ha : Compared A) (x u v y : Vec p k l κ) :
    gap A x y ≤ ‖x-u‖ + gap A u v + ‖v-y‖ := by sorry

theorem coordinate_compared (p K : ℕ) (f : rowWidth k m B κ τ ≤ M)
    (g : rowWidth l m B κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compared (coordinateStage p K f g U V dual y s) := by sorry

def comparison (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (x z : W k l (2^p) 1) :=
  gap (coordinateStage p K f g U V dual y s) (wave κ p k l y x) (wave κ p k l y z)

def drift (p k l κ : ℕ) (y : PulseChoice) (v : W k l (2^p) 1) :=
  ‖changeDefect (2^κ) (sequence p) false y.2.2.1 v‖

theorem local_error (hκ : 0 < κ) (K : ℕ) (f : rowWidth k m B κ τ ≤ M)
    (g : rowWidth l m B κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (x z w : W k l (2^p) 1) :
    digitalError K f g U V P dual y s
      (words (wordGate p k l y) (sample P k l p false x))
      (words (wordGate p k l y) (sample P k l p false w)) ≤
    drift p k l κ y x + comparison p K f g U V dual y s x z +
      ‖wave κ p k l y z - wave κ p k l y w‖ + drift p k l κ y w := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Waves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum over all physical modes by the exact grid-to-digits bijection,
with the second orientation exchanging the word factors. -/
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
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (amplitudes before after)
open PulseSparseSample (wave cellEquiv)
open NandCompiler (ket)

theorem wave_before (m K b κ : ℕ) (c : Header τ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1) :
    amplitudes (before m K (b^2) c) (wave κ p k l y v) =
      ketSum (fun i : SparseInput p k l κ => code (fullLabel m K b c i))
        (fun i => tableIndex i (wavesLeft (k:=k) (l:=l) (w:=0) κ hg dual y v)) := by sorry

theorem wave_after (m K b κ : ℕ) (c : Header τ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1) :
    amplitudes (after m K (b^2) c) (wave κ p k l y v) =
      ketSum (fun i : SparseInput p l k κ => code (fullLabel m K b c i))
        (fun i => tableIndex i (wavesRight (k:=k) (l:=l) (w:=0) κ hg dual y v)) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix estimates suffice even with an arbitrary external reference. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.PulseSlot
open Model HaarTail PulseGrid PulseCompact
open scoped Classical
universe u
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {m n N d : ℕ} {I : Type u} {J : Type}

theorem chain_flatten (C : J → Circuit N) (l : List J) :
    chain C l = l.reverse.flatMap C := by sorry

theorem sweep_coherent (h : n ≤ N) (A : E → Space n) (C : Fin m → Circuit N)
    (T : Fin m → E ≃ₗᵢ[ℂ] E) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (x : I → Fin d → E) (δ : ℝ)
    (cost : Fin m → E → ℝ)
    (hst : ∀ a u, ‖defect (C a) h (A u) (A (T a u))‖ ≤ cost a u)
    (he : ∀ a (l : List (Fin m)), let r := fun i => ∑ z, (cost a (groupProduct T l (x i z)))^2
      Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    CoherentBound (fun i z => ‖defect ((List.finRange m).flatMap C) h (A (x i z))
      (A (groupProduct T Finset.univ.toList (x i z)))‖) (m*δ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cumulative reference-system error for one sparse circuit -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

universe ι

theorem empty_defect (κ : ℕ) (v w : DataState p k l) :
    ‖defect [] le_rfl (raw v) (raw w)‖ = ‖vacuum κ v - vacuum κ w‖ := by sorry

theorem assemble (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) (hu : 0 < u) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} {d : ℕ} (v w : I → Fin d → DataState p k l)
        (x z : ℕ → I → Fin d → W k l (2^p) 1)
        (a b : ℝ) (α δ γ β : ℕ → ℝ),
        CoherentBound (fun i q => vacuum (2*u) (v i q) - sample P k l p false (x 0 i q)) a →
        CoherentBound (fun i q => vacuum (2*u) (w i q) - sample P k l p false (x t i q)) b →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x j i q)) (α j)) →
        (∀ j < t, CoherentBound (fun i q => comparison p K f g U V dual (y j) (s j)
          (x j i q) (z j i q)) (δ j)) →
        (∀ j < t, CoherentBound (fun i q => wave (2*u) p k l (y j) (z j i q) -
          wave (2*u) p k l (y j) (x (j+1) i q)) (γ j)) →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x (j+1) i q)) (β j)) →
        CoherentBound (fun i q => defect C e (raw (v i q)) (raw (w i q)))
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The comparison used by the actual sparse trajectory in either orientation. -/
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
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram reference_first reference_second)
open PulseSparseSample (comparison wave)
open PulseSparseRotate (coordinateStage)

theorem compareLeft (K : ℕ) (f : PulseSparsePlace.rowWidth k m (b^2) κ τ ≤ M)
    (g : PulseSparsePlace.rowWidth l m (b^2) κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (D : Circuit (M+1)) (hd : Controls U D)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (s : BitVec (τ+2)) (v w : W k l (2^p) 1) :
    let A := fun x : W k l (2^p) 1 => referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y s)
      (wavesLeft (k:=k) (l:=l) (w:=0) (p:=p) κ hg dual y x)
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l f D
    comparison (k:=k) (l:=l) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p K f g U V dual y s v w =
      ‖defect H (Nat.le_add_right _ _) (A v) (A w)‖ := by sorry

theorem compareRight (K : ℕ) (f : PulseSparsePlace.rowWidth k m (b^2) κ τ ≤ M)
    (g : PulseSparsePlace.rowWidth l m (b^2) κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (D : Circuit (N+1)) (hd : Controls V D)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (s : BitVec (τ+2)) (v w : W k l (2^p) 1) :
    let A := fun x : W k l (2^p) 1 => referenceState (k:=l) (l:=k) (p:=p) (κ:=κ) m K b (header dual y s)
      (wavesRight (k:=k) (l:=l) (w:=0) (p:=p) κ hg dual y x)
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k g D
    comparison (k:=k) (l:=l) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p K f g U V dual y s v w =
      ‖defect H (Nat.le_add_right _ _) (A v) (A w)‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Scan Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent comparison of the entire physical left sweep. -/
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
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes before)

universe u
variable {d : ℕ} {I : Type u}
theorem scanLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=k) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (x : I → Fin d → W k l (2^p) (2^0)) (u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y u
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Scan Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent comparison of the entire physical right sweep. -/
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
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes after)

universe u
variable {d : ℕ} {I : Type u}
theorem scanRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=l) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (x : I → Fin d → W k l (2^p) (2^0)) (u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y u
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Basis changes and grouped pulses on the exact infinite-dimensional prefix -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

def atStep (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ) (h : ℕ) (i : I) (z : Fin dist.n) :
    W k l (2^p) 1 :=
  pulseState (k:=k) (l:=l) (g:=2^p) (r:=1) dual dist (x i)
    ((chosen 1 ⟨p,rfl⟩ dual) ∘ y) time h z

def grouped (p k l L c : ℕ) (dual : Bool) (y : PulseChoice) (time : ℝ) :=
  groupedPulse k l (chosen 1 (g:=2^p) ⟨p,rfl⟩ dual y) (HaarTail.capacity 1 L c) time

theorem prefix_drift (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ 2^p*1*1) (hl : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (q : PulseChoice) (hA : 0 < A) :
    CoherentBound (fun i z => drift p k l (2*clockDepth a A L c) q
      (atStep dual dist x y time h i z)) (Real.exp (-(A*L))) := by sorry

theorem prefix_guard (κ : ℕ) (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ 2^p*1*1) (hl : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let v := atStep dual dist x y time
    let G := grouped p k l L c dual (y h) (time h)
    CoherentBound (fun i z => wave κ p k l (y h) (G (v h i z)) -
      wave κ p k l (y h) (v (h+1) i z)) (2*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Scan Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent sparse scan on a supplied time word. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes before)

universe u
variable {d : ℕ} {I : Type u}
theorem scanLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=k) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (x : I → Fin d → W k l (2^p) (2^0)) (sample u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl sample u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y sample
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Play Sparse Scan Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent sparse scan on a supplied time word. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes after)

universe u
variable {d : ℕ} {I : Type u}
theorem scanRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=l) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (x : I → Fin d → W k l (2^p) (2^0)) (sample u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl sample u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y sample
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gaussian initialization and readout for an arbitrary coherent seed and reference -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared rotated_sq coherent_mono)

def rotatedData (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) : DataState p k l :=
  (rotated dual dist x z).val

theorem sample_distance (P : Circuit (gridBits 1 1 κ)) (x y : W k l (2^p) 1) :
    ‖sample P k l p false x - sample P k l p false y‖ =
      ‖initialGrid κ k l (2^p) 1 false x - initialGrid κ k l (2^p) 1 false y‖ := by sorry

theorem start_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (he : prepError u (2^p) 1 ≤ ε) :
    CoherentBound (fun i z => vacuum (2*u) (rotatedData dual dist (x i) z) -
      sample P k l p false (atStep dual dist x y time 0 i z)) ε := by sorry

theorem end_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (he : prepError u (2^p) 1 ≤ ε)
    (w : I → Fin dist.n → W k l (2^p) 1) {η : ℝ}
    (hw : CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false (w i z) -
      samplePrepared (2*u) k l (2^p) 1 false dual dist (x i) z) η) :
    CoherentBound (fun i z => vacuum (2*u) (rotatedData dual dist (x i) z) -
      sample P k l p false (w i z)) (ε+η) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sparse trace bound with the actual oscillator clock and a prescribed reference error -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

def ReferenceError (p K L c : ℕ) (f : rowWidth k m r (2*u) τ ≤ M)
    (g : rowWidth l m r (2*u) τ ≤ N) (U : Circuit M) (V : Circuit N)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ) (s : ℕ → BitVec (τ+2))
    (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1) (j : ℕ) (δ : ℝ) : Prop :=
  let v := atStep dual dist x y time
  let G := grouped p k l L c dual (y j) (time j)
  CoherentBound (fun i z => comparison p K f g U V dual (y j) (s j)
    (v j i z) (G (v j i z))) δ

def overallError (t : ℕ) (ε η : ℝ) (δ : ℕ → ℝ) :=
  Real.sqrt (t+1) * (ε + ∑ j ∈ range t, (4*ε + δ j)) + (ε + η)

theorem trace (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (hu : u = clockDepth a A L c)
    (hT : T = L^(degree c)) (hh : t ≤ cap L c)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (ht : ∀ i < t, |time i| ≤ duration L c)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x w : I → States k l (2^p) 1)
        (δ : ℕ → ℝ) (η : ℝ),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
        HasSum (fun i => ‖x i‖^2) 1 → HasSum (fun i => ‖w i‖^2) 1 →
        (∀ j < t, ReferenceError p K L c f g U V dual y time s dist x j (δ j)) →
        CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false
          (atStep dual dist x y time t i z) -
          samplePrepared (2*u) k l (2^p) 1 false dual dist (w i) z) η →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Absorbing the sparse projection surcharge in the shared precision -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos)

theorem power_room (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (he : Real.exp (quality A a c + 4*(a+1)) ≤ L) : (2*c)^2 ≤ L := by sorry

theorem sqrt_budget (hL : 240 ≤ L) (h : t ≤ cap L c) (hs : (2*c)^2 ≤ L) :
    7*Real.sqrt (t+1) ≤ Real.exp L := by sorry

theorem absorb_prices {G H E : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (he : 0 ≤ E)
    (h : (t:ℝ) ≤ H) (hs : 7*Real.sqrt (t+1) ≤ Real.exp L)
    {δ : ℕ → ℝ} (hd : ∀ j < t, δ j ≤ G * E) :
    Real.sqrt (t+1)*(E + ∑ j ∈ range t, (4*E + δ j)) + E ≤
      Real.exp L * (H*(G*E)) := by sorry

theorem budget (hg : 2^p = Moments.groupCount K (bits L c D))
    (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hA : 0 < A) (he : Real.exp (quality A a c + 4*(a+1)) ≤ L)
    (hh : t ≤ cap L c) {δ : ℕ → ℝ}
    (hd : ∀ j < t, δ j ≤ (2:ℝ)^p * Real.exp (-(quality A a c*L))) :
    overallError t (Real.exp (-(quality A a c*L))) (Real.exp (-A*L)) δ ≤
      2*Real.exp (-A*L) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse schedule's local error hypothesis follows from the actual
digital group bound, with no vacuum or reference-system restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem sparse_reference (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : achieved.{ι} hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (hs : |time h| ≤ 1) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ (time h)) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot

end
end
