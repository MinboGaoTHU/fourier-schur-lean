import Reference.Arithmetic.ModularOperations
import Reference.Uniformity.ReversibleEvaluation
import Reference.Interactions.CommutatorIdentity
import Reference.Synthesis.PhaseObstruction
import Reference.Synthesis.DenseLibrary
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.CircuitPrimitives.ElementarySeries
import Reference.Hecke.Reduction
import Reference.Foundations.RegisterBlocks
import Reference.MainResults.TransformDefinitions
import Reference.HarmonicAnalysis.FockExpansion
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.QueryCircuits.QueryKeyBase
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.Interactions.PhaseLogCalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.Uniformity.GeneratedCircuits
import Reference.Foundations.FreeWords
import Reference.Discretization.GridCutoffKernel
import Reference.Fourier.CosetCircuits

-- Uniform Digit Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Encoding of two variable binary digits, a spectator flag and a
register used as a zero-test in the controlled phase. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitPhase
open Model NandCompiler RoutingRecord

variable {w m : ℕ}

def bits (x : Word w) : Bits w := fun i => x.val.testBit i.val

theorem bits_bijective (w : ℕ) : Function.Bijective (bits (w := w)) := by sorry

def key (x : Word w) (flag : Bits w) (y : Word w) (t : Bits m) : Bits (w+w+w+m) :=
  join (join (join (bits x) flag) (bits y)) t

end FourierSchur.UniformDigitPhase

end
end

-- Effective Library Seq
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sequential composition of finite stack machines

Two subroutines use disjoint banks. Each intermediate letter moves twice
through the wrapper. The output alphabet of the first machine and the
input alphabet of the second may use different physical representations.
-/
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibrarySeq
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryJoin

variable (A B : Machine)

def callL : Frame A.tm (alphabet A B) (Mode A B) (State A B) :=
  { left A B with label := fun l => match l with
    | some v => .inl v
    | none => .inr (.inr .strip) }

def callR : Frame B.tm (alphabet A B) (Mode A B) (State A B) :=
  { right A B with label := fun l => match l with
    | some v => .inr (.inl v)
    | none => .inr (.inr .second) }

def memoryL : Storage (callL A B) :=
  let s := storeL A B (blank _)
  ⟨s.store,s.at_index,s.update⟩

def memoryR : Storage (callR A B) :=
  let s := storeR A B (blank _)
  ⟨s.store,s.at_index,s.update⟩

def sequence : Mode A B → Cmd A B
  | .inl l => (callL A B).translate (A.tm.m l)
  | .inr (.inl l) => (callR A B).translate (B.tm.m l)
  | .inr (.inr .start) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .start)) (loop A B .copy)
  | .inr (.inr .copy) => takeOne A B (.inr (.inr true)) id
      (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
        (loop A B .copy)) (jump A B (.inl A.tm.main))
  | .inr (.inr .strip) => takeOne A B (.inl A.tm.k₁) A.outputAlphabet
      (.push (.inr (.inr true)) (current A B) (loop A B .strip)) (loop A B .first)
  | .inr (.inr .first) => takeOne A B (.inr (.inr true)) id
      (.push (.inr (.inl B.tm.k₀)) (fun v => B.inputAlphabet.symm (current A B v))
        (loop A B .first)) (jump A B (.inr (.inl B.tm.main)))
  | .inr (.inr .second) => takeOne A B (.inr (.inl B.tm.k₁)) B.outputAlphabet
      (.push (.inr (.inr false)) (current A B) (loop A B .second)) (loop A B .finish)
  | .inr (.inr .finish) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .finish))
      (.load (fun _ => idle A B) .halt)

def seqTM : FinTM2 := { machine A B 0 0 [] with m := sequence A B }

def serial : Machine where
  tm := seqTM A B
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

theorem finite (hA : ∀ i, Finite (A.tm.Γ i)) (hB : ∀ i, Finite (B.tm.Γ i)) :
    ∀ k, Finite ((serial A B).tm.Γ k) := by sorry

abbrev steps := Runs (TM2.step (sequence A B))

def feedA (x y : Tape) : Cfg A B :=
  atOp A B .copy (ins A y) (blank _) [] x

def feedB (x y : Tape) : Cfg A B :=
  atOp A B .first (blank _) (ins B y) [] x

def startA (x : Tape) : Cfg A B :=
  ⟨some (.inl A.tm.main),idle A B,banks A B (ins A x) (blank _) [] []⟩

def startB (x : Tape) : Cfg A B :=
  ⟨some (.inr (.inl B.tm.main)),idle A B,banks A B (blank _) (ins B x) [] []⟩

def collectA (x y : Tape) : Cfg A B :=
  atOp A B .strip (outs A x) (blank _) [] y

def collectB (x y : Tape) : Cfg A B :=
  atOp A B .second (blank _) (outs B x) y []

theorem enter (x y : Tape) :
    steps A B (x.length+1) (readState A B x y) (feedA A B (x.reverse ++ y) []) := by sorry

theorem inputA (x y : Tape) :
    steps A B (x.length+1) (feedA A B x y) (startA A B (x.reverse ++ y)) := by sorry

theorem inputB (x y : Tape) :
    steps A B (x.length+1) (feedB A B x y) (startB A B (x.reverse ++ y)) := by sorry

theorem runA {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B p (startA A B x) (collectA A B y []) := by sorry

theorem runB {x y : Tape} {p : ℕ} (hb : Prints B x y p) :
    steps A B p (startB A B x) (collectB A B y []) := by sorry

theorem outputA (u x : Tape) :
    steps A B (u.length+1) (collectA A B u x) (feedB A B (u.reverse ++ x) []) := by sorry

theorem outputB (v x : Tape) :
    steps A B (v.length+1) (collectB A B v x) (deliver A B (v.reverse ++ x) []) := by sorry

theorem leave (x y : Tape) :
    steps A B (x.length+1) (deliver A B x y) (done A B (x.reverse ++ y)) := by sorry

/-- Running time includes both copies of all three tapes. -/
theorem serial_prints {x y z : Tape} {p q : ℕ} (ha : Prints A x y p) (hb : Prints B y z q) :
    Prints (serial A B) x z (p+q+2*(x.length+y.length+z.length)+6) := by sorry

end FourierSchur.EffectiveLibrarySeq

end
end

-- SK Stability
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Solovay–Kitaev commutator stability (Lemma A.6)

Subtracting the identity from the fixed factor before varying the other
factor keeps a product of two small errors. We work on the whole unit
sphere, so the dimension and the choice of computational basis play no role.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKStability
open Model SpecialLibrary

variable {n : ℕ} {α β δ : ℝ}

/-- Homogeneous continuation of a uniform unit-sphere estimate. -/
theorem scale (A B : UnitaryOn n) (hα : 0 ≤ α) (hab : Near A B α) (v : Space n) :
    ‖A v - B v‖ ≤ α * ‖v‖ := by sorry

/-- A conjugation can be evaluated using only the displacement B − I. -/
theorem displacement (A B : UnitaryOn n) (x : Space n) :
    A (B (A.symm x)) = A (B (A.symm x) - A.symm x) + x := by sorry

/-- Vary just the conjugating unitary. Both occurrences contribute a
factor αβ, where β bounds the distance of the conjugated map to I. -/
theorem conjugate (A B A' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : Near A' A α) (hb : ∀ v : Space n, ‖v‖ = 1 → ‖B v - v‖ ≤ β)
    (x : Space n) (hx : ‖x‖ = 1) :
    ‖A' (B (A'.symm x)) - A (B (A.symm x))‖ ≤ 2 * α * β := by sorry

theorem change_first (A B A' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : Near A' A α) (hb : ∀ v : Space n, ‖v‖ = 1 → ‖B v - v‖ ≤ β) :
    Near (comm A' B) (comm A B) (2 * α * β) := by sorry

theorem inverse_comm (A B : UnitaryOn n) : (comm A B).symm = comm B A := by sorry

theorem change_second (A B B' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hb : Near B' B α) (ha : ∀ v : Space n, ‖v‖ = 1 → ‖A v - v‖ ≤ β) :
    Near (comm A B') (comm A B) (2 * α * β) := by sorry

/-- Two perturbations of size α at distance at most β from the identity. -/
theorem simultaneous (A B A' B' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ β)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ β)
    (ha' : Near A' A α) (hb' : Near B' B α) :
    Near (comm A' B') (comm A B) (2 * α * (2 * β + α)) := by sorry

/-- The Solovay–Kitaev stage actually costs at most 18δ³ for the prescribed factors. -/
theorem sharp_bound (A B A' B' : UnitaryOn n) (hp : 0 < δ) (hd : δ ≤ 1)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4 * δ)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4 * δ)
    (ha' : Near A' A (δ^2)) (hb' : Near B' B (δ^2)) :
    Near (comm A' B') (comm A B) (18 * δ ^ 3) := by sorry

theorem stability (A B A' B' : UnitaryOn n) (hp : 0 < δ) (hd : δ ≤ 1)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4 * δ)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4 * δ)
    (ha' : ∀ x : Space n, ‖x‖ = 1 → ‖A' x - A x‖ ≤ δ ^ 2)
    (hb' : ∀ x : Space n, ‖x‖ = 1 → ‖B' x - B x‖ ≤ δ ^ 2)
    (x : Space n) (hx : ‖x‖ = 1) :
    ‖A' (B' (A'.symm (B'.symm x))) - A (B (A.symm (B.symm x)))‖ ≤ 20 * δ ^ 3 := by sorry

end FourierSchur.SKStability

end
end

-- SK Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6. Passing between an arbitrary inverse-closed physical library and
its special-unitary normalization. Taking the commutator cancels both
word phases, including the phases arising from inverse letters. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKTransfer
open Model Library LibrarySynthesis SpecialLibrary SpecialNormalize

variable {G : Alphabet} {n k b : ℕ} {ε : ℝ}

theorem closed (G : Alphabet) : Closed (SpecialNormalize.library G) := by sorry

/-- Both targets for the recursive calls belong to the special unitary
group even if the supplied commutator factors do not. -/
theorem special_factors (U : UnitaryOn n) (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    ∃ A B : UnitaryOn n, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧ U = comm A B := by sorry

theorem comm_error {A B C D : UnitaryOn n} (ha : Near A B (ε/4))
    (hc : Near C D (ε/4)) : Near (comm A C) (comm B D) ε := by sorry

/-- Only density in SU on the given small register sizes is required. -/
theorem universal (hG : Universal G) : Universal (SpecialNormalize.library G) := by sorry

/-- Inverse letters may use a phase different from the chosen
normalization of the inverse. The inverse-closed original alphabet
supplies the correct unnormalized letter. -/
theorem original_letter (hG : Closed G) (U : UnitaryOn k)
    (h : U ∈ SpecialNormalize.library G k) :
    ∃ (V : UnitaryOn k) (z : ℂ), V ∈ G k ∧ ‖z‖ = 1 ∧ ∀ x, U x = z • V x := by sorry

theorem original_gate (hG : Closed G) (g : Gate n)
    (h : g.U ∈ SpecialNormalize.library G g.active) :
    ∃ (d : Gate n) (z : ℂ), d.U ∈ G d.active ∧ ‖z‖ = 1 ∧ ∀ x, g.act x = z • d.act x := by sorry

theorem original_word (hG : Closed G) (c : Circuit n)
    (h : Allowed (SpecialNormalize.library G) c) :
    ∃ (d : Circuit n) (z : ℂ), Allowed G d ∧ d.length = c.length ∧
      ‖z‖ = 1 ∧ ∀ x, run c x = z • run d x := by sorry

theorem comm_length (c d : Circuit n) :
    (circuitComm c d).length = 2*(c.length+d.length) := by sorry

/-- Return to the unnormalized library on the same wires. There is no
residual phase in the approximation, and no flag or extra work register
is needed for this step. -/
theorem budget (hG : Closed G)
    (h : Budget (SpecialNormalize.library G) n (ε/4) b) : Budget G n ε (4*b) := by sorry

end FourierSchur.SKTransfer

end
end

-- Design Local Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Precision and word length for the short-interval net -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
variable {I : Type*} {b t r K : ℕ} {C : ℝ}

def tolerance (b t : ℕ) := ((8:ℝ)*t*256^b)⁻¹

theorem tolerance_pos (b : ℕ) (ht : 1 ≤ t) : 0 < tolerance b t := by sorry

theorem tolerance_le (b : ℕ) (ht : 1 ≤ t) : tolerance b t ≤ 1 := by sorry

theorem tolerance_error (b : ℕ) (ht : 1 ≤ t) :
    2*(t:ℝ)*((256:ℝ)^b * tolerance b t) = 1/4 := by sorry

theorem word_cost (hK : (K:ℝ) ≤ C*((tolerance b t)⁻¹)^6) (ht : 1 ≤ t) :
    ((256^b*K+1:ℕ):ℝ) ≤ (C*8^6+1)*(256:ℝ)^(7*b)*(t:ℝ)^6 := by sorry

theorem polynomial_cost (h : b ≤ r * Nat.clog 2 (t+1)) (ht : 1 ≤ t) (hC : 0 ≤ C) :
    C*(256:ℝ)^(7*b)*(t:ℝ)^6 ≤ C*2^(56*r)*(t:ℝ)^(56*r+6) := by sorry

end FourierSchur.DesignLocal

end
end

-- Fock Readout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gaussian vacuum and the fourfold interaction in real coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockReadout

open FourierSchur.Fock FourierSchur.FockWords FourierSchur.FockFields
open FourierSchur.FockCoupling FourierSchur.FockInteraction FourierSchur.Collective
open FourierSchur.HermiteState FourierSchur.FockCoordinate
open scoped Classical

variable {X M : Type*} [Fintype M] [DecidableEq M]

theorem position_entry (r : ℕ) (e : M) (x : X) (q : M × Bool → ℝ) (v : Vec (States X M)) :
    readout x q (act (positionEntry r e) v) = normFactor r *
      ((q (e,false) : ℂ) + Complex.I * q (e,true)) * readout x q v := by sorry

theorem momentum_entry (r : ℕ) (e : M) (x : X) (q : M × Bool → ℝ) (v : Vec (States X M)) :
    readout x q (act (momentumEntry r e) v) = normFactor r *
      ((-Complex.I * deriv (fun t => readout x (Function.update q (e,false) t) v) (q (e,false))) +
        Complex.I * (-Complex.I * deriv
          (fun t => readout x (Function.update q (e,true) t) v) (q (e,true)))) := by sorry

variable {S I : Type*} {g r : ℕ}

omit [DecidableEq M] in
theorem with_vacuum (v : WordSpace S I) (x : S → I) (q : M → ℝ) :
    readout (Sum.inl ∘ x) q (embed (0 : M → ℕ) v) =
      v x * ∏ i, (gaussian (q i) : ℂ) := by sorry

omit [DecidableEq M] in
theorem off_sector (v : WordSpace S I) (x : S → I ⊕ I) (hx : ¬ clean x) (q : M → ℝ) :
    readout x q (embed (0 : M → ℕ) v) = 0 := by sorry

variable [DecidableEq S]

theorem action (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (coupling g r s t d) (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (target s t d v) := by sorry

theorem coordinate_output (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) (q : Entry g r × Bool → ℝ) (x : S → Letters g r) :
    readout (Sum.inl ∘ x) q (act (coupling g r s t d) (embed (0 : Occupation g r) v)) =
      target s t d v x * ∏ i, (gaussian (q i) : ℂ) := by sorry

theorem no_leakage (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) (q : Entry g r × Bool → ℝ) (x : Data S g r) (hx : ¬clean x) :
    readout x q (act (coupling g r s t d) (embed (0 : Occupation g r) v)) = 0 := by sorry

end FourierSchur.FockReadout

end
end

-- Bottom Factors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bottom-row crossing factors in Lemma D.5

The factor of one tableau is an unordered product over its cell inversions.
The position function is padded by the length k off each row. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomFactors
open Tableaux BottomSort

variable {k : ℕ} {s : Shape k} {d i a : ℕ} {t : ℝ}

theorem count_antitone (s : Shape k) : Antitone (fun i => count i s) := by sorry

theorem exists_cell (s : Shape k) (i a : ℕ) :
    a < count i s ↔ ∃ c : Cell s, (row c).val = i ∧ (col c).val = a := by sorry

def cell (s : Shape k) (i a : ℕ) (ha : a < count i s) : Cell s :=
  ((exists_cell s i a).mp ha).choose

theorem cell_spec (s : Shape k) (i a : ℕ) (ha : a < count i s) :
    (row (cell s i a ha)).val = i ∧ (col (cell s i a ha)).val = a := by sorry

def time (P : SYT s) (i a : ℕ) : ℕ :=
  if ha : a < count i s then (P.val (cell s i a ha)).val else k

theorem time_cell (P : SYT s) (x : Cell s) (hx : (row x).val = i) :
    time P i (col x).val = (P.val x).val := by sorry

theorem time_mono (P : SYT s) (i : ℕ) : Monotone (time P i) := by sorry

theorem time_lt (P : SYT s) (hi : i < d) (a : ℕ) (ha : a < count d s) :
    time P i a < time P d a := by sorry

def product (t : ℝ) (d : ℕ) (P : SYT s) : ℝ :=
  ∏ p ∈ inversions d P, Hecke.offDiag t (content p.2 - content p.1)

theorem product_last (t : ℝ) (hs : height s ≤ d+1) (P : SYT s) (h : last d P) :
    product t d P = 1 := by sorry

theorem product_step (t : ℝ) (P U : SYT s) {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    product t d P =
      Hecke.offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) * product t d U := by sorry

theorem inv_gap (P : SYT s) (p : Cell s × Cell s) (hp : p ∈ inversions d P) :
    (col p.1).val < (col p.2).val ∧ 2 ≤ content p.2 - content p.1 := by sorry

theorem product_pos (ht : 0 < t) (d : ℕ) (P : SYT s) : 0 < product t d P := by sorry

end FourierSchur.BottomFactors

end
end

-- Strip Instance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arbitrary horizontal strips in Lemma B.5

We realize a pair of zero-padded partitions as two successive shapes of a
semistandard tableau.  Every standard refinement reaches the prescribed
prefix at the start of the final equal-letter strip.  The row index types
in the input partitions and in the actual diagram may differ.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.StripInstance

open Tableaux StripRows StripLaw HighestWeight Finset

variable {k d n : ℕ} {s : Shape k} {α ν : Fin d → ℕ}

/-- There is at most one new box in each column, with zero-based coordinates. -/
def Horizontal (α ν : Fin d → ℕ) : Prop :=
  ∀ (j : ℕ) (u v : Fin d), α u ≤ j → j < ν u → α v ≤ j → j < ν v → u = v

theorem horizontal_iff (ha : Antitone α) (hn : Antitone ν) :
    Horizontal α ν ↔ ∀ u v, u < v → ν v ≤ α u := by sorry

/-- Lengths of a subdiagram in an arbitrary ambient row indexing type. -/
def Lengths (D : Finset (Cell s)) (β : Fin d → ℕ) : Prop :=
  ∀ (u : Fin d) (j : ℕ), j < β u ↔
    ∃ c ∈ D, (row c).val = u.val ∧ (col c).val = j

def index (hd : height s ≤ d) (c : Cell s) : Fin d :=
  ⟨(row c).val,lt_of_lt_of_le (show (row c).val < height s from
    Finset.le_sup (f := fun z : Fin k × Fin k => z.1.val + 1) c.property) hd⟩

theorem lengths_univ (hw : shapeWeight s d = ν) : Lengths (s := s) univ ν := by sorry

theorem Lengths.card {D : Finset (Cell s)} (hl : Lengths D α) (hd : height s ≤ d) :
    D.card = ∑ u, α u := by sorry

theorem Lengths.rowLen_eq {D : Finset (Cell s)} (hl : Lengths D α)
    {r : Fin k} {u : Fin d} (e : r.val = u.val) :
    rowLen D r = α u := by sorry

/-- Fill the old boxes by their row numbers, and all new boxes by the
single new largest letter. -/
def fill (s : Shape k) (hd : height s ≤ d) (α : Fin d → ℕ) (c : Cell s) : Fin (d+1) :=
  if (col c).val < α (index hd c) then (index hd c).castSucc else Fin.last d

theorem fill_inner (hd : height s ≤ d) (α : Fin d → ℕ) (c : Cell s) :
    (fill s hd α c).val < d ↔ (col c).val < α (index hd c) := by sorry

def tableau (s : Shape k) (hd : height s ≤ d) (hw : shapeWeight s d = ν)
    (ha : Antitone α) (hs : ∀ u v, u < v → ν v ≤ α u) : SSYT s (d+1) :=
  ⟨fill s hd α, by
    intro a b hab
    have hle : index hd a ≤ index hd b := hab.1
    by_cases hb : (col b).val < α (index hd b)
    · have h : (col a).val < α (index hd a) :=
        lt_of_le_of_lt hab.2 (hb.trans_le (ha hle))
      rw [fill,fill,if_pos h,if_pos hb]
      exact hle
    · unfold fill
      rw [if_neg hb]
      exact Fin.le_last _, by
    intro a b he hr
    have hlt : index hd a < index hd b := hr
    have h : (col a).val < α (index hd a) := by
      rw [he]
      exact ((lengths_univ hw _ _).mpr ⟨b,mem_univ _,rfl,rfl⟩).trans_le (hs _ _ hlt)
    rw [fill,if_pos h,fill]
    split
    · exact hlt
    · exact (index hd a).isLt⟩

theorem lengths_inner (hd : height s ≤ d) (hw : shapeWeight s d = ν)
    (ha : Antitone α) (hi : ∀ u, α u ≤ ν u) (hs : ∀ u v, u < v → ν v ≤ α u) :
    Lengths (gt (tableau s hd hw ha hs) d) α := by sorry

theorem path_gt (G : SSYT s n) (T : SYT s) (ht : Refines G T) (a : ℕ) :
    path T (gt G a).card = gt G a := by sorry

theorem last_letter (G : SSYT s (d+1)) (T : SYT s) (ht : Refines G T)
    (i : Fin k) (hi : i.val = (gt G d).card) : (letters G i).val = d := by sorry

def support (ν : Fin d → ℕ) : Finset (Fin d) := univ.filter fun u => 0 < ν u

/-- Reindex a product on nonzero rows, allowing any amount of padding
on the input partitions. The additional predicate can exclude a row. -/
theorem active_prod (G : SSYT s n) (i : Fin k) (hd : height s ≤ d)
    (hn : Lengths (gt G ((letters G i).val+1)) ν)
    (P : Fin k → Prop) (Q : Fin d → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ r u, r.val = u.val → (P r ↔ Q u))
    (f : Fin k → ℝ) (g : Fin d → ℝ) (hf : ∀ r u, r.val = u.val → f r = g u) :
    (∏ r ∈ (activeRows G i).filter P, f r) = ∏ u ∈ (support ν).filter Q, g u := by sorry

/-- The square root in (B.3), with products over the nonempty rows of ν. -/
def coefficient (α ν : Fin d → ℕ) (u : Fin d) : ℝ :=
  let m := (∑ v, ν v) - ∑ v, α v
  Real.sqrt ((∏ v ∈ support ν, ((ν v : ℝ) - v.val - α u + u.val)) /
    ((m : ℝ) * ∏ v ∈ (support ν).erase u, ((α v : ℝ) - v.val - α u + u.val)))

theorem formula_eq (G : SSYT s n) (T : SYT s) (i : Fin k) (hd : height s ≤ d)
    (ha : Lengths (path T i.val) α) (hn : Lengths (gt G ((letters G i).val+1)) ν)
    {r : Fin k} {u : Fin d} (e : r.val = u.val) :
    formula G T i r = coefficient α ν u := by sorry

/-- Any actual prefix with these two row profiles has (B.3) as its
conditional amplitude.  Its specified next cell is attained. -/
theorem available_row (G : SSYT s n) (T : SYT s) (ht : Refines G T)
    (i : Fin k) (hd : height s ≤ d)
    (ha : Lengths (path T i.val) α) (hn : Lengths (gt G ((letters G i).val+1)) ν)
    (u : Fin d) (hu : α u < ν u) :
    ∃ r : Fin k, r.val = u.val ∧ before T i r = α u ∧ after G i r = ν u ∧
      (∃ U ∈ rowFibre G T i r, (col (U.val.symm i)).val = α u) ∧
      0 < rowAmplitude (Canonical.vectors s G) T i r ∧
      rowAmplitude (Canonical.vectors s G) T i r = coefficient α ν u := by sorry

/-- Every nonempty horizontal strip occurs as an actual last-letter strip.
At its first step every refining prefix has positive mass, every available
row can be chosen, and its conditional amplitude is (B.3) with the given
partitions and their size difference. -/
theorem lemma_B_5 (α ν : Fin d → ℕ) (ha : Antitone α) (hn : Antitone ν)
    (hi : ∀ u, α u ≤ ν u) (hs : Horizontal α ν) (hm : (∑ u, α u) < ∑ u, ν u) :
    ∃ (s : Shape (∑ u, ν u)) (G : SSYT s (d+1)) (i : Fin (∑ u, ν u)),
      shapeWeight s d = ν ∧ i.val = ∑ u, α u ∧ (letters G i).val = d ∧
      Lengths (gt G d) α ∧ Lengths (gt G (d+1)) ν ∧
      (∃ T, Refines G T) ∧
      ∀ T, Refines G T →
        path T i.val = gt G d ∧
        (0 < ∑ U ∈ fibre G T i.val, ((Canonical.vectors s G).coeff U)^2) ∧
        ∀ u, α u < ν u →
          ∃ r, r.val = u.val ∧ before T i r = α u ∧ after G i r = ν u ∧
            (∃ U ∈ rowFibre G T i r, (col (U.val.symm i)).val = α u) ∧
            0 < rowAmplitude (Canonical.vectors s G) T i r ∧
            rowAmplitude (Canonical.vectors s G) T i r = coefficient α ν u := by sorry

end FourierSchur.StripInstance

end
end

-- Design Walk Diagonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Polynomial Lipschitz estimate in balanced degree -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignWalk
open Finset
open Model (UnitaryOn Bits difference)
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {t d b : ℕ}

theorem near_product {J : Type} (s : Finset J) (f : J → ℂ) {r : ℝ}
    (hn : ∀ j, ‖f j‖ = 1) (hf : ∀ j, ‖f j - 1‖ ≤ r) :
    ‖(∏ j ∈ s, f j) - 1‖ ≤ (s.card:ℝ)*r := by sorry

def weight (z : Fin d → ℂ) (i : Ind t d) :=
  ∏ k, z (i.1 k) * star (z (i.2 k))

theorem weight_near (z : Fin d → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    {r : ℝ} (hr : ∀ j, ‖z j - 1‖ ≤ r) (i : Ind t d) :
    ‖weight z i - 1‖ ≤ 2*(t:ℝ)*r := by sorry

theorem matrix_diag (t : ℕ) (D : Haar.Group d) {z : Fin d → ℂ}
    (hD : D.val = Matrix.diagonal z) :
    matrix t D = Matrix.diagonal (weight z : Ind t d → ℂ) := by sorry

theorem rep_diag (D : Haar.Group d) {z : Fin d → ℂ} (hD : D.val = Matrix.diagonal z)
    (x : Space t d) (i : Ind t d) :
    rep t d D x i = weight z i * x i := by sorry

theorem diag_bound (D : Haar.Group d) {z : Fin d → ℂ} (hD : D.val = Matrix.diagonal z)
    (hz : ∀ j, ‖z j‖ = 1) {r : ℝ} (hr : 0 ≤ r) (he : ∀ j, ‖z j - 1‖ ≤ r)
    (x : Space t d) :
    ‖rep t d D x - x‖ ≤ 2*(t:ℝ)*r*‖x‖ := by sorry

end FourierSchur.DesignWalk

end
end

-- Small Fourier Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Consecutive levels in the Young graph. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux
open scoped Classical
variable {k : ℕ}

def Covers (μ : Shape k) (s : Shape (k+1)) : Prop :=
  ∀ p ∈ μ.val, YoungPrefix.liftPos (Nat.le_succ k) p ∈ s.val

abbrev Up (μ : Shape k) := {s : Shape (k+1) // Covers μ s}

def probability (μ : Shape k) (s : Shape (k+1)) : ℝ :=
  (Fintype.card (SYT s) : ℝ) / ((k+1:ℝ)*Fintype.card (SYT μ))

def coefficient (μ : Shape k) (s : Shape (k+1)) : ℝ := Real.sqrt (probability μ s)

theorem probability_nonneg (μ : Shape k) (s : Shape (k+1)) : 0 ≤ probability μ s := by sorry

theorem coefficient_sq (μ : Shape k) (s : Shape (k+1)) :
    coefficient μ s ^ 2 = probability μ s := by sorry

theorem dim_pos (μ : Shape k) : 0 < Fintype.card (SYT μ) := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Sampling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Explicit finite error for center sampling and tails. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace FourierSchur.GridSampling
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages
open FourierSchur.GridGaussian FourierSchur.GridMoments FourierSchur.GridCenters

def lineAt (w m : ℕ) (h : ℝ) (j : ℕ) : ℂ :=
  if kept w m j then gaussian (mid h (index m j)) else 0

def planeAt (u w m : ℕ) (h : ℝ) (j k : ℕ) : ℂ :=
  if kept w m j ∧ kept w m k then wave u (mid h (index m j), mid h (index m k)) else 0

theorem line_samples (N w m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ i : Fin N, ‖lineSample m h i - (√h:ℂ) * lineAt w m h i‖^2) ≤
      2*w*h * (2*h)^2 + Real.exp (-((w:ℝ)*h)^2/2) * √2 := by sorry

theorem plane_samples (N u w m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
      (h:ℂ) * planeAt u w m h ij.1 ij.2‖^2) ≤
      (2*w*h)^2 * (4*((u:ℝ)+1)*h)^2 + Real.exp (-((w:ℝ)*h)^2/2) * 2^(u+1) := by sorry

def width (κ J : ℕ) (h : ℝ) : ℕ := ⌈((κ:ℝ)*J)/h⌉₊

theorem radius (κ J : ℕ) {h : ℝ} (hh : 0 < h) :
    (κ:ℝ)*J ≤ (width κ J h:ℝ)*h ∧ (width κ J h:ℝ)*h ≤ (κ:ℝ)*J + h := by sorry

theorem width_fits (κ J m : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h)
    (hJ : (κ:ℝ)*J + h ≤ π/h) : width κ J h ≤ m := by sorry

theorem paper_tail (κ J u : ℕ) (hκ : 2 ≤ κ) (hu : u+1 ≤ J) {h : ℝ} (hh : 0 < h) :
    Real.exp (-((width κ J h:ℝ)*h)^2/2) * 2^(u+1) ≤
      Real.exp 3 * tolerance κ ^ 2 := by sorry

end FourierSchur.GridSampling

end
end

-- Grid Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. A sufficient precision for logarithms and phases

The occupations satisfy u+1 ≤ 2^a. An absolute error of 2^(-(2b+a+2))
in each elementary scalar input, even before the u-term addition, suffices
for squared norm error at most 3·2^(-2b) in the two flag amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Real
namespace FourierSchur.GridPrecision
open FourierSchur.Shears FourierSchur.GridMoments FourierSchur.GridGaussian FourierSchur.GridPolar

def logApprox (u : ℕ) (x y : ℝ) (f : ℕ → ℝ) : ℝ :=
  (u:ℝ)*x - y - (∑ i ∈ range u, f i)/2

def rounded (b a u : ℕ) (x y t : ℝ) (f : ℕ → ℝ) : ℂ :=
  clipped (2*b+a+2) (logApprox u x y f) (u*t)

theorem radial_error (u : ℕ) (z : ℂ) {δ x y : ℝ} {f : ℕ → ℝ}
    (hx : |x - log ‖z‖| ≤ δ)
    (hy : |y - (‖z‖^2/2 + log π/2)| ≤ δ)
    (hf : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ δ) :
    |radialLog u z - logApprox u x y f| ≤ (u:ℝ)*δ + δ + (u:ℝ)*δ/2 := by sorry

theorem precision_budget {b a u : ℕ} (hu : u+1 ≤ 2^a) :
    let δ := tolerance (2*b+a+2)
    ((u:ℝ)*δ + δ + (u:ℝ)*δ/2) + (u:ℝ)*δ + δ ≤ tolerance (2*b) := by sorry

theorem signal_precision {b a u : ℕ} (hu : u+1 ≤ 2^a)
    {z : ℂ} (hz : z ≠ 0) {x y t : ℝ} {f : ℕ → ℝ}
    (hx : |x - log ‖z‖| ≤ tolerance (2*b+a+2))
    (hy : |y - (‖z‖^2/2 + log π/2)| ≤ tolerance (2*b+a+2))
    (ht : |t - z.arg| ≤ tolerance (2*b+a+2))
    (hf : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ tolerance (2*b+a+2)) :
    ‖occupation u z - rounded b a u x y t f‖ ≤ tolerance (2*b) := by sorry

theorem flag_error {b a u : ℕ} (hu : u+1 ≤ 2^a) {z : ℂ} (hz : z ≠ 0)
    {x y t d : ℝ} {f : ℕ → ℝ} (hd : |d| ≤ 1)
    (hx : |x - log ‖z‖| ≤ tolerance (2*b+a+2))
    (hy : |y - (‖z‖^2/2 + log π/2)| ≤ tolerance (2*b+a+2))
    (ht : |t - z.arg| ≤ tolerance (2*b+a+2))
    (hf : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ tolerance (2*b+a+2)) :
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*rounded b a u x y t f
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by sorry

end FourierSchur.GridPrecision

end
end

-- Discrete Gaussian Error Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One spacing of spare error in the reference MPS preparation.
The robustness statement includes arbitrary extra scratch wires. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Model MPS MPSCoordinates GaussianPreparation Grid GridGaussian GridWindow
open ExactThree (ket zeroBits)

theorem reference_circuit (c : ℕ) (hc : 2 ≤ c) :
    ∃ C : Circuit (2*c), C.length ≤ realCost c ∧
      ‖run C (ket (zeroBits (2*c))) - realState c‖ ≤ 4 * spacing (2^(2*c)) := by sorry

theorem reference_signed (c : ℕ) (hc : 2 ≤ c) :
    ∃ C : Circuit (2*c), C.length ≤ realCost c + 1 ∧
      ‖run C (ket (zeroBits (2*c))) - signedState (2*c)‖ ≤ 4 * spacing (2^(2*c)) := by sorry

theorem reference_padded (c : ℕ) (hc : 2 ≤ c) :
    ∃ C : Circuit (2*c), C.length ≤ realCost c + 1 ∧
      ∀ a : ℕ, ∀ ψ : Space (2*c+a),
        ‖ψ - clean (2*c) a (run C (ket (zeroBits (2*c))))‖ ≤ spacing (2^(2*c)) →
        ‖ψ - clean (2*c) a (signedState (2*c))‖ ≤ 5 * spacing (2^(2*c)) := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Main Deficit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A quantitative norm budget for deterministic amplification at every
precision. The first admissible precision needs no asymptotic estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open MeasureTheory Grid GridGaussian GridOperators GridFourier GaussianDeficit
open DiscreteGaussianError
open scoped Real

theorem moment_majorant (x : ℝ) : ‖x • gaussian x‖^2 ≤ (1/2) * reference x := by sorry

theorem second_moment : (∫ x : ℝ, ‖x • gaussian x‖^2) ≤ 1 := by sorry

theorem energy_loss (N : ℕ) [NeZero N] (hN : Even N) :
    energy (gaussian - projected N gaussian) ≤ 10/9 * spacing N ^ 2 := by sorry

theorem spacing_small {c : ℕ} (hc : 3 ≤ c) : spacing (2^(2*c)) ≤ 1/3 := by sorry

theorem deficit {c : ℕ} (hc : 3 ≤ c) :
    |1 - ‖signedState (2*c)‖| ≤ 2/3 * spacing (2^(2*c))^2 := by sorry

theorem error_budget {c : ℕ} (hc : 3 ≤ c) :
    (4*π+1)*(tolerance (c+3) + |1 - ‖signedState (2*c)‖|)+tolerance (c+3) ≤
      5*spacing (2^(2*c)) := by sorry

theorem first_precision (a : ℕ) (U : Model.Circuit (2*2+a)) :
    ‖Model.run U (NandCompiler.ket (NandCompiler.zeros (2*2+a))) -
      Model.clean (2*2) a (signedState (2*2))‖ ≤ 5*spacing (2^(2*2)) := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- C One Rotation Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Controlled real rotations of a selected physical wire -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.COneRotation
open Model NandCompiler Control Real
open SKTwoRotation (lo hi bit_cases inner_coords)
open scoped InnerProductSpace ComplexConjugate
variable {n a : ℕ}

def turn (φ : ℝ) : Space 1 →ₗ[ℂ] Space 1 where
  toFun x := WithLp.toLp 2 (fun i : Bits 1 =>
    if i 0 then (sin φ:ℂ)*x lo + (cos φ:ℂ)*x hi
    else (cos φ:ℂ)*x lo - (sin φ:ℂ)*x hi)
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    rcases bit_cases i with rfl|rfl <;> simp [lo,hi] <;> ring
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro i
    rcases bit_cases i with rfl|rfl <;> simp [lo,hi,PiLp.smul_apply] <;> ring

theorem turn_lo (φ : ℝ) (x : Space 1) :
    turn φ x lo = (cos φ:ℂ)*x lo - (sin φ:ℂ)*x hi := by sorry

theorem turn_hi (φ : ℝ) (x : Space 1) :
    turn φ x hi = (sin φ:ℂ)*x lo + (cos φ:ℂ)*x hi := by sorry

theorem turn_inner (φ : ℝ) (x y : Space 1) : ⟪turn φ x,turn φ y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

def rotate (φ : ℝ) : UnitaryOn 1 :=
  ((turn φ).isometryOfInner (turn_inner φ)).toLinearIsometryEquiv rfl

def line (p : Bool → Bits n) (θ : ℝ) : Space n :=
  (cos θ : ℂ) • ket (p false) + (sin θ : ℂ) • ket (p true)

def ray (θ : ℝ) : Space 1 := line (fun b _ => b) θ

theorem ray_lo (θ : ℝ) : ray θ lo = (cos θ : ℂ) := by sorry

theorem ray_hi (θ : ℝ) : ray θ hi = (sin θ : ℂ) := by sorry

theorem rotate_ray (θ φ : ℝ) : rotate φ (ray θ) = ray (θ + φ) := by sorry

theorem controlled (i j : Fin n) (hij : i ≠ j) (φ : ℝ) :
    ∃ c : Circuit n, c.length = 1 ∧ ∀ p : Bool → Bits n,
      (∀ b, p b i = b) → (∀ b t, t ≠ i → p b t = p false t) → ∀ θ,
      run c (line p θ) = line p (θ + if p false j then φ else 0) := by sorry

end FourierSchur.COneRotation

end
end

-- Count Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Fourier erasure of the high count register.
The estimate includes all workspace of the conditional rotation.
The inverse DFT of the occupied count is used before the positive phase
and the positive DFT. This is the adjoint of count readout. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountErase
open Model Control GridFlagAux
open ExactThree (ket ket_norm zeroBits)
open BinaryQFT (number label transform transform_cost inverse_character)
open ZMod (stdAddChar)

variable {n b : ℕ}

def high (n : ℕ) (c : Circuit b) := place (turn (flat n b)) c

theorem high_block (c : Circuit b) (i m : Bits b) (v : Space n) :
    split (flat n b) (run (high n c) (branch i v)) m = run c (ket i) m • v := by sorry

def inverseColumn (i : Bits b) : Space b := run (dagger (transform b)) (ket i)

theorem cancel (i m : Bits b) :
    inverseColumn i m * stdAddChar (label b m * label b i) =
      inverseColumn (zeroBits b) m := by sorry

def erase (c : Circuit (n+b)) : Circuit (n+b) :=
  let d := high n (dagger (transform b))
  d ++ c ++ dagger d

theorem erase_cost (c : Circuit (n+b)) :
    (erase (n:=n) (b:=b) c).length ≤ c.length + 2 * (b^2+b) := by sorry

theorem erase_bound (c : Circuit (n+b)) (i : Bits b) (v : Space n)
    (R : Bits b → UnitaryOn n) (hc : run c = multiplex (flat n b) R)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ m, ‖R m v - stdAddChar (label b m * label b i) • v‖ ≤ δ) :
    ‖run (erase (n:=n) (b:=b) c) (branch i v) - branch (zeroBits b) v‖ ≤ δ := by sorry

end FourierSchur.CountErase

end
end

-- Grid Tensor Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Tensoring physical circuits on disjoint wire sets

A dependent partition of wires allows an independently chosen number
of ancillary wires in each slot.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridTensorCore
open Model Control
open scoped Classical

variable {ι X : Type} [Fintype ι] {w : ι → ℕ} {N a : ℕ}

abbrev Wires (w : ι → ℕ) (N : ℕ) := (Σ i, Fin (w i)) ≃ Fin N

def read (L : Wires w N) : Bits N ≃ (∀ i, Bits (w i)) :=
  (Equiv.arrowCongr L.symm (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun _ _ => Bool))

omit [Fintype ι] in
theorem read_at (L : Wires w N) (b : Bits N) (i : ι) (j : Fin (w i)) :
    read L b i j = b (L ⟨i,j⟩) := by sorry

def state (L : Wires w N) (v : ∀ i, Space (w i)) : Space N :=
  WithLp.toLp 2 (fun b => ∏ i, v i (read L b i))

theorem state_at (L : Wires w N) (v : ∀ i, Space (w i)) (b : Bits N) :
    state L v b = ∏ i, v i (read L b i) := by sorry

theorem state_norm (L : Wires w N) (v : ∀ i, Space (w i)) :
    ‖state L v‖ = ∏ i, ‖v i‖ := by sorry

theorem update_diff (L : Wires w N) (v : ∀ i, Space (w i)) (i : ι) (x y : Space (w i)) :
    state L (Function.update v i x) - state L (Function.update v i y) =
      state L (Function.update v i (x-y)) := by sorry

theorem update_bound (L : Wires w N) (v : ∀ i, Space (w i))
    (hv : ∀ i, ‖v i‖ ≤ 1) (i : ι) (x y : Space (w i)) :
    ‖state L (Function.update v i x) - state L (Function.update v i y)‖ ≤ ‖x-y‖ := by sorry

omit [Fintype ι] in
theorem slot (L : Wires w N) (i : ι) :
    ∃ a, ∃ e : Layout N (w i) a, ∀ j, e (.inl j) = L ⟨i,j⟩ := by sorry

omit [Fintype ι] in
theorem off_slot (L : Wires w N) (i : ι)
    (e : Layout N (w i) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (b : Bits N) (x : Bits (w i)) {j : ι} (hj : j ≠ i) :
    read L (overwrite e b x) j = read L b j := by sorry

theorem placed (L : Wires w N) (v : ∀ i, Space (w i)) (i : ι)
    (e : Layout N (w i) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩) (C : Circuit (w i)) :
    run (place e C) (state L v) = state L (Function.update v i (run C (v i))) := by sorry

def stage (s : Finset ι) (u v : ∀ i, Space (w i)) (i : ι) : Space (w i) :=
  if i ∈ s then v i else u i

theorem partial_run (L : Wires w N) (C : ∀ i, Circuit (w i))
    (u v : X → ∀ i, Space (w i)) (δ : ι → ℝ)
    (hu : ∀ x i, ‖u x i‖ ≤ 1) (hv : ∀ x i, ‖v x i‖ ≤ 1)
    (he : ∀ x i, ‖run (C i) (u x i) - v x i‖ ≤ δ i)
    (s : Finset ι) :
    ∃ D : Circuit N, D.length = ∑ i ∈ s, (C i).length ∧
      ∀ x, ‖run D (state L (u x)) - state L (stage s (u x) (v x))‖ ≤ ∑ i ∈ s, δ i := by sorry

theorem parallel (L : Wires w N) (C : ∀ i, Circuit (w i))
    (u v : X → ∀ i, Space (w i)) (δ : ι → ℝ)
    (hu : ∀ x i, ‖u x i‖ ≤ 1) (hv : ∀ x i, ‖v x i‖ ≤ 1)
    (he : ∀ x i, ‖run (C i) (u x i) - v x i‖ ≤ δ i) :
    ∃ D : Circuit N, D.length = ∑ i, (C i).length ∧
      ∀ x, ‖run D (state L (u x)) - state L (v x)‖ ≤ ∑ i, δ i := by sorry

end FourierSchur.GridTensorCore

end
end

-- Shuffle Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Placing a fixed state preparation beside arbitrary coherent data -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
namespace FourierSchur.ShuffleLift

variable {I J : Type} [Fintype I] [Fintype J] {n k a m p : ℕ}

theorem norm_sum (v : I → Space n) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i j, ⟪v i,v j⟫_ℂ = if i = j then (r : ℂ)^2 else 0) (β : I → ℂ) :
    ‖∑ i, β i • v i‖ = r * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by sorry

theorem norm_basis (u : I → Bits n) (hu : Function.Injective u) (β : I → ℂ) :
    ‖∑ i, β i • ket (u i)‖ = ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by sorry

def slot (e : Layout n k a) (r : Bits a) : Space k →ₗᵢ[ℂ] Space n :=
  (split e).symm.toLinearIsometry.comp
    ({ toFun := fun v => PiLp.single 2 r v
       map_add' := fun _ _ => PiLp.single_add _ _
       map_smul' := by
         intro c v
         apply PiLp.ext
         intro j
         by_cases he : j = r
         · subst j; simp
         · simp [he]
       norm_map' := fun _ => PiLp.norm_single _ _ _ _ } : Space k →ₗᵢ[ℂ] Blocks k a)

theorem slot_block (e : Layout n k a) (r j : Bits a) (v : Space k) :
    split e (slot e r v) j = if j = r then v else 0 := by sorry

theorem slot_ket (e : Layout n k a) (r : Bits a) (x : Bits k) :
    slot e r (ket x) = ket (pack e r x) := by sorry

theorem slot_run (e : Layout n k a) (r : Bits a) (c : Circuit k) (v : Space k) :
    run (place e c) (slot e r v) = slot e r (run c v) := by sorry

theorem slot_inner (e : Layout n k a) (r s : Bits a) (v : Space k) :
    ⟪slot e r v,slot e s v⟫_ℂ = if r = s then (‖v‖ : ℂ)^2 else 0 := by sorry

theorem lift (e : Layout n k a) (r : I → Bits a) (hr : Function.Injective r)
    (c : Circuit k) (x : Bits k) (y : J → Bits k) (z : ℂ) (δ : ℝ)
    (hc : ‖run c (ket x) - z • ∑ j, ket (y j)‖ ≤ δ) (β : I → ℂ) :
    ‖run (place e c) (∑ i, β i • ket (pack e (r i) x)) -
      ∑ i, β i • z • ∑ j, ket (pack e (r i) (y j))‖ ≤
      δ * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by sorry

end FourierSchur.ShuffleLift

end
end

-- Occupation Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Tensor-product encoder and signed occupation states -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory
open scoped Real
namespace FourierSchur.OccupationSigned
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCoordinates FourierSchur.MPSControl
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow
open FourierSchur.GaussianPreparation FourierSchur.OccupationPreparation
open FourierSchur.ExactThree (ket zeroBits)

def tensor (u : ℕ) (h : ℝ) (j k : ℤ) : ℂ :=
  encode h (fun x => encode h (fun y => wave u (x,y)) k) j

theorem tensor_eq (u m j k : ℕ) {h : ℝ} (hh : 0 < h) :
    planeSample u m h j k = tensor u h ((j:ℤ)-m) ((k:ℤ)-m) := by sorry

def signedState (p u : ℕ) : Space (p+p) :=
  (split (flat p p)).symm (WithLp.toLp 2 (fun y => BinaryQFT.encode p (fun i =>
    tensor u (spacing (2^p)) (signed i) (signed (BinaryQFT.label p y)))))

theorem signed_at {p : ℕ} (u : ℕ) (x y : Bits p) :
    signedState p u (pack (flat p p) y x) =
      tensor u (spacing (2^p)) (signed (BinaryQFT.label p x)) (signed (BinaryQFT.label p y)) := by sorry

theorem to_signed (p u : ℕ) (hp : 0 < p) :
    ∃ c : Circuit (p+p), c.length ≤ 2 ∧
      run c (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by sorry

theorem fixed_occupation (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u + 2 ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - signedState (2*κ) u‖ ≤
        2 * step κ + 40 * step κ ^ 2 * ((u:ℝ)+1) := by sorry

def signedFamily (κ a : ℕ) (i : Bits a) : Space (2*κ+2*κ) :=
  signedState (2*κ) (BinaryQFT.number i)

theorem dyadic_signed (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    ∃ c : Circuit (2*κ+2*κ+a),
      c.length ≤ 2^a * (18*(a+2)^4*(occupationCost κ (2^a)+2)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (signedFamily κ a) α‖ ≤ 82*step κ*‖α‖ := by sorry

end FourierSchur.OccupationSigned

end
end

-- Duhamel All L
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma G.4 for every L ≥ 4

The finitely many degrees below the asymptotic threshold are covered by
a first order estimate, increasing only the fixed amplitude exponent.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DuhamelAllL

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.FreeWords FourierSchur.DuhamelQuartic
open FourierSchur.DuhamelTangent FourierSchur.DuhamelComparison FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelBudget FourierSchur.DuhamelLinear FourierSchur.DuhamelRates
open FourierSchur.DuhamelEvaluation Set

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : ι → End E} (F : Flow Y) {L : ℕ} {s Z A K : ℝ}

theorem first_order (w : Word ι) (s : ℝ) (v : E) (h : ∀ i, ‖Y i v‖ ≤ K) :
    ‖evolve F w s v - v‖ ≤ charge id w * K * |s| := by sorry

/-- A fixed natural exponent allowing for all degrees below the threshold. -/
def exponent (b m d : ℕ) (A Z : ℝ) : ℕ :=
  b+d+3+m+2 + (m*4 + ⌈(A+(Z+11)) * Real.exp (A+(Z+11))⌉₊)

theorem first_budget (b m d : ℕ) (hl : 4 ≤ L)
    (ha : (L:ℝ) < Real.exp (A+(Z+11)))
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹) :
    5 * ((L:ℝ)^b * (Real.exp (Z*L)*((L:ℝ)^m)^4) * |s|) ≤ Real.exp (-A*L) := by sorry

theorem quartic_movement (P : LieForm ι 4) (y : ℝ → E)
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → ‖P.value Y (y (u^4))‖ ≤ K) (hs : |s| ≤ 1) :
    ‖y (s^4) - y 0‖ ≤ 4*K*|s| := by sorry

theorem lemma_G_4_quartic (b m d : ℕ) (hl : 4 ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (P : LieForm ι 4) (hP : mass (P.value letter) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (P.value letter)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

theorem lemma_G_4_linear (b m d : ℕ) (hl : 4 ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹)
    (a : Word ι) (hc : charge id a ≤ (L:ℝ)^b)
    (w : ℝ → Word ι) (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ (L:ℝ)^b)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (f : ℝ → Jet ι L) (hf : FormalSolution (show 0 < ((L:ℝ)^(b+d+3))⁻¹ by
      have : 0 < L := by omega
      positivity) w f)
    (he : jetMass ((L:ℝ)^d)⁻¹ (cut L (series a) - f 1) ≤ ((L:ℝ)^(2*L))⁻¹)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DuhamelAllL

end
end

-- Grid Endpoint Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma G.3. Assembly from the differential equation and local translation estimates

A single degree bound suffices at both endpoints, including the geometric
series defining the inverse. The polynomial and its inverse are exact
identities in the truncated word algebra, prior to evaluation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse PowerSeries DuhamelPower Set
variable {ι : Type*} {L k N n : ℕ} {ν ρ K C₀ r M B z : ℝ}

/-- Evolution traced along the characteristic θ = νt. -/
structure Dynamics (hρ : 0 < ρ) (L : ℕ) (ν : ℝ)
    (E A : ℕ → Field ι) (U : ℝ → Series ι) : Prop where
  initial : U 0 = 1
  grid : let _ := jetNormedRing ι L hρ
         let _ := jetNormedAlgebra ι L hρ
         ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => specialize L E x (ν*x) 0)
           (specialize L A t (ν*t) 0 * specialize L E t (ν*t) 0) t
  target : let _ := jetNormedRing ι L hρ
           let _ := jetNormedAlgebra ι L hρ
           ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => cut L (U x))
             (specialize L A t (ν*t) 0 * cut L (U t)) t
  grid_cont : let _ := jetNormedRing ι L hρ
              ContinuousOn (fun x => specialize L E x (ν*x) 0) (Icc 0 1)
  target_cont : let _ := jetNormedRing ι L hρ
                ContinuousOn (fun x => cut L (U x)) (Icc 0 1)
  bounded : ∃ D : ℝ, ∀ t ∈ Ico (0:ℝ) 1, jetMass ρ (specialize L A t (ν*t) 0) ≤ D

def trace (L k : ℕ) (ν z e : ℝ) (E : ℕ → Field ι) (i j : ℕ) : Jet ι L :=
  let w := scale L (i+1) z
  specialize L E (e-j*w^k*(GridPrimitive.a ν+w)) (ν*e-j*w^k*GridPrimitive.b ν) w

def Localized (hρ : 0 < ρ) (L k : ℕ) (ν z K C₀ : ℝ) (E : ℕ → Field ι) (S : Seed ι) : Prop :=
  let _ := jetNormedRing ι L hρ
  ∀ e ∈ ({0,1} : Set ℝ), ∀ i < 2*L-1, Local (steps L k z) (spacing k ν (scale L (i+1) z)) K
    (C₀*(scale L (i+1) z)^(2*L)) (fun j => (table S L k ν z e i j : Jet ι L))
    (trace L k ν z e E i)

theorem eval_origin (a : PowerSeries (Jet ι L)) (N : ℕ) :
    FreeWords.eval N 0 a = constantCoeff a := by sorry

theorem major_pad {a : PowerSeries (Jet ι L)} (ha : Bounded n a)
    (hM : 0 ≤ M) (h : ∀ j ≤ n, Majorized M j (coeff j (1-a))) (j : ℕ) :
    Majorized M j (coeff j (1-a)) := by sorry

variable {S : Seed ι} {E A : ℕ → Field ι} {U : ℝ → Series ι} {hρ : 0 < ρ}

theorem Localized.at_endpoint (hl : Localized hρ L k ν z K C₀ E S) {e : ℝ}
    (he : e ∈ ({0,1} : Set ℝ)) {a : PowerSeries (Jet ι L)} (ha : Bounded n a)
    (hn : n ≤ N) (h : ∀ w, FreeWords.eval n w a = specialize L E e (ν*e) w) :
    GridLocal hρ N k z ν K C₀ a (table S L k ν z e) (trace L k ν z e E) := by sorry

structure Ready (hρ : 0 < ρ) (N L k : ℕ) (ν z K C₀ M : ℝ)
    (E : ℕ → Field ι) (S : Seed ι) (U : ℝ → Series ι)
    (a b : PowerSeries (Jet ι L)) : Prop where
  deg₁ : Bounded N a
  deg₀ : Bounded N b
  size₁ : ∀ j ≤ N, Majorized M j (coeff j (1-a))
  size₀ : ∀ j ≤ N, Majorized M j (coeff j (1-b))
  grid₁ : GridLocal hρ N k z ν K C₀ a (table S L k ν z 1) (trace L k ν z 1 E)
  grid₀ : GridLocal hρ N k z ν K C₀ b (table S L k ν z 0) (trace L k ν z 0 E)
  origin : constantCoeff a = cut L (U 1) * constantCoeff b

theorem prepare (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν z K C₀ E S) :
    ∃ (N : ℕ) (a b : PowerSeries (Jet ι L)), Ready hρ N L k ν z K C₀ M E S U a b := by sorry

/-- The two inverse polynomials, their pointwise bounds on the entire disk,
and the approximation to the actual ordered grid product at each node. -/
def GridConclusion (L k : ℕ) (ν z ρ K C₀ : ℝ) (S : Seed ι) (U : Series ι) : Prop :=
  ∃ (D : ℕ) (Q Q' : PowerSeries (Jet ι L)),
    Bounded D Q ∧ Bounded D Q' ∧ Q' * Q = 1 ∧ Q * Q' = 1 ∧
    FreeWords.eval D 0 Q = cut L U ∧
    (∀ w : ℂ, ‖w‖ ≤ ρ →
      FreeWords.eval D w Q' * FreeWords.eval D w Q = 1 ∧
      FreeWords.eval D w Q * FreeWords.eval D w Q' = 1 ∧
      jetMass ρ (FreeWords.eval D w Q) ≤ 3 ∧ jetMass ρ (FreeWords.eval D w Q') ≤ 3) ∧
    ∀ i < 2*L-1, jetMass ρ
      ((↑(gridUnit k z (table S L k ν z 1) (table S L k ν z 0) i) : Jet ι L) -
        FreeWords.eval D (sampled L z i) Q) ≤ 16 * localError L K C₀ z

theorem Ready.conclusion {a b : PowerSeries (Jet ι L)}
    (h : Ready hρ N L k ν z K C₀ M E S U a b) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) (hsmall : localError L K C₀ z ≤ 1/4) :
    GridConclusion L k ν z ρ K C₀ S (U 1) := by sorry

theorem assemble (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hs : ρ*M ≤ 1/8) (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν z K C₀ E S)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    GridConclusion L k ν z ρ K C₀ S (U 1) ∧
    weight L ρ (series (pulseWord S L k ν z).reverse - U 1) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Jet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Transfer of coefficient identities to the finite jet algebra

A field is differentiated by testing it against complex-linear maps to
normed spaces. In particular, each monomial insertion into the jet algebra
is an admissible test, so a finite sum gives the transport equation there.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset

variable {ι : Type} {L : ℕ}

/-- The symbol evaluated in the word algebra through degree L. -/
def total (L : ℕ) (E : ℕ → Field ι) (t θ : ℝ) (w : ℂ) : Jet ι L :=
  cut L (PowerSeries.mk fun n => E n t θ w)

/-- Weak derivative along the zero-spacing characteristic. No norm on
the infinite-dimensional coefficient space is required. -/
def tangent (ν : ℝ) (F G : Field ι) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (T : Poly ι →ₗ[ℂ] V) (t : ℝ),
    HasDerivAt (fun x => T (F x (ν*x) 0)) (T (G t (ν*t) 0)) t

theorem total_mul (L : ℕ) (A E : ℕ → Field ι) (t θ : ℝ) (w : ℂ) :
    total L (fun n => ∑ p ∈ antidiagonal n, A p.1 * E p.2) t θ w =
      total L A t θ w * total L E t θ w := by sorry

def monoSeries (n : ℕ) : Poly ι →ₗ[ℂ] Series ι where
  toFun u := PowerSeries.monomial n u
  map_add' u v := map_add _ u v
  map_smul' z u := by
    apply PowerSeries.ext
    intro i
    simp only [RingHom.id_apply,PowerSeries.coeff_smul,PowerSeries.coeff_monomial]
    split <;> simp

def monoJet (L n : ℕ) : Poly ι →ₗ[ℂ] Jet ι L :=
  (cut L).toLinearMap.comp (monoSeries n)

theorem total_sum (L : ℕ) (E : ℕ → Field ι) (t θ : ℝ) (w : ℂ) :
    total L E t θ w = ∑ n ∈ range (L+1), monoJet L n (E n t θ w) := by sorry

theorem total_tangent (E A : ℕ → Field ι) {ρ ν : ℝ} (hρ : 0 < ρ)
    (h : ∀ n ≤ L, tangent ν (E n) (∑ p ∈ antidiagonal n, A p.1 * E p.2)) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => total L E x (ν*x) 0) (total L A t (ν*t) 0 * total L E t (ν*t) 0) t := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Color
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Marking exactly the leaves carrying the common factor -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower

variable {ι : Type*}
abbrev Tag (ι : Type*) := ι × Bool

def active (b : ι → ℝ) (i : Tag ι) := if i.2 then b i.1 else 1

def realize (v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) : Word ι :=
  v.map fun p => (p.1.1,p.2 * active b p.1 * w)

def tagged (b : ι → ℝ) (i : Tag ι) : Poly ι :=
  (active b i : ℂ) • letter i.1

def subst (b : ι → ℝ) : Poly (Tag ι) →ₐ[ℂ] Poly ι :=
  MonoidAlgebra.lift ℂ _ _ (FreeMonoid.lift (tagged b))

theorem subst_letter (b : ι → ℝ) (i : Tag ι) :
    subst b (letter i) = tagged b i := by sorry

theorem realize_append (u v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) :
    realize (u++v) b w = realize u b w ++ realize v b w := by sorry

theorem realize_reverse (v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) :
    realize (reverseWord v) b w = reverseWord (realize v b w) := by sorry

def linear (l : List ι) : Word (Tag ι) := l.map fun i => ((i,true),1)

def paint : Pulse.Tree ι → Bool → Pulse.Tree (Tag ι)
  | .letter i, m => .letter (i,m)
  | .fork p q, m => .fork (paint p m) (paint q false)

def quartic (l : List (ℝ × Pulse.Tree ι)) : Word (Tag ι) :=
  l.flatMap fun t => compile (paint t.2 true) t.1 1

def leaves : Pulse.Tree ι → ℕ
  | .letter _ => 1
  | .fork p q => leaves p + leaves q

def treeValue : Pulse.Tree ι → Poly ι
  | .letter i => letter i
  | .fork p q => bracket (treeValue p) (treeValue q)

def quarticY (l : List (ℝ × Pulse.Tree ι)) : Poly ι :=
  (l.map fun t => (t.1 : ℂ) • treeValue t.2).sum

end FourierSchur.GridSeed

end
end

-- Shear Gates Decay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Error budget for the physical shears

The last estimate reserves one fifth of the target error for the shear.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesDecay

open Real FiniteShears ThreeModular ModularShear

variable {n l κ : ℕ} {h a m C A c L : ℝ}

theorem stage (ha : 1 ≤ a) (_h₁ : 0 ≤ h) (h₂ : h^2 ≤ 8)
    (hm : 0 ≤ m) (hb : m ≤ 3 * a^2) (_hc : 0 ≤ C) (hd : C ≤ 9) :
    error h (deviation h a) C m ≤ 50000 * a^4 * h^2 := by sorry

theorem polynomial (hn : 1 ≤ n) (hl : l ≤ n^2) (hh : 0 ≤ h) (hu : h^2 ≤ 8) :
    squaredBound n l h ≤ 450000 * (n:ℝ)^4 * h^2 := by sorry

theorem binary (hn : 1 ≤ n) (hl : l ≤ n^2) (κ : ℕ) :
    squaredBound n l (Grid.spacing (2^(2*κ))) ≤ (2000*(n:ℝ)^2 / 2^κ)^2 := by sorry

def slope (A c : ℝ) := (2*c + A + log 10000) / log 2

theorem exponential (hn : 1 ≤ n) (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ exp (c*L))
    (hk : slope A c * L ≤ (κ:ℝ)) :
    squaredBound n l (Grid.spacing (2^(2*κ))) ≤ (exp (-A*L)/5)^2 := by sorry

theorem stage_mono {x y z t : ℝ} (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : x ≤ y) (ht : z ≤ t) :
    error h x C z ≤ error h y C t := by sorry

theorem size_mono {k : ℕ} (hk : k ≤ n) (l : ℕ) (h : ℝ) :
    squaredBound k l h ≤ squaredBound n l h := by sorry

theorem scalar (hn : 1 ≤ n) (hl : l ≤ n^2) (κ : ℕ) :
    squaredBound 1 l (Grid.spacing (2^(2*κ))) ≤ (2000*(n:ℝ)^2 / 2^κ)^2 := by sorry

end FourierSchur.ShearGatesDecay

end
end
