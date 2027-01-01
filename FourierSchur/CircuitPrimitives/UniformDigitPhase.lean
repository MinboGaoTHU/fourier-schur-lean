import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Synthesis.PhaseObstruction
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.Hecke.Reduction
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.QueryCircuits.QueryKeyBase
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Foundations.FreeWords
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.Fourier.CosetCircuits

-- Uniform Digit Phase
section

/-! Encoding of two variable binary digits, a spectator flag and a
register used as a zero-test in the controlled phase. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitPhase
open Model NandCompiler RoutingRecord

variable {w m : ℕ}

def bits (x : Word w) : Bits w := fun i => x.val.testBit i.val

theorem bits_bijective (w : ℕ) : Function.Bijective (bits (w := w)) := by
  apply Fintype.bijective_iff_injective_and_card _ |>.mpr
  constructor
  · intro x y h
    apply Fin.ext
    have he : BitVec.ofFin x = BitVec.ofFin y := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [← BitVec.testBit_toNat,← BitVec.testBit_toNat]
      exact congrFun h ⟨i,hi⟩
    exact congrArg BitVec.toNat he
  · simp [Word,Bits,Fintype.card_fun]

def key (x : Word w) (flag : Bits w) (y : Word w) (t : Bits m) : Bits (w+w+w+m) :=
  join (join (join (bits x) flag) (bits y)) t

end FourierSchur.UniformDigitPhase

end
end

-- Effective Library Seq
section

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
    ∀ k, Finite ((serial A B).tm.Γ k) := by
  exact joined_finite _ _ hA hB 0 0 []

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
    steps A B (x.length+1) (readState A B x y) (feedA A B (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [readState,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateX,feedA,ins_nil]
    rfl
  | cons a x ih =>
    have h : steps A B 1 (readState A B (a::x) y) (readState A B x (a::y)) := by
      apply Runs.step
      rw [readState,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateX]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .start))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (blank _) x y)) = _
      rw [TM2.stepAux,updateY]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem inputA (x y : Tape) :
    steps A B (x.length+1) (feedA A B x y) (startA A B (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [feedA,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateY]
    rfl
  | cons a x ih =>
    have h : steps A B 1 (feedA A B (a::x) y) (feedA A B x (a::y)) := by
      apply Runs.step
      rw [feedA,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateY]
      change some (TM2.stepAux
        (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
          (loop A B .copy)) (A.tm.initialState,B.tm.initialState,some a)
            (banks A B (ins A y) (blank _) [] x)) = _
      rw [TM2.stepAux,updateL]
      simp only [banks,ins,single_get,single_update]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem inputB (x y : Tape) :
    steps A B (x.length+1) (feedB A B x y) (startB A B (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [feedB,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateY]
    rfl
  | cons a x ih =>
    have h : steps A B 1 (feedB A B (a::x) y) (feedB A B x (a::y)) := by
      apply Runs.step
      rw [feedB,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateY]
      change some (TM2.stepAux
        (.push (.inr (.inl B.tm.k₀)) (fun v => B.inputAlphabet.symm (current A B v))
          (loop A B .first)) (A.tm.initialState,B.tm.initialState,some a)
            (banks A B (blank _) (ins B y) [] x)) = _
      rw [TM2.stepAux,updateR]
      simp only [banks,ins,single_get,single_update]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

theorem runA {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B p (startA A B x) (collectA A B y []) := by
  have h := (callL A B).simulate (memoryL A B) (sequence A B)
    (fun _ => rfl) (b:=p) (u:=initList A.tm (x.map A.inputAlphabet.symm))
    (v:=haltList A.tm (y.map A.outputAlphabet.symm)) ha
  simp only [Frame.embed,init_stack,halt_stack] at h
  exact h

theorem runB {x y : Tape} {p : ℕ} (hb : Prints B x y p) :
    steps A B p (startB A B x) (collectB A B y []) := by
  have h := (callR A B).simulate (memoryR A B) (sequence A B)
    (fun _ => rfl) (b:=p) (u:=initList B.tm (x.map B.inputAlphabet.symm))
    (v:=haltList B.tm (y.map B.outputAlphabet.symm)) hb
  simp only [Frame.embed,init_stack,halt_stack] at h
  exact h

theorem outputA (u x : Tape) :
    steps A B (u.length+1) (collectA A B u x) (feedB A B (u.reverse ++ x) []) := by
  induction u generalizing x with
  | nil =>
    apply Runs.step
    rw [collectA,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateL,feedB,ins_nil]
    simp only [outs,banks,single_get,single_update,List.map_nil,List.tail_nil]
    rw [single_nil]; rfl
  | cons a u ih =>
    have h : steps A B 1 (collectA A B (a::u) x) (collectA A B u (a::x)) := by
      apply Runs.step
      rw [collectA,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateL]
      simp only [banks,outs,single_get,single_update,List.map_cons,List.tail_cons,
        List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .strip))
        (A.tm.initialState,B.tm.initialState,some a)
        (banks A B (outs A u) (blank _) [] x)) = _
      rw [TM2.stepAux,updateY]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (u.length+1)]
    exact h.trans (ih _)

theorem outputB (v x : Tape) :
    steps A B (v.length+1) (collectB A B v x) (deliver A B (v.reverse ++ x) []) := by
  induction v generalizing x with
  | nil =>
    apply Runs.step
    rw [collectB,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateR]
    simp only [outs,banks,single_get,single_update,List.map_nil,List.tail_nil]
    rw [single_nil]; rfl
  | cons a v ih =>
    have h : steps A B 1 (collectB A B (a::v) x) (collectB A B v (a::x)) := by
      apply Runs.step
      rw [collectB,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateR]
      simp only [banks,outs,single_get,single_update,List.map_cons,List.tail_cons,
        List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
      change some (TM2.stepAux (.push (.inr (.inr false)) (current A B) (loop A B .second))
        (A.tm.initialState,B.tm.initialState,some a)
        (banks A B (blank _) (outs B v) x [])) = _
      rw [TM2.stepAux,updateX]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (v.length+1)]
    exact h.trans (ih _)

theorem leave (x y : Tape) :
    steps A B (x.length+1) (deliver A B x y) (done A B (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Runs.step
    rw [deliver,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateX]; rfl
  | cons a x ih =>
    have h : steps A B 1 (deliver A B (a::x) y) (deliver A B x (a::y)) := by
      apply Runs.step
      rw [deliver,atOp,TM2.step,sequence,takeOne,TM2.stepAux,updateX]
      change some (TM2.stepAux (.push (.inr (.inr true)) (current A B) (loop A B .finish))
        (A.tm.initialState,B.tm.initialState,some a) (banks A B (blank _) (blank _) x y)) = _
      rw [TM2.stepAux,updateY]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (x.length+1)]
    exact h.trans (ih _)

/-- Running time includes both copies of all three tapes. -/
theorem serial_prints {x y z : Tape} {p q : ℕ} (ha : Prints A x y p) (hb : Prints B y z q) :
    Prints (serial A B) x z (p+q+2*(x.length+y.length+z.length)+6) := by
  have h₁ := enter A B x []
  have h₂ := inputA A B x.reverse []
  have h₃ := outputA A B y []
  have h₄ := inputB A B y.reverse []
  have h₅ := outputB A B z []
  have h₆ := leave A B z.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₁ h₂ h₃ h₄ h₅ h₆
  have ha' := (h₁.trans h₂).trans (runA A B ha)
  have hb' := (h₃.trans h₄).trans (runB A B hb)
  have hr := (ha'.trans hb').trans (h₅.trans h₆)
  change Runs (TM2.step (sequence A B)) _
    (initList (machine A B 0 0 []) (x.map (id : Γ' → Γ')))
    (haltList (machine A B 0 0 []) (z.map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,initial,final]
  exact hr.mono (by omega)

end FourierSchur.EffectiveLibrarySeq

end
end

-- SK Stability
section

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
    ‖A v - B v‖ ≤ α * ‖v‖ := by
  have he : ‖difference A B‖ ≤ α :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hα hab
  rw [← difference_apply]
  exact ((difference A B).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg v))

/-- A conjugation can be evaluated using only the displacement B − I. -/
theorem displacement (A B : UnitaryOn n) (x : Space n) :
    A (B (A.symm x)) = A (B (A.symm x) - A.symm x) + x := by
  rw [map_sub, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]

/-- Vary just the conjugating unitary. Both occurrences contribute a
factor αβ, where β bounds the distance of the conjugated map to I. -/
theorem conjugate (A B A' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : Near A' A α) (hb : ∀ v : Space n, ‖v‖ = 1 → ‖B v - v‖ ≤ β)
    (x : Space n) (hx : ‖x‖ = 1) :
    ‖A' (B (A'.symm x)) - A (B (A.symm x))‖ ≤ 2 * α * β := by
  let u := A'.symm x
  let v := A.symm x
  have hu : ‖u‖ = 1 := (A'.symm.norm_map x).trans hx
  have huv : ‖u - v‖ ≤ α := near_inverse ha x hx
  have hstep : ‖B (u-v) - (u-v)‖ ≤ β * ‖u-v‖ :=
    scale B (.refl ℂ _) hβ hb (u-v)
  rw [displacement, displacement A, add_sub_add_right_eq_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (B u - u)) _).trans ?_
  have h₁ := (scale A' A hα ha (B u - u)).trans
    (mul_le_mul_of_nonneg_left (hb u hu) hα)
  have h₂ : ‖A (B u - u) - A (B v - v)‖ ≤ β * α := by
    rw [← map_sub, LinearIsometryEquiv.norm_map,
      show B u - u - (B v - v) = B (u-v) - (u-v) by rw [map_sub]; abel]
    exact hstep.trans (mul_le_mul_of_nonneg_left huv hβ)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem change_first (A B A' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : Near A' A α) (hb : ∀ v : Space n, ‖v‖ = 1 → ‖B v - v‖ ≤ β) :
    Near (comm A' B) (comm A B) (2 * α * β) := by
  intro x hx
  exact conjugate A B A' hα hβ ha hb _ ((B.symm.norm_map x).trans hx)

theorem inverse_comm (A B : UnitaryOn n) : (comm A B).symm = comm B A := by
  simp only [SpecialLibrary.comm, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm]
  rfl

theorem change_second (A B B' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hb : Near B' B α) (ha : ∀ v : Space n, ‖v‖ = 1 → ‖A v - v‖ ≤ β) :
    Near (comm A B') (comm A B) (2 * α * β) := by
  have h := near_inverse (change_first B A B' hα hβ hb ha)
  rwa [inverse_comm, inverse_comm] at h

/-- Two perturbations of size α at distance at most β from the identity. -/
theorem simultaneous (A B A' B' : UnitaryOn n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ β)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ β)
    (ha' : Near A' A α) (hb' : Near B' B α) :
    Near (comm A' B') (comm A B) (2 * α * (2 * β + α)) := by
  have hb'' (x : Space n) (hx : ‖x‖ = 1) : ‖B' x - x‖ ≤ α + β :=
    (norm_sub_le_norm_sub_add_norm_sub _ (B x) _).trans (add_le_add (hb' x hx) (hb x hx))
  intro x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (comm A B' x) _).trans ?_
  exact (add_le_add (change_first A B' A' hα (add_nonneg hα hβ) ha' hb'' x hx)
    (change_second A B B' hα hβ hb' ha x hx)).trans_eq (by ring)

/-- The Solovay–Kitaev stage actually costs at most 18δ³ for the prescribed factors. -/
theorem sharp_bound (A B A' B' : UnitaryOn n) (hp : 0 < δ) (hd : δ ≤ 1)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4 * δ)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4 * δ)
    (ha' : Near A' A (δ^2)) (hb' : Near B' B (δ^2)) :
    Near (comm A' B') (comm A B) (18 * δ ^ 3) := by
  intro x hx
  refine (simultaneous A B A' B' (sq_nonneg δ) (by positivity) ha hb ha' hb' x hx).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hd (pow_nonneg hp.le 3)]

theorem stability (A B A' B' : UnitaryOn n) (hp : 0 < δ) (hd : δ ≤ 1)
    (ha : ∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4 * δ)
    (hb : ∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4 * δ)
    (ha' : ∀ x : Space n, ‖x‖ = 1 → ‖A' x - A x‖ ≤ δ ^ 2)
    (hb' : ∀ x : Space n, ‖x‖ = 1 → ‖B' x - B x‖ ≤ δ ^ 2)
    (x : Space n) (hx : ‖x‖ = 1) :
    ‖A' (B' (A'.symm (B'.symm x))) - A (B (A.symm (B.symm x)))‖ ≤ 20 * δ ^ 3 :=
  (sharp_bound A B A' B' hp hd ha hb ha' hb' x hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hp.le 3))

end FourierSchur.SKStability

end
end

-- SK Transfer
section

/-! A.6. Passing between an arbitrary inverse-closed physical library and
its special-unitary normalization. Taking the commutator cancels both
word phases, including the phases arising from inverse letters. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKTransfer
open Model Library LibrarySynthesis SpecialLibrary SpecialNormalize

variable {G : Alphabet} {n k b : ℕ} {ε : ℝ}

theorem closed (G : Alphabet) : Closed (SpecialNormalize.library G) :=
  SpecialNormalize.closed G

/-- Both targets for the recursive calls belong to the special unitary
group even if the supplied commutator factors do not. -/
theorem special_factors (U : UnitaryOn n) (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    ∃ A B : UnitaryOn n, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧ U = comm A B := by
  obtain ⟨A,B,h⟩ := Commutator.exists_commutator U hU
  refine ⟨normalized A,normalized B,normalized_det A,normalized_det B,?_⟩
  rw [scalar_cancel (phase_unit A) (phase_unit B) (normalized_apply A) (normalized_apply B)]
  exact LinearIsometryEquiv.ext h

theorem comm_error {A B C D : UnitaryOn n} (ha : Near A B (ε/4))
    (hc : Near C D (ε/4)) : Near (comm A C) (comm B D) ε := by
  have h := near_comm ha hc
  rw [show 2*(ε/4+ε/4) = ε by ring] at h
  exact h

/-- Only density in SU on the given small register sizes is required. -/
theorem universal (hG : Universal G) : Universal (SpecialNormalize.library G) := by
  intro m hm hm' U hU δ hδ
  obtain ⟨A,B,ha,hb,h⟩ := special_factors U hU
  obtain ⟨a,h₁,e₁⟩ := hG m hm hm' A ha (δ/4) (by positivity)
  obtain ⟨c,h₂,e₂⟩ := hG m hm hm' B hb (δ/4) (by positivity)
  obtain ⟨z,hz,hz'⟩ := run_phase a
  obtain ⟨w,hw,hw'⟩ := run_phase c
  refine ⟨circuitComm (a.map onGate) (c.map onGate),
    allowed_comm (closed G) (allowed h₁) (allowed h₂),?_⟩
  rw [run_comm,scalar_cancel hz hw hz' hw',h]
  exact comm_error (A := run a) (B := A) (C := run c) (D := B) e₁ e₂

/-- Inverse letters may use a phase different from the chosen
normalization of the inverse. The inverse-closed original alphabet
supplies the correct unnormalized letter. -/
theorem original_letter (hG : Closed G) (U : UnitaryOn k)
    (h : U ∈ SpecialNormalize.library G k) :
    ∃ (V : UnitaryOn k) (z : ℂ), V ∈ G k ∧ ‖z‖ = 1 ∧ ∀ x, U x = z • V x := by
  classical
  rcases Finset.mem_union.mp h with hu|hu
  · obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨V,phase V,hV,phase_unit V,normalized_apply V⟩
  · obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨V.symm,(phase V)⁻¹,hG k V hV,by rw [norm_inv,phase_unit,inv_one],
      scalar_symm (phase_unit V) (normalized_apply V)⟩

theorem original_gate (hG : Closed G) (g : Gate n)
    (h : g.U ∈ SpecialNormalize.library G g.active) :
    ∃ (d : Gate n) (z : ℂ), d.U ∈ G d.active ∧ ‖z‖ = 1 ∧ ∀ x, g.act x = z • d.act x := by
  obtain ⟨V,z,hV,hz,e⟩ := original_letter hG g.U h
  refine ⟨{g with U := V},z,hV,hz,?_⟩
  intro x
  change extend g.wires g.U x = z • extend g.wires V x
  apply (split g.wires).injective
  apply PiLp.ext
  intro r
  rw [map_smul,PiLp.smul_apply,extend_block,extend_block,e]

theorem original_word (hG : Closed G) (c : Circuit n)
    (h : Allowed (SpecialNormalize.library G) c) :
    ∃ (d : Circuit n) (z : ℂ), Allowed G d ∧ d.length = c.length ∧
      ‖z‖ = 1 ∧ ∀ x, run c x = z • run d x := by
  induction c with
  | nil =>
    exact ⟨[],1,fun _ hg => (List.not_mem_nil hg).elim,rfl,norm_one,
      fun x => (one_smul ℂ (run [] x)).symm⟩
  | cons g c ih =>
    obtain ⟨d,z,hd,hl,hz,e⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨f,w,hf,hw,f'⟩ := original_gate hG g (h g List.mem_cons_self)
    refine ⟨f :: d,z*w,?_,by simp [hl],by rw [norm_mul,hz,hw,one_mul],?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hf
      · exact hd u hu
    · intro x
      change run c (g.act x) = (z*w) • run d (f.act x)
      rw [e,f',map_smul,smul_smul]

theorem comm_length (c d : Circuit n) :
    (circuitComm c d).length = 2*(c.length+d.length) := by
  simp only [circuitComm,List.length_append,dagger_cost]
  omega

/-- Return to the unnormalized library on the same wires. There is no
residual phase in the approximation, and no flag or extra work register
is needed for this step. -/
theorem budget (hG : Closed G)
    (h : Budget (SpecialNormalize.library G) n (ε/4) b) : Budget G n ε (4*b) := by
  intro U hU
  obtain ⟨A,B,ha,hb,he⟩ := special_factors U hU
  obtain ⟨c,hc,lc,ec⟩ := h A ha
  obtain ⟨d,hd,ld,ed⟩ := h B hb
  obtain ⟨c',z,hc',lc',hz,ez⟩ := original_word hG c hc
  obtain ⟨d',w,hd',ld',hw,ew⟩ := original_word hG d hd
  refine ⟨circuitComm c' d',allowed_comm hG hc' hd',by rw [comm_length]; omega,?_⟩
  rw [run_comm,← scalar_cancel hz hw ez ew,he]
  exact comm_error (A := run c) (B := A) (C := run d) (D := B) ec ed

end FourierSchur.SKTransfer

end
end

-- Design Local Cost
section

/-! # Lemma 7.3. Precision and word length for the short-interval net -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
variable {I : Type*} {b t r K : ℕ} {C : ℝ}

def tolerance (b t : ℕ) := ((8:ℝ)*t*256^b)⁻¹

theorem tolerance_pos (b : ℕ) (ht : 1 ≤ t) : 0 < tolerance b t := by
  unfold tolerance
  positivity

theorem tolerance_le (b : ℕ) (ht : 1 ≤ t) : tolerance b t ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  unfold tolerance
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) ht') (one_le_pow₀ (by norm_num)))

theorem tolerance_error (b : ℕ) (ht : 1 ≤ t) :
    2*(t:ℝ)*((256:ℝ)^b * tolerance b t) = 1/4 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  unfold tolerance
  field_simp
  ring

theorem word_cost (hK : (K:ℝ) ≤ C*((tolerance b t)⁻¹)^6) (ht : 1 ≤ t) :
    ((256^b*K+1:ℕ):ℝ) ≤ (C*8^6+1)*(256:ℝ)^(7*b)*(t:ℝ)^6 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 1 ≤ (256:ℝ)^(7*b)*(t:ℝ)^6 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ ht')
  rw [tolerance,inv_inv] at hK
  rw [show 7*b = b*7 by omega,pow_mul] at hp ⊢
  push_cast
  have hx := mul_le_mul_of_nonneg_left hK (by positivity : (0:ℝ) ≤ 256^b)
  exact (add_le_add hx hp).trans (le_of_eq (by ring))

theorem polynomial_cost (h : b ≤ r * Nat.clog 2 (t+1)) (ht : 1 ≤ t) (hC : 0 ≤ C) :
    C*(256:ℝ)^(7*b)*(t:ℝ)^6 ≤ C*2^(56*r)*(t:ℝ)^(56*r+6) := by
  have hv : (256:ℝ)^b ≤ (2*(t:ℝ))^(8*r) := by exact_mod_cast interval_cost ht h
  have hu : (256:ℝ)^(7*b) ≤ (2*(t:ℝ))^(56*r) := by
    rw [show 7*b=b*7 by omega,show 56*r=8*r*7 by omega,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hv 7
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC)
    (pow_nonneg (Nat.cast_nonneg _) 6)).trans ?_
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

end FourierSchur.DesignLocal

end
end

-- Fock Readout
section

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
      ((q (e,false) : ℂ) + Complex.I * q (e,true)) * readout x q v := by
  rw [positionEntry, act_smul, act_add, act_smul, map_smul, map_add, map_smul,
    position_action, position_action]
  simp only [smul_eq_mul]
  ring

theorem momentum_entry (r : ℕ) (e : M) (x : X) (q : M × Bool → ℝ) (v : Vec (States X M)) :
    readout x q (act (momentumEntry r e) v) = normFactor r *
      ((-Complex.I * deriv (fun t => readout x (Function.update q (e,false) t) v) (q (e,false))) +
        Complex.I * (-Complex.I * deriv
          (fun t => readout x (Function.update q (e,true) t) v) (q (e,true)))) := by
  rw [momentumEntry, act_smul, act_add, act_smul, map_smul, map_add, map_smul,
    momentum_action, momentum_action]
  rfl

variable {S I : Type*} {g r : ℕ}

omit [DecidableEq M] in
theorem with_vacuum (v : WordSpace S I) (x : S → I) (q : M → ℝ) :
    readout (Sum.inl ∘ x) q (embed (0 : M → ℕ) v) =
      v x * ∏ i, (gaussian (q i) : ℂ) := by
  have he : ∀ y : S → I, (Sum.inl ∘ x : S → I ⊕ I) = Sum.inl ∘ y ↔ x = y := by
    intro y
    exact ⟨fun h => funext fun a => Sum.inl.inj (congrFun h a), by rintro rfl; rfl⟩
  rw [embed_eq, readout, Finsupp.lift_apply, Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self, smul_eq_mul]
  have hai (y : S → I) : addAux S I (0 : M → ℕ) y = (Sum.inl ∘ y, 0) := rfl
  simp [hai, he, wave_zero, mul_ite, Finsupp.mem_support_iff]
  exact Or.inl

omit [DecidableEq M] in
theorem off_sector (v : WordSpace S I) (x : S → I ⊕ I) (hx : ¬ clean x) (q : M → ℝ) :
    readout x q (embed (0 : M → ℕ) v) = 0 := by
  have he : ∀ y : S → I, x ≠ Sum.inl ∘ y := by
    rintro y rfl
    exact hx fun a => ⟨y a,rfl⟩
  rw [embed_eq, readout, Finsupp.lift_apply, Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map]
  have hai (y : S → I) : addAux S I (0 : M → ℕ) y = (Sum.inl ∘ y, 0) := rfl
  simp [hai, he]

variable [DecidableEq S]

theorem action (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (coupling g r s t d) (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (target s t d v) := by
  cases d
  · exact fourfold_swap hr s t hst v
  · exact fourfold_contraction hr s t hst v

theorem coordinate_output (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) (q : Entry g r × Bool → ℝ) (x : S → Letters g r) :
    readout (Sum.inl ∘ x) q (act (coupling g r s t d) (embed (0 : Occupation g r) v)) =
      target s t d v x * ∏ i, (gaussian (q i) : ℂ) := by
  rw [action hr s t hst, with_vacuum]

theorem no_leakage (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) (q : Entry g r × Bool → ℝ) (x : Data S g r) (hx : ¬clean x) :
    readout x q (act (coupling g r s t d) (embed (0 : Occupation g r) v)) = 0 := by
  rw [action hr s t hst, off_sector _ _ hx]

end FourierSchur.FockReadout

end
end

-- Bottom Factors
section

/-! # Bottom-row crossing factors in Lemma D.5

The factor of one tableau is an unordered product over its cell inversions.
The position function is padded by the length k off each row. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomFactors
open Tableaux BottomSort

variable {k : ℕ} {s : Shape k} {d i a : ℕ} {t : ℝ}

theorem count_antitone (s : Shape k) : Antitone (fun i => count i s) := by
  intro i j h
  exact HighestWeight.shapeWeight_antitone s (j+1)
    (show (⟨i,by omega⟩ : Fin (j+1)) ≤ Fin.last j from h)

theorem exists_cell (s : Shape k) (i a : ℕ) :
    a < count i s ↔ ∃ c : Cell s, (row c).val = i ∧ (col c).val = a :=
  Partition.in_row s (Fin.last i) a

def cell (s : Shape k) (i a : ℕ) (ha : a < count i s) : Cell s :=
  ((exists_cell s i a).mp ha).choose

theorem cell_spec (s : Shape k) (i a : ℕ) (ha : a < count i s) :
    (row (cell s i a ha)).val = i ∧ (col (cell s i a ha)).val = a :=
  ((exists_cell s i a).mp ha).choose_spec

def time (P : SYT s) (i a : ℕ) : ℕ :=
  if ha : a < count i s then (P.val (cell s i a ha)).val else k

theorem time_cell (P : SYT s) (x : Cell s) (hx : (row x).val = i) :
    time P i (col x).val = (P.val x).val := by
  have h := (exists_cell s i _).mpr ⟨x,hx,rfl⟩
  have hc := cell_spec s i _ h
  have he : cell s i _ h = x :=
    Subtype.ext (Prod.ext (Fin.ext (hc.1.trans hx.symm)) (Fin.ext hc.2))
  rw [time,dif_pos h,he]

theorem time_mono (P : SYT s) (i : ℕ) : Monotone (time P i) := by
  intro a b hab
  by_cases hb : b < count i s
  · have ha := hab.trans_lt hb
    rw [time,time,dif_pos hb,dif_pos ha]
    have h := cell_spec s i a ha
    have g := cell_spec s i b hb
    exact P.property.monotone (show cell s i a ha ≤ cell s i b hb from
      ⟨show (row (cell s i a ha)).val ≤ (row (cell s i b hb)).val by rw [h.1,g.1],
       show (col (cell s i a ha)).val ≤ (col (cell s i b hb)).val by rw [h.2,g.2]; exact hab⟩)
  · rw [time,time,dif_neg hb]
    split
    · exact (Fin.isLt _).le
    · exact le_rfl

theorem time_lt (P : SYT s) (hi : i < d) (a : ℕ) (ha : a < count d s) :
    time P i a < time P d a := by
  have hb := ha.trans_le (count_antitone s hi.le)
  have h := cell_spec s i a hb
  have g := cell_spec s d a ha
  rw [time,time,dif_pos hb,dif_pos ha]
  have hr : row (cell s i a hb) < row (cell s d a ha) := by
    rw [Fin.lt_def,h.1,g.1]
    exact hi
  have hc := Fin.ext (h.2.trans g.2.symm)
  exact P.property (show cell s i a hb < cell s d a ha from
    lt_of_le_not_ge ⟨hr.le,hc.le⟩ (fun e => hr.not_ge e.1))

def product (t : ℝ) (d : ℕ) (P : SYT s) : ℝ :=
  ∏ p ∈ inversions d P, Hecke.offDiag t (content p.2 - content p.1)

theorem product_last (t : ℝ) (hs : height s ≤ d+1) (P : SYT s) (h : last d P) :
    product t d P = 1 := by
  have he := (last_iff_zero _ _ hs).mp h
  rw [inv,Finset.card_eq_zero] at he
  rw [product,he,Finset.prod_empty]

theorem product_step (t : ℝ) (P U : SYT s) {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    product t d P =
      Hecke.offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) * product t d U := by
  have he : (P.val.symm i,P.val.symm j) ∈ inversions d P := by
    rw [mem_inversions]
    refine ⟨hi,hj,?_⟩
    simp only [Equiv.apply_symm_apply]
    omega
  rw [product,product,erase_pair P U h hi hj hU]
  exact (Finset.mul_prod_erase _ _ he).symm

theorem inv_gap (P : SYT s) (p : Cell s × Cell s) (hp : p ∈ inversions d P) :
    (col p.1).val < (col p.2).val ∧ 2 ≤ content p.2 - content p.1 := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_inversions d P p).mp hp
  have hl : (col p.1).val < (col p.2).val := by
    by_contra! he
    exact h₃.not_ge (P.property.monotone ⟨show (row p.2).val ≤ (row p.1).val by omega,he⟩)
  unfold content
  omega

theorem product_pos (ht : 0 < t) (d : ℕ) (P : SYT s) : 0 < product t d P :=
  Finset.prod_pos fun p hp => Hecke.offDiag_pos ht (inv_gap P p hp).2

end FourierSchur.BottomFactors

end
end

-- Strip Instance
section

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
    Horizontal α ν ↔ ∀ u v, u < v → ν v ≤ α u := by
  constructor
  · intro h u v huv
    by_contra! he
    exact huv.ne (h (α u) u v le_rfl (he.trans_le (hn huv.le)) (ha huv.le) he)
  · intro h j u v hu hu' hv hv'
    rcases lt_trichotomy u v with he|he|he
    · exact (hv'.not_ge ((h u v he).trans hu)).elim
    · exact he
    · exact (hu'.not_ge ((h v u he).trans hv)).elim

/-- Lengths of a subdiagram in an arbitrary ambient row indexing type. -/
def Lengths (D : Finset (Cell s)) (β : Fin d → ℕ) : Prop :=
  ∀ (u : Fin d) (j : ℕ), j < β u ↔
    ∃ c ∈ D, (row c).val = u.val ∧ (col c).val = j

def index (hd : height s ≤ d) (c : Cell s) : Fin d :=
  ⟨(row c).val,lt_of_lt_of_le (show (row c).val < height s from
    Finset.le_sup (f := fun z : Fin k × Fin k => z.1.val + 1) c.property) hd⟩

theorem lengths_univ (hw : shapeWeight s d = ν) : Lengths (s := s) univ ν := by
  intro u j
  rw [← hw, Partition.in_row]
  simp

theorem Lengths.card {D : Finset (Cell s)} (hl : Lengths D α) (hd : height s ≤ d) :
    D.card = ∑ u, α u := by
  let f (c : Cell s) (hc : c ∈ D) : Partition.Addr α :=
    ⟨index hd c, ⟨(col c).val,(hl _ _).mpr ⟨c,hc,rfl,rfl⟩⟩⟩
  have he : D.card = (univ : Finset (Partition.Addr α)).card := by
    refine Finset.card_bij f (fun _ _ => mem_univ _) ?_ ?_
    · intro a ha b hb e
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun z : Partition.Addr α => z.1.val) e))
        (Fin.ext (congrArg (fun z : Partition.Addr α => z.2.val) e)))
    · intro a _
      obtain ⟨c,hc,hr,hj⟩ := (hl a.1 a.2.val).mp a.2.isLt
      exact ⟨c,hc,Partition.addr_ext hr hj⟩
  rw [he,card_univ,Fintype.card_sigma]
  simp

theorem Lengths.rowLen_eq {D : Finset (Cell s)} (hl : Lengths D α)
    {r : Fin k} {u : Fin d} (e : r.val = u.val) :
    rowLen D r = α u := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => ?_
    obtain ⟨hc,hr⟩ := mem_filter.mp hc
    exact (hl u (col c).val).mpr ⟨c,hc,by rw [hr,e],rfl⟩
  · by_contra! ht
    obtain ⟨c,hc,hr,hj⟩ := (hl u _).mp ht
    have he : row c = r := Fin.ext (hr.trans e.symm)
    have h := rowLen_bound hc
    rw [he,hj] at h
    exact lt_irrefl _ h

/-- Fill the old boxes by their row numbers, and all new boxes by the
single new largest letter. -/
def fill (s : Shape k) (hd : height s ≤ d) (α : Fin d → ℕ) (c : Cell s) : Fin (d+1) :=
  if (col c).val < α (index hd c) then (index hd c).castSucc else Fin.last d

theorem fill_inner (hd : height s ≤ d) (α : Fin d → ℕ) (c : Cell s) :
    (fill s hd α c).val < d ↔ (col c).val < α (index hd c) := by
  unfold fill
  split <;> simp [*]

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
    Lengths (gt (tableau s hd hw ha hs) d) α := by
  intro u j
  constructor
  · intro h
    obtain ⟨c,_,hr,hj⟩ := (lengths_univ hw u _).mp (h.trans_le (hi u))
    refine ⟨c,(gt_mem _ _ _).mpr ((fill_inner hd α c).mpr ?_),hr,hj⟩
    rw [hj,show index hd c = u from Fin.ext hr]
    exact h
  · rintro ⟨c,hc,hr,hj⟩
    have h := (fill_inner hd α c).mp ((gt_mem _ _ _).mp hc)
    rw [hj,show index hd c = u from Fin.ext hr] at h
    exact h

theorem path_gt (G : SSYT s n) (T : SYT s) (ht : Refines G T) (a : ℕ) :
    path T (gt G a).card = gt G a := by
  have hle : (gt G a).card ≤ k :=
    (card_le_univ _).trans_eq ((Fintype.card_coe s.val).trans s.property.1)
  apply Finset.eq_of_subset_of_card_le _ (path_size T _ hle).symm.le
  intro c hc
  by_contra hn
  have he : gt G a ⊆ path T (T.val c).val := by
    intro b hb
    have hlt : T.val b < T.val c := by
      by_contra! hbc
      have hm : Monotone (letters G) := Tuple.monotone_sort _
      have hh := hm hbc
      rw [ht,ht] at hh
      exact hn ((gt_mem _ _ _).mpr (lt_of_le_of_lt hh ((gt_mem _ _ _).mp hb)))
    exact mem_filter.mpr ⟨mem_univ _,hlt⟩
  exact (mem_filter.mp hc).2.not_ge ((card_le_card he).trans_eq (path_size T _ (T.val c).isLt.le))

theorem last_letter (G : SSYT s (d+1)) (T : SYT s) (ht : Refines G T)
    (i : Fin k) (hi : i.val = (gt G d).card) : (letters G i).val = d := by
  have hn : T.val.symm i ∉ gt G d := by
    rw [← path_gt G T ht, ← hi]
    simp [path]
  have he := ht (T.val.symm i)
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  rw [gt_mem] at hn
  omega

def support (ν : Fin d → ℕ) : Finset (Fin d) := univ.filter fun u => 0 < ν u

/-- Reindex a product on nonzero rows, allowing any amount of padding
on the input partitions. The additional predicate can exclude a row. -/
theorem active_prod (G : SSYT s n) (i : Fin k) (hd : height s ≤ d)
    (hn : Lengths (gt G ((letters G i).val+1)) ν)
    (P : Fin k → Prop) (Q : Fin d → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ r u, r.val = u.val → (P r ↔ Q u))
    (f : Fin k → ℝ) (g : Fin d → ℝ) (hf : ∀ r u, r.val = u.val → f r = g u) :
    (∏ r ∈ (activeRows G i).filter P, f r) = ∏ u ∈ (support ν).filter Q, g u := by
  have hb (r) (hr : r ∈ (activeRows G i).filter P) : r.val < d := by
    have h := (mem_filter.mp (mem_filter.mp hr).1).2
    obtain ⟨c,_,he,_⟩ := row_exists (gt_lower G _) r 0 h
    rw [← he]
    exact (index hd c).isLt
  let cast (r) (hr : r ∈ (activeRows G i).filter P) : Fin d := ⟨r.val,hb r hr⟩
  have he (r : Fin k) (u : Fin d) (e : r.val = u.val) :
      r ∈ (activeRows G i).filter P ↔ u ∈ (support ν).filter Q := by
    have hr : after G i r = ν u := hn.rowLen_eq e
    simp [activeRows,support,hr,hp _ _ e]
  refine Finset.prod_bij cast (fun r hr => (he r (cast r hr) rfl).mp hr)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := d)) h)) ?_ (fun r hr => hf _ _ rfl)
  intro u hu
  have h := (mem_filter.mp (mem_filter.mp hu).1).2
  obtain ⟨c,_,hr,_⟩ := (hn u 0).mp h
  exact ⟨row c,(he _ _ hr).mpr hu,Fin.ext hr⟩

/-- The square root in (B.3), with products over the nonempty rows of ν. -/
def coefficient (α ν : Fin d → ℕ) (u : Fin d) : ℝ :=
  let m := (∑ v, ν v) - ∑ v, α v
  Real.sqrt ((∏ v ∈ support ν, ((ν v : ℝ) - v.val - α u + u.val)) /
    ((m : ℝ) * ∏ v ∈ (support ν).erase u, ((α v : ℝ) - v.val - α u + u.val)))

theorem formula_eq (G : SSYT s n) (T : SYT s) (i : Fin k) (hd : height s ≤ d)
    (ha : Lengths (path T i.val) α) (hn : Lengths (gt G ((letters G i).val+1)) ν)
    {r : Fin k} {u : Fin d} (e : r.val = u.val) :
    formula G T i r = coefficient α ν u := by
  have hi : i.val = ∑ v, α v := (path_size T _ i.isLt.le).symm.trans (ha.card hd)
  have hr : before T i r = α u := ha.rowLen_eq e
  have hnum :
      (∏ j ∈ activeRows G i, ((after G i j : ℝ) - j.val - before T i r + r.val)) =
        ∏ v ∈ support ν, ((ν v : ℝ) - v.val - α u + u.val) := by
    have h := active_prod G i hd hn (fun _ => True) (fun _ => True) (fun _ _ _ => Iff.rfl)
      (fun j => (after G i j : ℝ) - j.val - before T i r + r.val)
      (fun v => (ν v : ℝ) - v.val - α u + u.val)
      (fun j v hj => by rw [hr,e,show after G i j = ν v from hn.rowLen_eq hj,hj])
    simpa using h
  have hden :
      (∏ j ∈ (activeRows G i).erase r, ((before T i j : ℝ) - j.val - before T i r + r.val)) =
        ∏ v ∈ (support ν).erase u, ((α v : ℝ) - v.val - α u + u.val) := by
    rw [← Finset.filter_ne',← Finset.filter_ne']
    refine active_prod G i hd hn _ _ ?_ _ _ ?_
    · intro j v hj
      simp [Fin.ext_iff,hj,e]
    · intro j v hj
      rw [hr,e,show before T i j = α v from ha.rowLen_eq hj,hj]
  unfold formula coefficient
  dsimp only
  rw [hnum,hden,hn.card hd,hi]

/-- Any actual prefix with these two row profiles has (B.3) as its
conditional amplitude.  Its specified next cell is attained. -/
theorem available_row (G : SSYT s n) (T : SYT s) (ht : Refines G T)
    (i : Fin k) (hd : height s ≤ d)
    (ha : Lengths (path T i.val) α) (hn : Lengths (gt G ((letters G i).val+1)) ν)
    (u : Fin d) (hu : α u < ν u) :
    ∃ r : Fin k, r.val = u.val ∧ before T i r = α u ∧ after G i r = ν u ∧
      (∃ U ∈ rowFibre G T i r, (col (U.val.symm i)).val = α u) ∧
      0 < rowAmplitude (Canonical.vectors s G) T i r ∧
      rowAmplitude (Canonical.vectors s G) T i r = coefficient α ν u := by
  obtain ⟨c,_,he,_⟩ := (hn u _).mp hu
  have hb : before T i (row c) = α u := ha.rowLen_eq he
  have hf : after G i (row c) = ν u := hn.rowLen_eq he
  have hlt : before T i (row c) < after G i (row c) := by rw [hb,hf]; exact hu
  refine ⟨row c,he,hb,hf,?_,row_positive _ _ ht _ _ hlt,
    (conditional_row _ _ ht _ _ hlt).trans (formula_eq G T i hd ha hn he)⟩
  obtain ⟨U,hU⟩ := row_realization G T ht i (row c) hlt
  obtain ⟨h,hrow⟩ := mem_filter.mp hU
  have hag := ((mem_fibre _ _ _ _).mp h).2
  exact ⟨U,hU,by rw [current_col,← before_eq T U i hag,hrow,hb]⟩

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
            rowAmplitude (Canonical.vectors s G) T i r = coefficient α ν u := by
  obtain ⟨s,hd,hw⟩ := Partition.shape_of_partition ν hn
  have hstrip := (horizontal_iff ha hn).mp hs
  let G := tableau s hd hw ha hstrip
  let i : Fin (∑ u, ν u) := ⟨_,hm⟩
  have hA : Lengths (gt G d) α := lengths_inner hd hw ha hi hstrip
  have he : gt G (d+1) = univ := by
    ext c
    exact (gt_mem G _ c).trans (iff_of_true (G.val c).isLt (mem_univ _))
  have hN : Lengths (gt G (d+1)) ν := by rw [he]; exact lengths_univ hw
  have hi' : i.val = (gt G d).card := (hA.card hd).symm
  have hlast := last_letter G _ (standardize_refines G) i hi'
  refine ⟨s,G,i,hw,rfl,hlast,hA,hN,⟨_,standardize_refines G⟩,?_⟩
  intro T ht
  have hp : path T i.val = gt G d := by rw [hi',path_gt G T ht]
  refine ⟨hp,prefix_positive _ _ ht _,available_row G T ht i hd ?_ ?_⟩
  · rw [hp]; exact hA
  · rw [hlast]; exact hN

end FourierSchur.StripInstance

end
end

-- Design Walk Diagonal
section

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
    ‖(∏ j ∈ s, f j) - 1‖ ≤ (s.card:ℝ)*r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show f i * (∏ j ∈ s, f j) - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hn,one_mul]
    linarith only [ih,hf i]

def weight (z : Fin d → ℂ) (i : Ind t d) :=
  ∏ k, z (i.1 k) * star (z (i.2 k))

theorem weight_near (z : Fin d → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    {r : ℝ} (hr : ∀ j, ‖z j - 1‖ ≤ r) (i : Ind t d) :
    ‖weight z i - 1‖ ≤ 2*(t:ℝ)*r := by
  rw [show 2*(t:ℝ)*r = (univ : Finset (Fin t)).card * (2*r) by simp; ring]
  refine near_product univ (fun k => z (i.1 k) * star (z (i.2 k))) ?_ ?_
  · intro j
    rw [norm_mul,norm_star,hz,hz,one_mul]
  intro j
  let u := z (i.1 j)
  let v := z (i.2 j)
  change ‖u * star v - 1‖ ≤ _
  rw [show u * star v - 1 = u * (star v - 1) + (u - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖u‖ = 1 from hz _,one_mul,show star v - 1 = star (v-1) by rw [star_sub,star_one],norm_star,two_mul]
  exact add_le_add (hr _) (hr _)

theorem matrix_diag (t : ℕ) (D : Haar.Group d) {z : Fin d → ℂ}
    (hD : D.val = Matrix.diagonal z) :
    matrix t D = Matrix.diagonal (weight z : Ind t d → ℂ) := by
  ext i j
  rw [matrix,Matrix.of_apply,Haar.balanced,Matrix.diagonal_apply]
  by_cases he : i = j
  · subst j
    simp only [hD,Matrix.diagonal_apply,if_true,weight]
  rw [if_neg he]
  have hk : ∃ k, i.1 k ≠ j.1 k ∨ i.2 k ≠ j.2 k := by
    by_contra! h
    exact he (Prod.ext (funext fun k => (h k).1) (funext fun k => (h k).2))
  obtain ⟨k,hk⟩ := hk
  apply Finset.prod_eq_zero (mem_univ k)
  rcases hk with hk|hk <;> simp [hD,Matrix.diagonal_apply,hk]

theorem rep_diag (D : Haar.Group d) {z : Fin d → ℂ} (hD : D.val = Matrix.diagonal z)
    (x : Space t d) (i : Ind t d) :
    rep t d D x i = weight z i * x i := by
  change (matrix t D *ᵥ x.ofLp) i = _
  rw [matrix_diag t D hD,Matrix.mulVec_diagonal]

theorem diag_bound (D : Haar.Group d) {z : Fin d → ℂ} (hD : D.val = Matrix.diagonal z)
    (hz : ∀ j, ‖z j‖ = 1) {r : ℝ} (hr : 0 ≤ r) (he : ∀ j, ‖z j - 1‖ ≤ r)
    (x : Space t d) :
    ‖rep t d D x - x‖ ≤ 2*(t:ℝ)*r*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply,rep_diag D hD,← sub_one_mul,norm_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (weight_near _ hz he i) (norm_nonneg _)) _

end FourierSchur.DesignWalk

end
end

-- Small Fourier Base
section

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

theorem probability_nonneg (μ : Shape k) (s : Shape (k+1)) : 0 ≤ probability μ s := by
  unfold probability
  positivity

theorem coefficient_sq (μ : Shape k) (s : Shape (k+1)) :
    coefficient μ s ^ 2 = probability μ s := Real.sq_sqrt (probability_nonneg μ s)

theorem dim_pos (μ : Shape k) : 0 < Fintype.card (SYT μ) :=
  Fintype.card_pos_iff.mpr (YoungIrrep.nonempty_syt μ)

end FourierSchur.SmallFourier

end
end

-- Grid Sampling
section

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
      2*w*h * (2*h)^2 + Real.exp (-((w:ℝ)*h)^2/2) * √2 := by
  let F := fun x => Real.exp (x^2/2) * ‖gaussian x‖^2
  have hi : Integrable F := .of_integral_ne_zero (by unfold F; rw [real_half_moment]; positivity)
  have hc := GaussianDeficit.continuous_gaussian
  have hd : Continuous (fun x : ℝ => -(x • gaussian x)) := (continuous_id.smul hc).neg
  refine le_trans (midpoint_estimate (S := supportI w h)
    (c := fun i : Fin N => lineAt w m h i) (C := 2*h) (E := Real.exp (-((w:ℝ)*h)^2/2))
    (fun _ => measurableSet_Ioc) (line_pairwise N m hh) (Real.sqrt_pos.mpr hh)
    (fun _ => (interval_volume _ hh).trans (Real.sq_sqrt hh.le).symm)
    (fun _ => measure_Ioc_lt_top.ne) measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun _ => hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hi (fun x => by unfold F; positivity) (by positivity) ?_) ?_
  · intro i x hx
    unfold lineAt
    split
    · rename_i hk
      exact Or.inl ⟨cell_kept hh hx hk,
        cell_lipschitz hh hx hd GaussianDeficit.derivative gaussian_gradient⟩
    · rename_i hk
      rw [sub_zero]
      exact Or.inr (tail_weight (cell_lost hh hx hk) _)
  · unfold F
    rw [support_volume _ hh, real_half_moment]

theorem plane_samples (N u w m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
      (h:ℂ) * planeAt u w m h ij.1 ij.2‖^2) ≤
      (2*w*h)^2 * (4*((u:ℝ)+1)*h)^2 + Real.exp (-((w:ℝ)*h)^2/2) * 2^(u+1) := by
  let F := fun p : ℝ × ℝ => Real.exp ((p.1^2+p.2^2)/2) * ‖wave u p‖^2
  have hi : Integrable F := .of_integral_ne_zero (by unfold F; rw [plane_half_moment]; positivity)
  let S := supportI w h ×ˢ supportI w h
  have hs : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : volume S ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  refine le_trans (midpoint_estimate (S := S) (C := 4*((u:ℝ)+1)*h)
    (c := fun ij : Fin N × Fin N => planeAt u w m h ij.1 ij.2)
    (E := Real.exp (-((w:ℝ)*h)^2/2))
    (fun _ => rect_measurable _ _ _ _) (rect_pairwise N m hh) hh
    (fun _ => rect_volume _ hh _ _) (fun _ => rect_finite _ _ _ _) hs hf
    (fun _ => rect_integrable (wave_cont u) _ _ _ _) hi
    (fun p => by unfold F; positivity) (by positivity) ?_) ?_
  · intro ij p hp
    unfold planeAt
    split
    · rename_i hk
      exact Or.inl ⟨⟨cell_kept hh hp.1 hk.1, cell_kept hh hp.2 hk.2⟩, plane_variation u hh hp⟩
    · rename_i hk
      rw [sub_zero]
      refine Or.inr (tail_weight (t := p.1^2+p.2^2) ?_ _)
      by_cases hx : kept w m ij.1
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (cell_lost hh hp.2 (fun hy => hk ⟨hx,hy⟩))
      · exact le_add_of_le_of_nonneg (cell_lost hh hp.1 hx) (sq_nonneg _)
  · unfold F S
    rw [plane_half_moment, Measure.volume_eq_prod, measureReal_prod_prod, support_volume _ hh,
      ← sq (2*w*h)]

def width (κ J : ℕ) (h : ℝ) : ℕ := ⌈((κ:ℝ)*J)/h⌉₊

theorem radius (κ J : ℕ) {h : ℝ} (hh : 0 < h) :
    (κ:ℝ)*J ≤ (width κ J h:ℝ)*h ∧ (width κ J h:ℝ)*h ≤ (κ:ℝ)*J + h := by
  refine ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _), ?_⟩
  have h₁ := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((κ:ℝ)*J)/h)) hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h₁
  exact h₁.le

theorem width_fits (κ J m : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h)
    (hJ : (κ:ℝ)*J + h ≤ π/h) : width κ J h ≤ m := by
  have hb := le_of_mul_le_mul_right (((radius κ J hh).2.trans hJ).trans_eq hπ.symm) hh
  exact_mod_cast hb

theorem paper_tail (κ J u : ℕ) (hκ : 2 ≤ κ) (hu : u+1 ≤ J) {h : ℝ} (hh : 0 < h) :
    Real.exp (-((width κ J h:ℝ)*h)^2/2) * 2^(u+1) ≤
      Real.exp 3 * tolerance κ ^ 2 := by
  have h₁ : 2 ≤ (κ:ℝ) := by exact_mod_cast hκ
  have h₂ : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have h₃ : (u:ℝ)+1 ≤ J := by exact_mod_cast hu
  let r := (width κ J h:ℝ)*h
  have hr : (κ:ℝ)*J ≤ r := (radius _ _ hh).1
  have hr' : 2*κ + ((u:ℝ)+1) ≤ r^2/2 + 3 := by
    nlinarith [sq_nonneg (r-2), mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [tolerance, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_assoc, ← pow_add]
  have ht : (2:ℝ)^(u+1+κ*2) ≤ Real.exp ((u+1+κ*2:ℕ):ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (u+1+κ*2)
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast
  unfold r at hr'
  linarith

end FourierSchur.GridSampling

end
end

-- Grid Precision
section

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
    |radialLog u z - logApprox u x y f| ≤ (u:ℝ)*δ + δ + (u:ℝ)*δ/2 := by
  have h₁ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) u)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u), ← abs_mul] at h₁
  have h₂ := log_sum_error u f hf
  rw [log_factorial] at h₂
  rw [abs_le] at h₁ hy h₂
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)] at h₁
  unfold radialLog logApprox
  rw [abs_le]
  constructor <;> linarith

theorem precision_budget {b a u : ℕ} (hu : u+1 ≤ 2^a) :
    let δ := tolerance (2*b+a+2)
    ((u:ℝ)*δ + δ + (u:ℝ)*δ/2) + (u:ℝ)*δ + δ ≤ tolerance (2*b) := by
  intro δ
  have h₁ : (u:ℝ)+1 ≤ 2^a := by exact_mod_cast hu
  have h₂ : 0 < δ := tolerance_pos _
  have h₃ : 4*2^a*δ = tolerance (2*b) := by
    unfold δ tolerance
    rw [pow_add, pow_add]
    field_simp
    ring
  rw [← h₃]
  nlinarith [mul_le_mul_of_nonneg_right h₁ h₂.le, Nat.cast_nonneg (α:=ℝ) u]

theorem signal_precision {b a u : ℕ} (hu : u+1 ≤ 2^a)
    {z : ℂ} (hz : z ≠ 0) {x y t : ℝ} {f : ℕ → ℝ}
    (hx : |x - log ‖z‖| ≤ tolerance (2*b+a+2))
    (hy : |y - (‖z‖^2/2 + log π/2)| ≤ tolerance (2*b+a+2))
    (ht : |t - z.arg| ≤ tolerance (2*b+a+2))
    (hf : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ tolerance (2*b+a+2)) :
    ‖occupation u z - rounded b a u x y t f‖ ≤ tolerance (2*b) := by
  rw [← polar_formula u hz, rounded]
  refine (clipped_error _ (radial_nonpos u hz) _ _ _).trans ?_
  refine le_trans (add_le_add (add_le_add (radial_error u z hx hy hf) ?_) le_rfl)
    (precision_budget hu)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem flag_error {b a u : ℕ} (hu : u+1 ≤ 2^a) {z : ℂ} (hz : z ≠ 0)
    {x y t d : ℝ} {f : ℕ → ℝ} (hd : |d| ≤ 1)
    (hx : |x - log ‖z‖| ≤ tolerance (2*b+a+2))
    (hy : |y - (‖z‖^2/2 + log π/2)| ≤ tolerance (2*b+a+2))
    (ht : |t - z.arg| ≤ tolerance (2*b+a+2))
    (hf : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ tolerance (2*b+a+2)) :
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*rounded b a u x y t f
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by
  intro v w
  have hc (q : ℂ) : ‖(d:ℂ)*q‖ ≤ ‖q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hd
  apply flag_precision b ((hc _).trans (occupation_modulus u z))
    ((hc _).trans (clipped_modulus _ _ _))
  rw [← mul_sub]
  exact (hc _).trans (signal_precision hu hz hx hy ht hf)

end FourierSchur.GridPrecision

end
end

-- Discrete Gaussian Error Reference
section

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
      ‖run C (ket (zeroBits (2*c))) - realState c‖ ≤ 4 * spacing (2^(2*c)) := by
  let n := 2^(2*c)
  let m := n/2
  let h := spacing n
  have hp : 0 < 2*c := by omega
  obtain ⟨P,hP,he⟩ := GridPolynomial.line_approximation n c m
    (spacing_pos n) (GaussianDeficit.spacing_parameters c hc).2
  have hd : P.natDegree ≤ 122*(c+3) := hP.trans
    (by simpa using GridPolynomial.linear_degree c 0)
  obtain ⟨C,hC,hce⟩ := approximate_line (2*c) (122*(c+3)) (lower c 0 m h)
    (upper c 0 m h) hp P hd (lineSample m h) (tolerance_pos c).le he
  refine ⟨C,hC,hce.trans ?_⟩
  have hl := GaussianDeficit.line_deficit (2*c) hp
  have ht := twice_tolerance c
  change 2*tolerance c + |1 - ‖realState c‖| ≤ 4*h
  change |1 - ‖realState c‖| ≤ 3*h at hl
  change 2*tolerance c ≤ h at ht
  linarith only [hl,ht]

theorem reference_signed (c : ℕ) (hc : 2 ≤ c) :
    ∃ C : Circuit (2*c), C.length ≤ realCost c + 1 ∧
      ‖run C (ket (zeroBits (2*c))) - signedState (2*c)‖ ≤ 4 * spacing (2^(2*c)) := by
  obtain ⟨C,hC,he⟩ := reference_circuit c hc
  unfold realState at he
  have hpos : 0 < 2*c := by omega
  generalize 2*c = n at C he hpos ⊢
  cases n with
  | zero => omega
  | succ p =>
    obtain ⟨d,hd,hde⟩ := signed_line p (encode (spacing (2^(p+1))) gaussian)
    refine ⟨C ++ d,by rw [List.length_append]; exact Nat.add_le_add hC hd,?_⟩
    rw [signedState,run_append,← hde,← map_sub,LinearIsometryEquiv.norm_map,
      ← show lineSample (2^(p+1)/2) (spacing (2^(p+1))) =
        (fun i : ℕ => encode (spacing (2^(p+1))) gaussian ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))
        from funext (GaussianDeficit.lineSample_eq _ _)]
    exact he

theorem reference_padded (c : ℕ) (hc : 2 ≤ c) :
    ∃ C : Circuit (2*c), C.length ≤ realCost c + 1 ∧
      ∀ a : ℕ, ∀ ψ : Space (2*c+a),
        ‖ψ - clean (2*c) a (run C (ket (zeroBits (2*c))))‖ ≤ spacing (2^(2*c)) →
        ‖ψ - clean (2*c) a (signedState (2*c))‖ ≤ 5 * spacing (2^(2*c)) := by
  obtain ⟨C,hC,he⟩ := reference_signed c hc
  refine ⟨C,hC,?_⟩
  intro a ψ hψ
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clean (2*c) a (run C (ket (zeroBits (2*c))))) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map]
  linarith only [he,hψ]

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Main Deficit
section

/-! A quantitative norm budget for deterministic amplification at every
precision. The first admissible precision needs no asymptotic estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open MeasureTheory Grid GridGaussian GridOperators GridFourier GaussianDeficit
open DiscreteGaussianError
open scoped Real

theorem moment_majorant (x : ℝ) : ‖x • gaussian x‖^2 ≤ (1/2) * reference x := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,gaussian_norm_sq,reference,← mul_div_assoc,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hx : x^2 ≤ 1/2 * Real.exp (3*x^2/4) := by
    rw [show 3*x^2/4 = (3*x^2/4-1)+1 by ring,Real.exp_add]
    have h : 3*x^2/4 ≤ Real.exp (3*x^2/4-1) := by
      linarith [Real.add_one_le_exp (3*x^2/4-1)]
    have h' : (8:ℝ)/3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith [mul_le_mul h h' (by norm_num) (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show 3*x^2/4 + -x^2 = -x^2/4 by ring]

theorem second_moment : (∫ x : ℝ, ‖x • gaussian x‖^2) ≤ 1 := by
  have hr : Integrable reference := .of_integral_ne_zero (by rw [reference_integral]; norm_num)
  refine (integral_mono moment_integral.1 (hr.const_mul (1/2)) moment_majorant).trans_eq ?_
  rw [integral_const_mul,reference_integral]
  norm_num

theorem energy_loss (N : ℕ) [NeZero N] (hN : Even N) :
    energy (gaussian - projected N gaussian) ≤ 10/9 * spacing N ^ 2 := by
  let h := spacing N
  have hp : 0 < h := spacing_pos N
  have hg : Continuous (fun x : ℝ => -(x • gaussian x)) :=
    (continuous_id.smul continuous_gaussian).neg
  have hi : Integrable (fun x : ℝ => ‖-(x • gaussian x)‖^2) := by
    simp only [norm_neg]
    exact moment_integral.1
  have he := reconstruction_error hp (N/2) (spacing_radius hN) hg derivative
    gaussian_integrable hi moment_integral.1
  simp only [norm_neg] at he
  unfold energy projected
  rw [signed_image hN]
  refine he.trans ?_
  have hπ : 9 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have h₁ : (∫ x : ℝ, ‖x • gaussian x‖^2) / (π/h)^2 ≤ 1/9 * h^2 := by
    rw [div_pow,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hπ (sq_nonneg h),
      mul_le_mul_of_nonneg_right second_moment (sq_nonneg h)]
  change _ ≤ 10/9 * h^2
  linarith [mul_le_mul_of_nonneg_left second_moment (sq_nonneg h)]

theorem spacing_small {c : ℕ} (hc : 3 ≤ c) : spacing (2^(2*c)) ≤ 1/3 := by
  have hn : (64:ℝ) ≤ 2^(2*c) :=
    (show (64:ℝ) ≤ 2^6 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold spacing
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_lt_d2]

theorem deficit {c : ℕ} (hc : 3 ≤ c) :
    |1 - ‖signedState (2*c)‖| ≤ 2/3 * spacing (2^(2*c))^2 := by
  let v := gaussian_lp.toLp gaussian
  have hv : ‖v‖^2 = 1 := by
    rw [← lp_energy,energy_ae gaussian_lp.coeFn_toLp]
    exact gaussian_norm_integral
  have hn : Even ((2:ℕ)^(2*c)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
    rw [hk,pow_succ]
    exact even_two.mul_left _
  have h := sampling_pythagoras (2^(2*c)) v
  rw [reconstruction_norm _ v gaussian_lp.coeFn_toLp,Real.sq_sqrt (by unfold energy; positivity),hv] at h
  have hh := h.symm.trans_le (energy_loss _ hn)
  change 1 - ‖E (2^(2*c)) ℂ (gaussian_lp.toLp gaussian)‖^2 ≤ _ at hh
  rw [← signedState_norm_eq] at hh
  have h₁ := signedState_norm (2*c)
  have h₂ : 2/3 ≤ ‖signedState (2*c)‖ := by
    nlinarith [norm_nonneg (signedState (2*c)),spacing_small hc,spacing_pos (2^(2*c))]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem error_budget {c : ℕ} (hc : 3 ≤ c) :
    (4*π+1)*(tolerance (c+3) + |1 - ‖signedState (2*c)‖|)+tolerance (c+3) ≤
      5*spacing (2^(2*c)) := by
  have h : tolerance (c+3) ≤ spacing (2^(2*c))/16 := by
    have ht := twice_tolerance c
    unfold tolerance at *
    rw [pow_add,mul_inv]
    norm_num
    linarith
  have ha : 4*π+1 ≤ 14 := by linarith [Real.pi_lt_d2]
  have hp := tolerance_pos (c+3)
  apply (add_le_add_left (mul_le_mul_of_nonneg_right ha
    (add_nonneg hp.le (abs_nonneg _))) _).trans
  have hs := spacing_pos (2^(2*c))
  nlinarith [deficit hc,mul_le_mul_of_nonneg_left (spacing_small hc) hs.le]

theorem first_precision (a : ℕ) (U : Model.Circuit (2*2+a)) :
    ‖Model.run U (NandCompiler.ket (NandCompiler.zeros (2*2+a))) -
      Model.clean (2*2) a (signedState (2*2))‖ ≤ 5*spacing (2^(2*2)) := by
  apply (norm_sub_le _ _).trans
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  have hk (n : ℕ) : ‖NandCompiler.ket (NandCompiler.zeros n)‖ = 1 := ExactThree.ket_norm _
  rw [hk]
  have h := twice_tolerance 2
  norm_num [tolerance] at h
  norm_num
  linarith [signedState_norm 4]

end FourierSchur.DiscreteGaussianMain

end
end

-- C One Rotation Gate
section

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
    turn φ x lo = (cos φ:ℂ)*x lo - (sin φ:ℂ)*x hi := rfl

theorem turn_hi (φ : ℝ) (x : Space 1) :
    turn φ x hi = (sin φ:ℂ)*x lo + (cos φ:ℂ)*x hi := rfl

theorem turn_inner (φ : ℝ) (x y : Space 1) : ⟪turn φ x,turn φ y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [inner_coords,inner_coords,turn_lo,turn_lo,turn_hi,turn_hi]
  simp only [map_add,map_sub,map_mul,Complex.conj_ofReal]
  have h : (sin φ:ℂ)^2 + (cos φ:ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq φ
  calc
    _ = ((sin φ:ℂ)^2+(cos φ:ℂ)^2)*(y lo * conj (x lo) + y hi * conj (x hi)) := by ring
    _ = _ := by rw [h,one_mul]

def rotate (φ : ℝ) : UnitaryOn 1 :=
  ((turn φ).isometryOfInner (turn_inner φ)).toLinearIsometryEquiv rfl

def line (p : Bool → Bits n) (θ : ℝ) : Space n :=
  (cos θ : ℂ) • ket (p false) + (sin θ : ℂ) • ket (p true)

def ray (θ : ℝ) : Space 1 := line (fun b _ => b) θ

theorem ray_lo (θ : ℝ) : ray θ lo = (cos θ : ℂ) := by
  change ((cos θ : ℂ) • ket lo + (sin θ : ℂ) • ket hi : Space 1) lo = _
  simp [PiLp.add_apply,PiLp.smul_apply,ket,SKTwoRotation.lo_ne_hi]

theorem ray_hi (θ : ℝ) : ray θ hi = (sin θ : ℂ) := by
  change ((cos θ : ℂ) • ket lo + (sin θ : ℂ) • ket hi : Space 1) hi = _
  simp [PiLp.add_apply,PiLp.smul_apply,ket,SKTwoRotation.lo_ne_hi.symm]

theorem rotate_ray (θ φ : ℝ) : rotate φ (ray θ) = ray (θ + φ) := by
  change turn φ (ray θ) = _
  apply PiLp.ext
  intro i
  rcases bit_cases i with rfl|rfl
  · rw [turn_lo,ray_lo,ray_hi,ray_lo,cos_add]
    push_cast
    ring
  · rw [turn_hi,ray_lo,ray_hi,ray_hi,sin_add]
    push_cast
    ring

theorem controlled (i j : Fin n) (hij : i ≠ j) (φ : ℝ) :
    ∃ c : Circuit n, c.length = 1 ∧ ∀ p : Bool → Bits n,
      (∀ b, p b i = b) → (∀ b t, t ≠ i → p b t = p false t) → ∀ θ,
      run c (line p θ) = line p (θ + if p false j then φ else 0) := by
  let e := bitLayout i
  have hi : e (.inl 0) = i := bitLayout_index i
  obtain ⟨k,hk⟩ := e.surjective j
  cases k with
  | inl k =>
    rw [Subsingleton.elim k 0,hi] at hk
    exact (hij hk).elim
  | inr k =>
    refine ⟨digitGate e k (rotate φ),rfl,?_⟩
    intro p h hp θ
    let s := (splitBits e (p false)).1
    have he (b : Bool) : p b = pack e s (fun _ => b) := by
      funext t
      obtain ⟨u,rfl⟩ := e.surjective t
      cases u with
      | inl u => rw [pack_left,Subsingleton.elim u 0,hi,h]
      | inr u =>
        rw [pack_right]
        exact hp b _ (by rw [←hi]; exact e.injective.ne (by simp))
    have hl (v : ℝ) (t : Bits (n-1)) :
        split e (line p v) t = if t=s then ray v else 0 := by
      simp only [line,he,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,GridFlagAux.split_ket]
      by_cases ht : t=s <;> simp [ht,ray,line]
    have hs : s k = p false j := by rw [←hk]; rfl
    apply (split e).injective
    apply PiLp.ext
    intro t
    rw [digitGate_run,hl,hl]
    by_cases ht : t=s
    · subst t
      simp only [if_true,hs]
      split <;> simp [rotate_ray]
    · simp [ht]

end FourierSchur.COneRotation

end
end

-- Count Erase
section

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
    split (flat n b) (run (high n c) (branch i v)) m = run c (ket i) m • v := by
  let e := flat n b
  have hw (x : Bits n) : split (turn e) (branch i v) x = v x • ket i := by
    apply PiLp.ext
    intro j
    rw [split_pack,pack_turn,← split_pack,branch_at]
    by_cases h : j = i <;> simp [h,ket]
  apply PiLp.ext
  intro x
  change split e _ m x = _
  rw [split_pack,← pack_turn]
  unfold high
  rw [← split_pack (turn e),place_run,hw,map_smul,PiLp.smul_apply,PiLp.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_comm]

def inverseColumn (i : Bits b) : Space b := run (dagger (transform b)) (ket i)

theorem cancel (i m : Bits b) :
    inverseColumn i m * stdAddChar (label b m * label b i) =
      inverseColumn (zeroBits b) m := by
  have hz : label b (zeroBits b) = 0 := by
    change (number (NandCompiler.zeros b) : ZMod (2^b)) = _
    rw [FlagFourier.number_zero,Nat.cast_zero]
  change Generation.entry b (run (dagger (transform b))) m i * _ =
    Generation.entry b (run (dagger (transform b))) m (zeroBits b)
  rw [inverse_character,inverse_character,hz,mul_zero,neg_zero,mul_assoc,
    ← AddChar.map_add_eq_mul,neg_add_cancel]

def erase (c : Circuit (n+b)) : Circuit (n+b) :=
  let d := high n (dagger (transform b))
  d ++ c ++ dagger d

theorem erase_cost (c : Circuit (n+b)) :
    (erase (n:=n) (b:=b) c).length ≤ c.length + 2 * (b^2+b) := by
  unfold erase high
  simp only [List.length_append,dagger_cost,place_length]
  have := transform_cost b
  omega

theorem erase_bound (c : Circuit (n+b)) (i : Bits b) (v : Space n)
    (R : Bits b → UnitaryOn n) (hc : run c = multiplex (flat n b) R)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ m, ‖R m v - stdAddChar (label b m * label b i) • v‖ ≤ δ) :
    ‖run (erase (n:=n) (b:=b) c) (branch i v) - branch (zeroBits b) v‖ ≤ δ := by
  let d := high n (dagger (transform b))
  change ‖run (d ++ c ++ dagger d) _ - _‖ ≤ δ
  rw [run_append,run_append,run_dagger,← (run d).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,← (split (flat n b)).norm_map,map_sub,hc]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have ha : ∑ m, ‖inverseColumn i m‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq,inverseColumn,LinearIsometryEquiv.norm_map,ket_norm,one_pow]
  calc
    _ ≤ ∑ m, ‖inverseColumn i m‖^2 * δ^2 := by
      apply Finset.sum_le_sum
      intro m _
      rw [PiLp.sub_apply,multiplex_block]
      unfold d
      rw [high_block,high_block,map_smul]
      change ‖inverseColumn i m • R m v - inverseColumn (zeroBits b) m • v‖^2 ≤ _
      rw [← cancel i,← smul_smul,← smul_sub,norm_smul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h m) _) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,ha,one_mul]

end FourierSchur.CountErase

end
end

-- Grid Tensor Core
section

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
    read L b i j = b (L ⟨i,j⟩) := by rfl

def state (L : Wires w N) (v : ∀ i, Space (w i)) : Space N :=
  WithLp.toLp 2 (fun b => ∏ i, v i (read L b i))

theorem state_at (L : Wires w N) (v : ∀ i, Space (w i)) (b : Bits N) :
    state L v b = ∏ i, v i (read L b i) := by rfl

theorem state_norm (L : Wires w N) (v : ∀ i, Space (w i)) :
    ‖state L v‖ = ∏ i, ‖v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,← Finset.prod_pow]
  simp only [state_at,norm_prod,← Finset.prod_pow,PiLp.norm_sq_eq_of_L2]
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp (read L) (fun b => ∏ i, ‖v i (b i)‖^2)

theorem update_diff (L : Wires w N) (v : ∀ i, Space (w i)) (i : ι) (x y : Space (w i)) :
    state L (Function.update v i x) - state L (Function.update v i y) =
      state L (Function.update v i (x-y)) := by
  apply PiLp.ext
  intro b
  rw [PiLp.sub_apply,state_at,state_at,state_at]
  have hu (r : Space (w i)) :
      (∏ j, Function.update v i r j (read L b j)) =
        r (read L b i) * ∏ j ∈ Finset.univ.erase i, v j (read L b j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hu,hu,hu,PiLp.sub_apply,sub_mul]

theorem update_bound (L : Wires w N) (v : ∀ i, Space (w i))
    (hv : ∀ i, ‖v i‖ ≤ 1) (i : ι) (x y : Space (w i)) :
    ‖state L (Function.update v i x) - state L (Function.update v i y)‖ ≤ ‖x-y‖ := by
  rw [update_diff,state_norm,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  exact hv j

omit [Fintype ι] in
theorem slot (L : Wires w N) (i : ι) :
    ∃ a, ∃ e : Layout N (w i) a, ∀ j, e (.inl j) = L ⟨i,j⟩ := by
  exact layout_exists (⟨fun j => L ⟨i,j⟩, fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (L.injective h)).2⟩ : Fin (w i) ↪ Fin N)

omit [Fintype ι] in
theorem off_slot (L : Wires w N) (i : ι)
    (e : Layout N (w i) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (b : Bits N) (x : Bits (w i)) {j : ι} (hj : j ≠ i) :
    read L (overwrite e b x) j = read L b j := by
  funext k
  rw [read_at,read_at]
  obtain ⟨r,hr⟩ := e.surjective (L ⟨j,k⟩)
  cases r with
  | inl r =>
    rw [he] at hr
    exact (hj (congrArg Sigma.fst (L.injective hr.symm))).elim
  | inr r => rw [← hr,overwrite_inactive]

theorem placed (L : Wires w N) (v : ∀ i, Space (w i)) (i : ι)
    (e : Layout N (w i) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩) (C : Circuit (w i)) :
    run (place e C) (state L v) = state L (Function.update v i (run C (v i))) := by
  apply PiLp.ext
  intro b
  let c := ∏ j ∈ Finset.univ.erase i, v j (read L b j)
  have hread : (splitBits e b).2 = read L b i := by
    funext j
    rw [splitBits_active,he,read_at]
  have hsplit : split e (state L v) (splitBits e b).1 = c • v i := by
    apply PiLp.ext
    intro x
    change state L v (overwrite e b x) = _
    rw [state_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      PiLp.smul_apply,smul_eq_mul,mul_comm c]
    have hx : read L (overwrite e b x) i = x := by
      funext j
      rw [read_at,← he,overwrite_active]
    rw [hx]
    congr 1
    unfold c
    exact Finset.prod_congr rfl fun j hj => by rw [off_slot L i e he b x (Finset.mem_erase.mp hj).1]
  rw [run_place,extend_apply,hsplit,hread,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm c,
    state_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  unfold c
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def stage (s : Finset ι) (u v : ∀ i, Space (w i)) (i : ι) : Space (w i) :=
  if i ∈ s then v i else u i

theorem partial_run (L : Wires w N) (C : ∀ i, Circuit (w i))
    (u v : X → ∀ i, Space (w i)) (δ : ι → ℝ)
    (hu : ∀ x i, ‖u x i‖ ≤ 1) (hv : ∀ x i, ‖v x i‖ ≤ 1)
    (he : ∀ x i, ‖run (C i) (u x i) - v x i‖ ≤ δ i)
    (s : Finset ι) :
    ∃ D : Circuit N, D.length = ∑ i ∈ s, (C i).length ∧
      ∀ x, ‖run D (state L (u x)) - state L (stage s (u x) (v x))‖ ≤ ∑ i ∈ s, δ i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,?_⟩
    intro x
    rw [show stage ∅ (u x) (v x) = u x by funext i; simp [stage]]
    simp [run]
  | @insert i s hi ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨a,e,hE⟩ := slot L i
    let d := place e (C i)
    refine ⟨D ++ d,by rw [List.length_append,hD,place_length,Finset.sum_insert hi,add_comm],?_⟩
    intro x
    let f := stage s (u x) (v x)
    have hf : f i = u x i := by simp [f,stage,hi]
    have hf' (j : ι) : ‖f j‖ ≤ 1 := by
      unfold f stage
      split_ifs
      · exact hv x j
      · exact hu x j
    have hupdate : stage (insert i s) (u x) (v x) = Function.update f i (v x i) := by
      funext j
      by_cases hji : j = i
      · subst j; simp [stage]
      · simp [f,stage,hji]
    rw [run_append,hupdate,Finset.sum_insert hi,add_comm (δ i)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run d (state L f)) _).trans
      (add_le_add ?_ ?_)
    · rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact h x
    · rw [show run d (state L f) = _ from placed L f i e hE (C i),hf]
      exact (update_bound L f hf' i _ _).trans (he x i)

theorem parallel (L : Wires w N) (C : ∀ i, Circuit (w i))
    (u v : X → ∀ i, Space (w i)) (δ : ι → ℝ)
    (hu : ∀ x i, ‖u x i‖ ≤ 1) (hv : ∀ x i, ‖v x i‖ ≤ 1)
    (he : ∀ x i, ‖run (C i) (u x i) - v x i‖ ≤ δ i) :
    ∃ D : Circuit N, D.length = ∑ i, (C i).length ∧
      ∀ x, ‖run D (state L (u x)) - state L (v x)‖ ≤ ∑ i, δ i := by
  obtain ⟨D,hD,h⟩ := partial_run L C u v δ hu hv he Finset.univ
  refine ⟨D,hD,fun x => ?_⟩
  have hs : stage Finset.univ (u x) (v x) = v x := by funext i; simp [stage]
  simpa only [hs] using h x

end FourierSchur.GridTensorCore

end
end

-- Shuffle Lift
section

/-! # Lemma 4.4. Placing a fixed state preparation beside arbitrary coherent data -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
namespace FourierSchur.ShuffleLift

variable {I J : Type} [Fintype I] [Fintype J] {n k a m p : ℕ}

theorem norm_sum (v : I → Space n) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i j, ⟪v i,v j⟫_ℂ = if i = j then (r : ℂ)^2 else 0) (β : I → ℂ) :
    ‖∑ i, β i • v i‖ = r * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by
  let b : EuclideanSpace ℂ I := WithLp.toLp 2 β
  have he : ⟪∑ i, β i • v i,∑ i, β i • v i⟫_ℂ = (r : ℂ)^2 * ⟪b,b⟫_ℂ := by
    rw [sum_inner, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i,inner_smul_left,inner_smul_right,h,if_pos rfl]
    · change _ = _ * ⟪β i,β i⟫_ℂ
      rw [RCLike.inner_apply]
      ring
    · intro j _ hj
      rw [inner_smul_left,inner_smul_right,h,if_neg hj.symm,mul_zero,mul_zero]
    · simp
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have hsq : ‖∑ i, β i • v i‖^2 = (r * ‖b‖)^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
    exact he
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg b))).mp hsq

theorem norm_basis (u : I → Bits n) (hu : Function.Injective u) (β : I → ℂ) :
    ‖∑ i, β i • ket (u i)‖ = ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by
  have h (i j : I) : ⟪ket (u i),ket (u j)⟫_ℂ =
      if i = j then ((1:ℝ):ℂ)^2 else 0 := by
    simp [ket,EuclideanSpace.inner_single_left,hu.eq_iff]
  simpa only [one_mul] using norm_sum _ 1 zero_le_one h β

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
    split e (slot e r v) j = if j = r then v else 0 := by
  change split e ((split e).symm (PiLp.single 2 r v)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply,PiLp.single_apply]

theorem slot_ket (e : Layout n k a) (r : Bits a) (x : Bits k) :
    slot e r (ket x) = ket (pack e r x) := by
  apply (split e).injective
  apply PiLp.ext
  intro j
  rw [slot_block,GridFlagAux.split_ket]

theorem slot_run (e : Layout n k a) (r : Bits a) (c : Circuit k) (v : Space k) :
    run (place e c) (slot e r v) = slot e r (run c v) := by
  apply (split e).injective
  apply PiLp.ext
  intro j
  rw [place_run,slot_block,slot_block]
  split <;> simp

theorem slot_inner (e : Layout n k a) (r s : Bits a) (v : Space k) :
    ⟪slot e r v,slot e s v⟫_ℂ = if r = s then (‖v‖ : ℂ)^2 else 0 := by
  by_cases he : r = s
  · subst s
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,LinearIsometry.norm_map]
    rfl
  · rw [if_neg he,← (split e).inner_map_map,PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [slot_block,slot_block]
    by_cases hj : j = r
    · subst j; simp [he]
    · simp [hj]

theorem lift (e : Layout n k a) (r : I → Bits a) (hr : Function.Injective r)
    (c : Circuit k) (x : Bits k) (y : J → Bits k) (z : ℂ) (δ : ℝ)
    (hc : ‖run c (ket x) - z • ∑ j, ket (y j)‖ ≤ δ) (β : I → ℂ) :
    ‖run (place e c) (∑ i, β i • ket (pack e (r i) x)) -
      ∑ i, β i • z • ∑ j, ket (pack e (r i) (y j))‖ ≤
      δ * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖ := by
  let v := run c (ket x) - z • ∑ j, ket (y j)
  have h (i j : I) : ⟪slot e (r i) v,slot e (r j) v⟫_ℂ =
      if i = j then (‖v‖ : ℂ)^2 else 0 := by
    simp only [slot_inner,hr.eq_iff]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [← norm_sum _ _ (norm_nonneg v) h β]
  simp only [v,map_sum,map_smul,map_sub,smul_sub,Finset.sum_sub_distrib,← slot_ket,slot_run]

end FourierSchur.ShuffleLift

end
end

-- Occupation Signed
section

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
    planeSample u m h j k = tensor u h ((j:ℤ)-m) ((k:ℤ)-m) := by
  have hi := GridAverages.rect_integrable (GridAverages.wave_cont u) m h j k
  rw [rectangle,GridWindow.index,GridWindow.index,Measure.volume_eq_prod] at hi
  rw [planeSample,rectangle,GridWindow.index,GridWindow.index,Measure.volume_eq_prod,
    setIntegral_prod (wave u) hi]
  unfold tensor encode
  rw [integral_smul,smul_smul,← sq,inv_pow,Real.sq_sqrt hh.le,
    Complex.real_smul,Complex.ofReal_inv]

def signedState (p u : ℕ) : Space (p+p) :=
  (split (flat p p)).symm (WithLp.toLp 2 (fun y => BinaryQFT.encode p (fun i =>
    tensor u (spacing (2^p)) (signed i) (signed (BinaryQFT.label p y)))))

theorem signed_at {p : ℕ} (u : ℕ) (x y : Bits p) :
    signedState p u (pack (flat p p) y x) =
      tensor u (spacing (2^p)) (signed (BinaryQFT.label p x)) (signed (BinaryQFT.label p y)) := by
  rw [← split_pack,signedState,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem to_signed (p u : ℕ) (hp : 0 < p) :
    ∃ c : Circuit (p+p), c.length ≤ 2 ∧
      run c (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨c,hc,he⟩ := signed_plane p (tensor u (spacing (2^(p+1))))
  refine ⟨c,hc,?_⟩
  apply PiLp.ext
  intro v
  obtain ⟨⟨y,x⟩,hv⟩ := (splitBits (flat (p+1) (p+1))).symm.surjective v
  change pack (flat (p+1) (p+1)) y x = v at hv
  subst v
  have hw : planeSample u (2^(p+1)/2) (spacing (2^(p+1))) =
      (fun i j : ℕ => tensor u (spacing (2^(p+1))) ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ))
        ((j:ℤ) - ((2^(p+1)/2:ℕ):ℤ))) :=
    funext fun i => funext fun j => tensor_eq _ _ i j (spacing_pos _)
  rw [hw,he,signed_at]

theorem fixed_occupation (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u + 2 ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - signedState (2*κ) u‖ ≤
        2 * step κ + 40 * step κ ^ 2 * ((u:ℝ)+1) := by
  obtain ⟨c,hc,he⟩ := prepare κ u hκ
  obtain ⟨d,hd,hd'⟩ := to_signed (2*κ) u (by omega)
  refine ⟨c ++ d,by rw [List.length_append]; exact Nat.add_le_add hc hd,?_⟩
  rw [run_append,← hd',← map_sub,LinearIsometryEquiv.norm_map]
  exact he

def signedFamily (κ a : ℕ) (i : Bits a) : Space (2*κ+2*κ) :=
  signedState (2*κ) (BinaryQFT.number i)

theorem dyadic_signed (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    ∃ c : Circuit (2*κ+2*κ+a),
      c.length ≤ 2^a * (18*(a+2)^4*(occupationCost κ (2^a)+2)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (signedFamily κ a) α‖ ≤ 82*step κ*‖α‖ := by
  have hs := positive_step κ
  have hf := (scale_bound κ a hκ hfit).1
  apply controlled _ (by positivity)
  intro i
  obtain ⟨c,hc,he⟩ := fixed_occupation κ (BinaryQFT.number i) hκ
  have hi := BinaryQFT.number_lt i
  refine ⟨c,hc.trans (Nat.add_le_add_right (cost_mono κ hi.le) _),he.trans ?_⟩
  have hi' : (BinaryQFT.number i:ℝ) + 1 ≤ 2^a := by exact_mod_cast Nat.succ_le_of_lt hi
  linarith [mul_le_mul_of_nonneg_left hi' (sq_nonneg (step κ)),
    mul_le_mul_of_nonneg_left hf hs.le]

end FourierSchur.OccupationSigned

end
end

-- Duhamel All L
section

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
    ‖evolve F w s v - v‖ ≤ charge id w * K * |s| := by
  induction w with
  | nil => simp [evolve,charge]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have hd := movement (b := b*s) (A := K) (fun t => (derivative F i v t).sub_const v)
      (fun t _ => by rw [F.intertwine, F.norm]; exact h i)
    simp only [F.zero, Module.End.one_apply, sub_self, norm_zero, zero_add, abs_mul] at hd
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve F w s v) _).trans ?_
    rw [evolve, Module.End.mul_apply, ← map_sub, evolve_norm]
    refine (add_le_add hd ih).trans ?_
    change _ ≤ (|b| + charge id w)*K*|s|
    exact le_of_eq (by ring)

/-- A fixed natural exponent allowing for all degrees below the threshold. -/
def exponent (b m d : ℕ) (A Z : ℝ) : ℕ :=
  b+d+3+m+2 + (m*4 + ⌈(A+(Z+11)) * Real.exp (A+(Z+11))⌉₊)

theorem first_budget (b m d : ℕ) (hl : 4 ≤ L)
    (ha : (L:ℝ) < Real.exp (A+(Z+11)))
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹) :
    5 * ((L:ℝ)^b * (Real.exp (Z*L)*((L:ℝ)^m)^4) * |s|) ≤ Real.exp (-A*L) := by
  let q := ⌈(A+(Z+11)) * Real.exp (A+(Z+11))⌉₊
  have h4 : (4:ℝ) ≤ L := by exact_mod_cast hl
  have h1 : (1:ℝ) ≤ L := by linarith
  have ht : 0 ≤ A+(Z+11) := Real.one_le_exp_iff.mp (h1.trans ha.le)
  have hp : Real.exp (Z*L) * Real.exp (A*L) ≤ (L:ℝ)^q := by
    rw [← Real.exp_add]
    refine le_trans (b := Real.exp q) (Real.exp_le_exp.mpr ?_) ?_
    · refine le_trans ?_ (Nat.le_ceil _)
      nlinarith [mul_le_mul_of_nonneg_left ha.le ht]
    · rw [show Real.exp q = Real.exp 1 ^ q by rw [← Real.exp_nat_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  have hk : 5 * ((L:ℝ)^b * ((L:ℝ)^m)^4) * (L:ℝ)^q ≤ (L:ℝ)^exponent b m d A Z := by
    rw [← pow_mul]
    calc
      _ ≤ (L:ℝ)^2 * ((L:ℝ)^b * (L:ℝ)^(m*4)) * (L:ℝ)^q := by gcongr; nlinarith
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, ← pow_add]
        apply pow_le_pow_right₀ h1
        unfold exponent q
        omega
  rw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = 5 * ((L:ℝ)^b * ((L:ℝ)^m)^4) * (Real.exp (Z*L) * Real.exp (A*L)) * |s| := by ring
    _ ≤ (L:ℝ)^exponent b m d A Z * ((L:ℝ)^exponent b m d A Z)⁻¹ :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hk) hs
        (abs_nonneg _) (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem quartic_movement (P : LieForm ι 4) (y : ℝ → E)
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → ‖P.value Y (y (u^4))‖ ≤ K) (hs : |s| ≤ 1) :
    ‖y (s^4) - y 0‖ ≤ 4*K*|s| := by
  let I := Icc (-|s|) |s|
  let f := fun u : ℝ => y (u^4)
  let g := fun u : ℝ => (4*u^3) • P.value Y (f u)
  have hd : ∀ u ∈ I, HasDerivWithinAt f (g u) I u := by
    intro u hu
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, g, Function.comp_def] using!
      (hy u (abs_le.mpr hu)).scomp (h := fun t : ℝ => t^4) u ((hasDerivAt_id' u).pow 4)
  have hb : ∀ u ∈ I, ‖g u‖ ≤ 4*K := by
    intro u hu
    have hu' := abs_le.mpr (show -|s| ≤ u ∧ u ≤ |s| from hu)
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (abs_nonneg _) (hu'.trans hs))) (h u hu') (norm_nonneg _) (by norm_num)
  have h0 : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have hs' : s ∈ I := abs_le.mp le_rfl
  simpa [f, Real.norm_eq_abs] using
    (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hs'

theorem lemma_G_4_quartic (b m d : ℕ) (hl : 4 ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (P : LieForm ι 4) (hP : mass (P.value letter) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (P.value letter)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  have hx : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hM : (1:ℝ) ≤ (L:ℝ)^m := one_le_pow₀ hx
  have hs' : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹ :=
    hs.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by unfold exponent; omega)))
  by_cases ha : Real.exp (A+(Z+11)) ≤ L
  · exact DuhamelRates.lemma_G_4_quartic F b m d hl ha hs' w hw hc P hP he y hy h
  let K := Real.exp (Z*L) * ((L:ℝ)^m)^4
  have hk : 0 ≤ K := by unfold K; positivity
  have h0 (i : ι) : ‖Y i (y 0)‖ ≤ K := by
    have hh := h 0 (by simp) [] (by simp)
      (by rw [show charge id ([] : Word ι) = 0 by rfl, mul_zero]; positivity) [] i (by simp)
    simp only [List.length_nil, Nat.zero_add, pow_one, pull, Module.End.one_apply,
      zero_pow (by decide : 4 ≠ 0), nest] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by decide : 4 ≠ 0)) (by positivity))
  have hi (u : ℝ) (hu : |u| ≤ |s|) : ‖P.value Y (y (u^4))‖ ≤ K * (L:ℝ)^b := by
    refine le_trans (dynkin_bound (d := 3) (realize_form Y P) _ (K := K) ?_)
      (mul_le_mul_of_nonneg_left hP hk)
    intro p j hp
    have hh := h u hu [] (by simp)
      (by rw [show charge id ([] : Word ι) = 0 by rfl, mul_zero]; positivity) p j (by omega)
    simpa only [hp, pull, Module.End.one_apply] using hh
  have ht := quartic_movement P y hy hi (hs.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hx)))
  rw [norm_sub_rev] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y 0) _).trans
    ((add_le_add (first_order F w s (y 0) h0) ht).trans ?_)
  refine le_trans ?_ (first_budget b m d hl (lt_of_not_ge ha) hs)
  change charge id w * K * |s| + 4*(K * (L:ℝ)^b)*|s| ≤ 5*((L:ℝ)^b*K*|s|)
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk) (abs_nonneg s)]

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
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  have hx : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hB : (1:ℝ) ≤ (L:ℝ)^b := one_le_pow₀ hx
  have hM : (1:ℝ) ≤ (L:ℝ)^m := one_le_pow₀ hx
  have hs' : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹ :=
    hs.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by unfold exponent; omega)))
  by_cases ha : Real.exp (A+(Z+11)) ≤ L
  · exact DuhamelRates.lemma_G_4_linear F b m d hl ha hs' a hc w hw y cy hy f hf he hv h
  let K := Real.exp (Z*L) * ((L:ℝ)^m)^4
  have hk : 0 ≤ K := by unfold K; positivity
  have h0 (i : ι) : ‖Y i (y 0)‖ ≤ K := by
    have hh := h (y 0) hv [] i (by simp)
    simp only [List.length_nil, Nat.zero_add, pow_one, nest] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by decide : 4 ≠ 0)) (by positivity))
  have hρ : 0 < ((L:ℝ)^(b+d+3))⁻¹ := by positivity
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  let _ := jetNormOne ι L hρ
  obtain ⟨hf₀,cf,hf'⟩ := hf
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv',hp,_⟩ := joint_approximation (cut L) F (by omega) hρ.le
    (fun _ => rfl) w (by positivity) hw y f hf₀ cy cf hy hf' ε hε
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve F v s (y 0)) _).trans (add_le_add ?_ hp.le)
  have ht := first_order F v s (y 0) h0
  rw [norm_sub_rev] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y 0) _).trans
    ((add_le_add (first_order F a s (y 0) h0) ht).trans ?_)
  refine le_trans ?_ (first_budget b m d hl (lt_of_not_ge ha) hs)
  change charge id a * K * |s| + charge id v * K * |s| ≤ 5*((L:ℝ)^b*K*|s|)
  have hh : charge id a + charge id v ≤ 5*(L:ℝ)^b := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hk) (abs_nonneg s)]

end FourierSchur.DuhamelAllL

end
end

-- Grid Endpoint Assembly
section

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
    FreeWords.eval N 0 a = constantCoeff a := by
  rw [FreeWords.eval,Finset.sum_range_succ']
  simp [coeff_zero_eq_constantCoeff_apply]

theorem major_pad {a : PowerSeries (Jet ι L)} (ha : Bounded n a)
    (hM : 0 ≤ M) (h : ∀ j ≤ n, Majorized M j (coeff j (1-a))) (j : ℕ) :
    Majorized M j (coeff j (1-a)) := by
  by_cases hj : j ≤ n
  · exact h j hj
  rw [(bounded_one.sub ha) j (by omega)]
  exact ⟨0,map_zero _,map_zero _,fun l _ _ => by rw [map_zero,mass_zero]; positivity⟩

variable {S : Seed ι} {E A : ℕ → Field ι} {U : ℝ → Series ι} {hρ : 0 < ρ}

theorem Localized.at_endpoint (hl : Localized hρ L k ν z K C₀ E S) {e : ℝ}
    (he : e ∈ ({0,1} : Set ℝ)) {a : PowerSeries (Jet ι L)} (ha : Bounded n a)
    (hn : n ≤ N) (h : ∀ w, FreeWords.eval n w a = specialize L E e (ν*e) w) :
    GridLocal hρ N k z ν K C₀ a (table S L k ν z e) (trace L k ν z e E) := by
  let _ := jetNormedRing ι L hρ
  intro i hi
  refine ⟨?_,hl e he i hi⟩
  rw [ha.eval_eq hn,h,sampled_scale]
  simp [trace]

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
    ∃ (N : ℕ) (a b : PowerSeries (Jet ι L)), Ready hρ N L k ν z K C₀ M E S U a b := by
  have hm := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r*M) hr
  obtain ⟨n,a,ha,hma,ea⟩ := endpoint hr hrM h0 h (t:=1) le_rfl (ν*1)
  obtain ⟨m,b,hb,hmb,eb⟩ := endpoint hr hrM h0 h (t:=0) zero_le_one (ν*0)
  refine ⟨max n m,a,b,ha.weaken (le_max_left _ _),hb.weaken (le_max_right _ _),
    fun j _ => major_pad ha hm hma j,fun j _ => major_pad hb hm hmb j,
    hl.at_endpoint (by simp) ha (le_max_left _ _) ea,
    hl.at_endpoint (by simp) hb (le_max_right _ _) eb,?_⟩
  obtain ⟨D,hD⟩ := hd.bounded
  rw [← eval_origin a n,← eval_origin b m,ea,eb]
  exact cancel hρ E A U hd.initial hd.grid hd.target hd.grid_cont hd.target_cont hD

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
    GridConclusion L k ν z ρ K C₀ S (U 1) := by
  obtain ⟨ha,hA⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h.deg₁ h.size₁
  obtain ⟨hb,hB⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h.deg₀ h.size₀
  let q := ratioUnit a b ha hb
  obtain ⟨hd,hi⟩ := bounded_ratio ha hb h.deg₁ h.deg₀
  refine ⟨N+L*N,↑q,↑q⁻¹,hd,?_,Units.inv_mul q,Units.mul_inv q,?_,?_,?_⟩
  · rw [← inverse_constantUnit]
    exact hi
  · rw [eval_origin]
    exact cancel_negative _ hb h.origin
  · intro w hw
    rw [← inverse_constantUnit]
    exact endpoint_values hρ hρ hw ha hb h.deg₁ h.deg₀ hA hB
  · intro i hi
    have hz'' : ‖(z:ℂ)‖ ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact endpoint_ratio_approx (by omega) hρ (sampled_norm (L:=L) hz'' i)
      hM hs h.deg₁ h.deg₀ h.size₁ h.size₀ _ _ hsmall
      (h.grid₁.approx hL hk hν hK hC hz hz' hi)
      (h.grid₀.approx hL hk hν hK hC hz hz' hi)

theorem assemble (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hs : ρ*M ≤ 1/8) (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν z K C₀ E S)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    GridConclusion L k ν z ρ K C₀ S (U 1) ∧
    weight L ρ (series (pulseWord S L k ν z).reverse - U 1) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by
  have hM := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r*M) hr
  obtain ⟨N,a,b,hp⟩ := prepare hr hrM h0 h hd hl
  exact ⟨hp.conclusion hL hk hν hK hC hz hz' hzρ hM hs (by linarith only [hsmall]),
    formal_accuracy hρ hL hk hν hK hC hz hz' hzρ hM hs hp.deg₁ hp.deg₀ hp.size₁ hp.size₀
      S _ _ hp.grid₁ hp.grid₀ (U 1) hp.origin hsmall⟩

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Jet
section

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
      total L A t θ w * total L E t θ w := by
  unfold total
  rw [← map_mul,cut_eq]
  intro n _
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,Finset.sum_apply,Pi.mul_apply]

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
    total L E t θ w = ∑ n ∈ range (L+1), monoJet L n (E n t θ w) := by
  change cut L _ = ∑ n ∈ range (L+1), cut L (PowerSeries.monomial n (E n t θ w))
  rw [← map_sum,cut_eq]
  intro i hi
  rw [PowerSeries.coeff_mk,map_sum]
  simp only [PowerSeries.coeff_monomial]
  simp [mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem total_tangent (E A : ℕ → Field ι) {ρ ν : ℝ} (hρ : 0 < ρ)
    (h : ∀ n ≤ L, tangent ν (E n) (∑ p ∈ antidiagonal n, A p.1 * E p.2)) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => total L E x (ν*x) 0) (total L A t (ν*t) 0 * total L E t (ν*t) 0) t := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  rw [← total_mul]
  simp only [total_sum]
  refine HasDerivAt.fun_sum (A := fun n x => monoJet L n (E n x (ν*x) 0)) ?_
  intro n hn
  exact h n (Nat.le_of_lt_succ (mem_range.mp hn)) (Jet ι L) (monoJet L n) t

end FourierSchur.GridSymbol

end
end

-- Grid Seed Color
section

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
    subst b (letter i) = tagged b i := by
  simp [subst,letter]

theorem realize_append (u v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) :
    realize (u++v) b w = realize u b w ++ realize v b w := List.map_append

theorem realize_reverse (v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) :
    realize (reverseWord v) b w = reverseWord (realize v b w) := by
  simp [realize,reverseWord,Function.comp_def]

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
    error h (deviation h a) C m ≤ 50000 * a^4 * h^2 := by
  have hp : 3 * (2 + (2 * π)^2) ≤ 198 := by
    nlinarith [pi_pos, pi_le_four]
  have hu : 0 ≤ deviation h a := by unfold deviation; positivity
  have he : deviation h a ≤ 198 * (a^2 * h^2) := by
    rw [deviation, mul_pow a h]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have he' : deviation h a ≤ 1584 * a^2 := by
    refine he.trans ?_
    linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]
  calc
    _ ≤ 9 * (198 * (a^2*h^2)) * (4 * (3 * a^2)) +
        2 * (4*h^2) * ((1584*a^2 + 9*(3*a^2)) + (1584*a^2 + 3*9*(3*a^2))) := by
      unfold error
      gcongr
    _ ≤ _ := by
      have hs : a^2 ≤ a^4 := pow_le_pow_right₀ ha (by decide)
      linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg h), show 0 ≤ a^4*h^2 by positivity]

theorem polynomial (hn : 1 ≤ n) (hl : l ≤ n^2) (hh : 0 ≤ h) (hu : h^2 ≤ 8) :
    squaredBound n l h ≤ 450000 * (n:ℝ)^4 * h^2 := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : 2*(n:ℝ)^2 + l ≤ 3*(n:ℝ)^2 := by
    linarith [show (l:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hl]
  have he (C : ℝ) := stage (C:=C) hx hh hu (by positivity) hb
  unfold squaredBound total
  linarith [he 1 (by norm_num) (by norm_num), he 3 (by norm_num) (by norm_num),
    he 9 (by norm_num) (by norm_num)]

theorem binary (hn : 1 ≤ n) (hl : l ≤ n^2) (κ : ℕ) :
    squaredBound n l (Grid.spacing (2^(2*κ))) ≤ (2000*(n:ℝ)^2 / 2^κ)^2 := by
  have hh : Grid.spacing (2^(2*κ))^2 ≤ 8 / ((2:ℝ)^κ)^2 := by
    rw [Grid.spacing, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      Nat.mul_comm 2 κ, pow_mul]
    exact div_le_div_of_nonneg_right (by linarith [pi_le_four]) (by positivity)
  have hu : Grid.spacing (2^(2*κ))^2 ≤ 8 := hh.trans
    (div_le_self (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  refine (polynomial hn hl (Grid.spacing_pos _).le hu).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [show 0 ≤ (n:ℝ)^4 by positivity]

def slope (A c : ℝ) := (2*c + A + log 10000) / log 2

theorem exponential (hn : 1 ≤ n) (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ exp (c*L))
    (hk : slope A c * L ≤ (κ:ℝ)) :
    squaredBound n l (Grid.spacing (2^(2*κ))) ≤ (exp (-A*L)/5)^2 := by
  refine (binary hn hl κ).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : (2*c+A+log 10000)*L ≤ (κ:ℝ)*log 2 := by
    unfold slope at hk
    rw [div_mul_eq_mul_div] at hk
    exact (div_le_iff₀ h₂).mp hk
  have hc : log 10000 + (2:ℕ) * (c*L) ≤ -A*L + (κ:ℝ)*log 2 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left hL (log_pos (by norm_num : (1:ℝ) < 10000)).le]
  have h := exp_le_exp.mpr hc
  rw [exp_add, exp_add, exp_log (by norm_num), exp_nat_mul, exp_nat_mul,
    exp_log (by norm_num)] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at h ⊢
  linarith [pow_le_pow_left₀ (by positivity) ha 2]

theorem stage_mono {x y z t : ℝ} (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : x ≤ y) (ht : z ≤ t) :
    error h x C z ≤ error h y C t := by
  unfold error
  gcongr
  exact mul_nonneg hC (hx.trans hy)

theorem size_mono {k : ℕ} (hk : k ≤ n) (l : ℕ) (h : ℝ) :
    squaredBound k l h ≤ squaredBound n l h := by
  have ha : (k:ℝ)^2 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hk 2
  have hδ : deviation h k ≤ deviation h n := by
    unfold deviation
    rw [mul_pow (k:ℝ), mul_pow (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (sq_nonneg h)) (by positivity)
  have hm : 2 * (k:ℝ)^2 + l ≤ 2 * (n:ℝ)^2 + l := by linarith
  have he (C : ℝ) (hc : 0 ≤ C) := stage_mono (h:=h) hc
    (show 0 ≤ deviation h k by unfold deviation; positivity) (by positivity) hδ hm
  unfold squaredBound total
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (he 1 (by norm_num)) (he 3 (by norm_num))) (he 9 (by norm_num))) (by norm_num)

theorem scalar (hn : 1 ≤ n) (hl : l ≤ n^2) (κ : ℕ) :
    squaredBound 1 l (Grid.spacing (2^(2*κ))) ≤ (2000*(n:ℝ)^2 / 2^κ)^2 := by
  exact (size_mono hn _ _).trans (binary hn hl κ)

end FourierSchur.ShearGatesDecay

end
end
