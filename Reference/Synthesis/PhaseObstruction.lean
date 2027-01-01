import Reference.Synthesis.DenseLibrary

-- Special Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Inverse-closed dense libraries of determinant-one local gates

Normalizing local gates preserves each circuit up to a scalar of unit
modulus. In the commutator of two circuits both scalars cancel exactly.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialLibrary
open Model Library SynthesisFailure

def Special (G : Alphabet) : Prop :=
  ∀ k, ∀ U ∈ G k, LinearMap.det U.toLinearEquiv.toLinearMap = 1

def Full (G : Alphabet) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ U : UnitaryOn n, LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C : Circuit n, Allowed G C ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε

theorem universal {G : Alphabet} (h : Full G) : Universal G := by sorry

variable {n : ℕ}

def Near (A B : UnitaryOn n) (δ : ℝ) : Prop :=
  ∀ x : Space n, ‖x‖ = 1 → ‖A x - B x‖ ≤ δ

def comm (A B : UnitaryOn n) : UnitaryOn n :=
  B.symm.trans (A.symm.trans (B.trans A))

theorem comm_apply (A B : UnitaryOn n) (x : Space n) :
    comm A B x = A (B (A.symm (B.symm x))) := by sorry

theorem near_inverse {A B : UnitaryOn n} {δ : ℝ} (h : Near A B δ) :
    Near A.symm B.symm δ := by sorry

theorem near_comp {A B C D : UnitaryOn n} {δ η : ℝ} (h : Near A B δ) (k : Near C D η) :
    Near (A.trans C) (B.trans D) (δ + η) := by sorry

theorem near_comm {A B C D : UnitaryOn n} {δ η : ℝ}
    (h : Near A B δ) (k : Near C D η) :
    Near (comm A C) (comm B D) (2 * (δ + η)) := by sorry

theorem scalar_symm {A B : UnitaryOn n} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ x, A x = z • B x) (x : Space n) :
    A.symm x = z⁻¹ • B.symm x := by sorry

/-- The two normalized words need not have the same phase. -/
theorem scalar_cancel {A B C D : UnitaryOn n} {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ∀ x, A x = z • B x) (k : ∀ x, C x = w • D x) :
    comm A C = comm B D := by sorry

def circuitComm (c d : Circuit n) : Circuit n :=
  ((dagger d ++ dagger c) ++ d) ++ c

theorem run_comm (c d : Circuit n) : run (circuitComm c d) = comm (run c) (run d) := by sorry

theorem allowed_dagger {G : Alphabet} (hG : Closed G) {c : Circuit n} (hc : Allowed G c) :
    Allowed G (dagger c) := by sorry

theorem allowed_comm {G : Alphabet} (hG : Closed G) {c d : Circuit n}
    (hc : Allowed G c) (hd : Allowed G d) : Allowed G (circuitComm c d) := by sorry

/-- Every unitary with determinant one is assumed to be a commutator.
Only the full alphabet G is used to obtain approximations before taking
this commutator. The resulting physical circuit uses only H. -/
theorem transfer {G H : Alphabet} (hG : AllWidths.Full G) (hH : Closed H)
    (hnorm : ∀ (m : ℕ) (c : Circuit m), Allowed G c →
      ∃ (d : Circuit m) (z : ℂ), Allowed H d ∧ ‖z‖ = 1 ∧ ∀ x, run d x = z • run c x)
    (hsu : ∀ (m : ℕ) (U : UnitaryOn m), LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
      ∃ A B : UnitaryOn m, ∀ x, U x = A (B (A.symm (B.symm x)))) :
    Full H := by sorry

/-- A single finite library of one- and two-qubit special unitaries
whose physical circuits are dense in SU on every positive width. -/
theorem base : ∃ G : Alphabet, Supported G ∧ Closed G ∧ Special G ∧ Full G := by sorry

end FourierSchur.SpecialLibrary

end
end

-- Special Twist
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous conjugation also preserves exact SU membership. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialTwist
open scoped Classical
open Model Library PhaseTwist TwistedLibrary Amplitude Obstruction SynthesisFailure SpecialLibrary

theorem preserves_special {G : Alphabet} (z : Circle) (hs : Special G) :
    Special (changeBasis z G) := by sorry

theorem preserves_density {G : Alphabet} (z : Circle) (hu : Full G) :
    Full (changeBasis z G) := by sorry

theorem zero_entry {G : Alphabet} {z : Circle} (hz : (z : ℂ) ∉ exceptional G)
    {a : ℕ} {C : Circuit (1+a)} (hg : Allowed (changeBasis z G) C)
    (hC : run C ∈ Coded.coded (1+a)) : amp (run C) = 0 := by sorry

theorem distance_of_zero {a : ℕ} {C : Circuit (1+a)} (h : amp (run C) = 0) :
    1 ≤ ‖run C (input a) - output a‖ := by sorry

end FourierSchur.SpecialTwist

end
end

-- Strict SU
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A separating example for Lemma A.6 with exact special unitary gates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.StrictSU
open Model Library SynthesisFailure SpecialLibrary Amplitude Obstruction
open PhaseTwist TwistedLibrary SpecialTwist

/-- Membership of the entire physical generated group, its density,
and the separation between existence and uniform synthesis. -/
def Separation (G : Alphabet) : Prop :=
  Supported G ∧ Closed G ∧ Special G ∧
  (∀ n : ℕ, ∀ C : Circuit n, Allowed G C →
    LinearMap.det (run C).toLinearEquiv.toLinearMap = 1) ∧
  Full G ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : Circuit (1+1), Allowed G C ∧ approximates C ε) ∧
  (∀ (ι : Type) (params : Computability.Encoding ι Bool) (aux : ι → ℕ)
    (C : ∀ i, Circuit (1+aux i)),
    Generation.Uniform params (fun i => 1+aux i) C →
    ∀ i, Allowed G (C i) →
      1 ≤ ‖run (C i) (input (aux i)) - output (aux i)‖) ∧
  ¬ CanSynthesizeFlip G

theorem separates {G : Alphabet} (hs : Supported G) (hc : Closed G) (hp : Special G)
    (hd : Full G) {z : Circle} (hz : (z : ℂ) ∉ exceptional G) :
    Separation (changeBasis z G) := by sorry

theorem counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    ∃ G : Alphabet, Separation G := by sorry

end FourierSchur.StrictSU

end
end
