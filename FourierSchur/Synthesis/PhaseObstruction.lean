import FourierSchur.Synthesis.DenseLibrary

-- Special Library
section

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

theorem universal {G : Alphabet} (h : Full G) : Universal G := by
  exact fun n hn _ => h n hn

variable {n : ℕ}

def Near (A B : UnitaryOn n) (δ : ℝ) : Prop :=
  ∀ x : Space n, ‖x‖ = 1 → ‖A x - B x‖ ≤ δ

def comm (A B : UnitaryOn n) : UnitaryOn n :=
  B.symm.trans (A.symm.trans (B.trans A))

theorem comm_apply (A B : UnitaryOn n) (x : Space n) :
    comm A B x = A (B (A.symm (B.symm x))) := by
  rfl

theorem near_inverse {A B : UnitaryOn n} {δ : ℝ} (h : Near A B δ) :
    Near A.symm B.symm δ := by
  intro x hx
  have hu := h (B.symm x) (by rw [LinearIsometryEquiv.norm_map, hx])
  rw [← LinearIsometryEquiv.norm_map A, map_sub, LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  rw [LinearIsometryEquiv.apply_symm_apply] at hu
  exact hu

theorem near_comp {A B C D : UnitaryOn n} {δ η : ℝ} (h : Near A B δ) (k : Near C D η) :
    Near (A.trans C) (B.trans D) (δ + η) := by
  intro x hx
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C (B x)) _).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact add_le_add (h x hx) (k (B x) (by rw [LinearIsometryEquiv.norm_map,hx]))

theorem near_comm {A B C D : UnitaryOn n} {δ η : ℝ}
    (h : Near A B δ) (k : Near C D η) :
    Near (comm A C) (comm B D) (2 * (δ + η)) := by
  rw [show 2 * (δ + η) = η + (δ + (η + δ)) by ring]
  exact near_comp (near_inverse k) (near_comp (near_inverse h) (near_comp k h))

theorem scalar_symm {A B : UnitaryOn n} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ x, A x = z • B x) (x : Space n) :
    A.symm x = z⁻¹ • B.symm x := by
  have hp : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  apply A.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, h,
    LinearIsometryEquiv.apply_symm_apply, inv_smul_smul₀ hp]

/-- The two normalized words need not have the same phase. -/
theorem scalar_cancel {A B C D : UnitaryOn n} {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ∀ x, A x = z • B x) (k : ∀ x, C x = w • D x) :
    comm A C = comm B D := by
  have hp : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hq : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  apply LinearIsometryEquiv.ext
  intro x
  rw [comm_apply, comm_apply, scalar_symm hz h, scalar_symm hw k, h, k]
  simp only [map_smul]
  rw [smul_comm w z⁻¹, smul_inv_smul₀ hp, smul_inv_smul₀ hq]

def circuitComm (c d : Circuit n) : Circuit n :=
  ((dagger d ++ dagger c) ++ d) ++ c

theorem run_comm (c d : Circuit n) : run (circuitComm c d) = comm (run c) (run d) := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [circuitComm, run_append, run_append, run_append, run_dagger, run_dagger, comm_apply]

theorem allowed_dagger {G : Alphabet} (hG : Closed G) {c : Circuit n} (hc : Allowed G c) :
    Allowed G (dagger c) := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  exact hG v.active v.U (hc v (List.mem_reverse.mp hv))

theorem allowed_comm {G : Alphabet} (hG : Closed G) {c d : Circuit n}
    (hc : Allowed G c) (hd : Allowed G d) : Allowed G (circuitComm c d) := by
  exact DensePhysical.allowed_append (DensePhysical.allowed_append
    (DensePhysical.allowed_append (allowed_dagger hG hd) (allowed_dagger hG hc)) hd) hc

/-- Every unitary with determinant one is assumed to be a commutator.
Only the full alphabet G is used to obtain approximations before taking
this commutator. The resulting physical circuit uses only H. -/
theorem transfer {G H : Alphabet} (hG : AllWidths.Full G) (hH : Closed H)
    (hnorm : ∀ (m : ℕ) (c : Circuit m), Allowed G c →
      ∃ (d : Circuit m) (z : ℂ), Allowed H d ∧ ‖z‖ = 1 ∧ ∀ x, run d x = z • run c x)
    (hsu : ∀ (m : ℕ) (U : UnitaryOn m), LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
      ∃ A B : UnitaryOn m, ∀ x, U x = A (B (A.symm (B.symm x)))) :
    Full H := by
  intro m hm U hu ε hε
  obtain ⟨A,B,hAB⟩ := hsu m U hu
  have he : U = comm A B := LinearIsometryEquiv.ext hAB
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨a,ha,he₁⟩ := hG m hm A _ hδ
  obtain ⟨b,hb,he₂⟩ := hG m hm B _ hδ
  obtain ⟨c,z,hc,hz,hc'⟩ := hnorm m a ha
  obtain ⟨d,w,hd,hw,hd'⟩ := hnorm m b hb
  refine ⟨circuitComm c d, allowed_comm hH hc hd,?_⟩
  have h₁ : Near (run a) A (ε / 4) := he₁
  have h₂ : Near (run b) B (ε / 4) := he₂
  have h := near_comm h₁ h₂
  rw [show 2 * (ε / 4 + ε / 4) = ε by ring] at h
  rw [run_comm, scalar_cancel hz hw hc' hd', he]
  exact h

/-- A single finite library of one- and two-qubit special unitaries
whose physical circuits are dense in SU on every positive width. -/
theorem base : ∃ G : Alphabet, Supported G ∧ Closed G ∧ Special G ∧ Full G := by
  obtain ⟨G,hs,_,hg⟩ := AllWidths.base
  obtain ⟨H,hs',hc,hd,hn⟩ := SpecialNormalize.normalize hs
  exact ⟨H,hs',hc,hd,transfer hg hc hn (fun _ => Commutator.exists_commutator)⟩

end FourierSchur.SpecialLibrary

end
end

-- Special Twist
section

/-! Simultaneous conjugation also preserves exact SU membership. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialTwist
open scoped Classical
open Model Library PhaseTwist TwistedLibrary Amplitude Obstruction SynthesisFailure SpecialLibrary

theorem preserves_special {G : Alphabet} (z : Circle) (hs : Special G) :
    Special (changeBasis z G) := by
  intro k U hU
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
  exact (det_twist z V).trans (hs k V hV)

theorem preserves_density {G : Alphabet} (z : Circle) (hu : Full G) :
    Full (changeBasis z G) := by
  intro n hn U hU ε hε
  obtain ⟨C,hC,ha⟩ := hu n hn (twist z⁻¹ U) ((det_twist z⁻¹ U).trans hU) ε hε
  refine ⟨_,allowed_change z hC, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (diag z n).surjective x
  rw [LinearIsometryEquiv.norm_map] at hx
  have he : U (diag z n y) = diag z n (twist z⁻¹ U y) := by
    simp [twist, diag_inv]
  rw [onCircuit, he, ← map_sub, LinearIsometryEquiv.norm_map]
  exact ha y hx

theorem zero_entry {G : Alphabet} {z : Circle} (hz : (z : ℂ) ∉ exceptional G)
    {a : ℕ} {C : Circuit (1+a)} (hg : Allowed (changeBasis z G) C)
    (hC : run C ∈ Coded.coded (1+a)) : amp (run C) = 0 := by
  by_contra hn
  exact hz (exceptional_of_nonzero hg hC hn)

theorem distance_of_zero {a : ℕ} {C : Circuit (1+a)} (h : amp (run C) = 0) :
    1 ≤ ‖run C (input a) - output a‖ := by
  apply le_of_not_gt
  intro he
  exact amp_ne_zero _ he h

end FourierSchur.SpecialTwist

end
end

-- Strict SU
section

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
    Separation (changeBasis z G) := by
  have hp' := preserves_special z hp
  have hd' := preserves_density z hd
  refine ⟨?_,closed_change z hc,hp',fun _ _ h => SpecialGates.run_special hp' h,
    hd',?_,?_,?_⟩
  · intro k h1 h2
    simp [changeBasis, hs k h1 h2]
  · intro ε hε
    obtain ⟨b,hb⟩ := LibrarySynthesis.qualitative_target (universal hd') 1 ε hε
    obtain ⟨c,hc',_,he⟩ := hb 1 Flip.circuit Flip.circuit_length.le
    exact ⟨c,hc',he⟩
  · intro ι params aux C hu i hg
    exact distance_of_zero (zero_entry hz hg (Coded.uniform_mem hu i))
  · apply cannot_synthesize
    intro a C hg hC δ hδ ha
    exact necessary C hδ ha (zero_entry hz hg hC)

theorem counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    ∃ G : Alphabet, Separation G := by
  obtain ⟨G,hs,hc,hp,hd⟩ := SpecialLibrary.base
  obtain ⟨z,hz⟩ := exists_phase G
  exact ⟨Flip.circuit_length, FlipTM.uniform, Flip.describes, _,separates hs hc hp hd hz⟩

end FourierSchur.StrictSU

end
end
