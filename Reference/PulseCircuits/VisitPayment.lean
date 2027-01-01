import Reference.PulseCircuits.TapePrinted
import Reference.PulseCircuits.FlexStage
import Reference.PulseCircuits.VariableScan
import Reference.SparsePulses.BridgeTrajectory
import Reference.AlphabetCircuits.BankOuter
import Reference.SparsePulses.SampleFull
import Reference.PulseCircuits.MaskWidth
import Reference.PulseCircuits.PaddedClock
import Reference.PulseCircuits.VariableRepeat

-- Pulse Slot Visit Payment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordinary-gate count of the physical pulse survives outer
control, separately from its marked calls and from their expansions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse.Edge
variable {n m k a : ℕ} {T : Circuit n} {R : Circuit (n+1)} {C : Circuit m}

def Paid (T : Circuit n) (C : Circuit m) (k a : ℕ) : Prop :=
  budget T 1 C k a ∧ budget (dagger T) 1 (dagger C) k a ∧
  ∀ b : Bool, ∃ D : Circuit (m+1), Controls C D b ∧ Controls (dagger C) (dagger D) b ∧
    budget T 2 D k (22*a) ∧ budget (dagger T) 2 (dagger D) k (22*a) ∧
    D.length ≤ 22*a + k*(22^2*T.length)

theorem paid (h : PulseSparsePlace.Controls T R) (hl : R.length ≤ 22*T.length)
    (ht : Guard.Trace R C k) (hp : ∃ u ≤ a, C.length = u + k*R.length) :
    Paid T C k a := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reserve K new groups for each pulse. The unused mass is carried
as a squared tail until the vacuum is restored. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparse (opened selected blocked selected_iff key_inj opened_rep visible_ok mem_support)
open PulseSparseBridge (Agree Compatible saved saved_eq passive_rows opened_keys)
open PulseSparsePlace (read signal recover_signal)

open PulseSparseBridge (addressPort subword trace chronological addresses transfer)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros)

open PulseSparseBridge (Dense Kernel Vec fits Basis Growth Compared ordinary other)
open PulseSlot.Visit (budget)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

open PulseSparseBridge (Small project project_small project_inner act act_apply act_small gap tail decompose
  defect_square coeff)
open PulseCompact (defect)
open NandCompiler (ket)
variable {r : ℕ} {A : Kernel p k l κ} {e : width (Store p m K κ) ≤ M} {C : Circuit M}

open PulseSparseSample (DataState slice wordGate words words_slice words_project words_tail action action_route)
open PulseCompact (beside beside_length)
open PulseSparseRotate (rotated rotated_clean)
open ShuffleLift (slot slot_run slot_ket)
open Control (flat)
open HaarLoops (States)
open HaarTail (routeBasis)
open HaarDynamics (chosen)

open PulseSparseBridge (vacuum vacuum_small vacuum_norm rowChange Gaussian budget_step)
open PulseSparsePlace (localCost)
open PulseSparseRotate (stage)
open PulseCompact (gridBits)
open PulseSparseSample (accumulated)
open Finset (range sum_range_succ)
variable {t : ℕ}

open PulseSparseSample (DataGate)
open Finset (range_zero sum_empty)
theorem encode_inner (f : Frame p 0 K k) (g : Frame p 0 K l) {x y : Vec p k l κ} (hx : Small m x) (hy : Small m y) :
    ⟪encode f g m y,encode f g m x⟫_ℂ = ⟪y,x⟫_ℂ := by sorry

theorem projected_square (f : Frame p 0 K k) (g : Frame p 0 K l) (x : Vec p k l κ) (v : DataState p k l) (hr : r ≤ m) :
    ‖encode f g m (vacuum κ v) - encode f g m (project r x)‖^2 + tail r x ^ 2 =
      ‖vacuum κ v - x‖^2 := by sorry

def Follows (f : Frame p 0 K k) (g : Frame p 0 K l) (t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (e : width (Store p m K κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ (v : DataState p k l) (x : ℕ → Vec p k l κ),
    tail (t*K) (x t) ≤ accumulated A R v x t ∧
    ‖defect C e (encode f g m (vacuum κ v)) (encode f g m (project (t*K) (x t)))‖^2 ≤
      (t+1:ℝ) * (accumulated A R v x t ^ 2 - tail (t*K) (x t) ^ 2)

theorem follows_base (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l) :
    Follows f g 0 A R (le_refl (width (Store p m K κ))) [] := by sorry

theorem Follows.error (f : Frame p 0 K k) (g : Frame p 0 K l) {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Store p m K κ) ≤ N} {C : Circuit N}
    (hc : Follows f g t A R e C) (hm : t*K ≤ m)
    (v w : DataState p k l) (x : ℕ → Vec p k l κ) :
    ‖defect C e (encode f g m (vacuum κ v)) (encode f g m (vacuum κ w))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t + ‖vacuum κ w - x t‖ := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One chronological list of all the sparse sweeps. Every iteration
has the physical basis change, oscillator read and cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparse (opened selected blocked selected_iff key_inj opened_rep visible_ok mem_support)
open PulseSparseBridge (Agree Compatible saved saved_eq passive_rows opened_keys)
open PulseSparsePlace (read signal recover_signal)

open PulseSparseBridge (addressPort subword trace chronological addresses transfer)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros)

open PulseSparseBridge (Dense Kernel Vec fits Basis Growth Compared ordinary other)
open PulseSlot.Visit (budget)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

open PulseSparseBridge (Small project project_small project_inner act act_apply act_small gap tail decompose
  defect_square coeff)
open PulseCompact (defect)
open NandCompiler (ket)
variable {r : ℕ} {A : Kernel p k l κ} {e : width (Store p m K κ) ≤ M} {C : Circuit M}

open PulseSparseSample (DataState slice wordGate words words_slice words_project words_tail action action_route)
open PulseCompact (beside beside_length)
open PulseSparseRotate (rotated rotated_clean)
open ShuffleLift (slot slot_run slot_ket)
open Control (flat)
open HaarLoops (States)
open HaarTail (routeBasis)
open HaarDynamics (chosen)

open PulseSparseBridge (vacuum vacuum_small vacuum_norm rowChange Gaussian budget_step)
open PulseSparsePlace (localCost)
open PulseSparseRotate (stage)
open PulseCompact (gridBits)
open PulseSparseSample (accumulated)
open Finset (range sum_range_succ)
variable {t : ℕ}

def stepCost (p m K B u τ a : ℕ) :=
  2*(22*K*(p+1)) + pulseCost p m K B (2*u) τ (2*localCost u+a)

theorem basis_price {U : Gate p K} {y : PulseChoice} (hu : U.length ≤ walshCost K p y)
    (m κ : ℕ) : (basisGate m κ U).length ≤ 22*K*(p+1) := by sorry

theorem path (hs : K < 2^p) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B (2*u) τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (v : ℕ → BitVec (τ+2)) (ht : t*K ≤ m) :
    ∃ N, ∃ e : width (Store p m K (2*u)) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (t*(m*q)) (t*stepCost p m K B u τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Follows f g t (fun i => logicalStep hK hm h U P dual (y i) (v i) f g)
          (fun i => wordGate p k l (y i)) e C := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Vacuum initialization and cleanup with both masked words on the
same wires at the entrance and the exit of the sparse schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparse (opened selected blocked selected_iff key_inj opened_rep visible_ok mem_support)
open PulseSparseBridge (Agree Compatible saved saved_eq passive_rows opened_keys)
open PulseSparsePlace (read signal recover_signal)

open PulseSparseBridge (addressPort subword trace chronological addresses transfer)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros)

open PulseSparseBridge (Dense Kernel Vec fits Basis Growth Compared ordinary other)
open PulseSlot.Visit (budget)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

open PulseSparseBridge (Small project project_small project_inner act act_apply act_small gap tail decompose
  defect_square coeff)
open PulseCompact (defect)
open NandCompiler (ket)
variable {r : ℕ} {A : Kernel p k l κ} {e : width (Store p m K κ) ≤ M} {C : Circuit M}

open PulseSparseSample (DataState slice wordGate words words_slice words_project words_tail action action_route)
open PulseCompact (beside beside_length)
open PulseSparseRotate (rotated rotated_clean)
open ShuffleLift (slot slot_run slot_ket)
open Control (flat)
open HaarLoops (States)
open HaarTail (routeBasis)
open HaarDynamics (chosen)

open PulseSparseBridge (vacuum vacuum_small vacuum_norm rowChange Gaussian budget_step)
open PulseSparsePlace (localCost)
open PulseSparseRotate (stage)
open PulseCompact (gridBits)
open PulseSparseSample (accumulated)
open Finset (range sum_range_succ)
variable {t : ℕ}

open PulseSparsePlace (Matches)
open PulseSparseRotate (stage_gap digitalError)

def initial (m κ : ℕ) (v : Pair p 0 K) : Store p m K κ :=
  (rows m 0 (support (0 : Modes p (4*κ))),v)

theorem vacuum_code (f : Frame p 0 K k) (g : Frame p 0 K l) (m κ : ℕ) (v : DataState p k l) :
    encode f g m (vacuum κ v) = ∑ i, v i • ket (code (initial m κ (paired f g i))) := by sorry

theorem initial_matches (f : Frame p 0 K k) (g : Frame p 0 K l) (m κ : ℕ) (v : DataState p k l) :
    Matches (fun i => i) (initial m κ) (raw f g v) (encode f g m (vacuum κ v)) := by sorry

def boundary (p m K κ : ℕ) :=
  192*(2+0+0)+3*(width (Pair p 0 K)+width (Store p m K κ))

theorem vacuum_setup (p m K κ : ℕ) :
    Reach (fun i : Pair p 0 K => ket (code i))
      (fun i => ket (code (initial m κ i))) (boundary p m K κ) := by sorry

def allCost (p t K B u τ a : ℕ) :=
  2*boundary p (t*K) K (2*u) + t*stepCost p (t*K) K B u τ a

theorem circuit (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (h : PulseSparsePlace.rowWidth K (t*K) B (2*u) τ ≤ M) (U : Circuit M)
    (hU : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    let hm : K ≤ t*K := Nat.le_mul_of_pos_left K ht
    ∃ J, ∃ e : width (Pair p 0 K) ≤ J, ∃ C : Circuit J,
      budget T (d+1) C (t*(t*K*q)) (allCost p t K B u τ a) ∧
      ∀ {k l : ℕ} (c : Frame p 0 K k) (r : Frame p 0 K l),
        let f := row_bound (shared hK hm c.le).symm h
        let g := row_bound (shared hK hm r.le).symm h
        ∀ (v w : DataState p k l) (x : ℕ → Vec p k l (2*u)),
        ‖defect C e (raw c r v) (raw c r w)‖ ≤
          Real.sqrt (t+1) * (‖vacuum (2*u) v - x 0‖ + ∑ i ∈ range t,
            digitalError K f g U U P dual (y i) (s i)
              (words (wordGate p k l (y i)) (x i)) (words (wordGate p k l (y i)) (x (i+1)))) +
            ‖vacuum (2*u) w - x t‖ := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge all physical mask and complement wires, including the
additional high address bit used to distinguish blank sites. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparsePlace (Context Flags context_width signal_width head_width routeRate)
open PulseSparseBridge (setupPrice setupRate)
open scoped Classical
variable {p K t T m B κ τ : ℕ}

theorem store_width (p m K κ : ℕ) :
    width (Store p m K κ) = m*(p+1+4*κ) + 2*(K+K*(p+1)) := by sorry

theorem register_width (p m K B κ τ : ℕ) :
    width (Register p m K B κ τ) =
      (m+(τ+6+(1+m*(p+1)))+m*(τ+6+4*κ)) + (2*(K+K*(p+1))+outputWidth (p+1) 0 K m B) := by sorry

theorem price_diff (p m K B κ τ : ℕ) :
    fee p m K B κ τ ≤ 20*(PulseSparsePlace.price K p m K K B κ τ +
      PulseRoute.price (p+1) 0 K m B + setupPrice p m K K κ τ) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same counted sweep on the left and right words, with its
coherent error including the physical initialization and final cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model RoutingRecord PulseRoute BitCircuit RoutingCircuit
open PulseSparse (Requests key stop Modes support rows)
open scoped Classical InnerProductSpace
variable {K k l p m B κ τ M N u b : ℕ}

open PulseSparse (opened selected blocked selected_iff key_inj opened_rep visible_ok mem_support)
open PulseSparseBridge (Agree Compatible saved saved_eq passive_rows opened_keys)
open PulseSparsePlace (read signal recover_signal)

open PulseSparseBridge (addressPort subword trace chronological addresses transfer)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros)

open PulseSparseBridge (Dense Kernel Vec fits Basis Growth Compared ordinary other)
open PulseSlot.Visit (budget)
open HaarDynamics (PulseChoice)
variable {d q s a : ℕ} {T : Circuit s}

open PulseSparseBridge (Small project project_small project_inner act act_apply act_small gap tail decompose
  defect_square coeff)
open PulseCompact (defect)
open NandCompiler (ket)
variable {r : ℕ} {A : Kernel p k l κ} {e : width (Store p m K κ) ≤ M} {C : Circuit M}

open PulseSparseSample (DataState slice wordGate words words_slice words_project words_tail action action_route)
open PulseCompact (beside beside_length)
open PulseSparseRotate (rotated rotated_clean)
open ShuffleLift (slot slot_run slot_ket)
open Control (flat)
open HaarLoops (States)
open HaarTail (routeBasis)
open HaarDynamics (chosen)

open PulseSparseBridge (vacuum vacuum_small vacuum_norm rowChange Gaussian budget_step)
open PulseSparsePlace (localCost)
open PulseSparseRotate (stage)
open PulseCompact (gridBits)
open PulseSparseSample (accumulated)
open Finset (range sum_range_succ)
variable {t : ℕ}

open PulseSparsePlace (Matches)
open PulseSparseRotate (stage_gap digitalError)

open PulseSparseSample (sample wave comparison drift sum_charges as_norm dominate scale local_error)
open PulseGrid (CoherentBound coherent_add)
open HaarPulse.Pulse (W)
open Finset (sum_le_sum)
universe ι

theorem assemble (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (h : PulseSparsePlace.rowWidth K (t*K) B (2*u) τ ≤ M) (U : Circuit M)
    (hU : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) (hu : 0 < u) :
    let hm : K ≤ t*K := Nat.le_mul_of_pos_left K ht
    ∃ J, ∃ e : width (Pair p 0 K) ≤ J, ∃ C : Circuit J,
      budget T (d+1) C (t*(t*K*q)) (allCost p t K B u τ a) ∧
      ∀ {k l : ℕ} (c : Frame p 0 K k) (r : Frame p 0 K l),
        let f := row_bound (shared hK hm c.le).symm h
        let g := row_bound (shared hK hm r.le).symm h
        ∀ {I : Type ι} {d : ℕ} (v w : I → Fin d → DataState p k l)
        (x z : ℕ → I → Fin d → W k l (2^p) 1)
        (a b : ℝ) (α δ γ β : ℕ → ℝ),
        CoherentBound (fun i q => vacuum (2*u) (v i q) - PulseSparseSample.sample P k l p false (x 0 i q)) a →
        CoherentBound (fun i q => vacuum (2*u) (w i q) - PulseSparseSample.sample P k l p false (x t i q)) b →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x j i q)) (α j)) →
        (∀ j < t, CoherentBound (fun i q => comparison p K f g U U dual (y j) (s j)
          (x j i q) (z j i q)) (δ j)) →
        (∀ j < t, CoherentBound (fun i q => wave (2*u) p k l (y j) (z j i q) -
          wave (2*u) p k l (y j) (x (j+1) i q)) (γ j)) →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x (j+1) i q)) (β j)) →
        CoherentBound (fun i q => defect C e (raw c r (v i q)) (raw c r (w i q)))
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the high-bit bank by twice the original routing mass. All
rates below use the physical capacity tK, including bypassed slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparsePlace (Context Flags context_width signal_width head_width routeRate)
open PulseSparseBridge (setupPrice setupRate)
open scoped Classical
variable {p K t T m B κ τ : ℕ}

theorem bank_bound (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hT : 0 < T)
    (κ τ : ℕ) :
    PulseRoute.price (p+1) 0 K (t*K) ((2*T)^2) ≤
      2*(K*routeRate p (Nat.clog 2 K) t T κ τ) := by sorry

theorem fee_bound (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hT : 0 < T)
    (κ τ : ℕ) :
    fee p (t*K) K ((2*T)^2) κ τ ≤
      60*(K*routeRate p (Nat.clog 2 K) t T κ τ + K*setupRate p t κ τ) := by sorry

theorem boundary_bound (hK : 0 < K) (p t κ : ℕ) :
    boundary p (t*K) K κ ≤ 2*(K*PulseSparseBridge.boundaryRate p t κ) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparseSample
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

theorem trace (hs : K < 2^p) (hK : 0 < K) (ht₀ : 0 < t)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (hu : u = clockDepth a A L c)
    (hT : T = L^(degree c)) (hh : t ≤ cap L c)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (ht : ∀ i < t, |time i| ≤ duration L c)
    (h : PulseSparsePlace.rowWidth K (t*K) ((2*T)^2) (2*u) τ ≤ M) (U : Circuit M)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (s : ℕ → BitVec (τ+2)) :
    let hm : K ≤ t*K := Nat.le_mul_of_pos_left K ht₀
    ∃ J, ∃ e : width (Pair p 0 K) ≤ J, ∃ Q : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) Q (t*(t*K*q₀)) (allCost p t K ((2*T)^2) u τ b₁) ∧
      ∀ {k l : ℕ} (f₀ : Frame p 0 K k) (g₀ : Frame p 0 K l),
        let f := row_bound (shared hK hm f₀.le).symm h
        let g := row_bound (shared hK hm g₀.le).symm h
        ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x w : I → States k l (2^p) 1)
        (δ : ℕ → ℝ) (η : ℝ),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
        HasSum (fun i => ‖x i‖^2) 1 → HasSum (fun i => ‖w i‖^2) 1 →
        (∀ j < t, ReferenceError p K L c f g U U dual y time s dist x j (δ j)) →
        CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false
          (atStep dual dist x y time t i z) -
          samplePrepared (2*u) k l (2^p) 1 false dual dist (w i) z) η →
        CoherentBound (fun i z => defect Q e (raw f₀ g₀ (rotatedData dual dist (x i) z))
          (raw f₀ g₀ (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norms for a retained-time superposition and its evolved state.
This also covers slices of zero weight in a larger reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open scoped Classical Real
variable {k l j d p M L : ℕ} {A C : ℝ}

theorem split_time (v : Bits p → State k l j d) (t : Bits p) :
    split (front p (rawBits k l j)) (input data v) t = data (v t) := by sorry

theorem data_isometry (v : State k l j d) : ‖data v‖ = ‖v‖ := by sorry

theorem packed_norm (v : Bits p → State k l j d) :
    ‖input data v‖^2 = ∑ t, ‖v t‖^2 := by sorry

theorem packed_smul (c : ℂ) (v : Bits p → State k l j d) :
    input data (fun t => c • v t) = c • input data v := by sorry

def evolved (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) :=
  fun t => evolution k l j d dual (x t) (v t)

theorem evolved_norm (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) :
    ‖input data (evolved dual x v)‖ = ‖input data v‖ := by sorry

theorem evolved_smul (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) (c : ℂ) :
    input data (evolved dual x (fun i => c • v i)) = c • input data (evolved dual x v) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Flex Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse retained-letter steps pay the same polynomial rate, up to
a fixed multiplier independent of the number of active letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparsePlace (Context Flags context_width signal_width head_width routeRate)
open PulseSparseBridge (setupPrice setupRate)
open scoped Classical
variable {p K t T m B κ τ : ℕ}

open PulseSparsePlace (localCost)

theorem all_bound (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hT : 0 < T)
    (u τ a : ℕ) :
    allCost p t K ((2*T)^2) u τ a ≤
      120*(K*PulseSparseSample.allPrice p K t T u τ a a) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Once
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparseSample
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

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

theorem once (hs : K < 2^p) (hK : 0 < K) (ht₀ : 0 < t)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (h : PulseSparsePlace.rowWidth K (t*K) ((2*T)^2) (2*u) τ ≤ M) (U : Circuit M)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (s : ℕ → BitVec (τ+2)) :
    let hm : K ≤ t*K := Nat.le_mul_of_pos_left K ht₀
    ∃ J, ∃ e : width (Pair p 0 K) ≤ J, ∃ Q : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) Q (t*(t*K*q₀)) (allCost p t K ((2*T)^2) u τ b₁) ∧
      ∀ {k l : ℕ} (f₀ : Frame p 0 K k) (g₀ : Frame p 0 K l),
        let f := row_bound (shared hK hm f₀.le).symm h
        let g := row_bound (shared hK hm g₀.le).symm h
        ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U U dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw f₀ g₀ (rotatedData dual dist (x i) z))
          (raw f₀ g₀ (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count auxiliary wires by physical incidence, including inside subcalls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control
open scoped Classical
variable {n m k a : ℕ} {U V : Circuit n}

def footprint (U : Circuit n) : Finset (Fin n) :=
  U.toFinset.biUnion fun g => Finset.univ.image fun i : Fin g.active => g.wires (.inl i)

theorem touched (U : Circuit n) (g : Gate n) (hg : g ∈ U) (i : Fin g.active) :
    g.wires (.inl i) ∈ footprint U := by sorry

theorem footprint_bound (U : Circuit n) : (footprint U).card ≤ 2*U.length := by sorry

def covers (e : Layout n m a) (U : Circuit n) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j, e (.inl j) = g.wires (.inl i)

def keeps (h : k ≤ n) (e : Layout n (k+m) a) :=
  ∀ i : Fin k, e (.inl (Fin.castAdd m i)) = Fin.castLE h i

theorem directory (h : k ≤ n) (U : Circuit n) :
    ∃ m ≤ 2*U.length, ∃ a, ∃ e : Layout n (k+m) a, keeps h e ∧ covers e U := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The relative error of a retained-time circuit and its inverse
on any unnormalised block of the surrounding quantum register. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open scoped Classical Real
variable {k l j d M L : ℕ} {A C : ℝ} {dual : Bool}
variable {hw : rawBits k l j ≤ M} {V : Circuit (timePrecision L A C+2+M)}
abbrev Slice (L : ℕ) (A C : ℝ) := Bits (timePrecision L A C+2)

def encodes (L : ℕ) (A C : ℝ) (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d) :=
  ∀ t, v t ≠ 0 → |x t| ≤ 1 ∧ bits (timePrecision L A C) (x t) = t

theorem on_unit (h : correct.{0} k l j d L A C dual hw V)
    (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d)
    (hx : encodes L A C x v) (hn : ‖input data v‖ = 1) :
    ‖defect V (Nat.add_le_add_left hw _) (input data v)
      (input data (evolved dual x v))‖ ≤ Real.exp (-A*L) := by sorry

theorem relative (h : correct.{0} k l j d L A C dual hw V)
    (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d)
    (hx : encodes L A C x v) :
    ‖defect V (Nat.add_le_add_left hw _) (input data v)
      (input data (evolved dual x v))‖ ≤ Real.exp (-A*L) * ‖input data v‖ := by sorry

theorem relative_inverse (h : correct.{0} k l j d L A C dual hw V)
    (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d)
    (hx : encodes L A C x v) :
    ‖defect (dagger V) (Nat.add_le_add_left hw _) (input data (evolved dual x v))
      (input data v)‖ ≤ Real.exp (-A*L) * ‖input data (evolved dual x v)‖ := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Flex Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparseSample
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

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

def seedPair (c : Frame p 0 K k) (f : Frame p 0 K l) (dual : Bool)
    (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1) (z : Fin dist.n) :=
  padData c f (seededData dual dist x z)

def finiteTrajectory (Z : Circuit o) (d₀ q₀ : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (A C : ℝ) (price : ℕ) (dual : Bool) (y : ℝ) : Prop :=
  ∃ J, ∃ e : width (Pair p 0 K) ≤ J, ∃ Q : Circuit J, PulseSlot.Visit.budget Z d₀ Q q₀ price ∧
    ∀ {k l : ℕ} (c : Frame p 0 K k) (f : Frame p 0 K l) {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
      CoherentBound (fun i z => defect Q e
        (seedPair c f dual dist (x i) z) (seedPair c f dual dist (Y (x i)) z)) (Real.exp (-A*L))

theorem finite_mono {hg : 2^p = Moments.groupCount K (bits L countPower D)}
    {hr : 1 = Moments.groupSize K (bits L countPower D)} {price bound : ℕ}
    {dual : Bool} {y : ℝ}
    (h : Flex.finiteTrajectory.{ι} Z d₀ q₀ hg hr A C price dual y) (hb : price ≤ bound) :
    Flex.finiteTrajectory.{ι} Z d₀ q₀ hg hr A C bound dual y := by sorry

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (ht₀ : 0 < t)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (hD₁ : 1 ≤ D) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hsub : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (h : PulseSparsePlace.rowWidth K (t*K) ((2*T)^2) (2*u) τ ≤ M) (U : Circuit M)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (s : ℕ → BitVec (τ+2))
    (href : ∀ {k l : ℕ} (c₁ : Frame p 0 K k) (c₂ : Frame p 0 K l)
       {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower
        (row_bound (shared hK (Nat.le_mul_of_pos_left K ht₀) c₁.le).symm h)
        (row_bound (shared hK (Nat.le_mul_of_pos_left K ht₀) c₂.le).symm h)
        U U dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    Flex.finiteTrajectory.{ι} Z (d₀+1) (repetitions L (A+1) a*(t*(t*K*q₀))) hg hr A C
      (repetitions L (A+1) a * (allCost p t K ((2*T)^2) u τ b₁)) dual y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Trim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Delete unused wires by factoring every ordered tuple of active wires.
The gate matrices and their order are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control
variable {n m k a : ℕ} {e : Layout n m a}
variable {U V : Circuit n} {P Q : Circuit m}

inductive Connection (e : Layout n m a) : Gate n → Gate m → Prop
  | wire {s d b : ℕ} (h : s = 1 ∨ s = 2) (f : Layout n s d) (g : Layout m s b)
      (A : UnitaryOn s) (hw : ∀ i, e (.inl (g (.inl i))) = f (.inl i)) :
      Connection e ⟨s,h,d,f,A⟩ ⟨s,h,b,g,A⟩

theorem connect (g : Gate n)
    (hc : ∀ i : Fin g.active, ∃ j, e (.inl j) = g.wires (.inl i)) :
    ∃ p, Connection e g p := by sorry

def Wiring (e : Layout n m a) (U : Circuit n) (P : Circuit m) :=
  List.Forall₂ (Connection e) U P

theorem trim (hc : covers e U) : ∃ P, Wiring e U P := by sorry

theorem Wiring.size (hw : Wiring e U P) : U.length = P.length := by sorry

theorem Wiring.append (hu : Wiring e U P) (hv : Wiring e V Q) :
    Wiring e (U++V) (P++Q) := by sorry

theorem Wiring.reverse (h : Wiring e U P) : Wiring e (dagger U) (dagger P) := by sorry

theorem Wiring.run_eq (h : Wiring e U P) : run U = run (place e P) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 7.1 in the gate accounting of Section 6, including
uncomputation. Count actual occurrences, with no unused budget entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model QueryPhysical PulseGrid PulseCompact
open OriginalAlphabet OriginalAlphabet.Retained
open OriginalAlphabet.VacuumGrid (rawBits)
open scoped Classical Real
variable {o k l j D L K : ℕ} {A C : ℝ} {T : Circuit o} {dual : Bool}

def transcript (K L D : ℕ) (A C : ℝ) (dual : Bool) :=
  List.replicate (calls K L D A C dual).length (interactionBlock K L D)

def auditable (T : Circuit o) (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) :=
  let m := timePrecision L A C+2
  let b := interactionBlock K L D
  let lib := parts T b (controls K L D)
  let bs := transcript K L D A C dual
  squares bs ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
  (∀ a ∈ bs, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L) ∧
  bs.length*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L) ∧
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (m+M), ∃ u ≤ ordinaryBound K L A C,
    Billed lib V u bs ∧ Billed lib (dagger V) u bs ∧
    ∀ x : Retained.Slice L A C → ℝ, ∀ v : Retained.Slice L A C → State k l j D, encodes L A C x v →
      let y := input data v
      let z := input data (evolved dual x v)
      ‖defect V (Nat.add_le_add_left hw m) y z‖ ≤ Real.exp (-A*L)*‖y‖ ∧
      ‖defect (dagger V) (Nat.add_le_add_left hw m) z y‖ ≤ Real.exp (-A*L)*‖z‖

theorem weight_count {n m b w : ℕ} (hp : n ≤ m) (hs : (∑ _ : Fin m, b^2) ≤ w) :
    squares (List.replicate n b) ≤ w := by sorry

theorem size_count {b : ℕ} {w : ℝ} (n : ℕ) (hb : (b:ℝ) ≤ w) :
    ∀ a ∈ List.replicate n b, (a:ℝ) ≤ w := by sorry

theorem error_count {n m : ℕ} (b : ℕ) {δ ε : ℝ} (hp : n ≤ m) (hd : 0 ≤ δ)
    (he : m*δ ≤ ε) : (List.replicate n b).length * δ ≤ ε := by sorry

theorem audit (hL : 240 ≤ L) (H : installed.{0} T K k l j L D A C dual) :
    auditable T K k l j L D A C dual := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse evolution uses the emitted samples for every registered pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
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

open PaddedPhysical (countPower smallPower repetitions schedule_budget)
open DigitalPulse SmallCycleControl
open PulseSparseSample (finiteTrajectory finite_trajectory gatePolynomial callPolynomial
  weightPolynomial alphabetPolynomial)
variable {a σ P : ℝ}

variable {o : ℕ} {Z : Circuit o}

open PulseSlot.Visit (budget)
open PulseSlot.Visit.Sparse (slots)
open OriginalAlphabet.PulseAddress (total)

def rowCost (K p L u : ℕ) (a A : ℝ) :=
  let t := total L
  let b := HaarTail.capacity 1 L countPower
  repetitions L (A+1) a * allCost p t K (b^2) u u
    (PulseSparseSample.rowPrice K K t b u (repeats L (degree countPower)) 0)

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (HaarTail.capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : Visit.budget Z 1 W₀ (repeats L (degree countPower))
      ⌈PulseSlot.entry K 1 (HaarTail.capacity 1 L countPower) (repeats L (degree countPower)) u 0⌉₊)
    (ha₀ : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution u (sample j)
         (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    Flex.finiteTrajectory.{ι} Z 2 (Visit.Sparse.slots K L a A) hg hr A C (rowCost K p L u a A) dual y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Trim Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the original auxiliary state by putting zero spectators back. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control NandCompiler ShuffleLift PulseCompact
variable {n m k a : ℕ} {e : Layout n (k+m) a} {h : k ≤ n}
variable {U : Circuit n} {P : Circuit (k+m)}

theorem kept_idle (he : keeps h e) {z : Fin (k+m) ⊕ Fin a}
    (hz : ∀ i : Fin k, z ≠ .inl (Fin.castAdd m i)) : ¬(e z).val < k := by sorry

theorem trim_ket (he : keeps h e) (x : Bits k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) (ket x)) = ReachPad h (ket x) := by sorry

theorem trim_pad (he : keeps h e) (x : Space k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) x) = ReachPad h x := by sorry

theorem Wiring.defect_norm (hp : Wiring e U P) (he : keeps h e) (x y : Space k) :
    ‖run P (clean k m x) - clean k m y‖ = ‖defect U h x y‖ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Trim Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Witness subcall boundaries after deleting idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control QueryPhysical
variable {n m k a o b d u : ℕ} {e : Layout n m a}
variable {U : Circuit n} {P : Circuit m} {T : Circuit o}

def reduced (lib : Library) : Library :=
  fun w b P => ∃ n a, ∃ e : Layout n w a, ∃ U, lib n b U ∧ Wiring e U P

theorem reduced_priced {lib : Library} {R : ℕ} (h : Priced lib R) :
    Priced (reduced lib) R := by sorry

theorem trim_both (b : ℕ) (ht : Tiles T d U k u) (hc : covers e U) :
    let lib := reduced (parts T b d)
    let l := List.replicate k b
    ∃ P, Wiring e U P ∧ Billed lib P u l ∧ Billed lib (dagger P) u l := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Restrict Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the single transcript on all admissible input masks. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model PulseGrid
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarDynamics
open scoped Classical Matrix Real

variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

open Visit.Printer
open PulseAddress.Bank
open WithBank (aim aim_le)
variable {σ : ℝ}

def fitsInvoice (K L D : ℕ) (A C : ℝ) (dual : Bool) : Prop :=
  let bs := transcript K L D A C dual
  let G := PulseSparseSample.weightBudget (growth C) (A+1+1)
  squares bs ≤ K*(weightPoly A C + G).eval L ∧
  (∀ b ∈ bs, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial +
    PulseSparseSample.alphabetPolynomial).eval L) ∧
  bs.length * Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C G)*L) ≤
    Real.exp (-A*L)

theorem receipt (hL : 240 ≤ L) (he : Visit.installed.{0} Z K k l j L D A C dual) :
    fitsInvoice K L D A C dual := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Visit Trim Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single compressed circuit, with the same full-space norm defects in
both directions and separate bounds for wires, ordinary gates and calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control QueryPhysical PulseCompact
variable {n k b o d u t : ℕ} {T : Circuit o} {U : Circuit n}

theorem compress (h : k ≤ n) (b : ℕ) (ht : Tiles T d U t u) :
    let lib := reduced (parts T b d)
    let l := List.replicate t b
    ∃ m ≤ 2*(u+t*(22^d*T.length)), ∃ P : Circuit (k+m),
      P.length = U.length ∧ Billed lib P u l ∧ Billed lib (dagger P) u l ∧
      ∀ x y : Space k,
        ‖run P (clean k m x)-clean k m y‖ = ‖defect U h x y‖ ∧
        ‖run (dagger P) (clean k m y)-clean k m x‖ = ‖defect (dagger U) h y x‖ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Workspace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single bidirectional implementation with explicit physical workspace
and exact Section 6 dimensions. The tensor factor in the workspace is
charged using the actual device length. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model QueryPhysical PulseGrid PulseCompact
open OriginalAlphabet OriginalAlphabet.Retained
open OriginalAlphabet.VacuumGrid (rawBits)
open scoped Classical Real
variable {o k l j D L K : ℕ} {A C : ℝ} {T : Circuit o} {dual : Bool}

def localSize (k l j L : ℕ) (A C : ℝ) := timePrecision L A C+2+rawBits k l j

def paired (k l j D L : ℕ) (A C : ℝ) (dual : Bool)
    (y z : Space (localSize k l j L A C)) : Prop :=
  ∃ (x : Retained.Slice L A C → ℝ) (v : Retained.Slice L A C → State k l j D),
    encodes L A C x v ∧ y = input data v ∧ z = input data (evolved dual x v)

def room (K L D : ℕ) (A C : ℝ) (dual : Bool) (len : ℕ) :=
  2*(ordinaryBound K L A C + (calls K L D A C dual).length*(22^controls K L D*len))

def weightLimit (K L : ℕ) (A C : ℝ) :=
  K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L

def alphabetLimit (K L D : ℕ) : ℝ :=
  max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L

def bounded (T : Circuit o) (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) :=
  let n := localSize k l j L A C
  let b := interactionBlock K L D
  let lib := reduced (parts T b (controls K L D))
  let bs := transcript K L D A C dual
  squares bs ≤ weightLimit K L A C ∧
  (∀ a ∈ bs, (a:ℝ) ≤ alphabetLimit K L D) ∧
  ∃ m ≤ room K L D A C dual T.length, ∃ P : Circuit (n+m), ∃ u ≤ ordinaryBound K L A C,
    P.length ≤ u+bs.length*(22^controls K L D*T.length) ∧
    Billed lib P u bs ∧ Billed lib (dagger P) u bs ∧
    ∀ y z, paired k l j D L A C dual y z →
      ‖run P (clean n m y)-clean n m z‖ ≤ Real.exp (-A*L)*‖y‖ ∧
      ‖run (dagger P) (clean n m z)-clean n m y‖ ≤ Real.exp (-A*L)*‖z‖

theorem workspace (hL : 240 ≤ L) (H : installed.{0} T K k l j L D A C dual) :
    bounded T K k l j L D A C dual := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Counting the signed query register. The two occurrences of its sign
read the same physical bit and use the same printed row. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open scoped Classical Real
variable {p q n m M B k l j D d L r : ℕ} {T : Circuit n} {δ A C : ℝ}

def index (p : ℕ) : Fin (p+1+2) → Fin (p+2) :=
  Fin.append (Fin.castAdd 1) (fun _ : Fin 2 => Fin.last (p+1))

theorem index_weight (p : ℕ) (i : Fin (p+1+2)) :
    Signed.weights p i = weight p (index p i) := by sorry

theorem read_signed (a : Fin q → Fin p) (V : Fin q → Circuit m)
    (h : ∀ i, budget T d (V i) r B) (is : List (Fin q)) :
    ∃ C : Circuit (p+m), budget T (d+1) C (is.length*r) (is.length*(22*B)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V (t ∘ a) is) (split (front p m) ψ t) := by sorry

theorem signed_count (hL : 240 ≤ L) (hp : coefficient A C ≤ L) :
    ((timePrecision L A C+3:ℕ):ℝ) * Real.exp (-(A+1+1)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A circuit for every signed time on the physical input, including
a component of zero norm in the reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open scoped Classical Real
variable {p q n m M B k l j D d L r : ℕ} {T : Circuit n} {δ A C : ℝ}

theorem signed_physical (hL : 240 ≤ L) (dual : Bool) (hp : coefficient A C ≤ L)
    (h : ∀ i : Fin (timePrecision L A C+2),
      marked T d q k l j D dual (weight _ i) B (Real.exp (-(A+1+1)*L))) :
    let p := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*p+4+M),
      budget T (d+1) V ((p+3)*q) (2*((p+2)*(22*B))) ∧
      Signed.query p k l j D dual hw V (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed chronological records and the two-to-one sign lookup. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.PulseAddress
open HaarFinalParam (bits degree)
open PaddedPhysical (repetitions countPower)
open DigitalPulse (repeats)
variable {K L D : ℕ} {A C : ℝ} {dual : Bool}

abbrev SignedTrace (K L D : ℕ) (A C : ℝ) (dual : Bool) :=
  Index (timePrecision L A C+1) (earlier L (A+1+1) (growth C) dual)
    (times L (A+1+1) (growth C)) (total L) (width K L D) (repeats L (degree countPower))

def signedCalls (K L D : ℕ) (A C : ℝ) (dual : Bool) : List (SignedTrace K L D A C dual) :=
  order _ _ _ _ _ _

def unsign (z : SignedTrace K L D A C dual) : Trace K L D A C dual :=
  (index _ z.1,z.2)

theorem sign_read (z : SignedTrace K L D A C dual) :
    unsign z ∈ calls K L D A C dual ∧
    Signed.weights _ z.1 = Retained.weight _ (unsign z).1 := by sorry

theorem sign_once (K L D : ℕ) (A C : ℝ) (dual : Bool) :
    (signedCalls K L D A C dual).Nodup ∧
    (∀ z, z ∈ signedCalls K L D A C dual) := by sorry

theorem sign_length (K L D : ℕ) (A C : ℝ) (dual : Bool) :
    (signedCalls K L D A C dual).length ≤ 2*(calls K L D A C dual).length := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the actual dense branch to signed inputs and account for the extra sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

theorem dense_signed (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : solved T r L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*p+4+M),
      Signed.query p k l j D dual hw V (Real.exp (-A*L)) ∧
      budget T 2 V (signedCalls K L D A C dual).length (2*(K*(gatePoly A C).eval L)) ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the actual sparse branch to signed inputs and account for the extra sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

theorem sparse_signed (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : solved T 1 L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*p+4+M),
      Signed.query p k l j D dual hw V (Real.exp (-A*L)) ∧
      budget T 3 V (signedCalls K L D A C dual).length (2*(K*X.eval L)) ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Install
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Install a shared device on the signed register. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open WithBank
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

def signInstalled (T : Circuit o) (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) : Prop :=
  let p := timePrecision L A C
  let b := interactionBlock K L D
  let m := allowance K L D A C
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*p+4+M),
    Signed.query p k l j D dual hw V (Real.exp (-A*L)) ∧
    budget T (controls K L D) V (signedCalls K L D A C dual).length (2*ordinaryBound K L A C) ∧
    (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L ∧
    m*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L)

theorem install_signed (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : solved T (interactionGroup K L D) L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hsup : Supplies L D A C (growth C) dual bank) :
    signInstalled T K k l j L D A C dual := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Choose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select the interaction orientation with a coherent control. Both
branch lists appear in the circuit and both are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact
open scoped Classical Real
variable {n m p k d q u : ℕ} {T : Circuit n} {U : Circuit m} {δ : ℝ}

theorem budget.flip (h : budget T d U q u) (b : Bool) :
    ∃ C : Circuit (1+m), budget T (d+1) C q (22*u) ∧
      ∀ ψ t, split (front 1 m) (run C ψ) t = if t 0 = b then
        run U (split (front 1 m) ψ t) else split (front 1 m) ψ t := by sorry

theorem choose_branch {f : Bool → ℕ} {V : Bool → Circuit m}
    (h : ∀ b, budget T d (V b) (f b) u) :
    ∃ C : Circuit (1+m), budget T (d+1) C (f false+f true) (44*u) ∧
      ∀ ψ t, split (front 1 m) (run C ψ) t =
        run (V (t 0)) (split (front 1 m) ψ t) := by sorry

def onBranches (spec : Bool → Space k → Space k → Prop)
    (x y : Space (1+k)) : Prop :=
  ∀ b : Bits 1, spec (b 0) (split (front 1 k) x b) (split (front 1 k) y b)

theorem branch_split (h : k ≤ m) (x : Space (1+k)) (t : Bits 1) :
    split (front 1 m) (ReachPad (Nat.add_le_add_left h 1) x) t =
      ReachPad h (split (front 1 k) x t) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Choose Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orientation selection preserves the worst-case error on all
superpositions. Zero padding of the two workspaces is independent. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact
open scoped Classical Real
variable {n m k d q u : ℕ} {T : Circuit n} {δ : ℝ}

def realizes (T : Circuit n) (d q u : ℕ) (δ : ℝ) (spec : Space k → Space k → Prop) :=
  ∃ M, ∃ h : k ≤ M, ∃ U : Circuit M, budget T d U q u ∧
    ∀ x y, spec x y → ‖defect U h x y‖ ≤ δ*‖x‖

theorem realizes.choose {f : Bool → ℕ} {spec : Bool → Space k → Space k → Prop}
    (hδ : 0 ≤ δ) (h : ∀ b, realizes T d (f b) u δ (spec b)) :
    realizes T (d+1) (f false+f true) (44*u) δ (onBranches spec) := by sorry

theorem backward {h : k ≤ m} (V : Circuit m) (x y : Space k) :
    ‖defect (dagger V) h y x‖ = ‖defect V h x y‖ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Polarity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common slot for both Hamiltonians and all two's-complement times. -/
set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7450
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open scoped Classical Real
variable {n p k l j D K L : ℕ} {A C δ : ℝ} {T : Circuit n} {dual : Bool}

abbrev bitsUsed (p k l j : ℕ) := 2*p+4+rawBits k l j

def timed (p k l j D : ℕ) (dual : Bool) (x y : Space (bitsUsed p k l j)) : Prop :=
  ∃ v : Bits (2*p+4) → State k l j D,
    (∀ i, v i ≠ 0 → |Signed.duration p i| ≤ 1) ∧
    x = input data v ∧ y = input data (evolved dual (Signed.duration p) v)

theorem timed_eq {x y : Space (bitsUsed p k l j)} (h : timed p k l j D dual x y) :
    ‖y‖ = ‖x‖ := by sorry

theorem timed_error {M : ℕ} {h : rawBits k l j ≤ M} {V : Circuit (2*p+4+M)}
    (hδ : 0 ≤ δ) (hv : Signed.query p k l j D dual h V δ)
    (x y : Space (bitsUsed p k l j)) (ht : timed p k l j D dual x y) :
    ‖defect V (Nat.add_le_add_left h (2*p+4)) x y‖ ≤ δ*‖x‖ := by sorry

def slotCount (K L D : ℕ) (A C : ℝ) :=
  (signedCalls K L D A C false).length + (signedCalls K L D A C true).length

def dualSpec (p k l j D : ℕ) := onBranches (timed p k l j D)

theorem branch_norm {m : ℕ} {spec : Bool → Space m → Space m → Prop}
    (hs : ∀ b x y, spec b x y → ‖y‖ = ‖x‖) {x y : Space (1+m)} (h : onBranches spec x y) :
    ‖y‖ = ‖x‖ := by sorry

theorem sign_installed (h : signInstalled T K k l j L D A C dual) :
    realizes T (controls K L D) (signedCalls K L D A C dual).length
      (2*ordinaryBound K L A C) (Real.exp (-A*L)) (timed (timePrecision L A C) k l j D dual) := by sorry

theorem coherent_sign (h : ∀ b, signInstalled T K k l j L D A C b) :
    realizes T (controls K L D+1) (slotCount K L D A C) (88*ordinaryBound K L A C)
      (Real.exp (-A*L)) (dualSpec (timePrecision L A C) k l j D) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Dual Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations run on a single workspace. The charge for
uncomputation is the charge for the very same list in reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 7450
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model QueryPhysical OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open scoped Classical Real
variable {n p k l j D K L o d q u : ℕ} {A C δ : ℝ} {T : Circuit o}

def actualPair (lib : Library) (spec : Space n → Space n → Prop)
    (gates space : ℕ) (bs : List ℕ) (δ : ℝ) : Prop :=
  ∃ m ≤ 2*space, ∃ P : Circuit (n+m), ∃ u ≤ gates, P.length ≤ space ∧
    Billed lib P u bs ∧ Billed lib (dagger P) u bs ∧
    ∀ x y, spec x y →
      ‖run P (clean n m x)-clean n m y‖ ≤ δ*‖x‖ ∧
      ‖run (dagger P) (clean n m y)-clean n m x‖ ≤ δ*‖y‖

theorem realizes.actual {spec : Space n → Space n → Prop} (b : ℕ)
    (h : realizes T d q u δ spec) (hs : ∀ x y, spec x y → ‖y‖ = ‖x‖) :
    actualPair (reduced (parts T b d)) spec u (u+q*(22^d*T.length)) (List.replicate q b) δ := by sorry

def dualList (K L D : ℕ) (A C : ℝ) :=
  List.replicate (slotCount K L D A C) (interactionBlock K L D)

def dualSize (K L D : ℕ) (A C : ℝ) (len : ℕ) :=
  88*ordinaryBound K L A C + slotCount K L D A C*(22^(controls K L D+1)*len)

theorem dual_count (hL : 240 ≤ L) (K D : ℕ) (A C : ℝ) :
    slotCount K L D A C ≤ 4*allowance K L D A C := by sorry

theorem charge_four {b w n m : ℕ} (h : n ≤ 4*m) (hs : (∑ _ : Fin m, b^2) ≤ w) :
    squares (List.replicate n b) ≤ 4*w := by sorry

theorem dual_bill (hL : 240 ≤ L) (h : ∀ b, signInstalled T K k l j L D A C b) :
    let lib := reduced (parts T (interactionBlock K L D) (controls K L D+1))
    let bs := dualList K L D A C
    squares bs ≤ 4*weightLimit K L A C ∧
    (∀ a ∈ bs, (a:ℝ) ≤ alphabetLimit K L D) ∧
    actualPair lib (dualSpec (timePrecision L A C) k l j D)
      (88*ordinaryBound K L A C) (dualSize K L D A C T.length) bs (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparseSample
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

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient size_eq)
open OriginalAlphabet.VacuumGrid (target)

theorem blank_eq (c : Frame p 0 K k) (f : Frame p 0 K l)
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1) (z : Fin dist.n) :
    blankData 0 (padData c f) dual dist x z =
      ReachPad (Nat.le_add_left _ (gridBits (2^p) 1 0)) (seedPair c f dual dist x z) := by sorry

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (dual : Bool) (y : ℝ)
    (hf : Flex.finiteTrajectory.{ι} Z d₀ q₀ hg hr A (designCoefficient a) m dual y) :
    cleanBlock.{ι} Z d₀ q₀ K p 0 (2*designPrice K L D a + m) dual y (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse price includes the whole program and the reference trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

variable {o : ℕ} {Z : Circuit o}

open PulseSlot.Visit (solved)
def fullPrice (K p L : ℕ) (a A : ℝ) :=
  rowCost K p L (clockDepth a (quality ((A+1)+1) a countPower) L countPower) a A

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : solved Z 1 L a A)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    Flex.finiteTrajectory.{ι} Z 2 (Visit.Sparse.slots K L a A) hg hr A C (fullPrice K p L a A) dual y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Billing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial bound for the complete repeated sparse word. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid

open PulseAddress (total)
open PaddedPhysical (repetitions schedule_budget)
open DigitalPulse (repeats)

theorem full_bound (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    fullPrice K p L a A ≤ 120*(K*(PulseSparseSample.gatePolynomial a A).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Clocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same processor before any mask, both directions of the uniformly
generated clock service, and the genuine output state for every time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
theorem generated_sparse {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p D L : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
      (hr : 1 = Moments.groupSize K (bits L countPower D)),
      K < 2^p → 0 < K → ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (1) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (1) L a A₁ ∧
      ∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(1):ℕ):ℝ) / D
        (∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
        Flex.finiteTrajectory.{ι} T 2 (Visit.Sparse.slots K L a A₁) hg hr A₁ (designCoefficient a)
          (fullPrice K p L a A₁) dual y := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Measured
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both signs of the padded block generator at the algorithm's physical
time scale, including the two levels of controls on the same tensor device. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
def digitCost (K p L D : ℕ) (a A : ℝ) :=
  2*designPrice K L D a + fullPrice K p L a (A+1+1+1)

theorem measured_blocks {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 1 = Moments.groupSize K (bits L countPower D)),
      K < 2^p → 0 < K → ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (1) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (1) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(1):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      atScale.{ι} T 2 (Visit.Sparse.slots K L a A₁) K p 0 D L
        (digitCost K p L D a A₀)
        dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equation (7.1) for the retained-time sparse block. In particular the
same list of dimensions bills the executed circuit and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid HaarFinalParam DigitalPulse
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

open PaddedPhysical (countPower)
open Visit (copied)
variable {g r : ℕ}

open QueryPhysical (squares Billed)
def dimensions (K L : ℕ) (a A : ℝ) :=
  List.replicate (calls (Visit.Sparse.slots K L a (A+1+1+1)) L A a)
    (HaarTail.capacity 1 L countPower)

def boundPoly (z c d : ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(X^z * X^c * (2*X^d) * (2*X^d)^2)

def weightsPoly (a A : ℝ) := boundPoly (blockDegree a (A+1+1)) countPower (degree countPower)

theorem eval_bound (z c d L : ℕ) :
    (boundPoly z c d).eval L = L^2*(L^z * L^c * (2*L^d) * (2*L^d)^2) := by sorry

theorem collect_slots (k n t b : ℕ) :
    n * (t * (t*k*b)) ≤ k*(n*t*t*b) := by sorry

theorem digit_weight (K : ℕ) (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L) :
    calls (Visit.Sparse.slots K L a (A+1+1+1)) L A a * (HaarTail.capacity 1 L countPower)^2 ≤
      K*(weightsPoly a A).eval L := by sorry

def prices (K L D : ℕ) (a A : ℝ) :=
  let v := dimensions K L a A
  squares v ≤ K*(weightsPoly a A).eval L ∧
  (∀ b ∈ v, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L) ∧
  v.length * Real.exp (-callExponent A a (weightsPoly a A)*L) ≤ Real.exp (-A*L)

theorem invoice (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L)
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (hd₁ : 1 ≤ D) :
    prices K L D a A := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse, fully coherent, retained signed-time evolution on the extended
alphabet. The forward and inverse gates carry the same (7.1) list. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

def executed {o : ℕ} (Z : Circuit o) (K p D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  let v := dimensions K L a A
  let lib := Visit.parts Z (HaarTail.capacity (1) L countPower) 3
  let cost := ordinaryGates K p 0 L B A a
  let S : ℝ := ((2^p*1:ℕ):ℝ)
  ∃ M, ∃ hw : width (Pair p 0 K) ≤ M, ∃ U : Circuit (b+2+M),
    (∃ u ≤ cost, Billed lib U u v ∧ Billed lib (dagger U) u v) ∧
    U.length ≤ cost + v.length*(22^3*Z.length) ∧ (dagger U).length = U.length ∧
    ∀ {I : Type ι} (y : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p 0 K),
      (∀ i u, v i u ≠ 0 → |y i u| ≤ S/D ∧ Retained.bits b (y i u*D/S) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=0) (K:=K)
      let w' := fun i u => evolveAt dual (y i u) (v i u)
      let e := Nat.add_le_add_left hw (b+2)
      let ef := fun i => ‖defect U e (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem sparse_bound {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 1 = Moments.groupSize K (bits L countPower D)),
      K < 2^p → 0 < K → ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      (K:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (1) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (1) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(1):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D a A₀ ∧
      executed.{ι} T K p D L
        (digitCost K p L D a A₀)
        dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Ordinary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same linear dependence on capacity for the sparse clock,
including the masks and the two copies of the design. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid

def joint (n : ℕ) (P : Polynomial ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  2*(19*(X^n*X^3))+120*P

def costPoly (a A : ℝ) := joint (seedPower countPower) (PulseSparseSample.gatePolynomial a (A+1+1+1))

theorem cost_aggregate (K u b : ℕ) :
    2*(22*(K*u)) + 120*(K*b) ≤ 22*(K*(2*u+120*b)) := by sorry

theorem coalesce (n K L v j : ℕ) (P : Polynomial ℕ)
    (hv : v ≤ 22*(K*(19*(L^n*L^3))))
    (hj : j ≤ 120*(K*P.eval L)) :
    2*v+j ≤ 22*(K*(joint n P).eval L) := by sorry

theorem per_digit (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a (A+1+1+1) L)
    (hc : RationalPair.library.constant ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    digitCost K p L D a A ≤ 22*(K*(costPoly a A).eval L) := by sorry

def gatePoly (a A : ℝ) := multiplier (costPoly a A)

theorem clock_ordinary (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : Padded.ready a A L)
    (hc : RationalPair.library.constant ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    ordinaryGates K p 0 L (digitCost K p L D a A) A a ≤ K*(gatePoly a A).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.1 on the extended alphabet in the sparse regime.
The physical mask, sign and time registers are kept coherent. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Flex
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

theorem sparse_algorithm_7_1 {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := max C (power countPower:ℝ)
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 1 = Moments.groupSize K (bits L countPower D)),
      denseThreshold a A₀ ≤ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      K < 2^p → 0 < K → (K:ℝ) ≤ Real.exp (C*L) →
      let b := HaarTail.capacity (1) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (1) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(1):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D a A₀ ∧
      ordinaryGates K p 0 L (digitCost K p L D a A₀) A₀ a ≤ K*(gatePoly a A₀).eval L ∧
      executed.{ι} T K p D L (digitCost K p L D a A₀) dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable.Flex

end
end
