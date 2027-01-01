import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.PulseCircuits.FlexStage
import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.PulseCircuits.MaskWidth
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.VariableRepeat

-- Pulse Slot Visit Payment
section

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
    Paid T C k a := by
  have hs : Block T R 1 := .guard (b:=true) .base h hl
  obtain ⟨u,hu,he⟩ := lift_trace hs ht
  obtain ⟨v,hv,hv'⟩ := hp
  have h₁ : u ≤ a := by omega
  refine ⟨⟨u,h₁,hu⟩,⟨u,h₁,tiles_dagger hu⟩,?_⟩
  intro b
  obtain ⟨D,hd,_,w,hw,hw'⟩ := controlled_tiles hu b
  have h₂ := hw.trans (Nat.mul_le_mul_left 22 h₁)
  exact ⟨D,hd,dagger_control hd,⟨w,h₂,hw'⟩,⟨w,h₂,tiles_dagger hw'⟩,
    (total_price hw').trans (Nat.add_le_add_right h₂ _)⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Start
section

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
    ⟪encode f g m y,encode f g m x⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [encode,encode,sum_inner,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y i = 0
  · simp [hi]
  rw [inner_smul_left,inner_sum,Finset.sum_eq_single i]
  · rw [inner_smul_right,show
      ⟪ket (code (compress f g m i)),ket (code (compress f g m i))⟫_ℂ =
        ket (code (compress f g m i)) (code (compress f g m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,mul_comm]
  · intro j _ hj
    by_cases he : x j = 0
    · simp [he]
    have hne : code (compress f g m j) ≠ code (compress f g m i) :=
      fun hn => hj (compress_inj f g (hx j he) (hy i hi) (Encoding.inj hn))
    rw [inner_smul_right,show
      ⟪ket (code (compress f g m i)),ket (code (compress f g m j))⟫_ℂ =
        ket (code (compress f g m j)) (code (compress f g m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,Ne.symm hne]
  · simp

theorem projected_square (f : Frame p 0 K k) (g : Frame p 0 K l) (x : Vec p k l κ) (v : DataState p k l) (hr : r ≤ m) :
    ‖encode f g m (vacuum κ v) - encode f g m (project r x)‖^2 + tail r x ^ 2 =
      ‖vacuum κ v - x‖^2 := by
  have hv := (vacuum_small κ v).mono (Nat.zero_le r)
  rw [norm_sub_rev,norm_sub_rev (vacuum κ v) x,norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),
    encode_inner f g (hv.mono hr) ((project_small r x).mono hr),project_inner _ hv,
    encode_norm f g (hv.mono hr),encode_norm f g ((project_small _ _).mono hr)]
  linarith only [decompose r x]

def Follows (f : Frame p 0 K k) (g : Frame p 0 K l) (t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (e : width (Store p m K κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ (v : DataState p k l) (x : ℕ → Vec p k l κ),
    tail (t*K) (x t) ≤ accumulated A R v x t ∧
    ‖defect C e (encode f g m (vacuum κ v)) (encode f g m (project (t*K) (x t)))‖^2 ≤
      (t+1:ℝ) * (accumulated A R v x t ^ 2 - tail (t*K) (x t) ^ 2)

theorem follows_base (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l) :
    Follows f g 0 A R (le_refl (width (Store p m K κ))) [] := by
  intro v x
  rw [accumulated,zero_mul,range_zero,sum_empty,add_zero,Nat.cast_zero,zero_add,one_mul,defect]
  have h := projected_square f g (x 0) v (Nat.zero_le m)
  change _ ∧ ‖ReachPad (le_refl _) (encode f g m (vacuum κ v)) -
    ReachPad (le_refl _) (encode f g m (project 0 (x 0)))‖^2 ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h
  · exact (le_sub_iff_add_le).mpr h.le

theorem Follows.error (f : Frame p 0 K k) (g : Frame p 0 K l) {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Store p m K κ) ≤ N} {C : Circuit N}
    (hc : Follows f g t A R e C) (hm : t*K ≤ m)
    (v w : DataState p k l) (x : ℕ → Vec p k l κ) :
    ‖defect C e (encode f g m (vacuum κ v)) (encode f g m (vacuum κ w))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t + ‖vacuum κ w - x t‖ := by
  obtain ⟨ht,hx⟩ := hc v x
  have h₁ : ‖defect C e (encode f g m (vacuum κ v)) (encode f g m (project (t*K) (x t)))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans ht))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  have h₂ : ‖encode f g m (vacuum κ w) - encode f g m (project (t*K) (x t))‖ ≤ ‖vacuum κ w - x t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projected_square f g (x t) w hm)
  unfold defect
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad e (encode f g m (project (t*K) (x t)))) _).trans
    (add_le_add h₁ ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact h₂

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Path
section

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
    (m κ : ℕ) : (basisGate m κ U).length ≤ 22*K*(p+1) := by
  rw [basisGate,beside_length]
  apply hu.trans
  exact Nat.mul_le_mul_left _ (by split <;> omega)

theorem path (hs : K < 2^p) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B (2*u) τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (v : ℕ → BitVec (τ+2)) (ht : t*K ≤ m) :
    ∃ N, ∃ e : width (Store p m K (2*u)) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (t*(m*q)) (t*stepCost p m K B u τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Follows f g t (fun i => logicalStep hK hm h U P dual (y i) (v i) f g)
          (fun i => wordGate p k l (y i)) e C := by
  induction t with
  | zero =>
    refine ⟨_,_,[],?_,fun f g => follows_base f g m _ _⟩
    rw [zero_mul,zero_mul]
    exact ⟨0,le_rfl,.plain []⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨N,e,C,hn,hi⟩ := ih ((Nat.le_add_right _ _).trans ht)
    obtain ⟨J,j,D,hd,he⟩ := stage_all p hK hm h U hu hp dual (y t) (v t)
    obtain ⟨G,hG,hg⟩ := change_all hs dual (y t)
    let W := basisGate m (2*u) G
    let Q := rotated j W D
    have hW := OriginalAlphabet.VacuumGrid.serial_bound C Q e j
    refine ⟨_,e.trans (le_max_left N J),
      PulseGrid.extendCircuit (le_max_left N J) C ++ PulseGrid.extendCircuit (le_max_right N J) Q,?_,?_⟩
    · have hQ := PulseSparseRotate.Counted.conjugate j W hd
      have hq := hQ.mono (Nat.add_le_add (Nat.mul_le_mul_left 2 (basis_price hG m (2*u))) le_rfl)
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (Visit.extend hn _).join (Visit.extend hq _)
    intro k l f g w x
    let X := fun i => logicalStep hK hm h U P dual (y i) (v i) f g
    let R := fun i => wordGate p k l (y i)
    obtain ⟨ht₀,hX⟩ := hi f g w x
    obtain ⟨ha,hb,hD⟩ := he f g
    have ha' : accumulated X R w x (t+1) = accumulated X R w x t +
        gap (X t) (words (R t) (x t)) (words (R t) (x (t+1))) := by
      rw [accumulated,accumulated,sum_range_succ,add_assoc]
    change tail _ _ ≤ accumulated X R w x (t+1) ∧ _ ≤ _ * (accumulated X R w x (t+1)^2 - _)
    rw [Nat.succ_mul t K,ha',Nat.cast_succ t]
    have hq := word_charge f g hD ha hb ht G (y t) hg (x t) (x (t+1))
    obtain ⟨ht',hX'⟩ := budget_step (by positivity : 0 ≤ (t+1:ℝ)) (norm_nonneg _)
      (Real.sqrt_nonneg _) ht₀ hX hq
    exact ⟨ht',(pow_le_pow_left₀ (norm_nonneg _) (hW _ _ _) 2).trans hX'⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Boundary
section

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
    encode f g m (vacuum κ v) = ∑ i, v i • ket (code (initial m κ (paired f g i))) := by
  rw [encode,Fintype.sum_prod_type,Finset.sum_eq_single 0]
  · simp [vacuum,initial,compress]
  · intro i _ hi
    simp [vacuum,hi]
  · simp

theorem initial_matches (f : Frame p 0 K k) (g : Frame p 0 K l) (m κ : ℕ) (v : DataState p k l) :
    Matches (fun i => i) (initial m κ) (raw f g v) (encode f g m (vacuum κ v)) :=
  ⟨PulseSparseBridge.Words p k l,inferInstance,paired f g,fun i => v i,rfl,vacuum_code f g m κ v⟩

def boundary (p m K κ : ℕ) :=
  192*(2+0+0)+3*(width (Pair p 0 K)+width (Store p m K κ))

theorem vacuum_setup (p m K κ : ℕ) :
    Reach (fun i : Pair p 0 K => ket (code i))
      (fun i => ket (code (initial m κ i))) (boundary p m K κ) := by
  let input := fun i : Pair p 0 K => i
  let init := initial (p:=p) (K:=K) m κ
  let zero : Modes p (4*κ) := 0
  have hf : From input init (2+0) :=
    (PulseSparse.constant input (rows m zero (support zero))).pair (From.self input)
  have hb : From init input 0 := (From.self init).snd
  exact Reach.of_from hf hb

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
            ‖vacuum (2*u) w - x t‖ := by
  intro hm
  obtain ⟨J,e,C,hc,he⟩ := path (t:=t) hs hK hm h U hU hp dual y s le_rfl
  obtain ⟨N',j,W,hw,he'⟩ := PulseSparsePlace.Counted.finish (vacuum_setup p (t*K) K (2*u)) e C hc
  refine ⟨N',j,W,hw,?_⟩
  intro k l c r f g v w x
  rw [he' _ _ _ _ (initial_matches c r _ _ v) (initial_matches c r _ _ w)]
  simpa only [accumulated,logicalStep,stage_gap,digitalError] using
    Follows.error c r (he c r) le_rfl v w x

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Fee
section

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
    width (Store p m K κ) = m*(p+1+4*κ) + 2*(K+K*(p+1)) := by
  change width (PulseSparse.Table p (4*κ) m) +
    (width (Initial p 0 K) + width (Initial p 0 K)) = _
  rw [width_function,Fintype.card_fin,width_product,SortedJoin.width_word,SortedJoin.width_word,
    initial_width,mul_one,add_zero,two_mul]

theorem register_width (p m K B κ τ : ℕ) :
    width (Register p m K B κ τ) =
      (m+(τ+6+(1+m*(p+1)))+m*(τ+6+4*κ)) + (2*(K+K*(p+1))+outputWidth (p+1) 0 K m B) := by
  change (width (Flags (Context p m τ) m) + width (Fin m → Signals 1 κ τ)) +
    ((width (Initial p 0 K)+width (Initial p 0 K))+width (Layout (p+1) 0 K m B)) = _
  rw [context_width,width_function,Fintype.card_fin,signal_width,
    initial_width,mul_one,add_zero,two_mul,output_width]

theorem price_diff (p m K B κ τ : ℕ) :
    fee p m K B κ τ ≤ 20*(PulseSparsePlace.price K p m K K B κ τ +
      PulseRoute.price (p+1) 0 K m B + setupPrice p m K K κ τ) := by
  unfold fee
  change width (Store p m K κ)+_+_ + (192*_+3*(_+width (Store p m K κ)+_)) ≤ _
  rw [store_width,head_width,register_width,PulseSparsePlace.price,PulseSparsePlace.pack_formula,
    PulseRoute.sparsePrice,setupPrice,PulseSparseBridge.raw_width,PulseSparseBridge.basis_width]
  unfold gatheringCost restoreCost access laneCost preCost postCost PulseSparse.markedPrice
    PulseSparse.accessPrice PulseSparse.queryCost PulseSparse.rawWidth PulseRoute.extra
    PulseRoute.slotCost PulseRoute.price
  rw [letter_width,letter_width]
  ring_nf
  omega

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Schedule
section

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
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by
  intro hm
  obtain ⟨J,e,C,hc,he⟩ := circuit hs hK ht h U hU hp dual y s
  refine ⟨J,e,C,hc,?_⟩
  intro k l c r f g I d v w x z a b α δ γ β ha hb hα hδ hγ hβ
  let costs := fun j i q => drift p k l (2*u) (y j) (x j i q) +
    comparison p K f g U U dual (y j) (s j) (x j i q) (z j i q) +
    ‖wave (2*u) p k l (y j) (z j i q) - wave (2*u) p k l (y j) (x (j+1) i q)‖ +
    drift p k l (2*u) (y j) (x (j+1) i q)
  have hcost := sum_charges t costs (fun j => α j + δ j + γ j + β j)
    (fun j hj => coherent_add (coherent_add (coherent_add (hα j hj) (hδ j hj))
      (as_norm (hγ j hj))) (hβ j hj))
  refine dominate (coherent_add (scale (coherent_add (as_norm ha) hcost)
    (Real.sqrt_nonneg (↑t + 1))) (as_norm hb)) ?_
  intro i q
  refine (he c r (v i q) (w i q) (fun j => PulseSparseSample.sample P k l p false (x j i q))).trans ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.sqrt_nonneg _)) le_rfl
  exact sum_le_sum fun j _ => local_error (by omega) K f g U U P dual (y j) (s j)
    (x j i q) (z j i q) (x (j+1) i q)

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Rate
section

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
      2*(K*routeRate p (Nat.clog 2 K) t T κ τ) := by
  have hn := total_size p t T (le_refl K)
  rw [Moments.slots,if_neg hs.not_ge,PulseRoute.cap,Moments.sparse_group_size hs.le,mul_one] at hn
  have he := price_bound (p+1) 0 K (Nat.mul_pos ht hK) (by positivity) hn
  have hm := (address_mass p 0 _).trans (Nat.mul_le_mul_left 2 (mass_poly K p t T p 0 le_rfl))
  refine (he.trans (Nat.mul_le_mul_left _ hm)).trans ?_
  rw [Nat.mul_left_comm 600000 2,Nat.mul_left_comm 600000 K]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold routeRate PulseRoute.rate
  omega

theorem fee_bound (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hT : 0 < T)
    (κ τ : ℕ) :
    fee p (t*K) K ((2*T)^2) κ τ ≤
      60*(K*routeRate p (Nat.clog 2 K) t T κ τ + K*setupRate p t κ τ) := by
  apply (price_diff _ _ _ _ _ _).trans
  have h₁ := PulseSparsePlace.price_bound hs hK ht le_rfl le_rfl hT κ τ
  have h₂ := bank_bound hs hK ht hT κ τ
  have h₃ := PulseSparseBridge.setup_bound hK le_rfl le_rfl p t κ τ
  omega

theorem boundary_bound (hK : 0 < K) (p t κ : ℕ) :
    boundary p (t*K) K κ ≤ 2*(K*PulseSparseBridge.boundaryRate p t κ) := by
  have h : PulseSparseBridge.boundary p (t*K) K K κ ≤ K*PulseSparseBridge.boundaryRate p t κ :=
    PulseSparseBridge.boundary_bound hK le_rfl le_rfl p t κ
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [boundary,store_width,PulseSparseBridge.boundary,PulseSparseBridge.basis_width]
  change _+3*((width (Initial p 0 K)+width (Initial p 0 K))+_) ≤
    2*(_+3*((width (Source p 0 K)+width (Source p 0 K))+_))
  rw [initial_width,source_width]
  ring_nf
  omega

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Trace
section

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
          (raw f₀ g₀ (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by
  intro hm
  subst u
  have hc := (clock_bounds hL ha hA).1
  obtain ⟨P,hp⟩ := gaussian hc
  have ht' : 0 < T := by rw [hT]; exact pow_pos (by omega) _
  obtain ⟨J,e,Q,hq,hv⟩ := assemble.{ι} hs hK ht₀ h U hU hp dual y s (by omega)
  refine ⟨J,e,Q,hq,?_⟩
  intro k l f₀ g₀ f g I dist x w δ η hd hx hw hδ hη
  have hk := f₀.le
  have hl := g₀.le
  let ε := Real.exp (-(A*L))
  let v := atStep dual dist x y time
  let z := fun j i b => grouped p k l L c dual (y j) (time j) (v j i b)
  have hs' := prep_clock hL ha hA hD hg hr
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have dr (j : ℕ) (hj : j ≤ t) (q : PulseChoice) :=
    prefix_drift (h:=j) hg hr dual dist x y time hL ha hD (hj.trans hh) hk' hl' hx
      (fun i hi => ht i (hi.trans_le hj)) q hA
  have hc' := hv f₀ g₀ (fun i b => rotatedData dual dist (x i) b)
    (fun i b => rotatedData dual dist (w i) b) v z ε (ε+η)
    (fun _ => ε) δ (fun _ => 2*ε) (fun _ => ε)
    (start_error hp dual dist x y time hx hs')
    (end_error hp dual dist w y time hw hs' (v t) hη)
    (fun j hj => dr j hj.le (y j)) hδ
    (fun j hj => prefix_guard (h:=j) (2*clockDepth a A L c) hg hr dual dist x y time hL ha hD
      (hj.le.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj)) hlg hC hd he)
    (fun j hj => dr (j+1) hj (y j))
  have e' (j : ℕ) : ε + δ j + 2*ε + ε = 4*ε + δ j := by ring
  simp only [e'] at hc'
  exact hc'

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Norm
section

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
    split (front p (rawBits k l j)) (input data v) t = data (v t) := by
  simpa only [ReachPad_self] using split_input data v (le_refl _) t

theorem data_isometry (v : State k l j d) : ‖data v‖ = ‖v‖ := by
  rw [data,raw,LinearIsometry.norm_map]
  rfl

theorem packed_norm (v : Bits p → State k l j d) :
    ‖input data v‖^2 = ∑ t, ‖v t‖^2 := by
  rw [← (split (front p (rawBits k l j))).norm_map,PiLp.norm_sq_eq_of_L2]
  simp only [split_time,data_isometry]

theorem packed_smul (c : ℂ) (v : Bits p → State k l j d) :
    input data (fun t => c • v t) = c • input data v := by
  apply (split (front p (rawBits k l j))).injective
  apply PiLp.ext
  intro i
  rw [split_time,map_smul,PiLp.smul_apply,split_time]
  exact map_smul (wordRegister (Words k l j)) c (v i).val

def evolved (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) :=
  fun t => evolution k l j d dual (x t) (v t)

theorem evolved_norm (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) :
    ‖input data (evolved dual x v)‖ = ‖input data v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [packed_norm,packed_norm]
  simp only [evolved,evolution_norm]

theorem evolved_smul (dual : Bool) (x : Bits p → ℝ) (v : Bits p → State k l j d) (c : ℂ) :
    input data (evolved dual x (fun i => c • v i)) = c • input data (evolved dual x v) := by
  rw [← packed_smul]
  apply congrArg (input data)
  funext i
  exact map_smul (evolution k l j d dual (x i)) c (v i)

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Flex Charge
section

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
      120*(K*PulseSparseSample.allPrice p K t T u τ a a) := by
  have h₁ := boundary_bound hK p t (2*u)
  have h₂ := Nat.mul_le_mul_left t (fee_bound hs hK ht hT (2*u) τ)
  unfold allCost stepCost pulseCost PulseSparseSample.allPrice
    PulseSparseSample.stepPrice PulseSparseRotate.perStep PulseSparseBridge.overhead
    PulseSparsePlace.rate
  rw [max_self]
  ring_nf at h₁ h₂ ⊢
  omega

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Once
section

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
          (raw f₀ g₀ (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by
  intro hm
  subst t
  let t := (PaddedPhysical.schedule L dual y).length
  have hh : t ≤ cap L countPower := (schedule_budget hL dual y).1
  obtain ⟨J,e,Q,hq,hv⟩ := Flex.trace.{ι} hs hK ht₀ hg hr hL ha hD hlg hC
    (quality_pos hA ha) he hu hT hh dual (traceLabels L dual y) (traceTimes L dual y σ)
    (fun i _ => traceTimes_bound hL hσ dual y i) h U hU s
  refine ⟨J,e,Q,hq,?_⟩
  intro k l f₀ g₀ f g I dist x hd hx hn hδ
  have hk := f₀.le
  have hl := g₀.le
  let w := fun i => orbit dual y (x i) (σ^4)
  have hw : HasSum (fun i => ‖w i‖^2) 1 := by simpa only [w,orbit_norm] using hn
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have hη := orbit_reference (k:=k) (l:=l) (A:=A) (2*u) false hg hr dual dist x hx hn
    hL ha hlg hD hC hd hk' hl' y σ hσ
  let δ := fun _ : ℕ => (2:ℝ)^p * Real.exp (-(quality A a countPower*L))
  have h₁ := hv f₀ g₀ dist x w δ (Real.exp (-A*L)) hd hn hw hδ hη
  exact ⟨h₁.1,h₁.2.trans (PulseSparseSample.budget hg hr hL ha hD hA he hh (fun _ _ => le_rfl))⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Support
section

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
    g.wires (.inl i) ∈ footprint U :=
  Finset.mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem footprint_bound (U : Circuit n) : (footprint U).card ≤ 2*U.length := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _g ∈ U.toFinset, 2 := by
      apply Finset.sum_le_sum
      intro g _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ,Fintype.card_fin]
      rcases g.arity with h|h <;> omega
    _ ≤ 2*U.length := by
      rw [Finset.sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (List.toFinset_card_le U)

def covers (e : Layout n m a) (U : Circuit n) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j, e (.inl j) = g.wires (.inl i)

def keeps (h : k ≤ n) (e : Layout n (k+m) a) :=
  ∀ i : Fin k, e (.inl (Fin.castAdd m i)) = Fin.castLE h i

theorem directory (h : k ≤ n) (U : Circuit n) :
    ∃ m ≤ 2*U.length, ∃ a, ∃ e : Layout n (k+m) a, keeps h e ∧ covers e U := by
  let S := (footprint U).filter (fun i => k ≤ i.val)
  let t := S.equivFin.symm
  let G : Fin k ⊕ Fin S.card → Fin n := Sum.elim (Fin.castLE h) (fun i => (t i).val)
  have ht (j : Fin S.card) : k ≤ (t j).val.val := (Finset.mem_filter.mp (t j).property).2
  have hd (i : Fin k) (j : Fin S.card) : Fin.castLE h i ≠ (t j).val := by
    intro hf
    have he : i.val = (t j).val.val := congrArg Fin.val hf
    have := ht j
    omega
  have hi : Function.Injective G := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val n) hij))
    · exact (hd i j hij).elim
    · exact (hd j i hij.symm).elim
    · exact congrArg Sum.inr (t.injective (Subtype.ext hij))
  let w : Fin (k+S.card) ↪ Fin n :=
    ⟨G ∘ (flat k S.card).symm,hi.comp (flat k S.card).symm.injective⟩
  obtain ⟨a,e,he⟩ := layout_exists w
  have eq (i : Fin k ⊕ Fin S.card) : e (.inl (flat k S.card i)) = G i := by
    rw [he]
    change G ((flat k S.card).symm _) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨S.card,(Finset.card_filter_le _ _).trans (footprint_bound U),a,e,
    fun i => eq (.inl i),?_⟩
  intro g hg i
  by_cases hc : (g.wires (.inl i)).val < k
  · exact ⟨_,(eq (.inl ⟨_,hc⟩)).trans (Fin.ext rfl)⟩
  · let z : S := ⟨_,Finset.mem_filter.mpr ⟨touched U g hg i,le_of_not_gt hc⟩⟩
    refine ⟨_,(eq (.inr (t.symm z))).trans ?_⟩
    exact congrArg Subtype.val (t.apply_symm_apply z)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Relative
section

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
      (input data (evolved dual x v))‖ ≤ Real.exp (-A*L) := by
  have hn' : ∑ b, ‖v b‖^2 = 1 := by rw [← packed_norm,hn,one_pow]
  have hh := (h Unit (fun _ => x) (fun _ => v) (fun _ => hx) (by
    change HasSum (fun _ : Unit => ∑ b, ‖v b‖^2) 1
    simp only [hn']
    simp)).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hh
  exact hh

theorem relative (h : correct.{0} k l j d L A C dual hw V)
    (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d)
    (hx : encodes L A C x v) :
    ‖defect V (Nat.add_le_add_left hw _) (input data v)
      (input data (evolved dual x v))‖ ≤ Real.exp (-A*L) * ‖input data v‖ := by
  by_cases hz : input data v = 0
  · have hy : input data (evolved dual x v) = 0 :=
      norm_eq_zero.mp (by rw [evolved_norm,hz,norm_zero])
    simp [hz,hy,defect]
  let c := (‖input data v‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖input data v‖⁻¹ := by simp [c]
  have hn : ‖input data (fun i => c • v i)‖ = 1 := by
    rw [packed_smul,norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hs := on_unit h x (fun i => c • v i)
    (fun t ht => hx t (fun e => ht (by change c • v t = 0; rw [e,smul_zero]))) hn
  rw [packed_smul,evolved_smul,defect,map_smul,map_smul,map_smul,← smul_sub,
    norm_smul,hc,inv_mul_le_iff₀ (norm_pos_iff.mpr hz),mul_comm] at hs
  exact hs

theorem relative_inverse (h : correct.{0} k l j d L A C dual hw V)
    (x : Slice L A C → ℝ) (v : Slice L A C → State k l j d)
    (hx : encodes L A C x v) :
    ‖defect (dagger V) (Nat.add_le_add_left hw _) (input data (evolved dual x v))
      (input data v)‖ ≤ Real.exp (-A*L) * ‖input data (evolved dual x v)‖ := by
  rw [evolved_norm,defect,run_dagger,← (run V).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact relative h x v hx

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Flex Repeat
section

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
    Flex.finiteTrajectory.{ι} Z d₀ q₀ hg hr A C bound dual y := by
  obtain ⟨J,e,Q,hq,hv⟩ := h
  exact ⟨J,e,Q,hq.mono hb,hv⟩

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
      (repetitions L (A+1) a * (allCost p t K ((2*T)^2) u τ b₁)) dual y := by
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hσ : |σ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  obtain ⟨J,e,Q,hq,hv⟩ := Flex.once.{ι} hs hK ht₀ hg hr hL ha hD hlg hC
    (show 0 < (A+1)+1 by linarith) he hu hT dual y ht σ hσ h U hU s
  refine ⟨J,e,repetition Q n,?_,?_⟩
  · exact PulseSlot.Visit.repeat_count hq n
  intro k l c f I dist x hd hx hn Y
  have h₁ (w : I → States k l (2^p) 1) (hw : ∀ i, SetZero (w i))
      (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect Q e (seedPair c f dual dist (w i) z)
        (seedPair c f dual dist (orbit dual y (w i) (σ^4)) z)) (2*Real.exp (-((A+1)+1)*L)) := by
    exact hv c f dist w hd hw hn' (href c f dist w hd hn')
  have h₂ := Variable.iterate (g:=2^p) (r:=1) (k:=k) (l:=l) dual (seedPair c f dual dist) Q e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hsub)⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Trim
section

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
    ∃ p, Connection e g p := by
  choose w hw using hc
  have hi : Function.Injective w := by
    intro i j h
    exact Sum.inl.inj (g.wires.injective ((hw i).symm.trans (by rw [h,hw])))
  obtain ⟨b,f,hf⟩ := layout_exists ⟨w,hi⟩
  exact ⟨_,.wire g.arity g.wires f g.U fun i => by rw [hf]; exact hw i⟩

def Wiring (e : Layout n m a) (U : Circuit n) (P : Circuit m) :=
  List.Forall₂ (Connection e) U P

theorem trim (hc : covers e U) : ∃ P, Wiring e U P := by
  induction U with
  | nil => exact ⟨[],.nil⟩
  | cons g U ih =>
    obtain ⟨p,hp⟩ := connect g (hc g List.mem_cons_self)
    obtain ⟨P,hP⟩ := ih fun t ht => hc t (List.mem_cons_of_mem _ ht)
    exact ⟨p::P,.cons hp hP⟩

theorem Wiring.size (hw : Wiring e U P) : U.length = P.length :=
  List.Forall₂.length_eq hw

theorem Wiring.append (hu : Wiring e U P) (hv : Wiring e V Q) :
    Wiring e (U++V) (P++Q) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h ih

theorem Wiring.reverse (h : Wiring e U P) : Wiring e (dagger U) (dagger P) := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih =>
    simp only [dagger,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    apply Wiring.append ih
    cases hc with
    | wire h f g A hw => exact .cons (.wire h f g A.symm hw) .nil

theorem Wiring.run_eq (h : Wiring e U P) : run U = run (place e P) := by
  induction h with
  | nil => rfl
  | @cons g p _ _ hc _ ih =>
    have he : g.act = (placeGate e p).act := by
      cases hc with
      | wire ha f t A ht =>
        exact (extend_eq_of_active (e:=nest e t) (f:=f) ht A).symm
    simp only [run,place,List.map_cons] at *
    rw [he,ih]

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Invoice
section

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
    squares (List.replicate n b) ≤ w := by
  rw [parts_weight]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact (Nat.mul_le_mul_right (b^2) hp).trans hs

theorem size_count {b : ℕ} {w : ℝ} (n : ℕ) (hb : (b:ℝ) ≤ w) :
    ∀ a ∈ List.replicate n b, (a:ℝ) ≤ w := by
  intro a ha
  exact (List.mem_replicate.mp ha).2.symm ▸ hb

theorem error_count {n m : ℕ} (b : ℕ) {δ ε : ℝ} (hp : n ≤ m) (hd : 0 ≤ δ)
    (he : m*δ ≤ ε) : (List.replicate n b).length * δ ≤ ε := by
  rw [List.length_replicate]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hd).trans he

theorem audit (hL : 240 ≤ L) (H : installed.{0} T K k l j L D A C dual) :
    auditable T K k l j L D A C dual := by
  obtain ⟨M,hw,V,hv,⟨u,hu,ht⟩,hs,hb,he⟩ := H
  have hp := length_le hL K D A C dual
  have ht' := both_paid (interactionBlock K L D) ht
  have a := weight_count hp hs
  have b := size_count (calls K L D A C dual).length hb
  have c := error_count (interactionBlock K L D) hp (Real.exp_pos _).le he
  unfold auditable transcript
  exact ⟨a,b,c,M,hw,V,u,hu,ht'.1,ht'.2,fun x v hx =>
    ⟨relative hv x v hx,relative_inverse hv x v hx⟩⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Rows
section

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
    Flex.finiteTrajectory.{ι} Z 2 (Visit.Sparse.slots K L a A) hg hr A C (rowCost K p L u a A) dual y := by
  let t := (PaddedPhysical.schedule L dual y).length
  let T := L^degree countPower
  let b := HaarTail.capacity 1 L countPower
  have hL := H.1
  have hh : t ≤ HaarFinalParam.cap L countPower := (schedule_budget hL dual y).1
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  let ρ := PaddedTime.scale y (repetitions L (A+1) a)
  have hρ : |ρ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ :=
    ((PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))).2 y hy).1
  let time := traceTimes L dual y ρ
  have ht : ∀ j, |time j| ≤ duration L countPower := traceTimes_bound hL hρ dual y
  have he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  have h₁ := capacity_room 1 hL countPower
  have h₂ := capacity_two (r:=1) hL countPower
  obtain ⟨M,f,U,hU,hf,hf'⟩ := Visit.Sparse.sparse_port K t h₁ h₂ hw W₀ hc
  have ht₀ : 0 < t := by
    unfold t
    rw [OriginalAlphabet.PulseAddress.count]
    exact OriginalAlphabet.PulseAddress.Bank.total_pos (by omega)
  unfold Visit.Sparse.slots rowCost
  dsimp only
  rw [← OriginalAlphabet.PulseAddress.count L dual y]
  refine Flex.finite_trajectory.{ι} (T:=T) (t:=t) (τ:=u)
    hs hK ht₀ hg hr hL ha hD H.2.1 hC hA he hu rfl dual y rfl hD₁ hy H.2.2.2.2
    f U hU (fun j => clockWord u (sample j)) ?_
  intro k l c₁ c₂ I dist x hd hx j hj
  have hk := c₁.le
  have hl := c₂.le
  have hm : K ≤ t*K := Nat.le_mul_of_pos_left K ht₀
  have hk' := (shared hK hm hk).symm
  have hl' := (shared hK hm hl).symm
  obtain ⟨hk₁,hk₂⟩ := port_eq hk' h₁ h₂ hw W₀ f U hf hf'
  obtain ⟨hl₁,hl₂⟩ := port_eq hl' h₁ h₂ hw W₀ f U hf hf'
  exact Playback.sparse_reference (k:=k) (l:=l) (m:=referenceSize K (t*K))
    (b:=b) (κ:=2*u) (τ:=u) (p:=p) (h:=j)
    (size_pos _ _) hk hl hg hr h₁ h₂ hw W₀ ha₀ (row_bound hk' f) (row_bound hl' f)
    U U hk₁ hk₂ hl₁ hl₂ dual dist x (traceLabels L dual y) time hd (hj.le.trans hh)
    (by omega) (by omega) hx (fun i _ => ht i) (sample j) (hsample j hj)

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Visit Trim Pad
section

/-! Recover the original auxiliary state by putting zero spectators back. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control NandCompiler ShuffleLift PulseCompact
variable {n m k a : ℕ} {e : Layout n (k+m) a} {h : k ≤ n}
variable {U : Circuit n} {P : Circuit (k+m)}

theorem kept_idle (he : keeps h e) {z : Fin (k+m) ⊕ Fin a}
    (hz : ∀ i : Fin k, z ≠ .inl (Fin.castAdd m i)) : ¬(e z).val < k := by
  intro hc
  let i : Fin k := ⟨_,hc⟩
  exact hz i (e.injective ((show e z = Fin.castLE h i by rfl).trans (he i).symm))

theorem trim_ket (he : keeps h e) (x : Bits k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) (ket x)) = ReachPad h (ket x) := by
  rw [ReachPad_ket,ReachPad_ket,slot_ket]
  congr 1
  funext i
  obtain ⟨z,rfl⟩ := e.surjective i
  cases z with
  | inr j =>
    rw [pack_right,dif_neg (kept_idle he fun i => Sum.inr_ne_inl)]
    rfl
  | inl j =>
    rw [pack_left]
    by_cases hj : j.val < k
    · let t : Fin k := ⟨_,hj⟩
      have ht : j = Fin.castAdd m t := rfl
      rw [ht,he t,dif_pos (show (Fin.castAdd m t).val < k from t.isLt),
        dif_pos (show (Fin.castLE h t).val < k from t.isLt)]
      rfl
    · rw [dif_neg hj,dif_neg (kept_idle he (by
        intro i hi
        apply hj
        rw [Sum.inl.inj hi]
        exact i.isLt))]

theorem trim_pad (he : keeps h e) (x : Space k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) x) = ReachPad h x := by
  rw [← expand x]
  simp only [map_sum,map_smul,trim_ket he]

theorem Wiring.defect_norm (hp : Wiring e U P) (he : keeps h e) (x y : Space k) :
    ‖run P (clean k m x) - clean k m y‖ = ‖defect U h x y‖ := by
  rw [← (slot e (zeros a)).norm_map,map_sub,← slot_run,← hp.run_eq,
    ← ReachPad_add,trim_pad he,trim_pad he]
  rfl

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Trim Bill
section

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
    Priced (reduced lib) R := by
  rintro m b P ⟨n,a,e,U,hu,hp⟩
  rw [← hp.size]
  exact h n b U hu

theorem trim_both (b : ℕ) (ht : Tiles T d U k u) (hc : covers e U) :
    let lib := reduced (parts T b d)
    let l := List.replicate k b
    ∃ P, Wiring e U P ∧ Billed lib P u l ∧ Billed lib (dagger P) u l := by
  induction ht generalizing m a with
  | plain V =>
    obtain ⟨P,hp⟩ := trim hc
    refine ⟨P,hp,?_,?_⟩
    · rw [hp.size]; exact .gates _
    · rw [hp.size,← dagger_cost P]; exact .gates _
  | one hb =>
    obtain ⟨P,hp⟩ := trim hc
    exact ⟨P,hp,.call ⟨_,_,e,_,⟨rfl,.inl hb⟩,hp⟩,
      .call ⟨_,_,e,_,⟨rfl,.inr (block_dagger hb)⟩,hp.reverse⟩⟩
  | @append k q u v V W _ _ hi hj =>
    obtain ⟨P,hp,h₁,h₂⟩ := hi (e:=e) (fun g hg => hc g (List.mem_append_left _ hg))
    obtain ⟨Q,hq,h₃,h₄⟩ := hj (e:=e) (fun g hg => hc g (List.mem_append_right _ hg))
    refine ⟨P++Q,hp.append hq,?_,?_⟩
    · rw [List.replicate_add]
      exact .seq h₁ h₃
    · have hd : dagger (P++Q) = dagger Q ++ dagger P := by
        rw [dagger,List.reverse_append,List.map_append]; rfl
      rw [hd,Nat.add_comm u v,Nat.add_comm k q,List.replicate_add]
      exact .seq h₄ h₂

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Restrict Receipt
section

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
    fitsInvoice K L D A C dual := by
  obtain ⟨h₁,h₂,h₃,_⟩ := Visit.audit hL he
  exact ⟨h₁,h₂,h₃⟩

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Visit Trim Run
section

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
        ‖run (dagger P) (clean k m y)-clean k m x‖ = ‖defect (dagger U) h y x‖ := by
  obtain ⟨m,hm,a,e,he,hc⟩ := directory h U
  obtain ⟨P,hp,hf,hr⟩ := trim_both b ht hc
  exact ⟨m,hm.trans (Nat.mul_le_mul_left 2 (total_price ht)),P,hp.size.symm,hf,hr,
    fun x y => ⟨hp.defect_norm he x y,hp.reverse.defect_norm he y x⟩⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Workspace
section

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
    bounded T K k l j L D A C dual := by
  obtain ⟨M,hw,V,hv,⟨u,hu,ht⟩,hs,hb,he⟩ := H
  have hp := length_le hL K D A C dual
  have ha := weight_count hp hs
  have hc := size_count (calls K L D A C dual).length hb
  obtain ⟨m,hm,P,hp',hf,hr,hd⟩ := compress
    (Nat.add_le_add_left hw (timePrecision L A C+2)) (interactionBlock K L D) ht
  refine ⟨ha,hc,m,hm.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hu _)),P,u,hu,
    ?_,hf,hr,?_⟩
  · erw [hp',transcript,List.length_replicate]
    exact total_price ht
  · rintro y z ⟨x,v,hx,rfl,rfl⟩
    erw [(hd _ _).1,(hd _ _).2]
    exact ⟨relative hv x v hx,relative_inverse hv x v hx⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign
section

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
    Signed.weights p i = weight p (index p i) := by
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left j => rw [Signed.weights,index,Fin.append_left,Fin.append_left,weight,Fin.append_left]
  | right j =>
    rw [Signed.weights,index,Fin.append_right,Fin.append_right,weight,
      show Fin.last (p+1) = Fin.natAdd (p+1) (0 : Fin 1) by rfl,Fin.append_right]

theorem read_signed (a : Fin q → Fin p) (V : Fin q → Circuit m)
    (h : ∀ i, budget T d (V i) r B) (is : List (Fin q)) :
    ∃ C : Circuit (p+m), budget T (d+1) C (is.length*r) (is.length*(22*B)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V (t ∘ a) is) (split (front p m) ψ t) := by
  induction is with
  | nil => simp only [List.length_nil,zero_mul]; exact ⟨[],⟨0,Nat.zero_le _,.plain []⟩,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨v,hv,hs⟩ := h i
    obtain ⟨D,_,⟨w,hw,ht⟩,hd⟩ := digit (a i) hs
    have hD : budget T (d+1) D r (22*B) :=
      ⟨w,hw.trans (Nat.mul_le_mul_left 22 hv),ht⟩
    refine ⟨D++C,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ (22*B),Nat.add_comm _ r]
      exact hD.join hC
    intro ψ t
    rw [run_append,hc,hd,selected_cons,run_append]
    rfl

theorem signed_count (hL : 240 ≤ L) (hp : coefficient A C ≤ L) :
    ((timePrecision L A C+3:ℕ):ℝ) * Real.exp (-(A+1+1)*L) ≤ Real.exp (-A*L) := by
  let p := timePrecision L A C
  have h : ((p+3:ℕ):ℝ) ≤ ((p+2:ℕ):ℝ)+((p+2:ℕ):ℝ) := by
    exact_mod_cast (by omega : p+3 ≤ (p+2)+(p+2))
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  exact (add_le_add (bits_charge hL hp) (bits_charge hL hp)).trans (rounding_charge hL A)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Apply
section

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
      Signed.query p k l j D dual hw V (Real.exp (-A*L)) := by
  intro p
  let δ := Real.exp (-(A+1+1)*L)
  have hf (i : Fin (p+1+2)) :
      ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit M,
        budget T d V q B ∧ ∀ v : State k l j D,
          ‖defect V hw (data v) (data (evolution k l j D dual (Signed.weights p i) v))‖ ≤ ‖v‖*δ := by
    rw [index_weight]
    obtain ⟨M,hw,V,hV,hv⟩ := h (index p i)
    exact ⟨M,hw,V,hV,arbitrary_norm dual _ V hw hv⟩
  obtain ⟨M,hw,V,hV⟩ := Visit.common_width (Signed.weights p) data
    (fun t v => evolution k l j D dual t v) hf
  obtain ⟨U,hU,hu⟩ := read_signed (Signed.addresses p) V (fun i => (hV i).1)
    (List.finRange (p+1+2))
  rw [List.length_finRange] at hU
  refine ⟨M,hw,U,hU.mono ?_,?_⟩
  · rw [← Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by omega)
  intro u v ψ hv hψ
  have he := selected_error (Signed.weights p) (fun t v => evolution k l j D dual t v)
    (evolution_zero dual) (evolution_add dual) (evolution_norm dual) data hw V
    (Real.exp_pos _).le (fun i => (hV i).2) (u ∘ Signed.addresses p) (List.finRange (p+1+2)) v
  have hat : angle (Signed.weights p) (u ∘ Signed.addresses p) (List.finRange (p+1+2)) =
      Signed.decode p u := (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hat] at he
  rw [hu,hψ]
  have hh := he.trans (mul_le_mul_of_nonneg_left (signed_count hL hp) (norm_nonneg v))
  by_cases hz : v = 0
  · simp only [hz,map_zero] at hh ⊢
    exact hh
  rwa [Signed.decoded u (hv hz)] at hh

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Order
section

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
    Signed.weights _ z.1 = Retained.weight _ (unsign z).1 :=
  ⟨all _ _ _ _ _ _ _,index_weight _ _⟩

theorem sign_once (K L D : ℕ) (A C : ℝ) (dual : Bool) :
    (signedCalls K L D A C dual).Nodup ∧
    (∀ z, z ∈ signedCalls K L D A C dual) :=
  ⟨once _ _ _ _ _ _,all _ _ _ _ _ _⟩

theorem sign_length (K L D : ℕ) (A C : ℝ) (dual : Bool) :
    (signedCalls K L D A C dual).length ≤ 2*(calls K L D A C dual).length := by
  rw [signedCalls,calls,size,size,← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (by omega)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Dense
section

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
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by
  intro p b m
  obtain ⟨hc,ho⟩ := max_le_iff.mp (max_le_iff.mp ht).1
  have hL := (alphabet_ready (max_le_iff.mp ho).1).2.1
  obtain ⟨M,hw,V,hV,hv⟩ := Visit.signed_physical hL dual hc
    (fun i => Visit.original_from_tensor hg hr (by linarith : 0 < A+1+1) ho hD hs hk hl hj hj' dual
      (Retained.weight_bound _ i) (hbank.row (size_eq hg hr) i))
  have hcost := retained_cost hg hr hd hk hl hA ht (hj.trans hj') hD hK 0 0 0 0 0
  have hz : unitBound b L (A+1+1) C 0 0 0 0 0 = 0 := by
    unfold unitBound
    dsimp only
    rw [substitute_price]
    simp
  have hp := hcost.1
  rw [hz,Nat.mul_zero,Nat.add_zero] at hp
  refine ⟨M,hw,V,hv,?_,hcost.2⟩
  rw [signedCalls,size,width,if_pos hd,← hg]
  exact hV.mono (Nat.mul_le_mul_left 2 hp)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Sparse
section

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
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by
  intro a p b m X Q
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  obtain ⟨hc,hR⟩ := max_le_iff.mp ht''
  obtain ⟨hT,he⟩ := max_le_iff.mp ht'
  have hL := (evolution_bounds _ _ _).mp hT
  have hr := (Moments.sparse_group_size hs.le).symm
  have hg := Moments.group_partition K (bits L countPower D)
  rw [← hr,mul_one] at hg
  let n := sparsePrice K L a (A+1+1+1+1+1) 0
  obtain ⟨M,hw,V,hV,hv⟩ := Visit.signed_physical
    (T:=T) (d:=2)
    (q:=earlier L (A+1+1) a dual * Sparse.slots K L a (A+1+1+1+1+1))
    (B:=PulseSparseSample.specificPrice k l L D n a (A+1+1)) hL.1 dual hc (by
      intro i
      refine PulseSparseSample.Counted.specific (price:=n) hg.symm hr hL.1 ha
        (growth_bound hD) he hj hj' dual (Retained.weight_bound _ i) ?_
      intro t ht
      obtain ⟨hy,u,_,_,hsample⟩ := hbank.row (size_eq hg.symm hr) i t ht
      rw [← size_eq hg.symm hr] at hy
      exact Sparse.sparse_from_tensor.{0} hs hK hk hl hg.symm hr ha
        (by linarith : 0 < A+1+1+1+1+1) hL (growth_bound hD) (growth_bound hK')
        (coefficient_lower a) (hj.trans hj') hu dual t hy (bank i.val u) hsample)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=0) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  refine ⟨M,hw,V,hv,?_,hcost.2⟩
  rw [signedCalls,size,Visit.width,if_neg (not_le.mpr hs)]
  have hp := hcost.1
  rw [Nat.ceil_zero,Nat.mul_zero,Nat.add_zero] at hp
  exact hV.mono (Nat.mul_le_mul_left 2 hp)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sign Install
section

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
    signInstalled T K k l j L D A C dual := by
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  unfold signInstalled
  intro p b m
  unfold m allowance controls
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · rw [if_pos h,if_pos h]
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := Visit.dense_signed
      (r:=interactionGroup K L D) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual hsup
    refine ⟨M,hw,V,hv,hv₁.mono ?_,(raise_dense (X:=gatePoly A C) (X':=gatePoly A C)
      (z:=0) (v:=0) (Nat.zero_le _) hv₂ hv₃ hv₄).2⟩
    rw [ordinaryBound,Polynomial.eval_add]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [if_neg (not_le.mpr h),if_neg (not_le.mpr h)]
    have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    rw [hr] at hu
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := Visit.sparse_signed hA hs h hK hD hK' hu hk hl hj hj' dual hsup
    unfold b interactionBlock
    rw [hr]
    refine ⟨M,hw,V,hv,hv₁.mono ?_,(raise_sparse (X:=gatePoly A C) (X':=gatePoly A C)
      (z:=0) (v:=0) (Nat.zero_le _) hv₂ hv₃ hv₄).2⟩
    rw [ordinaryBound,Polynomial.eval_add]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Choose
section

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
        run U (split (front 1 m) ψ t) else split (front 1 m) ψ t := by
  obtain ⟨w,hw,ht⟩ := h
  obtain ⟨C,hc,_,v,hv,hs⟩ := controlled_tiles ht b
  let L := front 1 m
  refine ⟨place (promote L (bitLayout 0)) C,
    ⟨v,hv.trans (Nat.mul_le_mul_left 22 hw),embed_tiles hs _⟩,?_⟩
  intro ψ t
  rw [promote_control L (bitLayout 0) (run U) b C hc,bitLayout_index]

theorem choose_branch {f : Bool → ℕ} {V : Bool → Circuit m}
    (h : ∀ b, budget T d (V b) (f b) u) :
    ∃ C : Circuit (1+m), budget T (d+1) C (f false+f true) (44*u) ∧
      ∀ ψ t, split (front 1 m) (run C ψ) t =
        run (V (t 0)) (split (front 1 m) ψ t) := by
  obtain ⟨A,hA,ha⟩ := (h false).flip false
  obtain ⟨B,hB,hb⟩ := (h true).flip true
  refine ⟨A++B,?_,?_⟩
  · rw [show 44*u = 22*u+22*u by omega]
    exact hA.join hB
  intro ψ t
  rw [run_append,hb,ha]
  cases t 0 <;> simp

def onBranches (spec : Bool → Space k → Space k → Prop)
    (x y : Space (1+k)) : Prop :=
  ∀ b : Bits 1, spec (b 0) (split (front 1 k) x b) (split (front 1 k) y b)

theorem branch_split (h : k ≤ m) (x : Space (1+k)) (t : Bits 1) :
    split (front 1 m) (ReachPad (Nat.add_le_add_left h 1) x) t =
      ReachPad h (split (front 1 k) x t) := by
  have hx : input id (fun t => split (front 1 k) x t) = x := by
    apply (split (front 1 k)).injective
    apply PiLp.ext
    intro i
    simpa only [ReachPad_self,id_eq] using
      split_input id (fun t => split (front 1 k) x t) (le_refl _) i
  have hu := split_input id (fun t => split (front 1 k) x t) h t
  rw [hx] at hu
  exact hu

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Choose Run
section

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
    realizes T (d+1) (f false+f true) (44*u) δ (onBranches spec) := by
  unfold realizes at h
  choose M hw V hV using h
  let N := M false + M true
  have hN (b : Bool) : M b ≤ N := by cases b <;> unfold N <;> omega
  have hk := (hw false).trans (hN false)
  let W (b : Bool) := extendCircuit (hN b) (V b)
  obtain ⟨C,hC,hc⟩ := choose_branch (V:=W) fun b => Visit.extend (hV b).1 (hN b)
  refine ⟨1+N,Nat.add_le_add_left hk _,C,hC,?_⟩
  intro x y hxy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (front 1 N)).norm_map,defect,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    ← (split (front 1 k)).norm_map x,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [PiLp.sub_apply,hc,branch_split,branch_split,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (extend_defect (hw (t 0)) (hN (t 0)) (V (t 0)) _ _).trans_le
    ((hV (t 0)).2 _ _ (hxy t))

theorem backward {h : k ≤ m} (V : Circuit m) (x y : Space k) :
    ‖defect (dagger V) h y x‖ = ‖defect V h x y‖ := by
  rw [defect,defect,run_dagger,← (run V).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Polarity
section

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
    ‖y‖ = ‖x‖ := by
  obtain ⟨v,_,rfl,rfl⟩ := h
  exact evolved_norm _ _ _

theorem timed_error {M : ℕ} {h : rawBits k l j ≤ M} {V : Circuit (2*p+4+M)}
    (hδ : 0 ≤ δ) (hv : Signed.query p k l j D dual h V δ)
    (x y : Space (bitsUsed p k l j)) (ht : timed p k l j D dual x y) :
    ‖defect V (Nat.add_le_add_left h (2*p+4)) x y‖ ≤ δ*‖x‖ := by
  obtain ⟨v,ha,rfl,rfl⟩ := ht
  have H := Retained.coherent data h V v (evolved dual (Signed.duration p) v) hδ
    (fun i ψ hs => hv i (v i) ψ (ha i) hs)
  rw [← packed_norm,Real.sqrt_sq (norm_nonneg _),mul_comm _ δ] at H
  exact H

def slotCount (K L D : ℕ) (A C : ℝ) :=
  (signedCalls K L D A C false).length + (signedCalls K L D A C true).length

def dualSpec (p k l j D : ℕ) := onBranches (timed p k l j D)

theorem branch_norm {m : ℕ} {spec : Bool → Space m → Space m → Prop}
    (hs : ∀ b x y, spec b x y → ‖y‖ = ‖x‖) {x y : Space (1+m)} (h : onBranches spec x y) :
    ‖y‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split (front 1 m)).norm_map y,← (split (front 1 m)).norm_map x,
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun b _ => congrArg (·^2) (hs _ _ _ (h b)))

theorem sign_installed (h : signInstalled T K k l j L D A C dual) :
    realizes T (controls K L D) (signedCalls K L D A C dual).length
      (2*ordinaryBound K L A C) (Real.exp (-A*L)) (timed (timePrecision L A C) k l j D dual) := by
  obtain ⟨M,hw,V,hv,hV,_⟩ := h
  exact ⟨_,_,V,hV,timed_error (Real.exp_pos _).le hv⟩

theorem coherent_sign (h : ∀ b, signInstalled T K k l j L D A C b) :
    realizes T (controls K L D+1) (slotCount K L D A C) (88*ordinaryBound K L A C)
      (Real.exp (-A*L)) (dualSpec (timePrecision L A C) k l j D) := by
  rw [show 88*ordinaryBound K L A C = 44*(2*ordinaryBound K L A C) by omega]
  exact realizes.choose (f:=fun b => (signedCalls K L D A C b).length)
    (Real.exp_pos _).le (fun b => sign_installed (h b))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Dual Bill
section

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
    actualPair (reduced (parts T b d)) spec u (u+q*(22^d*T.length)) (List.replicate q b) δ := by
  obtain ⟨M,hw,V,⟨r,hr,ht⟩,hv⟩ := h
  obtain ⟨m,hm,P,hp,hf,hi,he⟩ := compress hw b ht
  have hle := Nat.add_le_add_right hr (q*(22^d*T.length))
  refine ⟨m,hm.trans (Nat.mul_le_mul_left _ hle),P,r,hr,hp.trans_le ((total_price ht).trans hle),
    hf,hi,?_⟩
  intro x y hxy
  rw [(he x y).1,(he x y).2,backward,hs x y hxy]
  exact ⟨hv x y hxy,hv x y hxy⟩

def dualList (K L D : ℕ) (A C : ℝ) :=
  List.replicate (slotCount K L D A C) (interactionBlock K L D)

def dualSize (K L D : ℕ) (A C : ℝ) (len : ℕ) :=
  88*ordinaryBound K L A C + slotCount K L D A C*(22^(controls K L D+1)*len)

theorem dual_count (hL : 240 ≤ L) (K D : ℕ) (A C : ℝ) :
    slotCount K L D A C ≤ 4*allowance K L D A C := by
  have h (b : Bool) := (sign_length K L D A C b).trans
    (Nat.mul_le_mul_left _ (length_le hL K D A C b))
  have h₁ := h false
  have h₂ := h true
  unfold slotCount
  omega

theorem charge_four {b w n m : ℕ} (h : n ≤ 4*m) (hs : (∑ _ : Fin m, b^2) ≤ w) :
    squares (List.replicate n b) ≤ 4*w := by
  rw [parts_weight]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact (Nat.mul_le_mul_right (b^2) h).trans
    ((Nat.mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ hs))

theorem dual_bill (hL : 240 ≤ L) (h : ∀ b, signInstalled T K k l j L D A C b) :
    let lib := reduced (parts T (interactionBlock K L D) (controls K L D+1))
    let bs := dualList K L D A C
    squares bs ≤ 4*weightLimit K L A C ∧
    (∀ a ∈ bs, (a:ℝ) ≤ alphabetLimit K L D) ∧
    actualPair lib (dualSpec (timePrecision L A C) k l j D)
      (88*ordinaryBound K L A C) (dualSize K L D A C T.length) bs (Real.exp (-A*L)) := by
  obtain ⟨M,hw,V,hv,hV,hs,hb,_⟩ := h false
  exact ⟨charge_four (dual_count hL K D A C) hs,size_count _ hb,
    (coherent_sign h).actual _ fun _ _ hxy => branch_norm (fun _ _ _ ht => timed_eq ht) hxy⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Flex Clean
section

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
      ReachPad (Nat.le_add_left _ (gridBits (2^p) 1 0)) (seedPair c f dual dist x z) :=
  PulseSparseSample.without_grid _

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (dual : Bool) (y : ℝ)
    (hf : Flex.finiteTrajectory.{ι} Z d₀ q₀ hg hr A (designCoefficient a) m dual y) :
    cleanBlock.{ι} Z d₀ q₀ K p 0 (2*designPrice K L D a + m) dual y (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let dist := OriginalAlphabet.RationalPair.library.sampler e hL a
  let _ : NeZero (2^p*1) := chosen_nonzero hg hr
  obtain ⟨J,h,Q,hq,he⟩ := hf
  have hw : Width K p 0 0 ≤ J := by
    change 0 + width (Pair p 0 K) ≤ J
    rw [zero_add]
    exact h
  obtain ⟨n,hn,U,hU,hu⟩ := decoder (κ:=0) (p:=p) (w:=0) (K:=K) e hL a dual hw hq
  refine ⟨n,hn,U,hU,?_⟩
  intro k l c f I X _ _ hx hX Y t
  have h₁ := he c f dist X (OriginalAlphabet.RationalPair.library.sampler_good e hL a) hx hX
  simp only [t,hu]
  simp only [blank_eq,defect,ReachPad_comp]
  exact h₁

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Tensor
section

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
    Flex.finiteTrajectory.{ι} Z 2 (Visit.Sparse.slots K L a A) hg hr A C (fullPrice K p L a A) dual y := by
  obtain ⟨N,hw,U,hu,hwork⟩ := Visit.pick_tensor hg hr ha hA H hD ht
  have hp : 0 < quality ((A+1)+1) a countPower := quality_pos (by linarith) ha
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr H.1 ha H.2.1 hD hC hp H.2.2.1 hw hwork
  exact Flex.sparse_rows.{ι} hs hK hg hr ha hA H hD hC hD₁ rfl hw U hu
    hprog dual y hy sample hsample

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Billing
section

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
    fullPrice K p L a A ≤ 120*(K*(PulseSparseSample.gatePolynomial a A).eval L) := by
  let u := clockDepth a (quality ((A+1)+1) a countPower) L countPower
  let T := L^degree countPower
  let q := repeats L (degree countPower)
  let M := PulseSparseSample.rowPrice K K (total L) (2*T) u q 0
  have hL := H.1
  have ht : total L ≤ HaarFinalParam.cap L countPower := by
    rw [← PulseAddress.count L false 0]
    exact (schedule_budget hL false 0).1
  have ht' : 0 < total L := PulseAddress.Bank.total_pos (by omega)
  have hT : 0 < T := pow_pos (by omega) _
  have h₁ := (PulseSparseSample.charge (P:=0) (m:=M) (n:=M) (u:=u) (T:=T) (q:=q)
    hs (le_refl K) (le_refl K) hg hr ha hA H hD hk ht rfl rfl rfl le_rfl le_rfl).1
  simp only [Nat.ceil_zero,mul_zero,add_zero] at h₁
  have h₂ := Nat.mul_le_mul_left (repetitions L (A+1) a) (all_bound hs hK ht' hT u u M)
  rw [Nat.mul_left_comm _ 120] at h₂
  rw [fullPrice,rowCost,HaarTail.capacity,mul_one]
  exact h₂.trans (Nat.mul_le_mul_left 120 h₁)

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Clocks
section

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
          (fullPrice K p L a A₁) dual y := by
  intro A₀ R
  have h₀ := hA.trans_le (Playback.level_large A a)
  obtain ⟨Q,hQ,hQ',Hq⟩ := Playback.bank A₀ (a+1) (A+1+1+1) a dual
  refine ⟨Q,hQ,hQ',Hq,?_⟩
  have hp : 0 < A₀+1+1+1 := by linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K p D L hg hr hK hK₀ ht hd hD b P A₁
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hL := he.1
  have ht' := H K (2^p) (1) D L hg hr he hD _
    (H' b L (DigitalPulse.capacity_two hL countPower) (by omega))
  obtain ⟨o,T,hT,hs⟩ := choose_tensor ht' hL
  refine ⟨o,T,hT,hs,?_⟩
  intro j y
  have hy := PaddedTime.rescale (Retained.weight_bound _ j) (2^p*1) D
  obtain ⟨sample,hrecord⟩ := Playback.physical_record Hq (Playback.level_exact A a)
    (size_eq hg hr) hL hd 0 0 K j
  exact ⟨⟨sample,hrecord⟩,sparse_from_tensor.{ι} hK hK₀ hg hr ha hp he hD (coefficient_lower a) hd hs
    dual y hy sample (fun i hi => (hrecord i hi).2.2.2.1)⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Measured
section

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
        dual A₀ a := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := generated_sparse.{0} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p D L hg hr hK hK₀ ht hd hD
  obtain ⟨o,T,hT,hs,hj⟩ := H K p D L hg hr hK hK₀ ht hd hD
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hL := ((evolution_bounds _ _ _).mp h₁).1
  have hs₀ : ((2^p*1:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size hL ha hD).2.2
  refine ⟨o,T,hT,hs,fun j => (hj j).1,physical_time hd
    (join_digits.{ι} (w:=0) (p:=p) hd hL (size_eq hg hr) hs₀ dual h₂ ?_)⟩
  intro j z
  obtain ⟨M,e,V,hv,he⟩ := Flex.finite_block.{0} hg hr hL dual z (hj j).2
  refine ⟨M,e,V,hv,?_⟩
  intro k l c f I X hk hl hx hn Y t
  obtain ⟨hsum,herr⟩ := he c f X hk hl hx hn
  exact ⟨hsum,herr.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Invoice
section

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
    (boundPoly z c d).eval L = L^2*(L^z * L^c * (2*L^d) * (2*L^d)^2) := by
  simp only [boundPoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_ofNat]

theorem collect_slots (k n t b : ℕ) :
    n * (t * (t*k*b)) ≤ k*(n*t*t*b) := le_of_eq (by ring)

theorem digit_weight (K : ℕ) (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L) :
    calls (Visit.Sparse.slots K L a (A+1+1+1)) L A a * (HaarTail.capacity 1 L countPower)^2 ≤
      K*(weightsPoly a A).eval L := by
  have hx := (Retained.digits_linear (Nat.le_trans (by decide : 1 ≤ 240) hL) A (a+1)).trans
    (Nat.mul_le_mul_right L hc)
  have ht := PaddedPhysical.schedule_count hL (A+1+1+1+1) a false 0
  rw [PulseAddress.count] at ht
  have hn : PulseAddress.total L ≤ L^countPower := by
    rw [← PulseAddress.count L false 0]
    exact (PaddedPhysical.schedule_budget hL false 0).1
  let b := 2*L^degree countPower
  have h₁ : Visit.Sparse.slots K L a (A+1+1+1) ≤
      K*(L^blockDegree a (A+1+1)*L^countPower*b) := by
    refine le_trans ?_ (Nat.mul_le_mul_left K
      (Nat.mul_le_mul_right b (Nat.mul_le_mul ht hn)))
    unfold Visit.Sparse.slots b
    rw [exact_repeats]
    dsimp only
    exact collect_slots _ _ _ _
  rw [weightsPoly,eval_bound]
  refine count_aux hx h₁ ?_
  rw [mul_assoc]
  simp only [HaarTail.capacity,mul_one,b,le_refl]

def prices (K L D : ℕ) (a A : ℝ) :=
  let v := dimensions K L a A
  squares v ≤ K*(weightsPoly a A).eval L ∧
  (∀ b ∈ v, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L) ∧
  v.length * Real.exp (-callExponent A a (weightsPoly a A)*L) ≤ Real.exp (-A*L)

theorem invoice (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L)
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (hd₁ : 1 ≤ D) :
    prices K L D a A := by
  have hw := digit_weight K hL hc
  have hb : D*HaarTail.capacity 1 L countPower ≤ max D K*PulseSparseSample.alphabetPolynomial.eval L := by
    rw [PulseSparseSample.eval_alphabet,HaarTail.capacity,mul_one]
    exact Nat.mul_le_mul_right _ (le_max_left D K)
  unfold prices dimensions
  simp only [Visit.parts_weight,List.mem_replicate,List.length_replicate]
  refine ⟨hw,?_,call_accuracy _ _ (by omega : 1 ≤ L) hK
    ((by decide : 1 ≤ 2).trans (capacity_two hL countPower)) hw⟩
  intro b he
  rw [he.2]
  exact real_alphabet hd₁ hb

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Bound
section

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
        dual A₀ a := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := measured_blocks.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p D L hg hr hK hK₀ ht hd hD hK'
  obtain ⟨o,T,hT,hs,hj,hc⟩ := H K p D L hg hr hK hK₀ ht hd hD
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hL := ((evolution_bounds _ _ _).mp h₁).1
  refine ⟨o,T,hT,hs,hj,invoice hL h₂ hK' hd,?_⟩
  obtain ⟨M,hw,U,hU,_,hcost,hlen,he⟩ := hc
  obtain ⟨u,hu,tu⟩ := hU
  refine ⟨M,hw,U,⟨u,hu,Visit.both_paid _ tu⟩,?_,hlen,he⟩
  rw [dimensions,List.length_replicate]
  exact hcost

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Ordinary
section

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
    2*(22*(K*u)) + 120*(K*b) ≤ 22*(K*(2*u+120*b)) := by
  ring_nf
  omega

theorem coalesce (n K L v j : ℕ) (P : Polynomial ℕ)
    (hv : v ≤ 22*(K*(19*(L^n*L^3))))
    (hj : j ≤ 120*(K*P.eval L)) :
    2*v+j ≤ 22*(K*(joint n P).eval L) := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 hv) hj).trans ?_
  simp only [joint,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  exact cost_aggregate _ _ _

theorem per_digit (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a (A+1+1+1) L)
    (hc : RationalPair.library.constant ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    digitCost K p L D a A ≤ 22*(K*(costPoly a A).eval L) := by
  have hw := walk_bound (le_refl K) (le_refl K) hK ha hD H.1 hc H.2.1
  have hd := (design_bound K L D a).trans (Nat.mul_le_mul_left 22 hw)
  have hf := full_bound hs hK hg hr ha (by linarith : 0 < A+1+1+1) H hD hk
  exact coalesce (seedPower countPower) K L _ _ (PulseSparseSample.gatePolynomial a (A+1+1+1)) hd hf

def gatePoly (a A : ℝ) := multiplier (costPoly a A)

theorem clock_ordinary (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : Padded.ready a A L)
    (hc : RationalPair.library.constant ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    ordinaryGates K p 0 L (digitCost K p L D a A) A a ≤ K*(gatePoly a A).eval L := by
  obtain ⟨he,hu⟩ := max_le_iff.mp ht
  have hr₀ := (evolution_bounds _ _ _).mp he
  have hL : 1 ≤ L := (by decide : 1 ≤ 240).trans hr₀.1
  have hx : timePrecision L A (a+1) + 2 ≤ L^2 :=
    (Retained.digits_linear hL A (a+1)).trans ((Nat.mul_le_mul_right L hu).trans_eq (sq L).symm)
  have hb := (size_parameters ha (by linarith : 0 < A+1+1+1) hr₀ hD hk).1
  have hlabel := label_bound (K:=K) ((exponents (w:=0) hg hr).2.2.trans_le hb)
  exact clock_aggregate hx hlabel (per_digit hs hK hg hr ha hA hr₀ hc hD hk)

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Algorithm
section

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
      executed.{ι} T K p D L (digitCost K p L D a A₀) dual A₀ a := by
  intro a A₀ R
  have ha : (power countPower:ℝ) ≤ a := le_max_right ..
  have h₀ : 0 < A₀ := hA.trans_le (Playback.level_large A a)
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := sparse_bound.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p D L hg hr ht hd hD hs₀ hk hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hc : Real.exp (C*L) ≤ Real.exp (a*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  obtain ⟨o,T,hT,hs,hj,hp,he⟩ := H K p D L hg hr hs₀ hk h₁ hd (hD.trans hc) (hK.trans hc)
  exact ⟨o,T,hT,hs,hj,hp,clock_ordinary hs₀ hk hg hr ha h₀ h₁ h₂ (hD.trans hc) (hK.trans hc),he⟩

end FourierSchur.PulseSlot.Variable.Flex

end
end
