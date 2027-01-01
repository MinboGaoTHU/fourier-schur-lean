import FourierSchur.PulseCircuits.FlexWidth
import FourierSchur.PulseCircuits.VariableSites
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.CircuitPrimitives.CFourBlocks

-- Pulse Slot Flex Logical
section

/-! Equality with the full logical kernel on a fixed mask summand.
The row program and physical length field are chosen before the masks. -/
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

open PulseSparse (request)
open PulseSparseBridge (rowKernel)

theorem request_compatible (B : ℕ) (z w : Modes p u)
    (f : Frame p 0 K k) (x y : Source p 0 k) :
    Compatible B (asks (f.fill x)) z w x y ↔ Compatible B (request K x) z w x y := by
  unfold Compatible PulseSparseBridge.saved
  simp only [requested f x]

theorem logical {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (e : PulseSparsePlace.rowWidth K m B κ τ ≤ M)
    (e' : PulseSparsePlace.rowWidth k m' B κ τ ≤ M) (U : Circuit M)
    (c : PulseSlot.Header τ) (z w : PulseSparse.Frame p (4*κ) m K)
    (v v' : Initial p 0 K) (f : Frame p 0 K k) (x y : Source p 0 k)
    (hz : blocked z = false) (hx : z.q = asks (f.fill x)) (hy : w.q = asks (f.fill y)) :
    formula e U (wired B c z v (f.fill x)) (wired B c w v' (f.fill y)) =
      if v = v' then rowKernel K e' U c z.x w.x x y else 0 := by
  have ht : mask x = mask y → z.q = w.q :=
    fun hm => hx.trans ((same_asks f x y hm).trans hy.symm)
  unfold formula
  rw [frame_iff B c z w v v' f x y hz ht]
  by_cases he : v = v'
  · rw [if_pos he,and_iff_right he,rowKernel]
    have heq : Compatible B z.q z.x w.x x y ↔ Compatible B (request K x) z.x w.x x y :=
      hx.symm ▸ request_compatible B z.x w.x f x y
    rw [← heq]
    by_cases ha : Compatible B z.q z.x w.x x y
    · have hr := (slots_stable (ht ha.2.1) hz ha.1).2.2.2
      have had : addresses z.q = addresses (request K x) := by
        rw [hx,addresses,addresses,requested]
      rw [if_pos ha,if_pos ha,ordered B c z w v v' f x y hz hr,had]
      exact as_reference hs B c z.x w.x x y _ e e' U
    · rw [if_neg ha,if_neg ha]
  rw [if_neg he,if_neg (fun h => he h.1)]

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Basis
section

/-! Physical basis encoding of the two variable words and their sparse
oscillators. The same map is used at both ends of every pulse. -/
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

abbrev Store (p m K κ : ℕ) := Compressed p (4*κ) m K

def compress (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ)
    (i : Dense p k l κ) : Store p m K κ :=
  (rows m i.1 (support i.1),paired f g i.2)

theorem compress_inj (f : Frame p 0 K k) (g : Frame p 0 K l)
    {i j : Dense p k l κ} (hi : fits m i) (hj : fits m j)
    (he : compress f g m i = compress f g m j) : i = j := by
  have ht := congrArg Prod.fst he
  have hd := congrArg Prod.snd he
  exact PulseSparseBridge.compress_inj hi hj (Prod.ext ht (paired_inj f g hd))

def Represents (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (A : Kernel p k l κ)
    (e : width (Store p m K κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ i j, (support i.1).card + K ≤ m → fits m j →
    PulseSparseBridge.entry e C (compress f g m i) (compress f g m j) = A i j

def direct (f : Frame p 0 K k) (g : Frame p 0 K l) (i : Dense p k l κ)
    (hi : fits m i) : State p (4*κ) m K :=
  ⟨i.1,(f.fill i.2.1,g.fill i.2.2),hi⟩

def reversed (f : Frame p 0 K k) (g : Frame p 0 K l) (i : Dense p k l κ)
    (hi : fits m i) : State p (4*κ) m K :=
  ⟨i.1,(g.fill i.2.2,f.fill i.2.1),hi⟩

theorem no_overflow (i : State p u m K) (hi : (support i.z).card + K ≤ m) :
    blocked (sheet i) = false :=
  decide_eq_false (Nat.not_lt.mpr ((PulseSparse.domain_le _ _).trans hi))

theorem row_bound {m' : ℕ} (hs : widthN (K+m) = widthN (k+m'))
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) :
    PulseSparsePlace.rowWidth k m' B κ τ ≤ M := by
  change width (RowBits (widthN (k+m')) B κ τ) ≤ M
  rw [← hs]
  exact h

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Compiled
section

/-! A single counted physical program per orientation. Both logical
ports use the same reference capacity independently of k and l. -/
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

theorem ordinary_sweep (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K κ) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B κ τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Represents f g m (ordinary p l K (row_bound (shared hK hm f.le).symm h)
          U (PulseSlot.header dual y v)) e C := by
  obtain ⟨N,e,C,hc,he⟩ := compile p h U hu dual false y v
  refine ⟨N,e,C,hc,?_⟩
  intro k l f g i j hi hj
  have hs : fits m i := (Nat.le_add_right _ _).trans hi
  let x := direct f g i hs
  let z := direct f g j hj
  have hf := (shared hK hm f.le).symm
  have hl := logical hf h (row_bound hf h) U (PulseSlot.header dual y v) (sheet x) (sheet z)
    (g.fill i.2.2) (g.fill j.2.2) f i.2.1 j.2.1 (no_overflow x hi) rfl rfl
  simp only [g.inj.eq_iff] at hl
  exact (he x z).trans hl

theorem other_sweep (p : ℕ) (hK : 0 < K) (hm : K ≤ m)
    (h : PulseSparsePlace.rowWidth K m B κ τ ≤ M) (U : Circuit M)
    (hu : budget T d U q a) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    ∃ N, ∃ e : width (Store p m K κ) ≤ N, ∃ C : Circuit N,
      budget T (d+1) C (m*q) (pulseCost p m K B κ τ a) ∧
      ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l),
        Represents f g m (other p k K (row_bound (shared hK hm g.le).symm h)
          U (PulseSlot.header dual y v)) e C := by
  obtain ⟨N,e,C,hc,he⟩ := compile p h U hu dual true y v
  refine ⟨N,e,C,hc,?_⟩
  intro k l f g i j hi hj
  have hs : fits m i := (Nat.le_add_right _ _).trans hi
  let x := reversed f g i hs
  let z := reversed f g j hj
  have hf := (shared hK hm g.le).symm
  have hl := logical hf h (row_bound hf h) U (PulseSlot.header dual y v) (sheet x) (sheet z)
    (f.fill i.2.1) (f.fill j.2.1) g i.2.2 j.2.2 (no_overflow x hi) rfl rfl
  simp only [f.inj.eq_iff] at hl
  exact (he x z).trans hl

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Mass
section

/-! Coherent loss at the moving support cutoff, on each sector of
the same register. The inequality keeps all physical work qubits. -/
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

abbrev HW (p m K κ : ℕ) := Space (width (Store p m K κ))

def encode (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ)
    (x : Vec p k l κ) : HW p m K κ :=
  ∑ i, x i • ket (code (compress f g m i))

variable (f : Frame p 0 K k) (g : Frame p 0 K l)

theorem encode_norm_sq {x : Vec p k l κ} (hx : Small m x) :
    ‖encode f g m x‖^2 = ‖x‖^2 := by
  rw [encode,UniformDigit.pythagoras,EuclideanSpace.norm_sq_eq]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖ket (code (compress f g m i))‖ = 1 from ExactThree.ket_norm _,mul_one]
  · intro i j hij
    by_cases hi : x i = 0
    · simp [hi]
    by_cases hj : x j = 0
    · simp [hj]
    have hne : code (compress f g m i) ≠ code (compress f g m j) :=
      fun he => hij (compress_inj f g (hx i hi) (hx j hj) (Encoding.inj he))
    rw [inner_smul_left,inner_smul_right,show
      ⟪ket (code (compress f g m i)), ket (code (compress f g m j))⟫_ℂ =
        ket (code (compress f g m j)) (code (compress f g m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,hne]

theorem encode_norm {x : Vec p k l κ} (hx : Small m x) : ‖encode f g m x‖ = ‖x‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (encode_norm_sq f g hx)

theorem coherent (hc : Represents f g m A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    coeff e C (encode f g m x) (encode f g m y) = ⟪y,act A x⟫_ℂ := by
  rw [coeff,encode,encode,map_sum,map_sum,map_sum,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  rw [map_smul,inner_smul_left,inner_sum,RCLike.inner_apply']
  apply congrArg ((starRingEnd ℂ) (y j) * ·)
  rw [act_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  rw [map_smul,map_smul,inner_smul_right]
  exact congrArg (x i * ·)
    (hc i j ((Nat.add_le_add_right (hx i hi) K).trans hr) (hy j hj))

theorem error_square (hc : Represents f g m A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode f g m x) (encode f g m y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by
  rw [defect_square,coherent f g hc hx hr hy,encode_norm f g hy,
    encode_norm f g (hx.mono ((Nat.le_add_right r K).trans hr))]

theorem step_charge (hc : Represents f g m A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (x y : Vec p k l κ) :
    ‖defect C e (encode f g m (project r x)) (encode f g m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A x y)^2 := by
  have h := hb.left (project r x) x y
  rw [norm_sub_rev] at h
  have hn : 0 ≤ gap A (project r x) y := Real.sqrt_nonneg _
  refine le_trans ?_ (pow_le_pow_left₀ hn h 2)
  rw [error_square f g hc (project_small _ _) hr ((project_small _ _).mono hr),
    project_inner y (act_small ha (project_small _ _)),hb.square]
  linarith only [decompose (r+K) y]

end FourierSchur.PulseSlot.Variable.Flex

end
end

-- Pulse Slot Flex Word
section

/-! On the sparse branch the width promise holds on every word
slice, even in the projected intermediate oscillator states. -/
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

abbrev Gate (p K : ℕ) := Circuit (width (Pair p 0 K))

def raw (f : Frame p 0 K k) (g : Frame p 0 K l) (x : DataState p k l) :
    Space (width (Pair p 0 K)) := ∑ i, x i • ket (code (paired f g i))

theorem unrestricted (hs : K < 2^p) (f : Frame p 0 K k) (g : Frame p 0 K l)
    (x : DataState p k l) : x ∈ HaarPair.space k l (2*(2^p*1)) (2^p*1) := by
  have hk := f.le
  have hl := g.le
  constructor
  · intro i j hj
    exact (Nat.not_lt.mpr ((RefinementPad.width_le j.1).trans (by omega)) hj).elim
  · intro i j hj
    exact (Nat.not_lt.mpr ((RefinementPad.width_le j.1).trans (by omega)) hj).elim

def Reads (U : Gate p K) (y : PulseChoice) : Prop :=
  ∀ {k l : ℕ} (f : Frame p 0 K k) (g : Frame p 0 K l) (x : DataState p k l),
    run U (raw f g x) = raw f g (action (wordGate p k l y) x)

theorem change_all (hs : K < 2^p) (dual : Bool) (y : PulseChoice) :
    ∃ U : Gate p K, U.length ≤ walshCost K p y ∧ Reads U y := by
  obtain ⟨U,hu,he⟩ := walsh K p 0 dual y
  refine ⟨U,hu,?_⟩
  intro k l f g x
  let v : States k l (2^p) 1 := ⟨x,unrestricted hs f g x⟩
  change run U (raw f g v.val) = raw f g (action (wordGate p k l y) v.val)
  rw [action_route p k l dual y v]
  exact he f g v

def basisGate (m κ : ℕ) (U : Gate p K) : Circuit (width (Store p m K κ)) :=
  beside (width (PulseSparse.Table p (4*κ) m)) U

def attach (m : ℕ) (z : Modes p (4*κ)) : Space (width (Pair p 0 K)) →ₗᵢ[ℂ] HW p m K κ :=
  slot (GridFlagAux.turn (flat (width (PulseSparse.Table p (4*κ) m)) (width (Pair p 0 K))))
    (code (rows m z (support z)))

theorem encoded (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (x : Vec p k l κ) :
    encode f g m x = ∑ z, attach m z (raw f g (slice x z)) := by
  rw [encode,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp only [raw,map_sum,map_smul,attach,slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair]
  rfl

theorem basis_action (f : Frame p 0 K k) (g : Frame p 0 K l) (m : ℕ) (U : Gate p K)
    (y : PulseChoice) (hu : Reads U y) (x : Vec p k l κ) :
    run (basisGate m κ U) (encode f g m x) = encode f g m (words (wordGate p k l y) x) := by
  rw [encoded,encoded,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [basisGate,beside,attach,slot_run,hu f g,words_slice]

theorem word_charge (f : Frame p 0 K k) (g : Frame p 0 K l) (hc : Represents f g m A e C)
    (ha : Growth K A) (hb : Compared A) (hr : r+K ≤ m) (U : Gate p K) (b : PulseChoice)
    (hu : Reads U b) (x y : Vec p k l κ) :
    ‖defect (rotated e (basisGate m κ U) C) e
      (encode f g m (project r x)) (encode f g m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A (words (wordGate p k l b) x) (words (wordGate p k l b) y))^2 := by
  rw [rotated_clean _ _ _ _ _,basis_action f g m U b hu,basis_action f g m U b hu,
    words_project,words_project]
  simpa only [words_tail] using step_charge f g hc ha hb hr
    (words (wordGate p k l b) x) (words (wordGate p k l b) y)

end FourierSchur.PulseSlot.Variable.Flex

end
end
