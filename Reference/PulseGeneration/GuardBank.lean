import Reference.PulseCircuits.PaddedClock
import Reference.SparsePulses.SampleFull
import Reference.AlphabetCircuits.ScheduleCutoff

-- Digital Pulse Edge TM Guard Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A length test with a power of the same controlled tensor list, then the exact inverse comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

abbrev room (k N : ℕ) := flagWidth k + N
theorem fits (k N : ℕ) : registers k + N ≤ room k N := by sorry

def test (k i N : ℕ) : Circuit (room k N) :=
  place (Reach.gapLayout (flag_room k) N) (compareDigit k i)

def bank (k i q : ℕ) (F : Circuit (N+1)) : Circuit (room k N) :=
  around (test k i N) (widen (fits k N) (attach k (copies F q)))

theorem test_run (hk : 0 < k) (i d : Digit k) (v : Space N) :
    run (test k i.val N) (ReachPad (fits k N) (tagged (off d) v)) =
      ReachPad (fits k N) (tagged (mark i d) v) := by sorry

theorem bank_run (hk : 0 < k) (i d : Digit k) (q : ℕ) (hF : Controls C F) (v : Space N) :
    run (bank k i.val q F) (ReachPad (fits k N) (tagged (off d) v)) =
      ReachPad (fits k N) (tagged (off d) (if d < i then run (copies C q) v else v)) := by sorry

theorem test_length (k i N : ℕ) : (test k i N).length = (compareDigit k i).length := by sorry

theorem bank_length (k i q : ℕ) (F : Circuit (N+1)) :
    (bank k i q F).length = (compareDigit k i).length + q*F.length + (compareDigit k i).length := by sorry

theorem bank_cost (k i q : ℕ) (h : F.length ≤ 22*C.length) :
    (bank k i q F).length ≤ price k + 22*(q*C.length) + price k := by sorry

variable {w a t r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

theorem bank_uniform (ha : Fast a) (ht : Fast t) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    Uniform parameters (fun z => room (a z) (w z))
      (fun z => bank (a z) (t z) (r z) (D z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The overflow subspace permits every payload. The accepted subspace uses exactly q copies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

def before (K b : ℕ) (hK : 0 < K) : Digit (K+b^2) := ⟨b^2+1,by omega⟩

def applyPower (K b q : ℕ) (D : Circuit (N+1)) := bank (K+b^2) (b^2+1) q D

theorem port (K b : ℕ) (h : n ≤ N) : registers (K+b^2)+n ≤ room (K+b^2) N := by sorry

theorem port_pad (K b : ℕ) (h : n ≤ N) (d : Digit (K+b^2)) (v : Space n) :
    ReachPad (port K b h) (tagged (off d) v) =
      ReachPad (fits (K+b^2) N) (tagged (off d) (ReachPad h v)) := by sorry

theorem power_action (hK : 0 < K) (b q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : Digit (K+b^2)) (v : Space n) :
    run (applyPower K b q F) (ReachPad (port K b h) (tagged (off d) v)) =
      ReachPad (fits (K+b^2) N) (tagged (off d)
        (if d.val ≤ b^2 then run (copies C q) (ReachPad h v) else ReachPad h v)) := by sorry

theorem power_error (hK : 0 < K) (b q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : Digit (K+b^2)) (v w : Space n) :
    ‖run (applyPower K b q F) (ReachPad (port K b h) (tagged (off d) v)) -
      ReachPad (port K b h) (tagged (off d) w)‖ =
      if d.val ≤ b^2 then ‖run (copies C q) (ReachPad h v) - ReachPad h w‖ else ‖v-w‖ := by sorry

variable {X : Type} {δ : ℝ}

theorem overflow (hK : 0 < K) (q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : X → Digit (b^2)) (v : X → Space n)
    (j : {j : Digit (K+b^2) // b^2 < j.val}) (ψ : Space n) :
    run (applyPower K b q F) (ReachPad (port K b h) (guarded K d v (.inr (j,ψ)))) =
      ReachPad (port K b h) (guarded K d v (.inr (j,ψ))) := by sorry

theorem guarded_error (hK : 0 < K) (q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : X → Digit (b^2)) (v w : X → Space n) (hδ : 0 ≤ δ)
    (hc : ∀ x, ‖run (copies C q) (ReachPad h (v x)) - ReachPad h (w x)‖ ≤ δ) :
    ∀ x, ‖run (applyPower K b q F) (ReachPad (port K b h) (guarded K d v x)) -
      ReachPad (port K b h) (guarded K d w x)‖ ≤ δ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the same tensor list at each power. The accumulated error includes the entire matrix word. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TensorCall (Input InputWidth exactInput exactOutput)
open ShearGatesWords (Block)
open BitCircuit (width)
open scoped ShearGatesPhysical
variable {j u : ℕ} {δ ε P : ℝ}

abbrev widthAt (b j : ℕ) := width (Block b (j+3)) + InputWidth (b^2) b

def Solves (hb : 2 ≤ b) (h : widthAt b j ≤ N) (C : Circuit N) (δ : ℝ) : Prop :=
  ∀ x : Input (b^2) b (j+3) j, ‖run C (ReachPad h (exactInput hb x)) -
    ReachPad h (exactOutput hb x)‖ ≤ δ

theorem solve_power {hb : 2 ≤ b} {h : widthAt b j ≤ N} (hc : Solves hb h C δ)
    (x : Input (b^2) b (j+3) j) (q : ℕ) :
    ‖run (copies C q) (ReachPad h (exactInput hb x)) -
      ReachPad h (exactInput hb (progress x q))‖ ≤ q*δ := by sorry

theorem solve_word [NeZero u] {hb : 2 ≤ b} {h : widthAt b j ≤ N}
    (hc : Solves hb h C δ) (hq : 0 < q) (G : Group u b q j)
    {H : Block b (j+3)} (hH : G.Usable H ε) (hε : 0 ≤ ε) :
    ‖run (copies C q) (ReachPad h (G.src hb H)) - ReachPad h (G.dst hb H)‖ ≤
      q*δ + (b:ℝ)^2*(q*ε) := by sorry

theorem solve_both {x y : Space n} (h : n ≤ N)
    (hc : ‖run C (ReachPad h x) - ReachPad h y‖ ≤ δ) :
    ‖run C (ReachPad h x) - ReachPad h y‖ ≤ δ ∧
      ‖run (dagger C) (ReachPad h y) - ReachPad h x‖ ≤ δ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output-sensitive generation of the entire length-test, controlled repetition and inverse test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {w a g r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

theorem uniform_program (ha : Fast a) (hg : Fast g) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    let m := fun z => room (a z + g z ^ 2) (w z)
    let U := fun z => applyPower (a z) (g z) (r z) (D z)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by sorry

theorem applyPower_cost {P : ℝ} (K b q : ℕ) (hc : (C.length:ℝ) ≤ P)
    (hf : F.length ≤ 22*C.length) :
    ((applyPower K b q F).length:ℝ) ≤ guardedCost (K+b^2) (q*P) := by sorry

theorem program_size (K b q : ℕ) (F : Circuit (N+1)) :
    room (K+b^2) N ≤ registers (K+b^2)+N+price (K+b^2) ∧
      (applyPower K b q F).length =
        2*(compareDigit (K+b^2) (b^2+1)).length + q*F.length ∧
      (dagger (applyPower K b q F)).length = (applyPower K b q F).length := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each allocated group gets one guarded list on its own consecutive payload and scratch bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open OriginalAlphabet.PulseAddress
open GridTensorCore (state)
open OriginalAlphabet.Hot (rows)
variable {w a g v r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

def grouped (t K b q : ℕ) (F : Circuit (N+1)) : Circuit (t*room (K+b^2) N) :=
  Bank.bank (fun _ : Fin t => applyPower K b q F)

theorem grouped_run (t K b q : ℕ) (F : Circuit (N+1)) (x : Fin t → Space (room (K+b^2) N)) :
    run (grouped t K b q F) (state (OriginalAlphabet.Hot.rows t _) x) =
      state (OriginalAlphabet.Hot.rows t _) (fun i => run (applyPower K b q F) (x i)) := by sorry

theorem grouped_length (t K b q : ℕ) (F : Circuit (N+1)) :
    (grouped t K b q F).length = t*(applyPower K b q F).length := by sorry

theorem grouped_count (t K b q : ℕ) (F : Circuit (N+1)) :
    (grouped t K b q F).length =
      t*(2*(compareDigit (K+b^2) (b^2+1)).length) + (t*q)*F.length := by sorry

theorem uniform_groups (hv : Fast v) (hv₁ : ∀ z, 0 < v z)
    (ha : Fast a) (hg : Fast g) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    let m := fun z => v z * room (a z + g z ^ 2) (w z)
    let U := fun z => grouped (v z) (a z) (g z) (r z) (D z)
    Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A retained selector controls a placed subroutine while all remaining wires pass through. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {a M : ℕ}

def flagAt (L : Layout M N a) : Layout (M+1) (N+1) a :=
  promote (nest (flat M 1) L) (Control.last a)

def embedded (L : Layout M N a) (F : Circuit (N+1)) := place (flagAt L) F

theorem embed_controls (L : Layout M N a) (hf : Controls C F) :
    Controls (place L C) (embedded L F) := by sorry

theorem embed_length (L : Layout M N a) (F : Circuit (N+1)) :
    (embedded L F).length = F.length := by sorry

def field (a : ℕ) (h : a+N ≤ M) : Layout M N (a+(M-(a+N))) :=
  nest (SmallUniform.widenLayout h) (turn (flat a N))

theorem on_field (h : a+N ≤ M) (C : Circuit N) (t : Bits a) (v : Space N) :
    run (place (field a h) C) (ReachPad h (tagged t v)) =
      ReachPad h (tagged t (run C v)) := by sorry

def offset (a N M i : ℕ) := if i < N then a+i else M

theorem flag_wire (h : a+N ≤ M) (i : Fin (N+1)) :
    (flagAt (field a h) (.inl i)).val = offset a N M i.val := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the actual matrix packet, including the boundary of the promise on the scaled matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work gain)
open scoped ShearGatesPhysical
variable {g r d τ j : ℕ} {δ ε P : ℝ} {z : ℤ}

abbrev Request (K g r b q d τ : ℕ) :=
  FlagInput (Frame g r b q d τ) K b (widthAt b (work d+τ))

def live (X : Frame g r b q d τ) := X.k

def source (hb : 2 ≤ b) (z : ℤ) (x : Request K g r b q d τ) :=
  guarded K live (fun y => y.group.src hb (y.control z)) x

def target (hb : 2 ≤ b) (z : ℤ) (x : Request K g r b q d τ) :=
  guarded K live (fun y => y.group.dst hb (y.control z)) x

def Executes (K g r q d τ : ℕ) (hb : 2 ≤ b) (z : ℤ)
    (h : widthAt b (work d+τ) ≤ N) (F : Circuit (N+1)) (δ : ℝ) : Prop :=
  ∀ x : Request K g r b q d τ,
    let u := ReachPad (port K b h) (source hb z x)
    let v := ReachPad (port K b h) (target hb z x)
    let D := applyPower K b q F
    ‖run D u - v‖ ≤ margin r b q d δ ∧ ‖run (dagger D) v - u‖ ≤ margin r b q d δ

theorem executes (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : widthAt b (work d+τ) ≤ N) (hc : Solves hb h C δ) (hδ : 0 ≤ δ)
    (hf : Controls C F) : Executes K g r q d τ hb z h F δ := by sorry

theorem one_list {hb : 2 ≤ b} (h : Accepts hb j P δ) :
    ∃ N, ∃ hw : widthAt b j ≤ N, ∃ C : Circuit N, ∃ F : Circuit (N+1),
      (C.length:ℝ) ≤ P ∧ F.length ≤ 22*C.length ∧ Controls C F ∧ Solves hb hw C δ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A product estimate for the printed gate list itself, with no choice of a replacement circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open GridTensorCore (state update_bound)
open OriginalAlphabet.Hot (rows)
variable {t : ℕ} {δ : ℝ}

theorem telescope (x y : Fin t → Space N)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖state (OriginalAlphabet.Hot.rows t N) x - state (OriginalAlphabet.Hot.rows t N) y‖ ≤ t*δ := by sorry

theorem groups_error (t K b q : ℕ) (F : Circuit (N+1)) (x y : Fin t → Space (room (K+b^2) N))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖run (applyPower K b q F) (x i) - y i‖ ≤ δ) :
    let u := state (OriginalAlphabet.Hot.rows t _) x
    let v := state (OriginalAlphabet.Hot.rows t _) y
    let D := grouped t K b q F
    ‖run D u - v‖ ≤ t*δ ∧ ‖run (dagger D) v - u‖ ≤ t*δ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assemble a reversible matrix computation around a contiguous run of q copies. The comparison is made only once. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {H a M : ℕ}

abbrev span (a H N : ℕ) := max H (a+N)
def machine (a q : ℕ) (P : Circuit H) (C : Circuit N) : Circuit (span a H N) :=
  around (widen (Nat.le_max_left H (a+N)) P)
    (place (field a (Nat.le_max_right H (a+N))) (copies C q))

def selected (a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) : Circuit (span a H N+1) :=
  controlledAround (widen (Nat.le_max_left H (a+N)) P)
    (embedded (field a (Nat.le_max_right H (a+N))) (copies F q))

def device (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :=
  applyPower K b 1 (selected a q P F)

theorem selected_controls (a q : ℕ) (P : Circuit H) (hf : Controls C F) :
    Controls (machine a q P C) (selected a q P F) := by sorry

theorem device_length (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (device K b a q P F).length =
      2*(compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length := by sorry

theorem device_cost (K b a q : ℕ) {P : Circuit H} {s : ℕ} {A : ℝ}
    (hp : P.length ≤ s) (hc : (C.length:ℝ) ≤ A) (hf : F.length ≤ 22*C.length) :
    ((device K b a q P F).length:ℝ) ≤ guardedCost (K+b^2) (s + q*A + s) := by sorry

theorem device_error (hK : 0 < K) (b a q : ℕ) (P : Circuit H)
    (h : n ≤ span a H N) (hF : Controls C F) (d : Digit (K+b^2)) (v w : Space n) :
    ‖run (device K b a q P F) (ReachPad (port K b h) (tagged (off d) v)) -
      ReachPad (port K b h) (tagged (off d) w)‖ =
      if d.val ≤ b^2 then ‖run (machine a q P C) (ReachPad h v) - ReachPad h w‖ else ‖v-w‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Length flags, matrix packets and the physical target word all preserve unit norm. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Matrix ShearGatesWords HighestWeight
open Tableaux (Word)
open Arithmetic (work)
open scoped ShearGatesPhysical
variable {g r d τ j u l : ℕ}

theorem packet_size (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b (j+3)) (x : Word k.val b → ℂ) :
    ‖packet hb k H x‖ = ‖(WithLp.toLp 2 x : V k.val b)‖ := by sorry

theorem mass {T : HighestWeight.Mat b} (h : T ∈ unitary (HighestWeight.Mat b)) (v : V k b) :
    ‖(WithLp.toLp 2 (powerMatrix k T *ᵥ v.ofLp) : V k b)‖ = ‖v‖ := by sorry

theorem source_unit [NeZero u] (hb : 2 ≤ b) (G : Group u b q j) (H : Block b (j+3)) :
    ‖G.src hb H‖ = 1 := by sorry

theorem target_unit [NeZero u] (hb : 2 ≤ b) (G : Group u b q j) (H : Block b (j+3)) :
    ‖G.dst hb H‖ = 1 := by sorry

theorem packet_unit (hr : 0 < r) (hb : 2 ≤ b) (z : ℤ) (Y : Frame g r b q d τ) :
    let x : Request K g r b q d τ := .inl Y
    ‖source hb z x‖ = 1 ∧ ‖target hb z x‖ = 1 := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary machine prints the same matrix load, the physical copies, inverse load and reset at each slot. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TMPlaceCore (fast_unsigned)
open SmallUniform (uniform_place binary_k widen_uniform)
variable {w a n' K' b' q' g' M : ℕ → ℕ}
variable {P : ∀ z, Circuit (w z)} {D : ∀ z, Circuit (n' z+1)}

def shift (p : ℕ × ℕ × ℕ) := offset p.1 p.2.1 p.2.2

theorem shift_fast : Fast (fun z : (ℕ × ℕ × ℕ) × ℕ => shift z.1 z.2) := by sorry

theorem embed_uniform (ha : Fast a) (hn : Fast n') (hm : Fast M) (h : ∀ z, a z+n' z ≤ M z)
    (hd : Uniform parameters (fun z => n' z+1) D) :
    Uniform parameters (fun z => M z+1) (fun z => embedded (field (a z) (h z)) (D z)) := by sorry

theorem span_fast (ha : Fast a) (hw : Fast w) (hn : Fast n') :
    Fast (fun z => span (a z) (w z) (n' z)) := by sorry

theorem selected_uniform (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    Uniform parameters (fun z => span (a z) (w z) (n' z)+1)
      (fun z => selected (a z) (q' z) (P z) (D z)) := by sorry

theorem device_uniform (hk : Fast K') (hb : Fast b') (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    let m := fun z => room (K' z + b' z ^ 2) (span (a z) (w z) (n' z))
    let U := fun z => device (K' z) (b' z) (a z) (q' z) (P z) (D z)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by sorry

theorem full_groups_uniform (hg : Fast g') (hg₁ : ∀ z, 1 ≤ g' z)
    (hk : Fast K') (hb : Fast b') (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    let m := fun z => g' z * room (K' z + b' z ^ 2) (span (a z) (w z) (n' z))
    let U := fun z => grouped (g' z) (K' z) (b' z) 1 (selected (a z) (q' z) (P z) (D z))
    Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugate by one common reversible matrix loader on both ends. The same gate list acts on arbitrary payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open BitCircuit (width code HasCost Encoding)
open Arithmetic (loadCost)
variable {H a M s : ℕ} {A B : Type} [Encoding A] [Encoding B] {P : Circuit H}

def Loads (f : A → B) (n : ℕ) (P : Circuit H) (hi : width A + n ≤ H)
    (ho : width A + (width B+n) ≤ H) : Prop :=
  ∀ (x : A) (v : Space n), run P (ReachPad hi (tagged (code x) v)) =
    ReachPad ho (tagged (code x) (tagged (code (f x)) v))

theorem loader (f : A → B) (n : ℕ) (hf : HasCost f s) :
    ∃ H, ∃ hi : width A+n ≤ H, ∃ ho : width A+(width B+n) ≤ H, ∃ P : Circuit H,
      H ≤ width A+n+loadCost A B n s ∧ P.length ≤ loadCost A B n s ∧ Loads f n P hi ho := by sorry

theorem loaded_state {u : Space k} {x : Space n} {t : Bits a}
    (hi : k ≤ H) (ho : a+n ≤ H) (hw : n ≤ N)
    (h : run P (ReachPad hi u) = ReachPad ho (tagged t x)) :
    run (widen (Nat.le_max_left H (a+N)) P) (ReachPad (hi.trans (Nat.le_max_left H (a+N))) u) =
      ReachPad (Nat.le_max_right H (a+N)) (tagged t (ReachPad hw x)) := by sorry

theorem active_error (q : ℕ) (C : Circuit N) (u v : Space k) (x y : Space n) (t : Bits a)
    (hi : k ≤ H) (ho : a+n ≤ H) (hw : n ≤ N)
    (hu : run P (ReachPad hi u) = ReachPad ho (tagged t x))
    (hv : run P (ReachPad hi v) = ReachPad ho (tagged t y)) :
    let h := hi.trans (Nat.le_max_left H (a+N))
    ‖run (machine a q P C) (ReachPad h u) - ReachPad h v‖ =
      ‖run (copies C q) (ReachPad hw x) - ReachPad hw y‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Timed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete length and loaded-matrix gate list satisfies the physical real-time cell specification. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work gain output)
open BitCircuit (width code)
open PulseCompact (payloadWidth totalWidth)
open scoped ShearGatesPhysical
variable {H g r d : ℕ} {P : Circuit H} {δ ε : ℝ} {z : ℤ}

abbrev inletBits (r d : ℕ) := width (Arithmetic.Input r (2*d) (ticks d))
abbrev payload (r b d : ℕ) := payloadWidth r b (2*d) (ticks d)
abbrev packetBits (b d : ℕ) := widthAt b (work d+ticks d)
abbrev table (r b d : ℕ) (z : ℤ) := output (r:=r) (κ:=2*d) (τ:=ticks d) b (work d) z
abbrev spanAt (r d H N : ℕ) := span (inletBits r d) H N

theorem child_pad (hi : payload r b d ≤ H) (N : ℕ) :
    payload r b d ≤ spanAt r d H N := by sorry

theorem real_step (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : payload r b d ≤ H} {ho : inletBits r d + packetBits b d ≤ H}
    {hw : packetBits b d ≤ N}
    (hp : Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho)
    (hc : Solves hb hw C δ) (x : Timed g r b q d) :
    ‖run (machine (inletBits r d) q P C) (ReachPad (child_pad hi N) (timedSrc hb x)) -
      ReachPad (child_pad hi N) (timedDst hb x)‖ ≤ margin r b q d δ := by sorry

theorem cell (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : payload r b d ≤ H} {ho : inletBits r d + packetBits b d ≤ H}
    {hw : packetBits b d ≤ N}
    (hp : Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho)
    (hc : Solves hb hw C δ) (hf : Controls C F) (hε : 0 ≤ ε) (he : margin r b q d δ ≤ ε) :
    CellWorks hrb hb (port K b (child_pad hi N)) (device K b (inletBits r d) q P F) g q ε := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical instances of the same lists used by the binary compiler. Count each controlled call before multiplying its length. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work digits Price stageLoad output_cost bankWord prepare extent key)
open PulseCompact (totalWidth)
open scoped ShearGatesPhysical
variable {g r d : ℕ}

def actual (K g q d : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (z : ℤ) (cost δ ε : ℝ) : Prop :=
  ∃ H N, ∃ P : Circuit H, ∃ C : Circuit N, ∃ F : Circuit (N+1),
    ∃ hi : payload r b d ≤ H, ∃ ho : inletBits r d + packetBits b d ≤ H,
    ∃ hw : packetBits b d ≤ N,
    let U := device K b (inletBits r d) q P F
    Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho ∧
    H ≤ payload r b d + stageLoad r b (2*d) (ticks d) (work d) ∧
    P.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧ Controls C F ∧ F.length ≤ 22*C.length ∧
    U.length = 2*(compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length ∧
    (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q d (ticks d) cost) ∧
    CellWorks hrb hb (port K b (child_pad hi N)) U g q ε

theorem actual_cells {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧ Uniform parameters extent (prepare Z) ∧
      Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      actual K g q d hrb hb (bankWord Z (key r q d)).toInt
        (directCharge F B s E b σ A c L) (Real.exp (-(A+c+2)*L)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end
