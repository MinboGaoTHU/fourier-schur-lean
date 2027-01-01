import FourierSchur.AlphabetCircuits.SourceMachine

-- Original Alphabet Restore Dense
section

/-! Dense output in the original letter coordinates, after restoring
all auxiliary registers including the automatically generated keys. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

theorem unique (e : m = 2^p) : Unique (table p m e) := by
  subst m
  exact PulseRoute.all_unique p

def logical (b : ℕ) (q : Requests p m) (x : Source p w k) (v : Board K k m w c) :=
  ∑ f : Parts w (counts v), amplitude b v f • ket (plain (out (b^2) q x f))

def dense (b n : ℕ) (e : m = 2^p) (x : Source p w k) (z : Space s) (v : Board K k m w c) :=
  attach z (ReachPad (lower_bound k m p w (b^2) (m*n)) (logical b (table p m e) x v))

theorem clean (b n : ℕ) (e : m = 2^p) (x : Source p w k) (z : Space s) (v : Board K k m w c) :
    Unpack.change s k m p w (b^2) (m*n) (restored b n (table p m e) x z v) =
      dense b n e x z v := by
  rw [dense,logical]
  simp only [restored,map_sum,map_smul,Unpack.on_state]
  rw [distribute]

def runDense (k m p w b s n : ℕ) (h : field k m w b ≤ n) (U : Circuit (s+m*n)) :=
  shell s k m p w (b^2) (m*n) (Window.execute k m p w b s n h U)

theorem measured {v y : Board K k m w c} (h : field k m w b ≤ n)
    (e : m = 2^p) (hl : Fits (table p m e) x (counts v))
    (hy : Fits (table p m e) x (counts y)) (z : Space s) (U : Circuit (s+m*n)) :
    let C := runDense k m p w b s n h U
    let a := dense b n e x z v
    let f := dense b n e x z y
    let d := ‖run U (attach z (product b h v))-attach z (product b h y)‖
    ‖run C a - f‖ = d ∧ ‖run (dagger C) f - a‖ = d := by
  intro C a f d
  have he : ‖run C a - f‖ = d := by
    unfold C a f runDense
    rw [← clean,← clean,Unpack.same_run,← map_sub,LinearIsometryEquiv.norm_map]
    exact (between h (unique e) hl hy z U).1
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Line
section

/-! The original source gives a normalized delta in each occupied
row. There is no restriction on the number of simultaneous overflows. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

theorem fits_line (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (hu : Unique q) (x : Source p w k) : Fits q x (counts (line b hk R q x)) := by
  intro i
  have h := assigned_src b hk (R i) q hu x i
  exact congrArg (fun t => t.2.1.val) h

theorem normalized (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (x : Source p w k) (i : Fin m) :
    ∑ j, ‖(line b hk R q x i).values j‖^2 ≤ 1 := by
  simp only [line,basis]
  rw [Finset.sum_eq_single (GroupRows.assigned hk (R i) q x i).letters]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem entry (h : field k m w b ≤ n) (hk : k ≤ K)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (hu : Unique q) (x : Source p w k) :
    PulseRoutePlace.transport (perm m h) (product b h (line b hk R q x)) = ket (data b n q x) := by
  let y := data b n q x
  let L := rows m n
  have hs : (fun i => ReachPad h (rest (line b hk R q x i) b (cap_letters w) (by positivity))) =
      fun i => ket (read L (y ∘ perm m h) i) := by
    funext i
    dsimp only [line,L,y]
    rw [basis_rest,assigned_src _ _ _ _ hu,ReachPad_ket,GroupRows.read_data]
    rfl
  rw [product,hs,product_ket,transport_ket,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem identity (h : field k m w b ≤ n) (hk : k ≤ K)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (hu : Unique q)
    (x : Source p w k) (z : Space s) :
    restored b n q x z (line b hk R q x) = Window.input (m*n) (b^2) q x z := by
  apply (run (prepare s (m*n) k m p w (b^2))).injective
  rw [forward h hu (fits_line b hk R hu x),Window.placed h q x z (entry h hk R hu x)]

theorem initial (h : field k m w b ≤ n) (hk : k ≤ K)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (e : m = 2^p)
    (x : Source p w k) (z : Space s) :
    dense b n e x z (line b hk R (table p m e) x) =
      attach z (ReachPad (lower_bound k m p w (b^2) (m*n)) (ket (plain x))) := by
  rw [← clean,identity h hk R (unique e),Unpack.on_state]

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Comparison
section

/-! Comparing the output against a genuine superposition of ordinary
words, with both the forward and adjoint errors on the clean space. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

def reg (k m p w b n : ℕ) (x : Source p w k) (z : Space s) :=
  attach z (ReachPad (lower_bound k m p w (b^2) (m*n)) (ket (plain x)))

theorem comparison (h : field k m w b ≤ n) (hk : k ≤ K)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (e : m = 2^p)
    {y : Board K k m w c} (hy : Fits (table p m e) x (counts y))
    (z : Space s) (U : Circuit (s+m*n)) :
    let C := runDense k m p w b s n h U
    let i := reg k m p w b n x z
    let o := dense b n e x z y
    let v := line b hk R (table p m e) x
    let d := ‖run U (attach z (product b h v))-attach z (product b h y)‖
    ‖run C i-o‖ = d ∧ ‖run (dagger C) o-i‖ = d := by
  have he := measured h e (fits_line b hk R (unique e) x) hy z U
  dsimp only at he
  rw [initial h hk R e] at he
  exact he

variable {u : ℕ}

def sized (J k m p w u b j c N : ℕ) (hu : u = 2^(w+1))
    (U : Circuit (s+m*Window.span k m J w u b j c N)) :=
  runDense k m p w b s (Window.span k m J w u b j c N)
    (Window.contains k m J b j c N hu) U

theorem same_tail (hu : u = 2^(w+1)) (b j N : ℕ) (v : Board K k m w c)
    (H : 2*2^w ≤ u) (hp : 0 < u) :
    tailState N b j H hp v = product b (Window.contains k m K b j c N hu) v := by
  subst u
  rfl

theorem actual (hu : u = 2^(w+1)) (hk : k ≤ K) (b j N : ℕ)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (e : m = 2^p)
    {y : Board K k m w c} (hy : Fits (table p m e) x (counts y))
    (z : Space s) (U : Circuit (s+m*Window.span k m K w u b j c N)) :
    let n := Window.span k m K w u b j c N
    let C := sized K k m p w u b j c N hu U
    let i := reg k m p w b n x z
    let o := dense b n e x z y
    let v := line b hk R (table p m e) x
    let H : 2*2^w ≤ u := by rw [hu]; exact cap_letters w
    let hp : 0 < u := by rw [hu]; positivity
    let d := ‖run U (attach z (tailState N b j H hp v))-attach z (tailState N b j H hp y)‖
    ‖run C i-o‖ = d ∧ ‖run (dagger C) o-i‖ = d := by
  dsimp only [sized]
  rw [same_tail hu _ _ _ (line b hk R (table p m e) x),same_tail hu _ _ _ y]
  exact comparison (Window.contains k m K b j c N hu) hk R e hy z U

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Orbit
section

/-! Counts stay fixed under all the true local unitary updates,
including when an overflow branch has to remain unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

theorem walk_counts (b : ℕ) (hg : ∃ j : ℕ, g = 2^j) (a : Fin m → Fin g) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point g (2^w)) (X : Board K k m w c) (i : ℕ) :
    counts (walk b hg a dual y t v X i) = counts X := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem fits_walk (b : ℕ) (hg : ∃ j : ℕ, g = 2^j) (a : Fin m → Fin g) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point g (2^w)) (X : Board K k m w c)
    (h : Fits q x (counts X)) (i : ℕ) :
    Fits q x (counts (walk b hg a dual y t v X i)) := by
  rw [walk_counts]
  exact h

def valid (hr : 2*2^w ≤ b) (e : m = 2^p) (x : Source p w k) (c j n : ℕ)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) :=
  ∀ i < n, ∀ a : Fin m, 0 < (PulseRoute.length (table p m e) x a).val →
    v ∉ violation hr (chosen (2^w) ⟨p,rfl⟩ dual (y i)) j (frac (2*c) (ticks c)) (t i) (Fin.cast e a)

def knobs (c m w : ℕ) : Fin m → Input (2^w) (2*c) (ticks c) :=
  fun _ => default

def firstLine (b c : ℕ) (hk : k ≤ K) (e : m = 2^p) (x : Source p w k) :=
  line b hk (knobs c m w) (table p m e) x

def lastLine (b c : ℕ) (hk : k ≤ K) (e : m = 2^p) (x : Source p w k)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) (n : ℕ) :=
  walk b ⟨p,rfl⟩ (Fin.cast e) dual y t v (firstLine b c hk e x) n

theorem endFits (b c : ℕ) (hk : k ≤ K) (e : m = 2^p) (x : Source p w k)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) (n : ℕ) :
    Fits (table p m e) x (counts (lastLine b c hk e x dual y t v n)) :=
  fits_walk _ _ _ _ _ _ _ _ (fits_line b hk (knobs c m w) (unique e) x) n

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Time
section

/-! On the original ordinary word the computed error is the same
as on the clocked tensor product. Both the forward and reverse
claims pertain to the very same list of physical gates. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

abbrev frame (d₀ n₀ m w c : ℕ) :=
  Active.offset d₀ n₀ m (2^w) c + m*Cell.head (2^w) c

abbrev width (d₀ n₀ k m K w u b j c N : ℕ) :=
  frame d₀ n₀ m w c + m*Window.span k m K w u b j c N

def sampled (d₀ n₀ w c : ℕ) (e : m = 2^p) (z : Axis (2^p) (2^w) → ZMod (2^(2*c)))
    (X : Space (d₀+n₀*span c)) : Space (frame d₀ n₀ m w c) :=
  Active.input d₀ n₀ m (2^w) c (observed (Fin.cast e) z) X

theorem run_bound (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (e : m = 2^p) (x : Source p w k)
    (U : Circuit (width d₀ n₀ k m K w u b j c N)) (X : Space (d₀+n₀*span c))
    (h : Series.bound d₀ n₀ m K (2^PulseRoute.widthN (k+m)) u (2^w) b j c N U X
      dual y t L (2^p) hr δ)
    (z : Axis (2^p) (2^w) → ZMod (2^(2*c))) (v : Point (2^p) (2^w))
    (hz : v ∈ box z) (hv : valid hr e x c j L dual y t v) :
    let W := sampled d₀ n₀ w c e z X
    let n := Window.span k m K w u b j c N
    let C := sized K k m p w u b j c N hu U
    let a := reg k m p w b n x W
    let o := dense b n e x W (lastLine b c hk e x dual y t v L)
    let ε := L*(‖W‖*(m*δ))
    ‖Model.run C a-o‖ ≤ ε ∧ ‖Model.run (dagger C) o-a‖ ≤ ε := by
  have h₁ : 2*2^w ≤ u := by rw [hu]; exact cap_letters w
  have h₂ : 0 < u := by rw [hu]; positivity
  have hl := fits_line b hk (knobs c m w) (unique e) x
  have hx := h ⟨p,rfl⟩ h₁ h₂ (Fin.cast e) z v hz (firstLine b c hk e x)
    (normalized b hk (knobs c m w) (table p m e) x)
    (fun i hi a ha => hv i hi a (ha.trans_eq (hl a)))
  have he := actual hu hk b j N (knobs c m w) e
    (endFits b c hk e x dual y t v L) (sampled d₀ n₀ w c e z X) U
  exact ⟨he.1.trans_le hx.1,he.2.trans_le hx.1⟩

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Timed
section

/-! Transfer the checked clocked series to the dense verbatim source,
with no intermediate word or per-call instruction as a parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open GridPrinter.Request (Input)
open Retained
variable {A C a : ℝ} {flip : Bool} {r D : ℕ} {i : Input}

theorem expose (hL : 240 ≤ i.2.2.1) (hj : i.2.2.2.2 ≤ i.2.2.2.1)
    (hr : 2*r ≤ b) {V : Circuit (Port.size A C a dual i)}
    {U : Circuit (Active.width A C a dual i m K D u r b j N)}
    (h : Series.Checked A C a dual flip i hL hj m K D u r b j g N hr δ V U) :
    ∃ θ : Fin (Tape.index A C a dual i) → ℝ,
    Select.Controls A C a dual i θ ∧ Commands.Records A C a dual i θ ∧
    Fan.delivers A C a dual flip i.1 i.2.1 hL hj θ V ∧
    ∀ (t : Bits (Timed.clock A C i)) (ψ : State i.1 i.2.1 i.2.2.2.2 i.2.2.2.1),
      Series.bound (Commands.size A C a dual i) (Tape.index A C a dual i)
        m K D u r b j (Tape.depth A a i) N U (Fan.raw A C a dual hj t ψ) dual
        (Series.label A C a dual i) (Series.duration A C a dual i θ t) (Series.size A C a dual i)
        g hr δ := by
  rcases i with ⟨_,_,_,_,_⟩
  exact h

abbrev external (d₀ n₀ k m p K w u b j c N : ℕ) :=
  frame d₀ n₀ m w c +
    (GroupFlat.room k m p w (b^2) + m*Window.span k m K w u b j c N)

def holds (hk : k ≤ K) (hr : 2*2^w ≤ b) (e : m = 2^p)
    (Z : Circuit (frame d₀ n₀ m w c + (GroupFlat.room k m p w (b^2) + m*Window.span k m K w u b j c N))) (X : Space (d₀+n₀*span c))
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ (x : Source p w k) (z : Axis (2^p) (2^w) → ZMod (2^(2*c))) (v : Point (2^p) (2^w)),
    v ∈ box z → valid hr e x c j L dual y t v →
    let W := sampled d₀ n₀ w c e z X
    let n := Window.span k m K w u b j c N
    let a := reg k m p w b n x W
    let o := dense b n e x W (lastLine b c hk e x dual y t v L)
    let ε := L*(‖W‖*(m*δ))
    ‖Model.run Z a-o‖ ≤ ε ∧ ‖Model.run (dagger Z) o-a‖ ≤ ε

theorem from_clock (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (e : m = 2^p) (U : Circuit (width d₀ n₀ k m K w u b j c N)) (X : Space (d₀+n₀*span c))
    (h : Series.bound d₀ n₀ m K (2^PulseRoute.widthN (k+m)) u (2^w) b j c N U X
      dual y t L (2^p) hr δ) :
    holds (d₀:=d₀) (n₀:=n₀) (c:=c) (u:=u) (j:=j) (N:=N) hk hr e (sized K k m p w u b j c N hu U) X dual y t L δ :=
  by
    intro x z v hz hv
    exact run_bound (d₀:=d₀) (n₀:=n₀) (c:=c) (N:=N) (j:=j) hk hu hr e x U X h z v hz hv

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Select
section

/-! All durations, flags and chronological addresses are those of the
same chosen retained query. The initial command is its binary time word. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open GridPrinter.Request (Input)
open Retained
variable {A C a : ℝ} {flip : Bool} {r D : ℕ} {i : Input}

def works (A C a : ℝ) (dual flip : Bool) (i : Input)
    (hL : 240 ≤ i.2.2.1) (hj : i.2.2.2.2 ≤ i.2.2.2.1)
    (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (e : m = 2^p) (j N : ℕ) (δ : ℝ)
    (V : Circuit (Port.size A C a dual i))
    (U : Circuit (width (Commands.size A C a dual i) (Tape.index A C a dual i)
      k m K w u b j (Tape.depth A a i) N)) : Prop :=
  ∃ θ : Fin (Tape.index A C a dual i) → ℝ,
    Select.Controls A C a dual i θ ∧ Commands.Records A C a dual i θ ∧
    Fan.delivers A C a dual flip i.1 i.2.1 hL hj θ V ∧
    ∀ (t : Bits (Timed.clock A C i)) (ψ : State i.1 i.2.1 i.2.2.2.2 i.2.2.2.1),
      holds (d₀:=Commands.size A C a dual i) (n₀:=Tape.index A C a dual i)
        (c:=Tape.depth A a i) (u:=u) (j:=j) (N:=N) hk hr e
        (sized K k m p w u b j (Tape.depth A a i) N hu U)
        (Fan.raw A C a dual hj t ψ) dual (Series.label A C a dual i)
        (Series.duration A C a dual i θ t) (Series.size A C a dual i) δ

theorem transfer (hL : 240 ≤ i.2.2.1) (hj : i.2.2.2.2 ≤ i.2.2.2.1)
    (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (e : m = 2^p) (j N : ℕ)
    {V : Circuit (Port.size A C a dual i)}
    {U : Circuit (width (Commands.size A C a dual i) (Tape.index A C a dual i)
      k m K w u b j (Tape.depth A a i) N)}
    (h : Series.Checked A C a dual flip i hL hj m K (2^PulseRoute.widthN (k+m)) u
      (2^w) b j (2^p) N hr δ V U) :
    works A C a dual flip i hL hj hk hu hr e j N δ V U := by
  obtain ⟨θ,h₁,h₂,h₃,h₄⟩ := expose hL hj hr h
  refine ⟨θ,h₁,h₂,h₃,fun t ψ => ?_⟩
  exact from_clock (d₀:=Commands.size A C a dual i) (n₀:=Tape.index A C a dual i)
    (c:=Tape.depth A a i) (j:=j) (N:=N) hk hu hr e U (Fan.raw A C a dual hj t ψ) (h₄ t ψ)

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Original Alphabet Restore Checked
section

/-! Specialization at the actual binary request, without assuming a
per-instance tensor or a per-instance program. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Retained
variable {P : Polynomial ℕ}

def checked (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1)
    (hk : population side z ≤ limit z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (level z))
    (he : 2^(Fan.Request.exponent z) ≤ limit z) : Prop :=
  Reassemble.works A C a dual flip (Fan.Request.input z) hL hj hk (letters z)
    (Request.room z H.1) (dense he) (Request.rounds z) (workspace A a z) (Request.error A a z)
    (V (Fan.Request.input z)) (core Z A C a dual side V z)

theorem verified
    {hL : 240 ≤ (Fan.Request.input z).2.2.1}
    {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
    (hk : population side z ≤ limit z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (level z))
    (he : 2^(Fan.Request.exponent z) ≤ limit z)
    (h : Series.played Z A C a dual flip side V z (gates A a z) H hL hj) :
    checked Z A C a dual flip side V z hL hj hk H he :=
  Reassemble.transfer (i:=Fan.Request.input z) (V:=V (Fan.Request.input z))
    (U:=core Z A C a dual side V z) hL hj hk (letters z) (Request.room z H.1)
    (dense he) (Request.rounds z) (workspace A a z) h

theorem raw_eq (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    raw Z A C a dual side V z =
      Reassemble.sized (limit z) (population side z) (slots z) (groupBits z)
        (localBits z) (alphabet z) (capacity z) (Request.rounds z) (depth A a z)
        (workspace A a z) (letters z) (core Z A C a dual side V z) := rfl

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Original Alphabet Restore Built
section

/-! Simultaneous generation, trace and two-way numerical guarantee
on the dense original-alphabet word for the actual binary requests. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Retained
variable {P : Polynomial ℕ}

open DigitalPulse.Edge.Echo.Local (selected)

theorem counted (side : Bool) (z : ℕ)
    (hk : (Fan.Request.input z).1 ≤ limit z)
    (hl : (Fan.Request.input z).2.1 ≤ limit z) : population side z ≤ limit z := by
  cases side
  · exact hk
  exact hl

def implements (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ) (z : ℕ) : Prop :=
  let T := gates A a z
  let W := raw Z A C a dual side V z
  let n := Series.uses A C a dual z
  let x := Fan.Request.input z
  let L := level z
  Trace (trigger T) W n ∧ Trace (dagger (trigger T)) (dagger W) n ∧
    Trace (dagger T) W n ∧ Trace T (dagger W) n ∧ Trace (selected T) W n ∧
    ∀ (hk : x.1 ≤ limit z) (hl : x.2.1 ≤ limit z),
      (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      n * (rank z)^2 ≤ limit z * (Series.totalPoly A C a dual).eval L ∧
      Series.steps A C a dual z * ((Request.drive A C a dual V z).length +
        (dagger (Request.drive A C a dual V z)).length) ≤ limit z * P.eval L ∧
      ∀ (H : PulseGrid.evolutionReady a (Request.target A a) L)
        (he : 2^(Fan.Request.exponent z) ≤ limit z),
        checked Z A C a dual flip side V z hL hj (counted side z hk hl) H he

theorem enabled (h : Series.physical Z A C a dual flip side V P z) :
    implements Z A C a dual flip side V P z := by
  obtain ⟨_,_,ht,_,hs,_,hf⟩ := linked h
  have hi := raw_trace ht
  have hg := raw_trace hs
  have hr := DigitalPulse.Edge.Guard.inverted hg
  rw [TMAdjoint.involutive] at hr
  refine ⟨hi,DigitalPulse.Edge.Guard.inverted hi,hg,hr,raw_trace hf,?_⟩
  intro hk hl ha hA hd hD hL hR he hj
  obtain ⟨hc,hp,hy⟩ := h.2 hk hl ha hA hd hD hL hR he hj
  exact ⟨hc,hp,fun H he => verified (counted side z hk hl) H he (hy H)⟩

theorem dense_machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ side : Bool,
        let W := fun x => rawSize A C a dual side (Series.issue x)
        let U := fun x => raw Z A C a dual side V (Series.issue x)
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, implements Z A C a dual flip side V P (Series.issue x) := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := Series.assembler A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side
  obtain ⟨hw,hu,hi⟩ := raw_uniform side hZ hV
  exact ⟨hw.comp Series.issue_fast,Series.specialize hu,Series.specialize hi,
    fun x => enabled ((hr side).2.2.2 (Series.issue x))⟩

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Original Alphabet Sparse Physical
section

/-! Positioning an arbitrary live request tape. The mask and occupied
group data are supplied coherently, in the same external word basis
as in the dense machine. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.LiveRows
open Reassemble (Board counts Fits amplitude out logical endFits fits_walk normalized fits_line lastLine
  reg measured firstLine knobs frame width actual distribute product same_tail)
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open Window (along)
open ShuffleLift (slot)
open Unpack (remaining segment wires fits)

def entry (b n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s) :=
  attach z (slot (segment k m p w (b^2) (m*n)) (remaining k w (b^2) (m*n) q)
    (ket (plain x)))

def finish (b n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s)
    (v : Board K k m w c) :=
  attach z (slot (segment k m p w (b^2) (m*n)) (remaining k w (b^2) (m*n) q)
    (logical b q x v))

def route (k m p w b s n : ℕ) (h : GroupRows.field k m w b ≤ n) (U : Circuit (s+m*n)) :=
  Unpack.print s (fits k m p w (b^2) (m*n)) (Window.execute k m p w b s n h U)

def move (s k m p w b n : ℕ) :=
  PulseRoutePlace.transport (along s (wires (fits k m p w (b^2) (m*n))))

theorem entry_eq (b n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s) :
    move s k m p w b n (Window.input (m*n) (b^2) q x z) = entry b n q x z := by
  rw [move,Unpack.positioned,Unpack.paired,entry,ShuffleLift.slot_ket]

theorem finish_eq (b n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s)
    (v : Board K k m w c) :
    move s k m p w b n (Reassemble.restored b n q x z v) = finish b n q x z v := by
  rw [finish,logical]
  simp only [Reassemble.restored,map_sum,map_smul,entry_eq,entry]
  rw [distribute]

theorem comparison (h : GroupRows.field k m w b ≤ n) (hk : k ≤ K)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (hu : Unique q)
    {v : Board K k m w c} (hv : Fits q x (counts v))
    (z : Space s) (U : Circuit (s+m*n)) :
    let C := route k m p w b s n h U
    let i := entry b n q x z
    let o := finish b n q x z v
    let d := ‖Model.run U (attach z (product b h (line b hk R q x))) - attach z (product b h v)‖
    ‖Model.run C i-o‖ = d ∧ ‖Model.run (dagger C) o-i‖ = d := by
  intro C i o d
  have he : ‖Model.run C i-o‖ = d := by
    unfold C i o route
    rw [← entry_eq,← finish_eq,Unpack.print,move,PulseRoutePlace.run_relabel,
      ← map_sub,LinearIsometryEquiv.norm_map,← Reassemble.identity h hk R hu]
    exact (Reassemble.between h hu (fits_line b hk R hu x) hv z U).1
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (Model.run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

end FourierSchur.OriginalAlphabet.LiveRows

end
end

-- Original Alphabet Sparse Comparison
section

/-! Exact difference on the sparse request register as printed. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.LiveRows
open Reassemble (Board counts Fits amplitude out logical endFits fits_walk normalized fits_line lastLine
  reg measured firstLine knobs frame width distribute product same_tail)
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open Window (along)
open Unpack (remaining segment wires fits)

def sized (J k m p w u b j c N : ℕ) (hu : u = 2^(w+1))
    (U : Circuit (s+m*Window.span k m J w u b j c N)) :=
  route k m p w b s (Window.span k m J w u b j c N)
    (Window.contains k m J b j c N hu) U

theorem actual (hu : u = 2^(w+1)) (hk : k ≤ K) (b j N : ℕ)
    (R : Fin m → Input (2^w) (2*c) (ticks c)) (hq : Unique q)
    {y : Board K k m w c} (hy : Fits q x (counts y))
    (z : Space s) (U : Circuit (s+m*Window.span k m K w u b j c N)) :
    let n := Window.span k m K w u b j c N
    let C := sized K k m p w u b j c N hu U
    let i := entry b n q x z
    let o := finish b n q x z y
    let v := line b hk R q x
    let H : 2*2^w ≤ u := by rw [hu]; exact cap_letters w
    let hp : 0 < u := by rw [hu]; positivity
    let d := ‖Model.run U (attach z (tailState N b j H hp v))-attach z (tailState N b j H hp y)‖
    ‖Model.run C i-o‖ = d ∧ ‖Model.run (dagger C) o-i‖ = d := by
  dsimp only [sized]
  rw [same_tail hu _ _ _ (line b hk R q x),same_tail hu _ _ _ y]
  exact comparison (Window.contains k m K b j c N hu) hk R hq hy z U

end FourierSchur.OriginalAlphabet.LiveRows

end
end

-- Original Alphabet Sparse Time
section

/-! Unused rows need no estimate on the corresponding group.
An arbitrary default supplies their unobserved matrix coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.LiveRows
open Reassemble (Board counts Fits amplitude out logical fits_walk normalized fits_line
  reg measured knobs frame width distribute product same_tail)
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open Window (along)
open Unpack (remaining segment wires fits)
open Port (span)
variable {L : ℕ}

def ids (q : Requests p m) (e : Word p) (i : Fin m) := (q i).getD e
def valid (hr : 2*2^w ≤ b) (q : Requests p m) (e : Word p) (x : Source p w k) (c j n : ℕ)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) :=
  ∀ i < n, ∀ a : Fin m, 0 < (PulseRoute.length q x a).val →
    v ∉ violation hr (chosen (2^w) ⟨p,rfl⟩ dual (y i)) j (frac (2*c) (ticks c)) (t i) (ids q e a)

def firstLine (b c : ℕ) (hk : k ≤ K) (q : Requests p m) (x : Source p w k) :=
  line b hk (knobs c m w) q x

def lastLine (b c : ℕ) (hk : k ≤ K) (q : Requests p m) (e : Word p) (x : Source p w k)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) (n : ℕ) :=
  walk b ⟨p,rfl⟩ (ids q e) dual y t v (firstLine b c hk q x) n

theorem endFits (b c : ℕ) (hk : k ≤ K) (hq : Unique q) (e : Word p) (x : Source p w k)
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point (2^p) (2^w)) (n : ℕ) :
    Fits q x (counts (lastLine b c hk q e x dual y t v n)) :=
  fits_walk _ _ _ _ _ _ _ _ (fits_line b hk (knobs c m w) hq x) n

def sampled (d₀ n₀ w c : ℕ) (q : Requests p m) (e : Word p) (z : Axis (2^p) (2^w) → ZMod (2^(2*c)))
    (X : Space (d₀+n₀*span c)) : Space (frame d₀ n₀ m w c) :=
  Active.input d₀ n₀ m (2^w) c (observed (ids q e) z) X

theorem run_bound (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (hq : Unique q) (e : Word p) (x : Source p w k)
    (U : Circuit (width d₀ n₀ k m K w u b j c N)) (X : Space (d₀+n₀*span c))
    (h : Series.bound d₀ n₀ m K (2^PulseRoute.widthN (k+m)) u (2^w) b j c N U X
      dual y t L (2^p) hr δ)
    (z : Axis (2^p) (2^w) → ZMod (2^(2*c))) (v : Point (2^p) (2^w))
    (hz : v ∈ box z) (hv : valid hr q e x c j L dual y t v) :
    let W := sampled d₀ n₀ w c q e z X
    let n := Window.span k m K w u b j c N
    let C := sized K k m p w u b j c N hu U
    let a := entry b n q x W
    let o := finish b n q x W (lastLine b c hk q e x dual y t v L)
    let ε := L*(‖W‖*(m*δ))
    ‖Model.run C a-o‖ ≤ ε ∧ ‖Model.run (dagger C) o-a‖ ≤ ε := by
  have h₁ : 2*2^w ≤ u := by rw [hu]; exact cap_letters w
  have h₂ : 0 < u := by rw [hu]; positivity
  have hl := fits_line b hk (knobs c m w) hq x
  have hx := h ⟨p,rfl⟩ h₁ h₂ (ids q e) z v hz (firstLine b c hk q x)
    (normalized b hk (knobs c m w) q x)
    (fun i hi a ha => hv i hi a (ha.trans_eq (hl a)))
  have he := actual hu hk b j N (knobs c m w) hq
    (endFits b c hk hq e x dual y t v L) (sampled d₀ n₀ w c q e z X) U
  exact ⟨he.1.trans_le hx.1,he.2.trans_le hx.1⟩

end FourierSchur.OriginalAlphabet.LiveRows

end
end

-- Original Alphabet Sparse Timed
section

/-! Simultaneous output bounds for every sparse request tape. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.LiveRows
open Reassemble (Board counts Fits amplitude out logical fits_walk normalized fits_line
  reg measured knobs frame width distribute product same_tail)
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open Window (along)
open Unpack (remaining segment wires fits)
open Port (span)
variable {L : ℕ}

open GridPrinter.Request (Input)
open Retained
open Reassemble (expose)
variable {A C a : ℝ} {flip : Bool} {r D : ℕ} {i : Input}

def holds (hk : k ≤ K) (hr : 2*2^w ≤ b) (p : ℕ)
    (Z : Circuit (frame d₀ n₀ m w c + (GroupFlat.room k m p w (b^2) + m*Window.span k m K w u b j c N))) (X : Space (d₀+n₀*span c))
    (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ (q : Requests p m), Unique q → ∀ (e : Word p) (x : Source p w k) (z : Axis (2^p) (2^w) → ZMod (2^(2*c))) (v : Point (2^p) (2^w)),
    v ∈ box z → valid hr q e x c j L dual y t v →
    let W := sampled d₀ n₀ w c q e z X
    let n := Window.span k m K w u b j c N
    let a := entry b n q x W
    let o := finish b n q x W (lastLine b c hk q e x dual y t v L)
    let ε := L*(‖W‖*(m*δ))
    ‖Model.run Z a-o‖ ≤ ε ∧ ‖Model.run (dagger Z) o-a‖ ≤ ε

theorem from_clock (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (p : ℕ) (U : Circuit (width d₀ n₀ k m K w u b j c N)) (X : Space (d₀+n₀*span c))
    (h : Series.bound d₀ n₀ m K (2^PulseRoute.widthN (k+m)) u (2^w) b j c N U X
      dual y t L (2^p) hr δ) :
    holds (d₀:=d₀) (n₀:=n₀) (c:=c) (u:=u) (j:=j) (N:=N) hk hr p (sized K k m p w u b j c N hu U) X dual y t L δ :=
  by
    intro q hq e x z v hz hv
    exact run_bound (d₀:=d₀) (n₀:=n₀) (c:=c) (N:=N) (j:=j) hk hu hr hq e x U X h z v hz hv

end FourierSchur.OriginalAlphabet.LiveRows

end
end

-- Original Alphabet Sparse Select
section

/-! Common command words for the sparse address lists. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.LiveRows
open Reassemble (Board counts Fits amplitude out logical fits_walk normalized fits_line
  reg measured knobs frame width distribute product same_tail)
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

open Unpack (lower_bound plain table shell)

open GroupRows (line assigned_src basis basis_rest)
open DigitalPulse.Edge (ticks)

open ClockLift
open ClockLift.Loss (observed)
open ClockLift.Series (walk)
open DigitalPulse.Edge (violation frac)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {d₀ n₀ g u : ℕ} {δ : ℝ} {dual : Bool} {y : ℕ → PulseChoice} {t : ℕ → ℝ}

open ClockLift.Active (extent offset)
open Port (span)
variable {L : ℕ}

open Window (along)
open Unpack (remaining segment wires fits)
open Port (span)
variable {L : ℕ}

open GridPrinter.Request (Input)
open Retained
open Reassemble (expose)
variable {A C a : ℝ} {flip : Bool} {r D : ℕ} {i : Input}

def works (A C a : ℝ) (dual flip : Bool) (i : Input)
    (hL : 240 ≤ i.2.2.1) (hj : i.2.2.2.2 ≤ i.2.2.2.1)
    (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (p : ℕ) (j N : ℕ) (δ : ℝ)
    (V : Circuit (Port.size A C a dual i))
    (U : Circuit (width (Commands.size A C a dual i) (Tape.index A C a dual i)
      k m K w u b j (Tape.depth A a i) N)) : Prop :=
  ∃ θ : Fin (Tape.index A C a dual i) → ℝ,
    Select.Controls A C a dual i θ ∧ Commands.Records A C a dual i θ ∧
    Fan.delivers A C a dual flip i.1 i.2.1 hL hj θ V ∧
    ∀ (t : Bits (Timed.clock A C i)) (ψ : State i.1 i.2.1 i.2.2.2.2 i.2.2.2.1),
      holds (d₀:=Commands.size A C a dual i) (n₀:=Tape.index A C a dual i)
        (c:=Tape.depth A a i) (u:=u) (j:=j) (N:=N) hk hr p
        (sized K k m p w u b j (Tape.depth A a i) N hu U)
        (Fan.raw A C a dual hj t ψ) dual (Series.label A C a dual i)
        (Series.duration A C a dual i θ t) (Series.size A C a dual i) δ

theorem transfer (hL : 240 ≤ i.2.2.1) (hj : i.2.2.2.2 ≤ i.2.2.2.1)
    (hk : k ≤ K) (hu : u = 2^(w+1)) (hr : 2*2^w ≤ b)
    (p : ℕ) (j N : ℕ)
    {V : Circuit (Port.size A C a dual i)}
    {U : Circuit (width (Commands.size A C a dual i) (Tape.index A C a dual i)
      k m K w u b j (Tape.depth A a i) N)}
    (h : Series.Checked A C a dual flip i hL hj m K (2^PulseRoute.widthN (k+m)) u
      (2^w) b j (2^p) N hr δ V U) :
    works A C a dual flip i hL hj hk hu hr p j N δ V U := by
  obtain ⟨θ,h₁,h₂,h₃,h₄⟩ := expose hL hj hr h
  refine ⟨θ,h₁,h₂,h₃,fun t ψ => ?_⟩
  exact from_clock (d₀:=Commands.size A C a dual i) (n₀:=Tape.index A C a dual i)
    (c:=Tape.depth A a i) (j:=j) (N:=N) hk hu hr p U (Fan.raw A C a dual hj t ψ) (h₄ t ψ)

end FourierSchur.OriginalAlphabet.LiveRows

end
end

-- Original Alphabet Sparse Rack
section

/-! Relabelled machine with an external, coherently held address tape. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

def live (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Circuit (rawSize A C a dual side z) :=
  Unpack.print (command A C a dual z) (Unpack.fits (population side z) (slots z) (groupBits z)
    (localBits z) ((capacity z)^2) (slots z*block A a side z)) (circuit Z A C a dual side V z)

theorem live_uniform (side : Bool) (hZ : Fast Z)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    let W := rawSize A C a dual side
    let U := live Z A C a dual side V
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by
  have hb : Fast (fun z => (capacity z)^2) := by
    simp only [sq]
    exact fmul capacity_fast capacity_fast
  have hc : Generation.Uniform parameters (rawSize A C a dual side)
      (circuit Z A C a dual side V) := (program side hZ hv).2.1
  have ht := Unpack.plain_uniform (command_fast A C a dual) (population_fast side) slots_fast
    group_fast local_fast hb (fmul slots_fast (block_fast hZ A a side)) hc
  exact ⟨(program side hZ hv).1,ht,TMAdjoint.uniform_dagger ht⟩

theorem live_cost (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (live Z A C a dual side V z).length = (circuit Z A C a dual side V z).length :=
  Unpack.price (s:=command A C a dual z) (Unpack.fits (population side z) (slots z) (groupBits z)
    (localBits z) ((capacity z)^2) (slots z*block A a side z)) _

theorem live_trace {n l : ℕ} {T : Circuit n}
    (h : Trace T (circuit Z A C a dual side V z) l) :
    Trace T (live Z A C a dual side V z) l :=
  Unpack.tracked (s:=command A C a dual z) (Unpack.fits (population side z) (slots z) (groupBits z)
    (localBits z) ((capacity z)^2) (slots z*block A a side z)) h

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Original Alphabet Sparse Checked
section

/-! Specialization at the actual binary request, without assuming a
per-instance tensor or a per-instance program. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Retained
variable {P : Polynomial ℕ}

def available (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1)
    (hk : population side z ≤ limit z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (level z)) : Prop :=
  LiveRows.works A C a dual flip (Fan.Request.input z) hL hj hk (letters z)
    (Request.room z H.1) (groupBits z) (Request.rounds z) (workspace A a z) (Request.error A a z)
    (V (Fan.Request.input z)) (core Z A C a dual side V z)

theorem available_run
    {hL : 240 ≤ (Fan.Request.input z).2.2.1}
    {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
    (hk : population side z ≤ limit z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (level z))
    (h : Series.played Z A C a dual flip side V z (gates A a z) H hL hj) :
    available Z A C a dual flip side V z hL hj hk H :=
  LiveRows.transfer (i:=Fan.Request.input z) (V:=V (Fan.Request.input z))
    (U:=core Z A C a dual side V z) hL hj hk (letters z) (Request.room z H.1)
    (groupBits z) (Request.rounds z) (workspace A a z) h

theorem live_eq (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    live Z A C a dual side V z =
      LiveRows.sized (limit z) (population side z) (slots z) (groupBits z)
        (localBits z) (alphabet z) (capacity z) (Request.rounds z) (depth A a z)
        (workspace A a z) (letters z) (core Z A C a dual side V z) := rfl

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Original Alphabet Sparse Built
section

/-! Simultaneous generation, trace and two-way numerical guarantee
on the addressed original-alphabet word for the actual binary requests. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Retained
variable {P : Polynomial ℕ}

open DigitalPulse.Edge.Echo.Local (selected)

def implements_live (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ) (z : ℕ) : Prop :=
  let T := gates A a z
  let W := live Z A C a dual side V z
  let n := Series.uses A C a dual z
  let x := Fan.Request.input z
  let L := level z
  Trace (trigger T) W n ∧ Trace (dagger (trigger T)) (dagger W) n ∧
    Trace (dagger T) W n ∧ Trace T (dagger W) n ∧ Trace (selected T) W n ∧
    ∀ (hk : x.1 ≤ limit z) (hl : x.2.1 ≤ limit z),
      (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      n * (rank z)^2 ≤ limit z * (Series.totalPoly A C a dual).eval L ∧
      Series.steps A C a dual z * ((Request.drive A C a dual V z).length +
        (dagger (Request.drive A C a dual V z)).length) ≤ limit z * P.eval L ∧
      ∀ (H : PulseGrid.evolutionReady a (Request.target A a) L),
        available Z A C a dual flip side V z hL hj (counted side z hk hl) H

theorem enabled_live (h : Series.physical Z A C a dual flip side V P z) :
    implements_live Z A C a dual flip side V P z := by
  obtain ⟨_,_,ht,_,hs,_,hf⟩ := linked h
  have hi := live_trace ht
  have hg := live_trace hs
  have hr := DigitalPulse.Edge.Guard.inverted hg
  rw [TMAdjoint.involutive] at hr
  refine ⟨hi,DigitalPulse.Edge.Guard.inverted hi,hg,hr,live_trace hf,?_⟩
  intro hk hl ha hA hd hD hL hR he hj
  obtain ⟨hc,hp,hy⟩ := h.2 hk hl ha hA hd hD hL hR he hj
  exact ⟨hc,hp,fun H => available_run (counted side z hk hl) H (hy H)⟩

theorem live_machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ side : Bool,
        let W := fun x => rawSize A C a dual side (Series.issue x)
        let U := fun x => live Z A C a dual side V (Series.issue x)
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, implements_live Z A C a dual flip side V P (Series.issue x) := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := Series.assembler A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side
  obtain ⟨hw,hu,hi⟩ := live_uniform side hZ hV
  exact ⟨hw.comp Series.issue_fast,Series.specialize hu,Series.specialize hi,
    fun x => enabled_live ((hr side).2.2.2 (Series.issue x))⟩

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Original Alphabet Latched
section

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

/-! Once the preparation and command-generation circuit has run, no
subsequent pulse recomputes it. The register outside the command table
may contain any vector, including letters yet to be moved. -/

def readyWord (A C a : ℝ) (dual : Bool) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (w : Space (Commands.size A C a dual x)) :=
  Port.withPort A C a dual x t s w

theorem on_empty (x : Space n) : run [] x = x := rfl

theorem preserve (Z : Request → ℤ) (K D u r B q : ℕ) (hg : 1 ≤ g)
    (i : Fin n) (F : Circuit (N+1))
    (z : Bits (n*span c)) (v : Header c)
    (h : read (rows n (span c)) z i = code v)
    (V : Circuit (m+n*span c)) (X : Space (m+n*span c)) (w : Space m)
    (hv : run V X = slot (flat m (n*span c)) z w) (v' : Header (ticks c)) (he : lift v = v') :
    Active.Law Z m n g K D u r B q c F (Active.runAt Z m n g K D u r B q c hg i V F) X v' := by
  intro hu hp b y y'
  exact Active.stamped (K:=K) (D:=D) (m:=m) (r:=r) (u:=u)
    Z B q hu hp hg i V F z v b h X w hv y y' v' he

theorem latched (Z : Request → ℤ) (K D u r B q : ℕ) (hg : 1 ≤ g)
    (hr : Commands.Records A C a dual x s)
    (hs : Select.Controls A C a dual x s)
    (t : Bits (Timed.clock A C x)) (w : Space (Commands.size A C a dual x))
    (i : Fin (Tape.index A C a dual x)) (F : Circuit (N+1)) :
    let m := Commands.size A C a dual x
    let n := Tape.index A C a dual x
    let c := Tape.depth A a x
    let v := Select.take A C a dual x t s i
    |v| ≤ 1 ∧ Active.Law Z m n g K D u r B q c F
      (Active.runAt Z m n g K D u r B q c hg i [] F)
      (readyWord A C a dual x s t w) (wave c dual (pick A C a dual x i) v) := by
  obtain ⟨h,o,j₀,rfl⟩ := All.decode (A:=A) (C:=C) (R:=Tape.outer A a) (a:=a)
    (dual:=dual) (x:=Tape.request x) i
  refine ⟨(hs t h o j₀).1,?_⟩
  have hh := preserve (m:=Commands.size A C a dual x)
    (n:=Tape.index A C a dual x) (c:=Tape.depth A a x)
    Z K D u r B q hg (All.address h o j₀) F
    (Port.snapshot A C a dual x t s) (Fan.command A C a dual x s t h o j₀)
    (Port.header_at hr t h o j₀)
    [] (readyWord A C a dual x s t w) w (on_empty _) (Active.long A C a dual x s t h o j₀) (long_clock hs t h o j₀)
  dsimp only [Active.long] at hh ⊢
  rw [PulseAddress.trace_choice dual _ j₀.isLt] at hh
  rw [pick_eq]
  exact hh

theorem steady [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B (Tape.depth A a x) ≤
      RowMove.Matrix.extent K r B q (Tape.depth A a x) N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    (D u : ℕ) (hg : 1 ≤ g) (hd : Commands.Records A C a dual x s)
    (hs : Select.Controls A C a dual x s)
    (t : Bits (Timed.clock A C x)) (w : Space (Commands.size A C a dual x)) :
    bound (Commands.size A C a dual x) (Tape.index A C a dual x)
      g K D u r B q (Tape.depth A a x) N (list Z A C a dual x g K D u r B q F hg [])
      (readyWord A C a dual x s t w) dual (label A C a dual x)
      (duration A C a dual x s t) (size A C a dual x) p hr δ := by
  refine propagate (U:=block Z A C a dual x g K D u r B q F hg []) hw hδ ?_ _
  intro i
  exact latched Z K D u r B q hg hd hs t w (atTime A C a dual x i) F

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Original Alphabet Interlock
section

/-! The live word is already present in the preparation register.
Exchange it with a blank block by wire relabelling. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

def address (s t r i : ℕ) : ℕ :=
  if i < t then i else if i < t+r then s+(i-t) else if i < s then i
  else if i < s+r then t+(i-s) else i

theorem moved (_h : t+r ≤ s) (j : Fin r) : address s t r (t+j.val) = s+j.val := by
  unfold address
  split_ifs <;> omega

theorem sent (h : t+r ≤ s) (j : Fin r) : address s t r (s+j.val) = t+j.val := by
  unfold address
  split_ifs <;> omega

theorem restore (h : t+r ≤ s) (i : ℕ) : address s t r (address s t r i) = i := by
  by_cases hj : i < t
  · simp [address,hj]
  by_cases hk : i < t+r
  · let j : Fin r := ⟨i-t,by omega⟩
    rw [show i = t+j.val by simp [j];omega,moved h,sent h]
  by_cases hi : i < s
  · simp [address,hj,hk,hi]
  by_cases hp : i < s+r
  · let j : Fin r := ⟨i-s,by omega⟩
    rw [show i = s+j.val by simp [j];omega,sent h,moved h]
  simp [address,hj,hk,hi,hp]

def cross (h : t+r ≤ s) (hn : r ≤ n) : Equiv.Perm (Fin (s+n)) where
  toFun i := ⟨address s t r i.val,by unfold address; split_ifs <;> omega⟩
  invFun i := ⟨address s t r i.val,by unfold address; split_ifs <;> omega⟩
  left_inv i := Fin.ext (restore h i.val)
  right_inv i := Fin.ext (restore h i.val)

theorem cross_fast (hs : Fast S) (ht : Fast T) (hr : Fast R) :
    Fast (fun q : ℕ × ℕ => address (S q.1) (T q.1) (R q.1) q.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hi := h.snd
  have hs := hs.comp h.fst
  have ht := ht.comp h.fst
  have hr := hr.comp h.fst
  exact A2TM.choose (nat_lt.comp (hi.pair ht)) hi
    (A2TM.choose (nat_lt.comp (hi.pair (fadd ht hr))) (fadd hs (RawShuffle.difference hi ht))
      (A2TM.choose (nat_lt.comp (hi.pair hs)) hi
        (A2TM.choose (nat_lt.comp (hi.pair (fadd hs hr))) (fadd ht (RawShuffle.difference hi hs)) hi)))

theorem cross_uniform (hs : Fast S) (ht : Fast T) (hr : Fast R) (hn : Fast N)
    (h : ∀ z, T z+R z ≤ S z) (hu : ∀ z, R z ≤ N z)
    {C : ∀ z, Circuit (S z + N z)} (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters _ (fun z => relabel (cross (h z) (hu z)) (C z)) :=
  ClockLift.Stripe.uniform (fun z => cross (h z) (hu z))
    (fun z => address (S z) (T z) (R z)) (cross_fast hs ht hr)
    (fun _ _ => rfl) (fadd hs hn) hc

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Frame
section

/-! Contiguous subwords surrounded by a fixed basis state. Both
the unused seed bits and every clock and workspace bit are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

def Writes (t : ℕ) (f : Bits r → Bits s) : Prop :=
  (∀ x i j, (i : Fin s).val = t+(j : Fin r).val → f x i = x j) ∧
  (∀ x y i, (i : Fin s).val < t ∨ t+r ≤ i.val → f x i = f y i)

theorem Writes.refl (n : ℕ) : Writes 0 (id : Bits n → Bits n) := by
  refine ⟨fun x i j h => congrArg x (Fin.ext (by omega)),fun _ _ i h => by omega⟩

theorem Writes.append {f : Bits r → Bits s} (hf : Writes t f) (h : t+r ≤ s) (u : Bits n) :
    Writes t (fun x => join (f x) u) := by
  constructor
  · intro x i j e
    let q : Fin s := ⟨i.val,by omega⟩
    have hi : i = left s n q := Fin.ext rfl
    dsimp only
    rw [hi,join_left]
    exact hf.1 x q j e
  intro x y i hi
  obtain ⟨z,rfl⟩ := (finSumFinEquiv : Layout (s+n) s n).surjective i
  cases z with
  | inl j =>
    change join _ _ (left s n j) = join _ _ (left s n j)
    rw [join_left,join_left]
    exact hf.2 x y j hi
  | inr j =>
    change join _ _ (right s n j) = join _ _ (right s n j)
    rw [join_right,join_right]

theorem Writes.prepend {f : Bits r → Bits s} (hf : Writes t f) (u : Bits n) :
    Writes (n+t) (fun x => join u (f x)) := by
  constructor
  · intro x i j e
    let q : Fin s := ⟨i.val-n,by omega⟩
    have hi : i = right n s q := Fin.ext (show i.val = n+(i.val-n) by omega)
    dsimp only
    rw [hi,join_right]
    exact hf.1 x q j (show i.val-n = t+j.val by omega)
  intro x y i hi
  obtain ⟨z,rfl⟩ := (finSumFinEquiv : Layout (n+s) n s).surjective i
  cases z with
  | inl j =>
    change join _ _ (left n s j) = join _ _ (left n s j)
    rw [join_left,join_left]
  | inr j =>
    change join _ _ (right n s j) = join _ _ (right n s j)
    change n+j.val < n+t ∨ n+t+r ≤ n+j.val at hi
    rw [join_right,join_right]
    exact hf.2 x y j (by omega)

theorem crossed {f : Bits r → Bits s} (hf : Writes t f) (h : t+r ≤ s) (hu : r ≤ n)
    (x : Bits r) :
    PulseRoutePlace.transport (cross h hu)
      (attach (ket (f (zeros r))) (ReachPad hu (ket x))) =
      attach (ket (f x)) (ket (zeros n)) := by
  rw [ReachPad_ket,Select.attach_ket,Select.attach_ket,slot_ket,slot_ket,transport_ket]
  congr 1
  let y : Bits n := fun i => if hi : i.val < r then x ⟨i,hi⟩ else false
  change join (f (zeros r)) y ∘ (cross h hu).symm = join (f x) (zeros n)
  apply bits_ext
  · intro i
    rw [Function.comp_apply,join_left]
    by_cases hj : t ≤ i.val ∧ i.val < t+r
    · let j : Fin r := ⟨i.val-t,by omega⟩
      let l : Fin n := ⟨j.val,j.isLt.trans_le hu⟩
      have he : i.val = t+j.val := Nat.add_sub_of_le hj.1 |>.symm
      have ha : (cross h hu).symm (left s n i) = right s n l :=
        Fin.ext (show address s t r i.val = s+j.val by rw [he,moved h])
      rw [ha,join_right,hf.1 x i j he]
      exact dif_pos j.isLt
    have ha : (cross h hu).symm (left s n i) = left s n i :=
      Fin.ext (show address s t r i.val = i.val by unfold address;split_ifs <;> omega)
    rw [ha,join_left]
    exact hf.2 _ _ i (by omega)
  intro i
  rw [Function.comp_apply,join_right]
  by_cases hj : i.val < r
  · let j : Fin r := ⟨i.val,hj⟩
    let l : Fin s := ⟨t+i.val,by omega⟩
    have ha : (cross h hu).symm (right s n i) = left s n l := Fin.ext (sent h j)
    rw [ha,join_left,hf.1 _ l j rfl]
    rfl
  have ha : (cross h hu).symm (right s n i) = right s n i :=
    Fin.ext (show address s t r (s+i.val) = s+i.val by unfold address;split_ifs <;> omega)
  rw [ha,join_right]
  exact dif_neg hj

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Rotated
section

/-! Permit an additional, independently computed wire order in the
preparation. The permutation is extended by identities at each join. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along)
open RowMove (combine join_order)

def keep (n : ℕ) (e : Equiv.Perm (Fin s)) :=
  combine e (Equiv.refl (Fin n))

def Rotated (t : ℕ) (e : Equiv.Perm (Fin s)) (f : Bits r → Bits s) : Prop :=
  t+r ≤ s ∧ Writes t (fun x => f x ∘ e)

variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

theorem rotated (hw : Writes t f) (h : t+r ≤ s) (e : Equiv.Perm (Fin s)) :
    Rotated t e (fun x => f x ∘ e.symm) := by
  refine ⟨h,?_⟩
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hw

theorem Rotated.append (hf : Rotated t e f) (u : Bits n) :
    Rotated t (keep n e) (fun x => join (f x) u) := by
  refine ⟨hf.1.trans (Nat.le_add_right _ _),?_⟩
  simp only [keep,join_order]
  exact hf.2.append hf.1 u

theorem Rotated.prepend (hf : Rotated t e f) (u : Bits n) :
    Rotated (n+t) (along n e) (fun x => join u (f x)) := by
  refine ⟨by rw [Nat.add_assoc]; exact Nat.add_le_add_left hf.1 _,?_⟩
  simp only [along,join_order]
  exact hf.2.prepend u

theorem keep_attach (e : Equiv.Perm (Fin s)) (x : Space s) (y : Space n) :
    PulseRoutePlace.transport (keep n e) (attach x y) =
      attach (PulseRoutePlace.transport e x) y := by
  apply PiLp.ext
  intro i
  obtain ⟨v,w,rfl⟩ := UniformDigitCoin.join_surj i
  rw [transport_apply,keep,join_order,ClockLift.Bridge.value,ClockLift.Bridge.value,transport_apply]
  rfl

def bridge (h : t+r ≤ s) (hu : r ≤ n) (e : Equiv.Perm (Fin s)) :=
  (cross h hu).trans (keep n e)

theorem fused (hf : Rotated t e f) (hu : r ≤ n) (x : Bits r) :
    PulseRoutePlace.transport (bridge hf.1 hu e)
      (attach (ket (f (zeros r) ∘ e)) (ReachPad hu (ket x))) =
      attach (ket (f x)) (ket (zeros n)) := by
  have h : ∀ v, PulseRoutePlace.transport (bridge hf.1 hu e) v =
      PulseRoutePlace.transport (keep n e) (PulseRoutePlace.transport (cross hf.1 hu) v) := by
    intro v
    apply PiLp.ext
    intro i
    rfl
  rw [h,crossed hf.2 hf.1 hu x,keep_attach,transport_ket]
  simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock TM
section

/-! Constructive address generation for either side and its inverse circuit. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

def Computed (S : ℕ → ℕ) (E : ∀ z, Equiv.Perm (Fin (S z))) : Prop :=
  Fast S ∧ ∃ f : ℕ → ℕ → ℕ, Fast (fun z : ℕ × ℕ => f z.1 z.2) ∧
    ∀ z i, f z i.val = (E z i).val

variable {E : ∀ z, Equiv.Perm (Fin (S z))}

theorem Computed.before (he : Computed S E) (hn : Fast N) :
    Computed (fun z => N z+S z) (fun z => along (N z) (E z)) := by
  obtain ⟨hs,f,hf,h⟩ := he
  exact ⟨fadd hn hs,fun z => shift (N z) (f z),shift_fast (f:=f) hn hf,
    fun z => shift_val _ _ _ (h z)⟩

def last (s : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < s then f i else i

theorem last_val (n : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin s))
    (he : ∀ i, f i.val = (e i).val) (i : Fin (s+n)) : last s f i.val = (keep n e i).val := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin n ≃ _).surjective i
  rw [last,keep,combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (if j.val < s then f j.val else j.val) = _
    rw [if_pos j.isLt,he]
    rfl
  | inr j =>
    change (if s+j.val < s then _ else s+j.val) = _
    rw [if_neg (by omega)]
    rfl

theorem Computed.after (he : Computed S E) (hn : Fast N) :
    Computed (fun z => S z+N z) (fun z => keep (N z) (E z)) := by
  obtain ⟨hs,f,hf,h⟩ := he
  refine ⟨fadd hs hn,fun z => last (S z) (f z),?_,fun z => last_val _ _ _ (h z)⟩
  have i := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (nat_lt.comp (i.snd.pair (hs.comp i.fst))) hf i.snd

theorem Computed.fuse (he : Computed S E) (ht : Fast T) (hr : Fast R) (hn : Fast N)
    (h : ∀ z, T z+R z ≤ S z) (hu : ∀ z, R z ≤ N z) :
    Computed (fun z => S z+N z) (fun z => bridge (h z) (hu z) (E z)) := by
  have hc := cross_fast he.1 ht hr
  obtain ⟨hs,f,hf,hh⟩ := he.after hn
  refine ⟨hs,fun z i => f z (address (S z) (T z) (R z) i),?_,?_⟩
  · exact hf.comp ((fast_id (α:=ℕ × ℕ)).fst.pair hc)
  intro z i
  exact hh z (cross (h z) (hu z) i)

theorem Computed.generated (he : Computed S E)
    {C : ∀ z, Circuit (S z)} (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters _ (fun z => relabel (E z) (C z)) := by
  obtain ⟨hs,f,hf,hh⟩ := he
  exact ClockLift.Stripe.uniform E f hf hh hs hc

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Locate
section

/-! Keep track of the physical and unshuffled copies of one basis
packet through every slot used by the actual preparation. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

def Located (t : ℕ) (e : Equiv.Perm (Fin s)) (P Q : Bits r → Space s) : Prop :=
  t+r ≤ s ∧ (∀ x, P x = PulseRoutePlace.transport e (Q x)) ∧
  ∃ f : Bits r → Bits s, Writes t f ∧ ∀ x, Q x = ket (f x)

theorem Located.start (e : Equiv.Perm (Fin s)) (h : t+r ≤ s) (hf : Writes t f) :
    Located t e (fun x => PulseRoutePlace.transport e (ket (f x))) (fun x => ket (f x)) :=
  ⟨h,fun _ => rfl,f,hf,fun _ => rfl⟩

theorem Located.append (h : Located t e P Q) (u : Bits n) :
    Located t (keep n e) (fun x => slot (flat s n) u (P x))
      (fun x => slot (flat s n) u (Q x)) := by
  obtain ⟨hi,hp,g,hg,hq⟩ := h
  refine ⟨hi.trans (Nat.le_add_right _ _),?_,fun x => join (g x) u,hg.append hi u,?_⟩
  · intro x
    dsimp only
    rw [hp,← Select.attach_ket,← Select.attach_ket,keep_attach]
  intro x
  dsimp only
  rw [hq,slot_ket]
  rfl

theorem Located.blank (h : Located t e P Q) (n : ℕ) :
    Located t (keep n e) (fun x => clean s n (P x)) (fun x => clean s n (Q x)) := by
  obtain ⟨hi,hp,g,hg,hq⟩ := h
  refine ⟨hi.trans (Nat.le_add_right _ _),?_,fun x => join (g x) (zeros n),hg.append hi _,?_⟩
  · intro x
    dsimp only
    rw [hp,hq,transport_ket,clean_ket,clean_ket]
    have hw (v : Bits s) : attach (ket v) (ket (zeros n)) = ket (join v (zeros n)) := by
      rw [Select.attach_ket,slot_ket]
      rfl
    rw [← hw,← hw,keep_attach,transport_ket]
  intro x
  dsimp only
  rw [hq,clean_ket]

theorem prepend_word (u : Bits n) (v : Bits s) :
    slot (front n s) u (ket v) = ket (join u v) := by
  rw [slot_ket,front,GridFlagAux.pack_turn]
  rfl

theorem prepend_join (u : Bits n) (v : Bits s) :
    attach (ket u) (ket v) = ket (join u v) := by
  rw [Select.attach_ket,slot_ket]
  rfl

theorem Located.prepend (h : Located t e P Q) (u : Bits n) :
    Located (n+t) (along n e) (fun x => slot (front n s) u (P x))
      (fun x => slot (front n s) u (Q x)) := by
  obtain ⟨hi,hp,g,hg,hq⟩ := h
  refine ⟨by rw [Nat.add_assoc]; exact Nat.add_le_add_left hi _,?_,
    fun x => join u (g x),hg.prepend u,?_⟩
  · intro x
    dsimp only
    rw [hp,hq,transport_ket,prepend_word,prepend_word,← prepend_join,← prepend_join,
      Window.transport_prefix,transport_ket]
  intro x
  dsimp only
  rw [hq,prepend_word]

theorem Located.out (h : Located t e P Q) (hn : r ≤ n) (x : Bits r) :
    PulseRoutePlace.transport (bridge h.1 hn e) (attach (Q (zeros r)) (ReachPad hn (ket x))) =
      attach (P x) (ket (zeros n)) := by
  obtain ⟨hi,hp,g,hg,hq⟩ := h
  have h : ∀ v, PulseRoutePlace.transport (bridge hi hn e) v =
      PulseRoutePlace.transport (keep n e) (PulseRoutePlace.transport (cross hi hn) v) := by
    intro v
    apply PiLp.ext
    intro i
    rfl
  rw [h,hp,hq,hq,crossed hg hi hn x,keep_attach]

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Header
section

/-! Lift an actual seed packet through both schedule tables, the
selected headers, the matrix grid and the zero-filled fanout. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

def headerMap (A C a : ℝ) (dual : Bool) (x : Input) :=
  let b := Tape.work A C a dual x
  let v := along (Timed.clock A C x) (keep b (RawShuffle.perm a x))
  keep (Port.extra A C a dual x) (keep (Commands.extra A C a dual x) (keep b v))

def recorded (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Fin (Tape.index A C a dual x) → ℝ) (v : Bits (Timed.clock A C x))
    (w : Space (Opening.width a x)) :=
  Commands.endState A C a dual x (Select.result A C a dual x v θ w)

def loaded (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Fin (Tape.index A C a dual x) → ℝ) (v : Bits (Timed.clock A C x))
    (w : Space (Opening.width a x)) :=
  Series.readyWord A C a dual x θ v (recorded A C a dual x θ v w)

theorem Located.header (v : Bits (Timed.clock A C x))
    (θ : Fin (Tape.index A C a dual x) → ℝ)
    {P Q : Bits r → Space (Opening.width a x)}
    (h : Located t (RawShuffle.perm a x) P Q) :
    Located (Timed.clock A C x+t) (headerMap A C a dual x)
      (fun u => loaded A C a dual x θ v (P u))
      (fun u => loaded A C a dual x θ v (Q u)) := by
  have hp := (h.append (Select.words (Tape.depth A a x) θ)).prepend v
  have hu := hp.append (Select.words (Tape.depth A a x) (Select.take A C a dual x v θ))
  exact (hu.append (Commands.staticBits A C a dual x)).append (Port.snapshot A C a dual x v θ)

def extend (g r c : ℕ) (e : Equiv.Perm (Fin s)) :=
  let b := bytes r (2*c)
  keep (g*Cell.head r c) (keep 1 (keep (g*(span c+b)) (keep (g*b) e)))

theorem Located.controls {P Q : Bits u → Space (m+n*span c)}
    {e : Equiv.Perm (Fin (m+n*span c))}
    (h : Located t e P Q) (b : Fin g → Planes r (2*c)) :
    Located t (extend g r c e)
      (fun x => Active.input m n g r c b (P x)) (fun x => Active.input m n g r c b (Q x)) := by
  have hw := h.append (bundle (arrays b))
  exact ((hw.blank (g*(span c+bytes r (2*c)))).blank 1).blank (g*Cell.head r c)

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Order
section

/-! Order for the full input, calculated from the binary request. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

def order (A C a : ℝ) (dual : Bool) (z : ℕ) : Equiv.Perm (Fin (command A C a dual z)) :=
  extend (slots z) (rank z) (depth A a z) (headerMap A C a dual (Fan.Request.input z))

theorem setup (a : ℝ) :
    Computed (fun z => Opening.width a (Fan.Request.input z)) (fun z => RawShuffle.perm a (Fan.Request.input z)) := by
  have hj := fast_id (α:=ℕ × ℕ)
  refine ⟨(Opening.fast_width a).comp input_fast,fun z => RawShuffle.gateAddress (Fan.Request.input z),?_,?_⟩
  · have hx := Fan.Request.input_fast.comp hj.fst
    dsimp only [RawShuffle.gateAddress]
    exact RawShuffle.fast_address (RawShuffle.fast_count.comp hx) (RawShuffle.fast_n.comp hx)
      (RawShuffle.fast_bits.comp hx) (RawShuffle.fast_spare.comp hx) hj.snd
  intro z i
  exact RawShuffle.wires_address (RawShuffle.row (Fan.Request.input z)) i

theorem header_fast (A C a : ℝ) (dual : Bool) :
    Computed (fun z => Port.size A C a dual (Fan.Request.input z))
      (fun z => headerMap A C a dual (Fan.Request.input z)) := by
  have hb := (Tape.work_fast A C a dual).comp input_fast
  have ht := (Timed.clock_fast A C).comp input_fast
  have hd := (Commands.extra_fast A C a dual).comp input_fast
  have hp := (Port.extra_fast A C a dual).comp input_fast
  exact (((((setup a).after hb).before ht).after hb).after hd).after hp

theorem order_fast (A C a : ℝ) (dual : Bool) :
    Computed (command A C a dual) (order A C a dual) := by
  have hg := fmul slots_fast (planes_fast A a)
  have hd := fmul slots_fast (fadd (bits_fast A a) (planes_fast A a))
  have hh := fmul slots_fast (Cell.head_fast rank_fast (depth_fast A a))
  exact ((((header_fast A C a dual).after hg).after hd).after (fast_const 1)).after hh

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Replace
section

/-! The two word intervals before the raw-alphabet permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

def patch (t : ℕ) (u : Bits s) (v : Bits r) : Bits s :=
  fun i => if h : t ≤ i.val ∧ i.val < t+r then v ⟨i.val-t,by omega⟩ else u i

def takeWord (h : t+r ≤ s) (u : Bits s) : Bits r :=
  fun i => u ⟨t+i.val,by omega⟩

theorem read_patch (u : Bits s) : Writes t (patch (r:=r) t u) := by
  refine ⟨?_,?_⟩
  · intro x i j h
    rw [patch,dif_pos (by omega)]
    exact congrArg x (Fin.ext (show i.val-t = j.val by omega))
  intro x y i h
  rw [patch,patch,dif_neg (by omega),dif_neg (by omega)]

theorem patch_take (h : t+r ≤ s) (u : Bits s) : patch t u (takeWord h u) = u := by
  funext i
  unfold patch
  split
  · exact congrArg u (Fin.ext (show t+(i.val-t) = i.val by omega))
  rfl

theorem take_patch (h : t+r ≤ s) (u : Bits s) (x : Bits r) :
    takeWord h (patch t u x) = x := by
  funext i
  exact (read_patch u).1 x _ i rfl

def fromSide (side : Bool) (k b : ℕ) := if side then k*(b+1) else 0

theorem fit_word (side : Bool) (k l : ℕ) (h : p+w = b) :
    fromSide side k b + Unpack.raw (if side then l else k) p w ≤ dataSize k l b := by
  rw [Unpack.raw,h,dataSize,Nat.add_mul]
  cases side <;> simp [fromSide]

theorem bits_fit (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1) : groupBits z + localBits z = Opening.b (Fan.Request.input z) := by
  have h : localBits z ≤ Fan.Request.exponent z := min_le_left _ _
  rw [groupBits,Nat.sub_add_cancel h,Fan.Request.exponent,Fan.Request.level_eq z hL]
  rfl

def beginAt (side : Bool) (z : ℕ) := fromSide side (Fan.Request.input z).1 (Opening.b (Fan.Request.input z))
def raw (side : Bool) (z : ℕ) := Unpack.raw (population side z) (groupBits z) (localBits z)

theorem interval (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    beginAt side z + raw side z ≤ Opening.data (Fan.Request.input z) :=
  fit_word side _ _ (bits_fit z hL)

theorem raw_fast (side : Bool) : Fast (raw side) :=
  fmul (population_fast side) (fadd (fadd Rack.group_fast Rack.local_fast) (fast_const 1))

theorem begin_fast (side : Bool) : Fast (beginAt side) := by
  cases side
  · exact fast_const 0
  exact fmul input_fast.fst (fadd (Opening.fast_b.comp input_fast) (fast_const 1))

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Finite
section

/-! A total address calculation, also on malformed requests with L = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

def guarded (s t : ℕ) (hu : r ≤ n) : Equiv.Perm (Fin (s+n)) :=
  if h : t+r ≤ s then cross h hu else Equiv.refl _

def joinMap (t : ℕ) (hu : r ≤ n) (e : Equiv.Perm (Fin s)) :=
  (guarded s t hu).trans (keep n e)

theorem joinMap_eq (h : t+r ≤ s) (hu : r ≤ n) (e : Equiv.Perm (Fin s)) :
    joinMap t hu e = bridge h hu e := by
  rw [joinMap,guarded,dif_pos h]
  rfl

theorem Computed.grow {E : ∀ z, Equiv.Perm (Fin (S z))}
    (he : Computed S E) (ht : Fast T) (hr : Fast R) (hn : Fast N)
    (hu : ∀ z, R z ≤ N z) :
    Computed (fun z => S z+N z) (fun z => joinMap (T z) (hu z) (E z)) := by
  let addr (z i : ℕ) :=
    if T z + R z ≤ S z then address (S z) (T z) (R z) i else i
  have hi := fast_id (α:=ℕ × ℕ)
  have ha : Fast (fun q : ℕ × ℕ => addr q.1 q.2) :=
    A2TM.choose (EffectiveLibraryBinary.nat_le.comp
      (((fadd ht hr).comp hi.fst).pair (he.1.comp hi.fst)))
      (cross_fast he.1 ht hr) hi.snd
  have hb (z : ℕ) (j : Fin (S z+N z)) :
      addr z j.val = (guarded (S z) (T z) (hu z) j).val := by
    dsimp only [addr]
    by_cases h : T z+R z ≤ S z
    · rw [guarded,dif_pos h,if_pos h]
      rfl
    rw [guarded,dif_neg h,if_neg h]
    rfl
  obtain ⟨hs,f,hf,hh⟩ := he.after hn
  refine ⟨hs,fun z i => f z (addr z i),hf.comp (hi.fst.pair ha),?_⟩
  intro z i
  dsimp only
  rw [hb,hh]
  rfl

def atWord (A C : ℝ) (side : Bool) (z : ℕ) :=
  Timed.clock A C (Fan.Request.input z)+beginAt side z

theorem at_fast (A C : ℝ) (side : Bool) : Fast (atWord A C side) :=
  fadd ((Timed.clock_fast A C).comp input_fast) (begin_fast side)

def bank (A a : ℝ) (side : Bool) (z : ℕ) :=
  Unpack.bank (population side z) (slots z) (groupBits z) (localBits z)
    ((capacity z)^2) (slots z*block A a side z)

theorem room (A a : ℝ) (side : Bool) (z : ℕ) : raw side z ≤ bank A a side z :=
  Unpack.lower_bound _ _ _ _ _ _

def fusedMap (A C a : ℝ) (dual side : Bool) (z : ℕ) :=
  joinMap (atWord A C side z) (room A a side z) (order A C a dual z)

theorem bank_fast {Z : DigitalPulse.Arithmetic.Request → ℤ} (hZ : Fast Z)
    (A a : ℝ) (side : Bool) : Fast (bank A a side) := by
  have hb : Fast (fun z => (capacity z)^2) := by
    simp only [sq]
    exact fmul capacity_fast capacity_fast
  exact fadd (GroupFlat.room_fast (population_fast side) slots_fast Rack.group_fast Rack.local_fast hb)
    (fmul slots_fast (Rack.block_fast hZ A a side))

theorem fused_fast {Z : DigitalPulse.Arithmetic.Request → ℤ} (hZ : Fast Z)
    (A C a : ℝ) (dual side : Bool) :
    Computed (Rack.rawSize A C a dual side) (fusedMap A C a dual side) :=
  (order_fast A C a dual).grow (at_fast A C side) (raw_fast side) (bank_fast hZ A a side)
    (room A a side)

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Axis
section

/-! Identify both intervals with the original letter coordinates.
The offset on the right is the length of the entire first word. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

def component (k l s : ℕ) : (d : Bool) → WordPair k l s →
    Tableaux.Word (if d then l else k) (2*s)
  | false,q => q.1
  | true,q => q.2

theorem letter_left (u : Bits (dataSize k l (p+w))) (i : Fin k) :
    read (rows k (p+w+1)) (takeWord (fit_word false k l (rfl : p+w = p+w)) u) i =
      read (dataWires k l (p+w)) u (.inl i) := by
  funext j
  erw [read_at,read_at]
  apply congrArg u
  apply Fin.ext
  change 0+(j.val+(p+w+1)*i.val) = j.val+(p+w+1)*i.val
  exact Nat.zero_add _

theorem letter_right (u : Bits (dataSize k l (p+w))) (i : Fin l) :
    read (rows l (p+w+1)) (takeWord (fit_word true k l (rfl : p+w = p+w)) u) i =
      read (dataWires k l (p+w)) u (.inr i) := by
  funext j
  erw [read_at,read_at]
  apply congrArg u
  apply Fin.ext
  change k*(p+w+1)+(j.val+(p+w+1)*i.val) = j.val+(p+w+1)*(k+i.val)
  ring

theorem read_side (side : Bool) (h : p+w = b) (u : Bits (dataSize k l b)) :
    Unpack.axis (if side then l else k) p w (takeWord (fit_word side k l h) u) =
      component k l (2^p*2^w) side
        (pairIndex k l ((pow_add 2 p w).symm.trans (congrArg (2^·) h)) u) := by
  subst b
  cases side
  · funext i
    exact congrArg (letterIndex (pow_add 2 p w).symm) (letter_left u i)
  funext i
  exact congrArg (letterIndex (pow_add 2 p w).symm) (letter_right u i)

def payload (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u : Bits (Opening.data (Fan.Request.input z))) :
    Source (groupBits z) (localBits z) (population side z) :=
  Unpack.axis _ _ _ (takeWord (interval side z hL) u)

theorem payload_eq (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u : Bits (Opening.data (Fan.Request.input z))) :
    let x := Fan.Request.input z
    let p := groupBits z
    let w := localBits z
    payload side z hL u = component x.1 x.2.1 (2^p*2^w) side
      (pairIndex x.1 x.2.1 ((pow_add 2 p w).symm.trans (congrArg (2^·) (bits_fit z hL))) u) :=
  read_side side (bits_fit z hL) u

theorem returned (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u : Bits (Opening.data (Fan.Request.input z))) :
    patch (beginAt side z) u (Unpack.plain (payload side z hL u)) = u := by
  rw [payload,Unpack.plain_axis]
  exact patch_take (interval side z hL) u

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Program
section

/-! This middle list consumes the already prepared word and headers.
No copy of the input or fresh command preparation is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open GridPrinter.Request (key parse parse_fast parse_key tag)
open TMPlaceCore (fast_unsigned)

def passive (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (Port.size A C a dual x) := []

theorem passive_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform GridPrinter.Request.parameters _ (passive A C a dual) := by
  have hk := Retained.Printer.read_key tag (n:=Port.size A C a dual) (passive A C a dual)
  have he := (fast_unsigned.comp ((Port.size_fast A C a dual).comp parse_fast)).apply
    (u:=fun t : Input × ℕ => key t.1) hk
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro t
  refine ⟨[],List.Forall₂.nil,?_⟩
  rw [parse_key,List.flatten_nil,List.append_nil]
  rfl

def slice (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z : ℕ) :=
  relabel (fusedMap A C a dual side z) (Rack.raw Z A C a dual side (passive A C a dual) z)

theorem printed (A C a : ℝ) (dual side : Bool) (hZ : Fast Z) :
    let W := Rack.rawSize A C a dual side
    let U := slice Z A C a dual side
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by
  have hu := Rack.raw_uniform side hZ (passive_uniform A C a dual)
  have he := (fused_fast hZ A C a dual side).generated hu.2.1
  exact ⟨hu.1,he,TMAdjoint.uniform_dagger he⟩

theorem slice_price (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z : ℕ) :
    (slice Z A C a dual side z).length =
      (Rack.raw Z A C a dual side (passive A C a dual) z).length :=
  relabel_length _ _

theorem slice_trace {F : Circuit d} {n : ℕ}
    (h : Trace F (Rack.raw Z A C a dual side (passive A C a dual) z) n) :
    Trace F (slice Z A C a dual side z) n := Trace.permute _ h

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Packet
section

/-! Construct the packet that occurs for a time basis state and a term
in the seeded pair-space sum. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

def Packet (A C a : ℝ) (dual : Bool) (x : Input) :=
  (Fin (Tape.index A C a dual x) → ℝ) × Bits (Timed.clock A C x) ×
    Bits (Opening.seed a x) × Bits (Opening.data x)

namespace Packet
def times (p : Packet A C a dual x) := p.1
def time (p : Packet A C a dual x) := p.2.1
def seed (p : Packet A C a dual x) := p.2.2.1
def data (p : Packet A C a dual x) := p.2.2.2

variable (p : Packet A C a dual x)

def keyed (p : Packet A C a dual x) (u : Bits (Opening.data x)) :=
  ket (join u p.seed)

def rawState (p : Packet A C a dual x) (u : Bits (Opening.data x)) :=
  loaded A C a dual x p.times p.time (p.keyed u)

def prepared (p : Packet A C a dual x) (u : Bits (Opening.data x)) :=
  loaded A C a dual x p.times p.time (PulseRoutePlace.transport (RawShuffle.perm a x) (p.keyed u))

theorem prefixed (p : Packet A C a dual x) (h : t+r ≤ Opening.data x) :
    Located (Timed.clock A C x+t) (headerMap A C a dual x)
      (fun i : Bits r => p.prepared (patch t p.data i))
      (fun i : Bits r => p.rawState (patch t p.data i)) := by
  have hh := (read_patch (r:=r) (t:=t) p.data).append h p.seed
  have hp := Located.start (RawShuffle.perm a x)
    (h.trans (Nat.le_add_right _ (Opening.seed a x))) hh
  exact hp.header p.time p.times

abbrev Matrices (A a : ℝ) (z : ℕ) :=
  Fin (slots z) → Planes (rank z) (2*depth A a z)

def inlet (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z) :=
  Active.input (Commands.size A C a dual (Fan.Request.input z))
    (Tape.index A C a dual (Fan.Request.input z)) (slots z) (rank z) (depth A a z) b

variable (q : Packet A C a dual (Fan.Request.input z))

def shown (q : Packet A C a dual (Fan.Request.input z)) (b : Matrices A a z)
    (u : Bits (Opening.data (Fan.Request.input z))) :=
  inlet A C a dual z b (q.prepared u)

def erased (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) (b : Matrices A a z) :=
  inlet A C a dual z b (q.rawState (patch (beginAt side z) q.data (zeros (raw side z))))

theorem placed (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) :
    Located (atWord A C side z) (order A C a dual z)
      (fun i : Bits (raw side z) => q.shown b (patch (beginAt side z) q.data i))
      (fun i : Bits (raw side z) =>
        inlet A C a dual z b (q.rawState (patch (beginAt side z) q.data i))) :=
  Located.controls (m:=Commands.size A C a dual (Fan.Request.input z))
    (n:=Tape.index A C a dual (Fan.Request.input z)) (q.prefixed (interval side z hL)) b

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Bounds
section

/-! Forward and reverse errors on the actual live-word coordinates,
including the simultaneous interference of the returned row amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

variable {ι : Type*} [Fintype ι]

def entered (n : ℕ) (P : Bits r → Space s) (x : Bits r) :=
  attach (P x) (ket (zeros n))

def replaced (n : ℕ) (P : Bits r → Space s) (a : ι → ℂ) (f : ι → Bits r) :=
  ∑ i, a i • entered n P (f i)

theorem Located.output (h : Located t e P Q) (hn : r ≤ n) (a : ι → ℂ) (f : ι → Bits r) :
    PulseRoutePlace.transport (joinMap t hn e)
      (attach (Q (zeros r)) (ReachPad hn (∑ i, a i • ket (f i)))) =
      replaced n P a f := by
  rw [joinMap_eq h.1]
  simp only [replaced,entered,map_sum,map_smul,Reassemble.distribute,h.out]

theorem Located.norm (h : Located t e P Q) (x : Bits r) : ‖Q x‖ = 1 := by
  obtain ⟨_,_,g,_,hg⟩ := h
  rw [hg]
  simp [ket]

theorem Located.transfer (h : Located t e P Q) (hn : r ≤ n) (C : Circuit (s+n))
    (x : Bits r) (a : ι → ℂ) (f : ι → Bits r) :
    let U := relabel (joinMap t hn e) C
    let d := ‖run C (attach (Q (zeros r)) (ReachPad hn (ket x))) -
      attach (Q (zeros r)) (ReachPad hn (∑ i, a i • ket (f i)))‖
    ‖run U (entered n P x)-replaced n P a f‖ = d ∧
    ‖run (dagger U) (replaced n P a f)-entered n P x‖ = d := by
  intro U d
  have hi : PulseRoutePlace.transport (joinMap t hn e)
      (attach (Q (zeros r)) (ReachPad hn (ket x))) = entered n P x := by
    rw [joinMap_eq h.1]
    exact h.out hn x
  have hu : ‖run U (entered n P x)-replaced n P a f‖ = d := by
    rw [← hi,← h.output hn a f]
    unfold U
    rw [run_relabel,← map_sub,LinearIsometryEquiv.norm_map]
  refine ⟨hu,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run U) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hu

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Clock
section

/-! Apply the shared header theorem to the calibrated generated tensor
implementation. The table is loaded only once. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

def legal (q : Packet A C a dual (Fan.Request.input z)) :=
  Select.Controls A C a dual (Fan.Request.input z) q.times ∧
    Commands.Records A C a dual (Fan.Request.input z) q.times

def word (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) :=
  patch (beginAt side z) q.data (zeros (raw side z))

def tag (q : Packet A C a dual (Fan.Request.input z)) :=
  Series.duration A C a dual (Fan.Request.input z) q.times q.time

theorem timed (side : Bool) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Series.bound (Commands.size A C a dual (Fan.Request.input z))
      (Tape.index A C a dual (Fan.Request.input z))
      (slots z) (limit z) (labels side z) (alphabet z) (rank z) (capacity z)
      (Request.rounds z) (depth A a z) (Rack.workspace A a z)
      (Rack.core Z A C a dual side (passive A C a dual) z) (q.rawState (q.word side))
      dual (Series.label A C a dual (Fan.Request.input z)) q.tag
      (Series.size A C a dual (Fan.Request.input z)) (Request.groups z) (Request.room z H.1)
      (Request.error A a z) := by
  obtain ⟨h,hw⟩ := Request.calibrate hZ ha hA z H hD (gates A a z) (Device.solved ha hA z H.1)
  let _ : NeZero (rank z) := ⟨(Request.positive_rank z).ne'⟩
  exact Series.steady (x:=Fan.Request.input z) (h:=h) hw (Real.exp_pos _).le
    (labels side z) (alphabet z) (slots_pos z) hq.2 hq.1 q.time
    (recorded A C a dual (Fan.Request.input z) q.times q.time (q.keyed (q.word side)))

theorem addressed (starting : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (e : slots z = 2^groupBits z) :
    Reassemble.holds (d₀:=Commands.size A C a dual (Fan.Request.input z))
      (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z)
      (u:=alphabet z) (j:=Request.rounds z) (N:=Rack.workspace A a z)
      (w:=localBits z) starting (Request.room z H.1) e
      (Rack.raw Z A C a dual side (passive A C a dual) z) (q.rawState (q.word side))
      dual (Series.label A C a dual (Fan.Request.input z)) q.tag
      (Series.size A C a dual (Fan.Request.input z)) (Request.error A a z) :=
  Reassemble.from_clock (d₀:=Commands.size A C a dual (Fan.Request.input z))
    (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z)
    (j:=Request.rounds z) (N:=Rack.workspace A a z) (w:=localBits z)
    starting (Rack.letters z) (Request.room z H.1) e
    (Rack.core Z A C a dual side (passive A C a dual) z)
    (q.rawState (q.word side)) (timed side hq hZ ha hA H hD)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Rows
section

/-! Scatter the evolved rows into the original alphabet, leaving the
rest of the prepared state, including the other word, on its own wires. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

def insertion (b n : ℕ) (e : m = 2^p) (x : Source p w k) (y : Board K k m w c)
    (P : Bits (Unpack.raw k p w) → Space s) :=
  replaced (Unpack.bank k m p w (b^2) (m*n)) P (amplitude b y)
    (fun f : Parts w (counts y) => plain (Reassemble.out (b^2) (table p m e) x f))

theorem Located.rows {P Q : Bits (Unpack.raw k p w) → Space s}
    (h : Located t e P Q) (b n : ℕ) (he : m = 2^p) (x : Source p w k)
    (y : Board K k m w c) (C : Circuit (s+Unpack.bank k m p w (b^2) (m*n))) :
    let U := relabel (joinMap t (lower_bound k m p w (b^2) (m*n)) e) C
    let d := ‖Model.run C (reg k m p w b n x (Q (zeros _))) - dense b n he x (Q (zeros _)) y‖
    let i := entered (Unpack.bank k m p w (b^2) (m*n)) P (plain x)
    let o := insertion b n he x y P
    ‖Model.run U i-o‖ = d ∧ ‖Model.run (dagger U) o-i‖ = d :=
  h.transfer (lower_bound k m p w (b^2) (m*n)) C (plain x) (amplitude b y)
    (fun f : Parts w (counts y) => plain (Reassemble.out (b^2) (table p m he) x f))

namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

abbrev DataState (z : ℕ) := Bits (Opening.data (Fan.Request.input z))
abbrev Last (A a : ℝ) (side : Bool) (z : ℕ) :=
  Board (limit z) (population side z) (slots z) (localBits z) (depth A a z)

def write (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (b : Matrices A a z) (u : Bits (raw side z)) :=
  q.shown b (patch (beginAt side z) q.data u)

def initial (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) (b : Matrices A a z) :=
  attach (q.shown b q.data) (ket (zeros (bank A a side z)))

def output (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) (b : Matrices A a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (y : Last A a side z) :=
  insertion (capacity z) (block A a side z) he (payload side z hL q.data) y (q.write side b)

theorem uncut (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (b : Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    entered (bank A a side z) (q.write side b) (plain (payload side z hL q.data)) =
      q.initial side b := by
  unfold entered write initial
  erw [returned]

theorem unit (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (b : Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) : ‖q.erased side b‖ = 1 :=
  (q.placed side hL b).norm (zeros _)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Load
section

/-! Load the headers and pair state exactly once, while preserving the
actual sampled control words. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

def loader (g r c n : ℕ) (V : Circuit s) :=
  let u := bytes r (2*c)
  place (flat _ n) (place (flat _ (g*Cell.head r c)) (place (flat _ 1)
    (place (flat _ (g*(span c+u))) (place (flat _ (g*u)) V))))

theorem loaded_once (n : ℕ) (b : Fin g → Planes r (2*c)) (W : Circuit (m+p*span c))
    (x : Space (m+p*span c)) :
    Model.run (loader g r c n W) (attach (Active.input m p g r c b x) (ket (zeros n))) =
      attach (Active.input m p g r c b (Model.run W x)) (ket (zeros n)) := by
  rw [Select.attach_ket,Select.attach_ket,loader,ShuffleLift.slot_run]
  unfold Active.input inlet ClockLift.start Fan.start
  rw [Fan.first,Fan.first,Fan.first,ShuffleLift.slot_run]

theorem loader_price (g r c n : ℕ) (V : Circuit s) :
    (loader g r c n V).length = V.length := by
  simp only [loader,place_length]

def placePreparation (A C a : ℝ) (dual side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    Circuit (Rack.rawSize A C a dual side z) :=
  loader (slots z) (rank z) (depth A a z) (bank A a side z) (W (Fan.Request.input z))

theorem place_uniform (side : Bool) (hZ : Fast Z)
    (hW : Generation.Uniform GridPrinter.Request.parameters _ W) :
    Generation.Uniform parameters _ (placePreparation A C a dual side W) := by
  have h := Fan.Request.pull input_fast hW
  have hu := uniform_flat h (fun z => slots z*planesPerRow A a z) (Request.lead_fast A C a dual)
  have hb := fadd (Request.lead_fast A C a dual)
    (fmul slots_fast (fadd (bits_fast A a) (planes_fast A a)))
  have hd := uniform_flat hu (fun z => slots z*(bitsPerRow A a z+planesPerRow A a z)) hb
  have he := uniform_flat hd (fun _ => 1) (Request.base_fast A C a dual)
  have hh := uniform_flat he (fun z => slots z*Cell.head (rank z) (depth A a z)) (Rack.command_fast A C a dual)
  exact uniform_flat hh (bank A a side) (fadd (Rack.command_fast A C a dual) (bank_fast hZ A a side))

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Aligned
section

/-! Equalities of two errors after the active-wire substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

def Same (V U : Circuit n) (i o i' o' : Space n) :=
  let d := ‖Model.run V i'-o'‖
  ‖Model.run U i-o‖ = d ∧ ‖Model.run (dagger U) o-i‖ = d

theorem Located.aligned {P Q : Bits (Unpack.raw k p w) → Space s}
    (h : Located t e P Q) (b n : ℕ) (he : m = 2^p) (x : Source p w k)
    (y : Board K k m w c) (C : Circuit (s+Unpack.bank k m p w (b^2) (m*n)))
    (i : Space (s+Unpack.bank k m p w (b^2) (m*n)))
    (hi : entered (Unpack.bank k m p w (b^2) (m*n)) P (plain x) = i) :
    Same C (relabel (joinMap t (lower_bound k m p w (b^2) (m*n)) e) C)
      i (insertion b n he x y P) (reg k m p w b n x (Q (zeros _))) (dense b n he x (Q (zeros _)) y) := by
  subst i
  exact h.rows b n he x y C

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Wrap
section

/-! A single preparation and its literal inverse surround the complete
stream. This is the same circuit on every basis branch. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

def close (V U : Circuit n) := V ++ U ++ dagger V

theorem closed (V U : Circuit n) (i o : Space n) :
    let C := close V U
    let y := Model.run (dagger V) o
    let x := Model.run V i
    ‖Model.run C i-y‖ = ‖Model.run U x-o‖ ∧
      ‖Model.run (dagger C) y-i‖ = ‖Model.run (dagger U) o-x‖ := by
  intro C y x
  have h : ‖Model.run C i-y‖ = ‖Model.run U x-o‖ := by
    unfold C close y x
    rw [run_append,run_append,← map_sub,LinearIsometryEquiv.norm_map]
  refine ⟨h,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (Model.run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,h,run_dagger]
  conv_rhs =>
    rw [← LinearIsometryEquiv.norm_map (Model.run U) (_-_),map_sub,
      LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem marked {F : Circuit d} {U : Circuit n} (V : Circuit n) (h : Trace F U k) :
    Trace F (close V U) k := DigitalPulse.Edge.Guard.both_sides V h

def session (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :=
  close (placePreparation A C a dual side W z) (slice Z A C a dual side z)

theorem session_uniform (side : Bool) (hZ : Fast Z)
    (hW : Generation.Uniform GridPrinter.Request.parameters _ W) :
    let S := Rack.rawSize A C a dual side
    let U := session Z A C a dual side W
    Fast S ∧ Generation.Uniform parameters S U ∧
      Generation.Uniform parameters S (fun z => dagger (U z)) := by
  have hv := place_uniform side hZ hW
  have hu := printed A C a dual side hZ
  have hw := TMAdjoint.uniform_append (TMAdjoint.uniform_append hv hu.2.1) (TMAdjoint.uniform_dagger hv)
  exact ⟨hu.1,hw,TMAdjoint.uniform_dagger hw⟩

theorem close_length (V U : Circuit n) {p q : ℕ} (h : V.length = p) (hh : U.length = q) :
    (close V U).length = p+q+p := by
  rw [close,List.length_append,List.length_append,dagger_cost,h,hh]

theorem session_price (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (session Z A C a dual side W z).length =
      (W (Fan.Request.input z)).length +
      (Rack.raw Z A C a dual side (passive A C a dual) z).length +
      (W (Fan.Request.input z)).length :=
  close_length (placePreparation A C a dual side W z) (slice Z A C a dual side z)
    (loader_price (slots z) (rank z) (depth A a z) (bank A a side z) (W (Fan.Request.input z)))
    (slice_price Z A C a dual side z)

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Merge
section

/-! The same error on the physical registers, at a specified retained time. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

def into (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) :=
  Reassemble.reg (population side z) (slots z) (groupBits z) (localBits z)
    (capacity z) (block A a side z) (payload side z hL q.data) (q.erased side b)

def fromRows (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z)
    (he : slots z = 2^groupBits z) (y : Last A a side z) :=
  Reassemble.dense (capacity z) (block A a side z) he (payload side z hL q.data)
    (q.erased side b) y

theorem identity (Z : Request → ℤ) (q : Packet A C a dual (Fan.Request.input z))
    (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (b : Matrices A a z) (he : slots z = 2^groupBits z) (y : Last A a side z) :
    Same (Rack.raw Z A C a dual side (passive A C a dual) z)
      (slice Z A C a dual side z) (q.initial side b) (q.output side b hL he y)
      (q.into side hL b) (q.fromRows side hL b he y) := by
  have h : Located (atWord A C side z) (order A C a dual z)
      (q.write side b) (fun i : Bits (Unpack.raw (population side z) (groupBits z) (localBits z)) =>
        inlet A C a dual z b (q.rawState (patch (beginAt side z) q.data i))) :=
    q.placed side hL b
  exact Located.aligned (k:=population side z) (p:=groupBits z) (w:=localBits z)
    (P:=q.write side b) h (capacity z) (block A a side z) he (payload side z hL q.data) y
    (Rack.raw Z A C a dual side (passive A C a dual) z) (q.initial side b) (q.uncut side b hL)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Expansion
section

/-! Resolve every basis term of the actual transported prepared vector.
This keeps the original coefficients, including the seed weights. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet

def readKey (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (b : Bits (Opening.width a x)) : Packet A C a dual x :=
  let e := splitBits (flat (Opening.data x) (Opening.seed a x)) b
  (θ,t,e.1,e.2)

theorem read_back (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (b : Bits (Opening.width a x)) :
    let p := readKey A C a dual x θ t b
    p.keyed p.data = ket b := by
  exact congrArg ket ((splitBits (flat (Opening.data x) (Opening.seed a x))).symm_apply_apply b)

def preparedState (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (X : Space (Opening.width a x)) :=
  loaded A C a dual x θ t (PulseRoutePlace.transport (RawShuffle.perm a x) X)

theorem alongTerm (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (b : Bits (Opening.width a x)) :
    let p := readKey A C a dual x θ t b
    preparedState A C a dual x θ t (ket b) = p.prepared p.data := by
  intro p
  have he : p.keyed p.data = ket b := read_back θ t b
  rw [Packet.prepared,he]
  rfl

def prepareMap (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x)) :
    Space (Opening.width a x) →ₗᵢ[ℂ] Space (Port.size A C a dual x) :=
  let τ := Tape.depth A a x
  let s := Tape.work A C a dual x
  let n := Opening.width a x
  let base := (PulseRoutePlace.transport (RawShuffle.perm a x)).toLinearIsometry
  let w := (slot (flat n s) (Select.words τ θ)).comp base
  let u := (slot (front (Timed.clock A C x) (n+s)) t).comp w
  let r := (slot (flat (Tape.width A C a dual x) s)
    (Select.words τ (Select.take A C a dual x t θ))).comp u
  (Port.withPort A C a dual x t θ).comp ((Commands.endState A C a dual x).comp r)

theorem decompose (θ : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (X : Space (Opening.width a x)) :
    preparedState A C a dual x θ t X =
      ∑ b, X b • (let p := readKey A C a dual x θ t b; p.prepared p.data) := by
  have he : preparedState A C a dual x θ t X =
      ∑ b, X b • preparedState A C a dual x θ t (ket b) := by
    let F := prepareMap A C a dual x θ t
    change F X = ∑ b, X b • F (ket b)
    conv_lhs => rw [← NandCompiler.expand X]
    simp only [map_sum,map_smul]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => X i • v) (alongTerm θ t i)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Trace
section

/-! Both directions retain the annotated tensor calls. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

open DigitalPulse.Edge.Echo.Local (selected)
open DigitalPulse.Edge.Guard (inverted)

theorem pass {F : Circuit d} {n : ℕ} (W : ∀ x, Circuit (Port.size A C a dual x))
    (h : Trace F (Rack.core Z A C a dual side (passive A C a dual) z) n) :
    Trace F (session Z A C a dual side W z) n := by
  have hm := Rack.transfer (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (side:=side) (V:=passive A C a dual) (z:=z) h
  have ht := Rack.raw_trace (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (side:=side) (V:=passive A C a dual) (z:=z) hm
  exact marked (placePreparation A C a dual side W z)
    (slice_trace (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual) (side:=side) (z:=z) ht)

def charged (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Prop :=
  let U := session Z A C a dual side W z
  let n := Series.uses A C a dual z
  let T := gates A a z
  Trace (trigger T) U n ∧ Trace (dagger (trigger T)) (dagger U) n ∧
    Trace (dagger T) U n ∧ Trace T (dagger U) n ∧ Trace (selected T) U n

theorem pricing (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : charged Z A C a dual side W z := by
  obtain ⟨hb,_,ht,_,hs,_⟩ := Series.traced Z A C a dual side (passive A C a dual) z (gates A a z)
  have h₁ := pass (Z:=Z) (side:=side) (z:=z) W hb
  have h₂ := pass (Z:=Z) (side:=side) (z:=z) W ht
  have h₃ := inverted h₂
  rw [TMAdjoint.involutive] at h₃
  exact ⟨h₁,inverted h₁,h₂,h₃,pass (Z:=Z) (side:=side) (z:=z) W hs⟩

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Normalize
section

/-! Actual word evolution through the gate list, with a common schedule
table and concrete tensor solver. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

abbrev Grid (A a : ℝ) (z : ℕ) :=
  Axis (2^groupBits z) (2^localBits z) → ZMod (2^(2*depth A a z))

def view (he : slots z = 2^groupBits z) (b : Grid A a z) : Matrices A a z :=
  observed (Fin.cast he) b

def finalRows (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (hk : population side z ≤ limit z)
    (he : slots z = 2^groupBits z) (v : Point (2^groupBits z) (2^localBits z)) :
    Last A a side z :=
  lastLine (capacity z) (depth A a z) hk he (payload side z hL q.data) dual
    (Series.label A C a dual (Fan.Request.input z)) q.tag v
    (Series.size A C a dual (Fan.Request.input z))

def clear (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (he : slots z = 2^groupBits z) (v : Point (2^groupBits z) (2^localBits z)) :=
  Reassemble.valid (w:=localBits z) (Request.room z H.1) he (payload side z hL q.data)
    (depth A a z) (Request.rounds z) (Series.size A C a dual (Fan.Request.input z))
    dual (Series.label A C a dual (Fan.Request.input z)) q.tag v

def amount (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  Series.size A C a dual (Fan.Request.input z) * (slots z * Request.error A a z)

def Distance (U : Circuit n) (x y : Space n) : ℝ := ‖Model.run U x-y‖

theorem normalize {U : Circuit n} {x y : Space n} {r d : ℝ} {w : Space m}
    (h : ‖Model.run U x-y‖ ≤ r*(‖w‖*d) ∧ ‖Model.run (dagger U) y-x‖ ≤ r*(‖w‖*d))
    (hw : ‖w‖ = 1) : Distance U x y ≤ r*d := by
  rw [hw,one_mul] at h
  exact h.1

def UnitSpace (x : Space n) : Prop := ‖x‖ = 1

theorem unit_erased (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (b : Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    UnitSpace (q.erased side b) := q.unit side b hL

theorem normalized_result {d₀ n₀ j L N : ℕ}
    {hk : k ≤ K} {hr : 2*2^w ≤ b} {e : m = 2^p}
    {U : Circuit (Reassemble.frame d₀ n₀ m w c +
      (GroupFlat.room k m p w (b^2) + m*Window.span k m K w u b j c N))}
    {X : Space (d₀+n₀*span c)}
    {y : ℕ → PulseChoice} {t : ℕ → ℝ} {δ : ℝ}
    (h : Reassemble.holds (d₀:=d₀) (n₀:=n₀) (j:=j) (N:=N) (c:=c) (u:=u)
      hk hr e U X dual y t L δ)
    (x : Source p w k) (z : Axis (2^p) (2^w) → ZMod (2^(2*c))) (v : Point (2^p) (2^w))
    (hz : v ∈ box z) (hv : Reassemble.valid hr e x c j L dual y t v)
    (hu : UnitSpace (Reassemble.sampled d₀ n₀ w c e z X)) :
    let W := Reassemble.sampled d₀ n₀ w c e z X
    let n := Window.span k m K w u b j c N
    let a := reg k m p w b n x W
    let o := dense b n e x W (lastLine b c hk e x dual y t v L)
    Distance U a o ≤ L*(m*δ) := by
  intro W n a o
  exact normalize (U:=U) (x:=a) (y:=o) (w:=W) (r:=L) (d:=m*δ) (h x z v hz hv) hu

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Readout
section

/-! Every basis coefficient of the prepared endpoint reaches the
actual command and matrix register, without measuring the seed. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet
open RationalPair (library)
variable {j L : ℕ}

def vector (a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (v : State k l j d) : Space (Opening.width a (k,l,L,d,j)) :=
  let e : 2^Opening.b (k,l,L,d,j) = 2^HaarFinalParam.bits L countPower d := rfl
  let h := hj.trans (RawShuffle.space_ready e)
  let hv := pad k l (OriginalAlphabet.inside h) (RawShuffle.space_ready e) v
  packets e (Hot.key e hL a)
    (seededData dual (library.sampler e hL a) (Opening.dressed h flip hv))

theorem at_port (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (θ : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (he : Fan.delivers A C a dual flip k l hL hj θ V)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :
    Model.run V (Fan.raw A C a dual hj t v) =
      preparedState A C a dual (k,l,L,d,j) θ t (vector a dual flip hL hj v) :=
  he t v

def attachAll (m p g r c n : ℕ) (b : Fin g → Planes r (2*c)) (x : Space (m+p*span c)) :=
  attach (Active.input m p g r c b x) (ket (zeros n))

theorem attach_sum {ι : Type} [Fintype ι]
    (m p g r c n : ℕ) (b : Fin g → Planes r (2*c)) (a : ι → ℂ) (x : ι → Space (m+p*span c)) :
    attachAll m p g r c n b (∑ i, a i • x i) = ∑ i, a i • attachAll m p g r c n b (x i) := by
  simp only [attachAll,Select.attach_ket,Active.input,ClockLift.inlet,ClockLift.start,
    Fan.start,pre,Fan.body,ClockLift.carry,ClockLift.size,map_sum,map_smul]

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Estimate
section

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

theorem price (hk : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : Point (2^groupBits z) (2^localBits z)) (hv : v ∈ box b)
    (hc : q.clear side hL H he v) :
    Distance (Rack.raw Z A C a dual side (passive A C a dual) z)
      (q.into side hL (view (A:=A) (a:=a) he b))
      (q.fromRows side hL (view (A:=A) (a:=a) he b) he (q.finalRows side hL hk he v)) ≤
      amount A C a dual z := by
  exact normalized_result (d₀:=Commands.size A C a dual (Fan.Request.input z))
    (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z) (w:=localBits z)
    (j:=Request.rounds z) (N:=Rack.workspace A a z) (u:=alphabet z)
    (addressed hk hq hZ ha hA H hD he) (payload side z hL q.data)
    b v hv hc (q.unit_erased side (view (A:=A) (a:=a) he b) hL)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Channel
section

/-! Run the physical printed prefix, not an externally supplied
command state, before the word-routing and tensor stream. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet
variable {j L : ℕ}

def portIn (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (w : Space (Port.size A C a dual (Fan.Request.input z))) :
    Space (Rack.rawSize A C a dual side z) :=
  attachAll (Commands.size A C a dual (Fan.Request.input z))
    (Tape.index A C a dual (Fan.Request.input z)) (slots z) (rank z) (depth A a z)
    (bank A a side z) b w

theorem route_sum (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    {ι : Type} [Fintype ι] (α : ι → ℂ)
    (v : ι → Space (Port.size A C a dual (Fan.Request.input z))) :
    portIn A C a dual side z b (∑ i, α i • v i) =
      ∑ i, α i • portIn A C a dual side z b (v i) :=
  attach_sum (Commands.size A C a dual (Fan.Request.input z))
    (Tape.index A C a dual (Fan.Request.input z)) (slots z) (rank z) (depth A a z)
    (bank A a side z) b α v

theorem front_applied (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (W : ∀ x, Circuit (Port.size A C a dual x))
    (v : Space (Port.size A C a dual (Fan.Request.input z))) :
    Model.run (placePreparation A C a dual side W z) (portIn A C a dual side z b v) =
      portIn A C a dual side z b (Model.run (W (Fan.Request.input z)) v) :=
  loaded_once (m:=Commands.size A C a dual (Fan.Request.input z))
    (p:=Tape.index A C a dual (Fan.Request.input z))
    (bank A a side z) b (W (Fan.Request.input z)) v

def term (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Fin (Tape.index A C a dual (Fan.Request.input z)) → ℝ)
    (t : Bits (Timed.clock A C (Fan.Request.input z)))
    (i : Bits (Opening.width a (Fan.Request.input z))) :=
  readKey A C a dual (Fan.Request.input z) θ t i

def emit {x : Input} (F : Space (Port.size A C a dual x) → Space n)
    (θ : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x)) (X : Space (Opening.width a x)) :=
  ∑ i, X i • F (let p := readKey A C a dual x θ t i; p.prepared p.data)

def series (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (θ : Fin (Tape.index A C a dual (Fan.Request.input z)) → ℝ)
    (t : Bits (Timed.clock A C (Fan.Request.input z)))
    (X : Space (Opening.width a (Fan.Request.input z))) :
    Space (Rack.rawSize A C a dual side z) :=
  emit (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (portIn A C a dual side z b) θ t X

theorem dispatch {x : Input}
    (F : Space (Port.size A C a dual x) → Space n)
    (hf : ∀ (α : Bits (Opening.width a x) → ℂ)
      (v : Bits (Opening.width a x) → Space (Port.size A C a dual x)),
      F (∑ i, α i • v i) = ∑ i, α i • F (v i))
    (θ : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x)) (X : Space (Opening.width a x)) :
    F (preparedState A C a dual x θ t X) = emit (x:=x) (A:=A) (C:=C) (a:=a) (dual:=dual) F θ t X := by
  rw [decompose]
  exact hf (fun i => X i) (fun i =>
    let p := readKey A C a dual x θ t i
    p.prepared p.data)

theorem started (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (θ : Fin (Tape.index A C a dual (Fan.Request.input z)) → ℝ)
    (t : Bits (Timed.clock A C (Fan.Request.input z)))
    (X : Space (Opening.width a (Fan.Request.input z)))
    (W : ∀ x, Circuit (Port.size A C a dual x))
    (v : Space (Port.size A C a dual (Fan.Request.input z)))
    (h : Model.run (W (Fan.Request.input z)) v =
      preparedState A C a dual (Fan.Request.input z) θ t X) :
    Model.run (placePreparation A C a dual side W z) (portIn A C a dual side z b v) =
      series A C a dual side z b θ t X := by
  rw [front_applied,h]
  exact dispatch (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (portIn A C a dual side z b) (route_sum (ι:=Bits (Opening.width a (Fan.Request.input z))) A C a dual side z b) θ t X

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Result
section

/-! End-to-end estimate on a basis packet in the prepared space. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

namespace Packet
variable {q : Packet A C a dual (Fan.Request.input z)}

def Two (U : Circuit n) (x y : Space n) (d : ℝ) :=
  ‖Model.run U x-y‖ ≤ d ∧ ‖Model.run (dagger U) y-x‖ ≤ d

theorem both {V U : Circuit n} {i o i' o' : Space n} {d : ℝ}
    (h : Same V U i o i' o') (hd : Distance V i' o' ≤ d) :
    Two U i o d := ⟨h.1.trans_le hd,h.2.trans_le hd⟩

theorem run_slice (hk : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : Point (2^groupBits z) (2^localBits z)) (hv : v ∈ box b)
    (hc : q.clear side hL H he v) :
    Two (slice Z A C a dual side z) (q.initial side (view he b))
      (q.output side (view he b) hL he (q.finalRows side hL hk he v)) (amount A C a dual z) :=
  both (q.identity Z side hL (view he b) he (q.finalRows side hL hk he v))
    (price hk hq hZ ha hA H hD hL he b v hv hc)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Source
section

/-! The emitted vector is the exact padded, dressed, and seeded
pair-space state, on all input vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet
abbrev ClockInput (A C : ℝ) (x : Input) := Bits (Timed.clock A C x)
abbrev DataInput (x : Input) := State x.1 x.2.1 x.2.2.2.2 x.2.2.2.1
abbrev Times (A C a : ℝ) (dual : Bool) (x : Input) := Fin (Tape.index A C a dual x) → ℝ

def source (A C a : ℝ) (dual : Bool) (x : Input)
    (hj : x.2.2.2.2 ≤ x.2.2.2.1) (t : ClockInput A C x) (v : DataInput x) :
    Space (Port.size A C a dual x) :=
  Fan.raw A C a dual hj t v

def actual (a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1) (v : DataInput x) :
    Space (Opening.width a x) :=
  vector a dual flip hL hj v

def Sent (A C a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1)
    (V : Circuit (Port.size A C a dual x)) (θ : Times A C a dual x) : Prop :=
  Select.Controls A C a dual x θ ∧ Commands.Records A C a dual x θ ∧
    ∀ (t : ClockInput A C x) (v : DataInput x),
      Model.run V (source A C a dual x hj t v) = preparedState A C a dual x θ t
        (actual a dual flip x hL hj v)

theorem sent {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    {V : Circuit (Port.size A C a dual x)}
    (h : Fan.Loaded A C a dual flip x hL hj V) :
    ∃ θ : Times A C a dual x, Sent A C a dual flip x hL hj V θ := by
  rcases x with ⟨k,l,L,d,j⟩
  obtain ⟨θ,h₁,h₂,h₃⟩ := Fan.extract (A:=A) (C:=C) (a:=a) (dual:=dual) (flip:=flip)
    (k:=k) (l:=l) (hL:=hL) (hj:=hj) (V:=V) h
  exact ⟨θ,h₁,h₂,fun t v => at_port A C a dual flip hL hj θ h₃ t v⟩

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Joint
section

/-! Exact error for all coefficients together. In particular this
keeps every interference term between local words. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

variable {ι : Type} [Fintype ι]

def joint (α : ι → ℂ) (x : ι → Space n) := ∑ i, α i • x i

def residue (U : Circuit n) (α : ι → ℂ) (x y : ι → Space n) :=
  joint α (fun i => Model.run U (x i)-y i)

theorem simultaneous (U : Circuit n) (α : ι → ℂ) (x y : ι → Space n) :
    Model.run U (joint α x)-joint α y = residue U α x y := by
  simp only [residue,joint,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]

theorem opposite (U : Circuit n) (x y : Space n) :
    ‖Model.run (dagger U) y-x‖ = ‖Model.run U x-y‖ := by
  rw [run_dagger,← LinearIsometryEquiv.norm_map (Model.run U) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

def JointBound (V U : Circuit n) (i : Space n) (α : ι → ℂ) (x y : ι → Space n) : Prop :=
  let o := Model.run (dagger V) (joint α y)
  let d := ‖residue U α x y‖
  ‖Model.run (close V U) i-o‖ = d ∧ ‖Model.run (dagger (close V U)) o-i‖ = d

theorem joint_bound (V U : Circuit n) (i : Space n) (α : ι → ℂ) (x y : ι → Space n)
    (h : Model.run V i = joint α x) :
    JointBound V U i α x y := by
  have he := (closed V U i (joint α y)).1
  rw [h,simultaneous] at he
  exact ⟨he,(opposite _ _ _).trans he⟩

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Emitter
section

/-! One coherent error, with every prepared coefficient unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet
variable {hL : 240 ≤ (Fan.Request.input z).2.2.1}
variable {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
variable {θ' : Times A C a dual (Fan.Request.input z)}

def emitAt {x : Input} (F : Space (Port.size A C a dual x) → Space n)
    (θ : Times A C a dual x) (t : ClockInput A C x) (i : Bits (Opening.width a x)) :=
  let p := readKey A C a dual x θ t i
  F (p.prepared p.data)

theorem emit_joint {x : Input} (F : Space (Port.size A C a dual x) → Space n)
    (θ : Times A C a dual x) (t : ClockInput A C x) (X : Space (Opening.width a x)) :
    emit (x:=x) (A:=A) (C:=C) (a:=a) (dual:=dual) F θ t X =
      joint (fun i => X i) (emitAt (x:=x) (A:=A) (C:=C) (a:=a) (dual:=dual) F θ t) :=
  rfl

def branches (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z)) :=
  emitAt (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (portIn A C a dual side z b) θ t

def startState (A C a : ℝ) (dual side : Bool) (z : ℕ) (b : Matrices A a z)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1)
    (t : ClockInput A C (Fan.Request.input z)) (v : DataInput (Fan.Request.input z)) :=
  portIn A C a dual side z b (source A C a dual (Fan.Request.input z) hj t v)

theorem enter
    (h : Sent A C a dual flip (Fan.Request.input z) hL hj (W (Fan.Request.input z)) θ')
    (side : Bool) (b : Matrices A a z) (t : ClockInput A C (Fan.Request.input z))
    (v : DataInput (Fan.Request.input z)) :
    let X := actual a dual flip (Fan.Request.input z) hL hj v
    Model.run (placePreparation A C a dual side W z) (startState A C a dual side z b hj t v) =
      joint (fun i => X i) (branches A C a dual side z b θ' t) := by
  intro X
  have he := started A C a dual side z b θ' t X W
    (source A C a dual (Fan.Request.input z) hj t v) (h.2.2 t v)
  exact he.trans (emit_joint (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (portIn A C a dual side z b) θ' t X)

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end
