import Reference.MatrixMultiplication.Supplied
import Reference.ExteriorPowers.ExteriorFlowOrbitCharge
import Reference.TensorPowers.SegmentBatch
import Reference.Workspace.Rate
import Reference.AlphabetCircuits.GridSurround
import Reference.AlphabetCircuits.FanRequest
import Reference.TensorPowers.Depth
import Reference.TensorPowers.Diagonal
import Reference.CollectiveSwaps.WideBranches
import Reference.Workspace.PrintMass
import Reference.CollectiveSwaps.WideOutput
import Reference.CollectiveSwaps.Envelope
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.Recursion.Direct
import Reference.TensorPowers.Rate
import Reference.PulseGeneration.BookFineFullPhysical
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.PulseGeneration.BookPulseStep

-- Main Horner Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The matrix product is fixed once for the exponent. Every other input,
including both word lengths and the reciprocal accuracy, is read in binary.
The clean reverse operation uses the adjoint of exactly the printed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 281000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainHorner.Device

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open ShearGatesBudget (parameter)
open MainTensor (scale_one scale_dim cutoff cutoff_large cutoff_two cutoff_small scale_accuracy
  counts countSpan reverse_error)
open TensorCall (Sample controlled)
open DigitalPulse.Edge
open DigitalPulse.Edge.Binary (matrix result)
open OriginalAlphabet.Hot.Actual (pair_nat)
open scoped Classical ShearGatesPhysical

variable {L a p d q N : ℕ} {τ : ℝ} {l f u r g : ℕ → ℕ}

def key (L a p d q : ℕ) := Nat.pair L (Nat.pair a (Nat.pair p (Nat.pair d q)))
def len (x : ℕ) := x.unpair.1
def dim (x : ℕ) := max 2 x.unpair.2.unpair.1
def bits (x : ℕ) := max 1 x.unpair.2.unpair.2.unpair.1
def frac (x : ℕ) := min x.unpair.2.unpair.2.unpair.2.unpair.1 (bits x)
def goal (x : ℕ) := x.unpair.2.unpair.2.unpair.2.unpair.2

theorem key_fast (hL : Fast l) (ha : Fast f) (hp : Fast u) (hd : Fast r) (hq : Fast g) :
    Fast (fun i => key (l i) (f i) (u i) (r i) (g i)) := by sorry

theorem dim_pos (x : ℕ) : 2 ≤ dim x := by sorry

theorem bits_pos (x : ℕ) : 0 < bits x := by sorry

theorem frac_le (x : ℕ) : frac x ≤ bits x := by sorry

theorem unpack (L : ℕ) (ha : 2 ≤ a) (hp : 0 < p) (hd : d ≤ p) (q : ℕ) :
    let x := key L a p d q
    len x = L ∧ dim x = a ∧ bits x = p ∧ frac x = d ∧ goal x = q := by sorry

def product (hτ : Rank.omega < τ) : MainShear.Family τ :=
  (Tables.product_exists hτ).choose

theorem product_table (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q),
      (p:ℝ)/q < τ ∧ ∀ n w (hn : 0 < n) (hw : 0 < w),
        (product hτ).low hn hw = (Tables.select p q hq hp).low hn hw := by sorry

variable (F : MainShear.Family τ)

def wires (x : ℕ) :=
  shearWidth F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

def gates (x : ℕ) : Circuit (wires F x) :=
  shear F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

theorem fit (ha : 2 ≤ a) (q : ℕ) :
    LinearOccupationSort.bits (MainShearEnd.modes a) ≤ cutoff a q+1 := by sorry

theorem generated :
    Uniform parameters (wires F) (gates F) ∧
    Uniform parameters (wires F) (fun x => dagger (gates F x)) := by sorry

theorem controlled_print :
    Uniform parameters (fun x => wires F x + wires F x) (fun x => Echo.twin (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => Echo.Local.trigger (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => dagger (Echo.Local.trigger (gates F x))) ∧
    ∀ x, PulseSparsePlace.Controls (Echo.twin (gates F x)) (Echo.Local.trigger (gates F x)) ∧
      (Echo.twin (gates F x)).length = 2*(gates F x).length ∧
      (Echo.Local.trigger (gates F x)).length ≤ 30*(gates F x).length := by sorry

def Correct (L a p d q : ℕ) (C : Circuit N) : Prop :=
  ∀ [NeZero L] (ha : 2 ≤ a),
    ∃ hs : result a p + countSpan L a ≤ N, ∀ w : Sample L a p d,
      let src := ReachPad hs (controlled matrix (counts ha ∘ w.src) w.weight)
      let dst := ReachPad hs (controlled matrix (counts ha ∘ w.dst) w.weight)
      ‖run C src - dst‖ ≤ 1/(q:ℝ) ∧ ‖run (dagger C) dst - src‖ ≤ 1/(q:ℝ)

attribute [local irreducible] len dim bits frac goal cutoff mdDriver
theorem correct_of_action {a p d q L : ℕ} (C : Circuit N) (ε : ℝ)
    (h : ∀ [NeZero L] (ha : 2 ≤ a), MainTensor.shearAction L p d ha C ε)
    (he : ε ≤ 1/(q:ℝ)) : Correct L a p d q C := by sorry

theorem exact_request (x : ℕ) (hl : len x ≤ (dim x)^2)
    (hq : 0 < goal x) :
    Correct (len x) (dim x) (bits x) (frac x) (goal x) (gates F x) := by sorry

def Charged (τ : ℝ) (P : ℕ → ℕ) (a p q : ℕ) (C : Circuit N) : Prop :=
  ((N+C.length:ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p (cutoff a q)):ℝ) ∧
  ((N+(dagger C).length:ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p (cutoff a q)):ℝ)

theorem charge (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ x, len x ≤ (dim x)^2 →
      Charged τ P (dim x) (bits x) (goal x) (gates F x) := by sorry

theorem physical_for (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ Uniform parameters (wires F) (gates F) ∧
      Uniform parameters (wires F) (fun x => dagger (gates F x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates F (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C := by sorry

theorem physical_shear (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ Uniform parameters (wires (product hτ)) (gates (product hτ)) ∧
      Uniform parameters (wires (product hτ)) (fun x => dagger (gates (product hτ) x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates (product hτ) (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C := by sorry

end FourierSchur.MainHorner.Device

end
end

-- Main Tensor Binary Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary program of the compressed tensor schedule, with recycled
workspace. The key has six integer components as in Binary.answer. The
alphabet is clipped below at two for malformed inputs and the tolerance is
1/(q+1), so the running time is defined even for q = 0. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainTensor.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
variable {τ : ℝ} (hτ : Rank.omega < τ)

def alphabet (z : ℕ) := max 2 (a z)
theorem letters (z : ℕ) : 2 ≤ alphabet z := by sorry

theorem word_bits (z : ℕ) : 0 < fractionAt (v z)+3 := by sorry

def cols (z : ℕ) :=
  substitution (compact hτ) countDriver psRootExtra (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def program (z : ℕ) : Circuit (cols hτ z) :=
  substitute (compact hτ) countDriver psRoot (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def body (z : ℕ) :=
  substitute (compact hτ) countDriver omitted (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def queries (p : ℝ) (z : ℕ) := keys (alphabet z) (s p z) (v z)

theorem printed : Fast (cols hτ) ∧ Uniform parameters (cols hτ) (program hτ) ∧
    Uniform parameters (cols hτ) (fun z => dagger (program hτ z)) := by sorry

theorem accuracy (z : ℕ) :
    acts ((alphabet z)^2) (fractionAt (v z)+3) (fractionAt (v z)) (letters z)
      (program hτ z) (1/((q z:ℝ)+1)) := by sorry

attribute [local irreducible] a s v j Nat.unpair
theorem query_at (p : ℝ) (z : ℕ) (ha : 2 ≤ a z) :
    (answer p z).1 = (queries p z).length ∧
      (queries p z)[j z]? = (if j z < (answer p z).1 then some (answer p z).2 else none) := by sorry

theorem price (z : ℕ) :
    (program hτ z).length =
      (body hτ z).length + ((queries (τ-2) z).map (fun x => (psRoot x).length)).sum := by sorry

def bits (z : ℕ) := totalBits (clock (m z) (b z) (a z) (q z)) + 1

theorem room (z : ℕ) : Nat.clog 2 (alphabet z) ≤ bits z ∧ v z ≤ bits z := by sorry

theorem space :
    ∃ P : Polynomial ℕ, ∀ z, cols hτ z ≤ (alphabet z)^2 * P.eval (bits z) := by sorry

theorem fees :
    ∃ P G, IsPolynomial P ∧ IsPolynomial G ∧ ∀ z,
      let n := alphabet z
      let h := s (τ-2) z
      ((program hτ z).length:ℝ) ≤
        (((n^2/max 1 h:ℕ):ℝ)+2) * ((n:ℝ)^τ * (P (bits z):ℝ)) +
        4 * (n:ℝ)^2 * ((min (max 1 h) (n^2):ℕ):ℝ)^3 * (G (bits z):ℝ) := by sorry

open SchurSlice (W)

theorem recursive_action {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    {L M H X n : ℕ} (hm : 2 ≤ M) (hX : 2 ≤ X) (hL : Nat.clog 2 M ≤ L)
    (hn : 2 ≤ n) (hN : Nat.clog 2 n ≤ L)
    (hu : ∀ z ∈ keys n (binarySegment M H X) (depthBits L M),
      narrowAt z.1 (U z) ((2:ℝ)^depthBits L z.1)⁻¹) :
    let d := depthBits L M
    let t := binarySegment M H X
    acts (n^2) (fractionAt d+3) (fractionAt d) hn
      (substitute (compact hτ) countDriver (diagonal U) hn
        (by omega : 0 < fractionAt d+3) (fractionAt d) (target n t d) t) ((2:ℝ)^d)⁻¹ := by sorry

theorem exponential_action {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    {A c : ℝ} {L n : ℕ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hn : 2 ≤ n)
    (hN : (n:ℝ) ≤ Real.exp (c*L)) (t : ℕ)
    (hu : ∀ z ∈ keys n t (precisionRate A*L),
      narrowAt z.1 (U z) (Real.exp (-(A+increment c)*L))) :
    let d := precisionRate A*L
    acts (n^2) (fractionAt d+3) (fractionAt d) hn
      (substitute (compact hτ) countDriver (diagonal U) hn
        (by omega : 0 < fractionAt d+3) (fractionAt d) (target n t d) t) (Real.exp (-A*L)) := by sorry

end FourierSchur.MainTensor.Binary

end
end

-- Main Tensor Pulse Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact action, printability and Fourier charge of the same dense word
exposed to the pulse-slot installer by compactSource. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open ClockLift.Request (capacity)
open Fan.Request (depth)
open Device (cap)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
variable {τ : ℝ} (hτ : Rank.omega < τ)

theorem compactSource_word (A a : ℝ) (z : ℕ) :
    (compactSource hτ).word A a z =
      MainInstall.Tensor.program (compact hτ) countDriver psRoot stride
        (compact_ready hτ).choose A a z := by sorry

theorem compactSource_acts (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z)
      ((compactSource hτ).word A a z) ((2:ℝ)^d)⁻¹ := by sorry

theorem compactSource_binary (A a : ℝ) :
    Fast ((compactSource hτ).cols A a) ∧
    Uniform parameters ((compactSource hτ).cols A a) ((compactSource hτ).word A a) ∧
    Uniform parameters ((compactSource hτ).cols A a)
      (fun z => dagger ((compactSource hτ).word A a z)) := by sorry

def outerWord (z d : ℕ) :=
  MainInstall.Tensor.raw (compact hτ) countDriver omitted stride z d

def fourierCount (z d : ℕ) :=
  ((keys (capacity z) (stride z) d).map (fun q => (psRoot q).length)).sum

theorem compactSource_length (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    ((compactSource hτ).word A a z).length =
      2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by sorry

theorem compactSource_inverse_length (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    (dagger ((compactSource hτ).word A a z)).length =
      2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by sorry

theorem compactSource_local_bound :
    ∃ G, IsPolynomial G ∧ ∀ z d,
      ((outerWord hτ z d).length:ℝ) ≤
        ((((capacity z)^2/max 1 (stride z):ℕ):ℝ)+2) *
          ((capacity z:ℝ)^τ * (G (MainInstall.Tensor.radius z d):ℝ)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed installed device has a physical four-call profile and printed
execution at all capacities. Its local node supports the binary schedule
with the same token multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainTensor
open Model QueryPhysical OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open TransformReduction (Machine)
open MainPhysical (whole exact_pool execution)
open ClockLift.Request (capacity)
open Fan.Request (depth)
open Device (cap)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)

theorem installed_node {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      EffectiveLibraryBits.Fast (fun q => (T q).1) ∧
      InteractionLayerNext.Layer61 V T t K e ∧ InteractionLayerNext.Rows52 V T t K e ∧
      execution V T K e ∧ whole V T market K e ∧ actual_cover V T market K e (τ-2) ∧
      ∀ (A a : ℝ) (z : ℕ),
        let d := depth A a z
        acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z) (cpu.word A a z)
          ((2:ℝ)^d)⁻¹ ∧
        (cpu.word A a z).length =
          2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by sorry

end FourierSchur.MainTensor

end
end

-- Exterior Flow Widen Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! With no recursive oracle, a polynomial-size swap printer is
available directly. Every generated subrequest is priced on the same word. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Circuit)
open SmallUniform (index_fast max_fast)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open OriginalAlphabet.GridPrinter (fmul)
open PulseSlot.Variable.Physical.Digit.Unified (Generated scale)
open ExteriorJoin (SwapAction)
open ExteriorMask (Family relax supply_paid)
open MainSwap (Hypothesis precision)
variable {τ : ℝ} {V : Family} {c : ℕ}

def writer (V : Family) (c z : ℕ) :=
  let b := (Nat.unpair z).1
  let q := (Nat.unpair z).2
  issue V c b (exponent b q) (precision b q)

theorem writer_print
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ) :
    Generated (writer V c) := by sorry

def Tariff (τ : ℝ) (V : Family) (c : ℕ) (P : Polynomial ℕ) :=
  ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
    ((V b (2*t)).2.length:ℝ) ≤ (b:ℝ)^τ * (P.eval t:ℕ) ∧
    SwapAction (V b (2*t)).2 (c*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ)))

attribute [local irreducible] issue exponent precision Nat.unpair SwapAction
theorem hypothesis {P : Polynomial ℕ} (hτ : 0 ≤ τ) (hc : 32 ≤ c)
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z)))
    (h : Tariff τ V c P) :
    Hypothesis τ := by sorry

theorem quintic : Hypothesis 5 := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Orbit Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The square-space family can also be used at the original
reciprocal-accuracy interface of Corollary I.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open SmallUniform (uniform_reindex)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open MainSwap (Hypothesis price)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
variable {p q : ℝ}

theorem Book.mono (h : Book p) (hpq : p ≤ q) : Book q := by sorry

theorem Book.hypothesis (h : Book p) (hp : 0 ≤ p) : Hypothesis p := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Space Print Controlled Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single output-sensitive printer for binary lists of controlled
calls. Only the semantic statement needs address and range conditions.
When the register is wide enough, the transcript retains both copies
of each occurrence and its primitive-gate rate is linear in volume. -/
set_option autoImplicit false
set_option maxHeartbeats 346000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Batch
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open LayerEquipment
open Sequencer (atIndex volume)
universe u
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {N M d D G W r R : ℕ}
variable {off : ℕ → ℕ} {x : ℕ → Key}

def guarded (V : ℕ → Σ n, Circuit n) (N D : ℕ) (hn : 0<W)
    (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  Sequencer.marked hn r off (fun j => pulse V N D (x j))

theorem guarded_printed (hv : Printed V) {f g w k : ℕ → ℕ}
    {a : ℕ → ℕ → ℕ} {y : ℕ → ℕ → Key}
    (hf : Fast f) (hg : Fast g) (hw : Fast w) (hn : ∀ q, 0<w q) (hk : Fast k)
    (ha : Fast (atIndex a)) (hy : Fast (atIndex y)) :
    Printed (fun q => ⟨w q,guarded V (f q) (g q) (hn q) (k q) (a q) (y q)⟩) := by sorry

theorem guarded_run (V : ℕ → Σ n, Circuit n) (N D : ℕ) (hn : 0<W)
    (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) (z : Space W) :
    run (guarded V N D hn r off x) z = run (gates V N D W r off x) z := by sorry

theorem guarded_length (hn : 0<W) (hf : Fits V N D W r off x) :
    (guarded V N D hn r off x).length = total V N D ((List.range r).map x) + 2*r := by sorry

def mass (r : ℕ) (x : ℕ → Key) := volume r (fun j => (x j).1)

theorem pairs_sum (r : ℕ) (x : ℕ → Key) :
    (pairs r x).sum = 2*mass r x := by sorry

theorem guarded_receipt (h : Installed V lib N M D G R (precisionAt 1 10 N))
    (hd : d≤D) (hn : 0<W) (hx : ∀ j<r, Valid M d (x j))
    (hf : Fits V N D W r off x) :
    ∃ g ≤ mass r x * (16*G+16),
    ∃ l : List ℕ, squares l ≤ 2*mass r x*G ∧
      InteractionLayerNext.Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (guarded V N D hn r off x) (cost V N D r x + 2*r) g (pairs r x) l := by sorry

end FourierSchur.MainInstall.Batch

end
end

-- Main Physical Application
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No supplied device is assumed at this entry. The literal slot
implementation is uniform, and the common retained-bus action is
established separately from generation of the enclosing bus. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open TransformReduction (Machine)
open InteractionLayerNext (Printed)

theorem application :
    ∃ (V : Machine) (t K : ℕ) (A : ℝ) (s : ℕ), 0 < A ∧ Printed V ∧ bank V t K A s ∧
    ∀ (B C p : ℝ) (u : ℕ), ∃ L₀ t' : ℕ, Coherent V B C p u L₀ t' := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct hardware results. There is no family of assumed subroutines in
these assertions. The exponent of the actual expanded hardware used here
is the direct one. The outer printer is a separate obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerGeneral (required Range)
open InteractionLayerNext (request Rows52 Layer61 Printed)
open EffectiveLibraryBits (Fast)
open scoped Classical

theorem physical_rows :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Fast (fun q => (T q).1) ∧
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V T t K e A B := by sorry

theorem physical_basis :
    ∃ (V : Machine) (t : ℕ), Printed V ∧
    ∀ A C p : ℝ, ∃ (L₀ e : ℕ) (T : Machine), Fast (fun q => (T q).1) ∧
      0 < required A C p ∧
      ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
        let h := -((a:ℝ)/b)
        Range C p L M d w D h →
        operative V t A C p L M d w D e h (T (request L M d w D a b)) := by sorry

open GateBounds Recursion

theorem fixed_schur (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur Main.data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by sorry

end FourierSchur.MainPhysical

end
end

-- Interaction Layer General Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One bank at each precision serves every input length, alphabet,
and rational request. Its tensor occurrences accompany the same
physical transcript as the interpreted columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (interpret clock_fit bank physical_bank)
open RegisterBus.Schedule (Timing)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open scoped Classical

variable {V B U : Family} {J K t t' s m : ℕ} {A C p σ : ℝ}

def Built (V T : Family) (A C p σ : ℝ) (s e t L₀ : ℕ) : Prop :=
  Printed V ∧ Printed T ∧ 0 < σ ∧ 0 < required A C p ∧
  ∀ L ≥ L₀,
    let H := scale A C p * L
    ∃ G R u : ℕ, G ≤ L^(2*t) ∧ R ≤ L^(2*t) ∧ Deploy.fractionAt u + 3 ≤ (s*scale A C p)*L ∧
    ∀ M d w D a b : ℕ, 0 < b →
      let z := -((a:ℝ)/b)
      let q := request L M d w D a b
      let rate := (max 1 M / D + 1)^3 * R
      Range C p L M d w D z →
      ∃ (lib : Library) (δ : ℝ), δ ≤ Real.exp (-required A C p*L) ∧
        Installed V lib H (max 1 M) D G rate δ ∧
        (∀ n j (F : Circuit n), lib n j F → TensorOccurrence j u F (Real.exp (-σ*H))) ∧
        Both V lib H M d w D L G rate e A z δ (T q) ∧
        Result V lib H M d w D L rate e A z (interpret T q) ∧
        Calls V lib H M d D G (M*L^e) δ (interpret T q)

theorem built (hV : Printed V) (hU : Printed U) (hσ : 0 < σ)
    (h : bank V t K σ s) (ht : t ≤ t')
    (hu : Tables V U ⌈p⌉₊ m t' J) (hm : 4 ≤ m) (A C : ℝ) :
    Built V (machineAt A C p m U) A C p σ s (exponentAt p m) t
      (max (startAt A C p J K) (scale A C p)) := by sorry

theorem loadAt.raise [Timing] (hb : loadAt B t J) (ht : t ≤ t') : loadAt B t' J := by sorry

theorem install (A C p : ℝ) (hp : Printed B)
    (hb : letI : Timing := ⟨⌈p⌉₊⟩; loadAt B t J) :
    ∃ (V T : Family) (σ : ℝ) (s e t₀ L₀ : ℕ), Built V T A C p σ s e t₀ L₀ := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Exterior Join Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two one-site directories on the occupied subspace of the two-bank register. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 970
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open SmallEraseTM (parameters)
open SmallUniform (Encodes)
open OriginalAlphabet.GroupFlat (state)
open DigitalPulse.Edge
open PulseSparse (Modes Requests Frame support codeQ stored)
open ExteriorHaar (Register)
open ExteriorDual
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m w p K g i k l : ℕ}

theorem words_unique {n : ℕ} {a : ℕ → ℕ} {v : ℕ → Bool}
    {x y : RoutingRecord.Word n} (hx : Encodes v n a x.val) (hy : Encodes v n a y.val) :
    x=y := by sorry

def page (a : Frame p 1 m K) : Bits (Sparse.directoryBits m K p) :=
  state (Directory.prefixSize K p) (Directory.size m p 1) (Directory.work m K p 1)
    (OriginalAlphabet.GroupFlat.words (codeQ a.q)) (Directory.saved a) (fun _ => false)

theorem page_ket (a : Frame p 1 m K) : ket (page a) = Directory.start a := by sorry

theorem page_inj : Function.Injective (page (p:=p) (m:=m) (K:=K)) := by sorry

def storeBits (a : Frame p 1 m K) (X : Fin m → Bits w) :=
  join (page a) (Sparse.linearize X)

theorem store_ket (a : Frame p 1 m K) (X : Fin m → Bits w) :
    ket (storeBits a X) = Sparse.store a X := by sorry

theorem join_left_eq {n a : ℕ} {u v : Bits n} {x y : Bits a}
    (h : join u x=join v y) : u=v := by sorry

theorem join_right_eq {n a : ℕ} {u v : Bits n} {x y : Bits a}
    (h : join u x=join v y) : x=y := by sorry

def both (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (z : Archive p m) : Bits (Sparse.span m K p w + Sparse.span m K p w) :=
  join (storeBits (make R false z.val z.property) (X false))
    (storeBits (make R true z.val z.property) (X true))

theorem both_inj (R : Bool → Requests p K) (X : Bool → Fin m → Bits w) :
    Function.Injective (both R X) := by sorry

open PulseSlot.Variable.Physical.Masked.Link (entered entrance data scratch)
open ExteriorTint.Masked (frame branch_norm register_norm)
variable {D a : ℕ}
abbrev viewWidth (D p m K w : ℕ) := PulseSlot.Variable.Physical.Masked.Link.data D p 0 + scratch D + (Sparse.span m K p w + Sparse.span m K p w)

def view (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) : Space (viewWidth D p m K w) :=
  ∑ z : Archive p m, ShuffleLift.slot (Control.flat _ _) (both R X z) (entered c f (x z.val))

def input (n : ℕ) (t : Bits a) (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) :=
  frame n t (view R X c f x)

theorem view_norm (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) (hx : Supported (p:=p) m x) :
    ‖view R X c f x‖ = ‖x‖ := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Focus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For a requested group, pinning the native exterior bit at the
first wire of its physical row leaves a packet independent of its
mode. Thus both modes and every word of the group have one common
spectator state in the unprepared, compressed storage. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open NandCompiler (ket)
open PulseSparse (Frame Requests occupied domain selected key opened)
open ExteriorHaar (Register)
open ExteriorDual
open ExteriorDual.Sparse (active linearize linearize_read payload part store frame_row encodeFrame
    wire plug plug_bit packedWord packed_at packed_flip changeMode image written_words)
open Toffoli (flip_other)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ElementaryFixed (quant)
open ShuffleLift (slot slot_ket)
open Control (pack pack_left pack_right)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m p K k t N b w : ℕ}

def Focus (B : Frame p 1 m K) (i : Fin m) (F : Modes 1 → Frame p 1 m K) : Prop :=
  ∀ x, Same (F x) B ∧ payload (F x) i = (!x.val.testBit 0) ∧
    ∀ j, j ≠ i → (opened (F x)).2.1 j = (opened B).2.1 j

theorem focus_live {z : Register (2^p) 1} (hz : Fits m z) (q : Bool)
    (a : Fin (2^p)) (r : Requests p K) (ha : a ∈ occupied r)
    (hc : (domain (payloads z q) r).card ≤ m) :
    let B := make (fun _ => r) q z hz
    ∃ i : Fin m, selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a ∧
      Focus B i (fun x => make (fun _ => r) q (edit z q a x) (fits_edit hz q a r ha hc x)) := by sorry

def rest (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) : Bits (headBits t N+w) :=
  fun j => packedWord hN hb (quant t y) u 0 ((plug (wire hN hK hb)).symm j.succ)

theorem rest_at (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) (j : Fin (headBits t N+w)) :
    packedWord hN hb (quant t y) u x ((plug (wire hN hK hb)).symm j.succ) =
      rest hN hK hb y u j := by sorry

theorem pin_word (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) :
    Sparse.pin (wire hN hK hb) (ket (packedWord hN hb (quant t y) u x)) =
      ket (Fin.cons (!x.val.testBit 0) (rest hN hK hb y u)) := by sorry

theorem part_at (i : Fin m) (j : Fin (w+1)) : part i w (.inl j) = finProdFinEquiv (i,j) := by sorry

def outsideRow (B : Frame p 1 m K) (X : Fin m → Bits w) (i : Fin m) :=
  fun j => linearize (ExteriorDual.Sparse.active B X) (part i w (.inr j))

variable {B : Frame p 1 m K} {i : Fin m} {F : Modes 1 → Frame p 1 m K}

theorem Focus.pack_row (h : Focus B i F) (X : Fin m → Bits w) (x : Modes 1) (v : Bits w) :
    pack (part i w) (outsideRow B X i) (Fin.cons (!x.val.testBit 0) v) =
      linearize (ExteriorDual.Sparse.active (F x) (Function.update X i v)) := by sorry

theorem Focus.write (h : Focus B i F) (X : Fin m → Bits (headBits t N+w))
    (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) :
    encodeFrame B (headBits t N+w)
      (slot (part i _) (outsideRow B X i)
        (Sparse.pin (wire hN hK hb) (ket (packedWord hN hb (quant t y) u x)))) =
    store (F x) (Function.update X i (rest hN hK hb y u)) := by sorry

theorem Focus.write_sum (h : Focus B i F) (X : Fin m → Bits (headBits t N+w))
    (hN : nativeWidth t N b ≤ w+1) (hk : k ≤ N) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (f : ExteriorDual.Vector k 1) :
    encodeFrame B (headBits t N+w)
      (slot (part i _) (outsideRow B X i) (image hN hk hK hb y f)) =
    ∑ u, ∑ x, f (u,Sparse.singleSet x) • store (F x) (Function.update X i (rest hN hK hb y u)) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
