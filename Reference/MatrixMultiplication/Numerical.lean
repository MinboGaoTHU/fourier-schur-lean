import Reference.MatrixMultiplication.Device
import Reference.Uniformity.PositiveMatrixSign
import Reference.ExteriorPowers.ExteriorFlowOrbitCharge
import Reference.Uniformity.PositivePrefixPrint
import Reference.MatrixMultiplication.TreeBound
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.CollectiveSwaps.Seed
import Reference.MatrixMultiplication.Tables
import Reference.TensorPowers.Depth
import Reference.PulseGeneration.BookPulseStep
import Reference.ExteriorPowers.ExteriorJoinJoint

-- Main Horner Numerical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary reciprocal request gives the real-error estimate for the
middle shear, uniformly in the number of occupied letters. The same charge
bounds each direction, including all the extra wires. -/
set_option autoImplicit false
set_option maxHeartbeats 237000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Device

open Model Model.Generation SmallUniform
open SmallEraseTM (parameters)
open ShearGatesBudget (parameter)
open ShearEndEncoder (threshold)
open MainTensor (scale cutoff counts countSpan)
open TensorCall (Sample controlled)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical

variable {a p q N L d : ℕ} {τ ε : ℝ}

def factor : ℕ := ⌈threshold 1 1⌉₊ + 3 + 1

theorem bits_bound (a p q : ℕ) :
    parameter a p (cutoff a q) ≤ p + factor * psClock a (6*q) := by sorry

def precisionFactor := 1 + (factor:ℝ) * psClockFactor

theorem precisionFactor_pos : 0 < precisionFactor := by sorry

theorem log_bound (p : ℕ) (ha : 2 ≤ a) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (parameter a p (cutoff a ⌈1/ε⌉₊):ℝ) ≤ precisionFactor * (p+Real.log (a/ε)) := by sorry

theorem fee_bound {P : ℕ → ℕ} (hP : ElementarySize.IsPolynomial P) :
    ∃ (c : ℕ) (K : ℝ), 0 < K ∧
      ∀ (a p : ℕ) (ε : ℝ), 2 ≤ a → 0 < ε → ε ≤ 1/10 →
        (P (parameter a p (cutoff a ⌈1/ε⌉₊)):ℝ) ≤ K * (p+Real.log (a/ε))^c := by sorry

def Physical (τ K : ℝ) (c : ℕ) (W : ℕ → ℕ) (C : ∀ i, Circuit (W i)) : Prop :=
  Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) ∧
    ∀ (L a p d : ℕ) [NeZero L] (ha : 2 ≤ a) (ε : ℝ),
      L ≤ a^2 → 0 < p → d ≤ p → 0 < ε → ε ≤ 1/10 →
        let x := key L a p d ⌈1/ε⌉₊
        let G := (a:ℝ)^τ * (K * (p + Real.log (a/ε))^c)
        ((W x + (C x).length:ℕ):ℝ) ≤ G ∧ ((W x + (dagger (C x)).length:ℕ):ℝ) ≤ G ∧
        ∃ hs : result a p + countSpan L a ≤ W x, ∀ w : Sample L a p d,
          let src := ReachPad hs (controlled matrix (counts ha ∘ w.src) w.weight)
          let dst := ReachPad hs (controlled matrix (counts ha ∘ w.dst) w.weight)
          ‖run (C x) src - dst‖ ≤ ε ∧ ‖run (dagger (C x)) dst - src‖ ≤ ε

theorem realize_print {W : ℕ → ℕ} {V : ∀ i, Circuit (W i)}
    (hc : ∃ P, ElementarySize.IsPolynomial P ∧ Uniform parameters W V ∧
      Uniform parameters W (fun x => dagger (V x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := V (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c W V := by sorry

theorem real_error (F : MainShear.Family τ) (hτ : Rank.omega < τ) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c (wires F) (gates F) := by sorry

theorem arbitrary_exponent (hτ : Rank.omega < τ) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c (wires (product hτ)) (gates (product hτ)) := by sorry

open Tables (exponent exponent_gt)

def numerical (k : ℕ) (hk : 0 < k) : MainShear.Family (exponent k) :=
  Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl

theorem rational_shear (k : ℕ) (hk : 0 < k) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical (exponent k) K c
      (wires (numerical k hk)) (gates (numerical k hk)) := by sorry

theorem numerical_shear {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℝ) (c : ℕ) (W : ℕ → ℕ) (C : ∀ i, Circuit (W i)),
      0 < K ∧ Physical (9/4+η) K c W C := by sorry

end FourierSchur.MainHorner.Device

end
end

-- Main Horner Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform E.3 before changing the external register order. The same gate
list acts on every allowed occupation cutoff and every finite reference. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.MainShearEnd.Raw

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open MainShear (Family)
open MainHorner (output_copy binary_parameters)
open MainHorner.Device (key bits frac goal product bits_pos frac_le)
open MainTensor (scale_one scale_dim scale_accuracy cutoff cutoff_large cutoff_two cutoff_small)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesDecode (lift)
open ShearEndJoint (State operator)
open ShearGatesBudget (parameter)
open scoped Classical ShearGatesPhysical

variable {τ : ℝ} {n p d q κ l : ℕ} (F : Family τ)

theorem transfer_lower {k p n m : ℕ} {u v : Circuit n} {c d : Circuit m}
    (h : p ≤ u.length) (e : c.length = k+v.length) (hu : u=v) (hc : c=d) :
    p ≤ d.length := by sorry

attribute [local irreducible] mdDriver SmallUniform.codec
set_option maxHeartbeats 18000 in
theorem length_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    p ≤ (circuit F D hn hp hk d).length := by sorry

set_option maxHeartbeats 36000 in
theorem length_lower (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    p ≤ (circuit F mdDriver hn hp hk d).length := by sorry

def size (x : ℕ) := max 1 x.unpair.2.unpair.1
theorem size_pos (x : ℕ) : 0 < size x := by sorry

theorem room (hn : 0 < n) (q : ℕ) :
    LinearOccupationSort.bits (modes n) ≤ cutoff n q + 1 := by sorry

def width (hn : 0 < n) (hp : 0 < p) (d q : ℕ) :=
  widthAll n p (cutoff n q) (scratch mdDriver n (cutoff n q)) +
    extra F hn hp (cutoff_two n q) d

def gates (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Circuit (width F hn hp d q) :=
  circuit F mdDriver hn hp (cutoff_two n q) d

def wires (x : ℕ) := width F (size_pos x) (bits_pos x) (frac x) (goal x)
def emit (x : ℕ) : Circuit (wires F x) := gates F (size_pos x) (bits_pos x) (frac x) (goal x)

theorem generated : Uniform parameters (wires F) (emit F) := by sorry

theorem request (hn : 0 < n) (hp : 0 < p) (hd : d ≤ p) (q : ℕ) :
    let x := key 0 n p d q
    (⟨wires F x,emit F x⟩ : Σ k, Circuit k) =
      ⟨width F hn hp d q,gates F hn hp d q⟩ := by sorry

def ActionWith (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
  ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
    (∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) →
    let E (w : State R n p l) := encode (cutoff n q) (scratch D n (cutoff n q))
      (extra F hn hp (cutoff_two n q) d) w
    let C : Circuit (widthAll n p (cutoff n q) (scratch D n (cutoff n q)) + extra F hn hp (cutoff_two n q) d) := circuit F D hn hp (cutoff_two n q) d
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ 1/(q:ℝ) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ 1/(q:ℝ)

attribute [local irreducible] MainShearEnd.circuit MainShearEnd.encode Model.dagger ShearGatesDecode.lift Control.place SmallUniform.lowerFlat MainCount.Driver.encode
theorem action_with (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (d : ℕ) (hq : 0 < q) :
    ActionWith F D hn hp d q := by sorry

def Action (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
  ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
    (∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) →
    let E (w : State R n p l) := encode (cutoff n q) (scratch mdDriver n (cutoff n q))
      (extra F hn hp (cutoff_two n q) d) w
    let C : Circuit (widthAll n p (cutoff n q) (scratch mdDriver n (cutoff n q)) + extra F hn hp (cutoff_two n q) d) := gates F hn hp d q
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ 1/(q:ℝ) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ 1/(q:ℝ)

theorem action (hn : 0 < n) (hp : 0 < p) (d : ℕ) (hq : 0 < q) :
    Action F hn hp d q := by sorry

def Physical (τ : ℝ) (F : Family τ) : Prop :=
  Uniform parameters (wires F) (emit F) ∧
  Uniform parameters (wires F) (fun i => dagger (emit F i)) ∧
  ∃ P, IsPolynomial P ∧ ∀ n p d q (hn : 0 < n) (hp : 0 < p), d ≤ p → 0 < q →
    let i := key 0 n p d q
    let C := gates F hn hp d q
    let B := (n:ℝ)^τ * (P (parameter n p (cutoff n q)):ℝ)
    (⟨wires F i,emit F i⟩ : Σ k, Circuit k) = ⟨width F hn hp d q,C⟩ ∧
      ((width F hn hp d q + C.length:ℕ):ℝ) ≤ B ∧
      ((width F hn hp d q + (dagger C).length:ℕ):ℝ) ≤ B ∧ Action F hn hp d q

theorem physical (hτ : Rank.omega < τ) : Physical τ F := by sorry

theorem uniform_E_3 (hτ : Rank.omega < τ) : Physical τ (product hτ) := by sorry

end FourierSchur.MainShearEnd.Raw

end
end

-- Main Horner Compact Numerical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same integer search fixes a reversible multiplier with a forward
and an uncomputation pass. Its printed shear has a quadratic workspace
bound even when the multiplication exponent is strictly above two. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.MainHorner.Device.Compact

open Model SmallUniform
open MainSpace (Family)
open ShearGatesBudget (parameter)
open MainTensor (cutoff)
open Tables (exponent exponent_gt)
variable {τ η : ℝ} {p q k : ℕ}

def Quadratic (F : Family τ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Device.Physical τ K c (wires F) (gates F) ∧
    ∀ (L a p d : ℕ) (ε : ℝ), 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p →
      0 < ε → ε ≤ 1/10 →
      (wires F (key L a p d ⌈1/ε⌉₊):ℝ) ≤ (a:ℝ)^2 * (K * (p+Real.log (a/ε))^c)

theorem realize_quadratic {W : ℕ → ℕ} {V : ∀ i, Circuit (W i)}
    (hc :
    ∃ P Q, ElementarySize.IsPolynomial P ∧ ElementarySize.IsPolynomial Q ∧ Model.Generation.Uniform SmallEraseTM.parameters (W) (V) ∧
      Model.Generation.Uniform SmallEraseTM.parameters (W) (fun x => dagger (V x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := V (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        W (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q))) :
  ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Device.Physical τ K c (W) (V) ∧
    ∀ (L a p d : ℕ) (ε : ℝ), 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p →
      0 < ε → ε ≤ 1/10 →
      (W (key L a p d ⌈1/ε⌉₊):ℝ) ≤ (a:ℝ)^2 * (K * (p+Real.log (a/ε))^c) := by sorry

theorem quadratic (F : Family τ) (hτ : Rank.omega < τ) : Quadratic F := by sorry

theorem programmed (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ),
      Quadratic (machine hq hp ht) := by sorry

def numerical (k : ℕ) (hk : 0 < k) : Family (exponent k) :=
  machine (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl

theorem rational_shear (k : ℕ) (hk : 0 < k) : Quadratic (numerical k hk) := by sorry

theorem numerical_shear (hη : 0 < η) :
    ∃ k : ℕ, ∃ (hk : 0 < k) (ht : exponent k ≤ 9/4+η),
      Quadratic (machine (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) ht) := by sorry

end FourierSchur.MainHorner.Device.Compact

end
end

-- Main Space Print Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing the actual compact tensor map with any recursive Fourier
generator. The independent random-access stream reproduces exactly
the recursive part of the forward and reverse gate counts. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainTensor.Binary.RecursivePrinter
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainInstall.TensorStream (stream stream_printed stream_length width_fast)
open MainInstall.Sequencer (atIndex)
open ElementarySize (IsPolynomial)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
variable {τ : ℝ} (hτ : Rank.omega < τ)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

def cols (B : pvParameter → ℕ) (z : ℕ) :=
  substitution (compact hτ) countDriver (diagonalWidth B) (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def program (z : ℕ) : Circuit (cols hτ B z) :=
  substitute (compact hτ) countDriver (diagonal U) (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def device (z : ℕ) : Σ n, Circuit n := ⟨cols hτ B z,program hτ U z⟩

theorem from_print {b : ℕ → ℕ} {u : ∀ z, Circuit (b z)}
    (hf : Fast b) (hg : Uniform SmallEraseTM.parameters b u) :
    Printed (fun z => ⟨b z,u z⟩) := by sorry

theorem printed (hb : Fast (fun j => B (pvOpen j))) (hu : Uniform params (fun x => W x.1+B x) U) :
    Printed (device hτ U) := by sorry

theorem cost (z : ℕ) :
    (program hτ U z).length =
      (body hτ z).length + ((queries (τ-2) z).map (fun x => (U x).length)).sum := by sorry

theorem cost_inverse (z : ℕ) :
    (dagger (program hτ U z)).length =
      (dagger (body hτ z)).length + ((queries (τ-2) z).map (fun x => (U x).length)).sum := by sorry

theorem accuracy (z : ℕ) (h : ∀ x ∈ queries (τ-2) z,
    narrowAt x.1 (U x) (1/(x.2.2:ℝ))) :
    acts ((alphabet z)^2) (fractionAt (v z)+3) (fractionAt (v z)) (letters z)
      (program hτ U z) (1/((q z:ℝ)+1)) := by sorry

theorem workspace (P : Polynomial ℕ) :
    ∃ G : Polynomial ℕ, ∀ {B : pvParameter → ℕ} (z : ℕ),
      (∀ x ∈ queries (τ-2) z, B x ≤ (alphabet z)^2 * P.eval (bits z)) →
      cols hτ B z ≤ (alphabet z)^2 * G.eval (bits z) := by sorry

theorem rate :
    ∃ G, IsPolynomial G ∧ ∀ z,
      ((program hτ U z).length:ℝ) ≤
        (((alphabet z ^ 2 / max 1 (s (τ-2) z):ℕ):ℝ)+2) *
          ((alphabet z:ℝ)^τ * (G (bits z):ℝ)) +
        (((queries (τ-2) z).map (fun x => (U x).length)).sum:ℝ) := by sorry

attribute [local irreducible] Nat.unpair Nat.sqrt program body
theorem table_cost {a b c d e k : ℕ} (ha : a = b+c) (hd : d = c+2*k) (he : e=k) :
    a + 2*e = b+d := by sorry

theorem audit (hb : Fast (fun j => B (pvOpen j))) (hu : Uniform params (fun x => W x.1+B x) U)
    {H : ℕ → ℕ} {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (hh : Fast H) (hn : ∀ z, 0<H z) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    let words := fun z => stream U (alphabet z) (s (τ-2) z) (v z) (hn z) (off z) (rev z)
    Printed (device hτ U) ∧ Printed (fun z => ⟨H z,words z⟩) ∧
    ∀ z, (∀ i<count (alphabet z) (s (τ-2) z),
      let x := lookup (alphabet z) (s (τ-2) z) (v z) i
      off z i + (W x.1 + B x) ≤ H z) →
      (program hτ U z).length + 2*(queries (τ-2) z).length =
        (body hτ z).length + (words z).length := by sorry

end FourierSchur.MainTensor.Binary.RecursivePrinter

end
end

-- Exterior Sparse View
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse directory has no amplitude cost on physical prefixes,
even on the projected vectors entering the next call. As a map defined
on all states it is a contraction, as required for error accumulation. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open ExteriorHaar (Register W route routing rawGroups)
open ExteriorFlow (Choice install install_data generator phase)
open ExteriorFlow.Program (Total grid ready choice)
open HaarLoops (States)
open HaarDynamics (PulseChoice)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total)
open PulseSlot.Variable.Physical.Masked.Link (entered entrance)
open ExteriorTint.Masked (branch_norm register_norm)
open ShuffleLift (slot)
open Control (flat)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K n D w : ℕ}

theorem restrictRows_bound (m : ℕ) (x : W k l (2^p) 1) :
    ‖restrictRows k l p m x‖ ≤ ‖x‖ := by sorry

theorem restrictRows_supported (m : ℕ) (x : W k l (2^p) 1) :
    Supported m (restrictRows k l p m x) := by sorry

variable (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l)

def idle (x : W k l (2^p) 1) : Space (viewWidth D p m K w) :=
  ∑ z : Archive p m, slot (flat _ _) (both R X z) (loaded D p 0 (registerPair c f (x z.val)))

theorem idle_norm (x : W k l (2^p) 1) (hx : Supported m x) :
    ‖idle R X c f x‖ = ‖x‖ := by sorry

theorem idle_distance (x y : W k l (2^p) 1) :
    ‖idle R X c f x - idle R X c f y‖ ≤ ‖x-y‖ := by sorry

theorem view_distance (x y : W k l (2^p) 1) :
    ‖view R X c f x - view R X c f y‖ ≤ ‖x-y‖ := by sorry

theorem program_norm (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (A : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (a : Pulse.Word PulseChoice) (ha : a.length < n) (hcap : n*K ≤ m)
    (u : ℝ) (z : Fin A.n) (q : PulseChoice) (L b : ℕ) (M t : ℝ) (G : List (Fin (2^p))) :
    let v := choice q
    let x := Duhamel.evolve (E:=Total k l (2^p) 1 A.n) (grid k l 1 A.n hg d) a u (ready d A ψ) z
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    let y := x - P x
    let r := rawGroups k l 1 d v G t (route k l (routing 1 hg d v) y)
    let y' := phase (generator k l (2^p) 1 d v) (-t) y
    ‖idle R X c f x‖ = ‖x‖ ∧ ‖idle R X c f y‖ = ‖y‖ ∧
      ‖view R X c f r‖ = ‖r‖ ∧ ‖idle R X c f y'‖ = ‖y'‖ := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The r = 1 local evolution on an actual guarded prefix. The
superposition is over the compressed directory before preparation.
The row step operates inside the single shared prepared directory,
with no sorting or uncomputation cost between rows. -/
set_option autoImplicit false
set_option maxHeartbeats 256000
set_option maxRecDepth 5700
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open PulseSparse (Frame)
open ExteriorHaar (Register W route routing rawGroups standardHamilton)
open ExteriorFlow (Choice install install_data phase)
open ExteriorTint.Local (Block Clause Data good_slice good_prefix slice slice_woven woven_dataWidth)
open ExteriorDual
open ExteriorDual.Sparse (part store encodeFrame wire image anchored routine_action routine solitary
    singleSet single_middle single_woven prepare layer square_pos encoded_at)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ShuffleLift (slot slot_run)
open Control (place place_length)
open DigitalPulse.Edge.Guard (Trace unmarked inverted)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m p K k l j t b w : ℕ}

def extract (Y : Block j 1) : ExteriorDual.Vector j 1 :=
  WithLp.toLp 2 fun z => ∑ x : Modes 1, if singleSet x = z.2 then Y (z.1,solitary x) else 0

theorem extract_supported (Y : Block j 1) : supported (extract Y) := by sorry

theorem extract_exact (Y : Block j 1) : woven j 1 (extract Y) = Y := by sorry

def resident (F : Modes 1 → Frame p 1 m K) (i : Fin m) (X : Fin m → Bits (headBits t (b*b)+w))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (y : ℝ) (Y : Block j 1) :=
  run (prepare m K p (headBits t (b*b)+w))
    (∑ u, ∑ x, Y (u,solitary x) •
      store (F x) (Function.update X i (rest hN (square_pos hb) hb y u)))

def advance (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  let a := wire hN (square_pos hb) hb
  place (layer m K p (headBits t (b*b)+w))
    (place (part i _) (anchored a (routine t (b*b) b dual U a)))

theorem advance_trace (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (dual : Bool) (U : Circuit (w+1)) :
    Trace U (advance K p i hN hb dual U) b := by sorry

theorem advance_count (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (dual : Bool) (U : Circuit (w+1)) :
    ∃ g ≤ 2*b+b*b*(t+3)+6, (advance K p i hN hb dual U).length = g + b*U.length := by sorry

def cycleRows (n K p : ℕ) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  let P := prepare (n*K) K p (headBits t (b*b)+w)
  P ++ (List.finRange (n*K)).flatMap (fun i => advance K p i hN hb dual U) ++ dagger P

theorem cycle_rows (n K p : ℕ) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    cycleRows n K p hN hb dual U = Sparse.dispatch n K p t b dual U hN hb := by sorry

theorem cycle_cost {R n : ℕ} (hK : 0 < K) (hw : PulseRoute.widthN (n*K+K) ≤ R)
    (hp : p+1 ≤ R) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    let V := cycleRows n K p hN hb dual U
    Trace U V (n*K*b) ∧ Trace (dagger U) (dagger V) (n*K*b) ∧
      ∃ g ≤ K * Sparse.fee n R (2*b+b*b*(t+3)+4), V.length = g + (n*K*b)*U.length := by sorry

variable {B : Frame p 1 m K} {i : Fin m} {F : Modes 1 → Frame p 1 m K}
    {U : Circuit (w+1)} {ε y : ℝ}

theorem Focus.resident_eq (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (hj : j ≤ b*b)
    (y : ℝ) (f : ExteriorDual.Vector j 1) :
    resident F i X hN hb y (woven j 1 f) =
      slot (layer m K p (headBits t (b*b)+w)) (Sparse.spectator B (headBits t (b*b)+w))
        (slot (part i _) (outsideRow B X i) (image hN hj (square_pos hb) hb y f)) := by sorry

theorem Focus.advance_error (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hj : j ≤ b*b) (dual : Bool) (hy : |y| ≤ 1)
    {f : ExteriorDual.Vector j 1} (hf : supported f) (hd : dataWidth b f) :
    let S := resident (j:=j) F i X hN hb y
    let C := advance K p i hN hb dual U
    let A := S (woven j 1 f)
    let Z := S (woven j 1 (pulse j 1 dual y f))
    ‖A‖ = ‖f‖ ∧ ‖run C A - Z‖ ≤ tariff t (b*b) b ε * ‖f‖ ∧
      ‖run (dagger C) Z - A‖ ≤ tariff t (b*b) b ε * ‖f‖ := by sorry

variable {hg : ∃ r : ℕ, 2^p = 2^r} {L : ℕ} {M : ℝ} {d : Bool} {v : Choice}

attribute [local irreducible] ExteriorFlow.install ExteriorHaar.standardHamilton ExteriorFlow.phase ExteriorHaar.route ExteriorHaar.rawGroups
attribute [local irreducible] resident advance Model.run Sparse.opening SmallUniform.lowerFlat
theorem Focus.advance_prefix (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hy : |y| ≤ 1) (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    {a : Fin (2^p)} {T : Data k l (2^p) 1 j} (ht : Clause a v.1 T)
    (z : Register (2^p) 1) {x : W k l (2^p) 1}
    (hx : (install k l 1 hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin (2^p))) :
    let s := slice v.2.1 a z T
    let R := route k l (routing 1 hg d v)
    let Y := rawGroups k l 1 d v G y (R x)
    let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-y) Y
    let S := resident (j:=j) F i X hN hb y
    let C := advance K p i hN hb (v.1 && d) U
    ‖S (s Y)‖ = ‖s Y‖ ∧
      ‖run C (S (s Y)) - S (s Z)‖ ≤ tariff t (b*b) b ε * ‖s Y‖ ∧
      ‖run (dagger C) (S (s Z)) - S (s Y)‖ ≤ tariff t (b*b) b ε * ‖s Y‖ := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Boot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact preparation and unpreparation of the compressed exterior
vacuum. The request fields initially contain all-zero binary strings.
The only nonzero bits are the two sets of directory sentinels. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open ExteriorHaar (initial)
open HaarLoops (States)
open PulseSparse (Requests codeQ)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total total_fast uniform_both)
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary
  (state_head blank_bits high_iff slot_side zero_slot)
open Control (flat place place_length)
open ExteriorDual
open OriginalAlphabet.GroupFlat (words)
open GridFlagAux (place_ket pack_turn)
open NandCompiler (ket zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters uniform_flat)
open PulseCompact (beside beside_length)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K D w : ℕ}

def emptyRequests (p K : ℕ) : Bool → Requests p K := fun _ _ => some 0

theorem empty_code (p K : ℕ) (q : Bool) :
    words (codeQ (emptyRequests p K q)) = fun _ => false := by sorry

theorem empty_linear (m w : ℕ) :
    Sparse.linearize (fun _ : Fin m => zeros w) = zeros _ := by sorry

def started (p K m w : ℕ) : Bits (Sparse.span m K p w) :=
  join (high (Directory.prefixSize K p) p m (Sparse.directoryBits m K p)) (zeros (m*w))

theorem empty_store (p K m w : ℕ) (q : Bool) :
    storeBits (make (emptyRequests p K) q (ground p) (groundRow p m).property)
      (fun _ => zeros w) = started p K m w := by sorry

theorem idle_initial (p K m w : ℕ) (c : Frame p 0 D k) (f : Frame p 0 D l)
    (x : States k l (2^p) 1) :
    idle (emptyRequests p K) (fun _ _ => zeros w) c f (m:=m) (initial x) =
      ShuffleLift.slot (flat (total D p 0) _)
        (join (started p K m w) (started p K m w)) (loaded D p 0 (registerPair c f x)) := by sorry

theorem page_min (m K p : ℕ) : 0 < Sparse.directoryBits m K p := by sorry

def pageBoot (m K p w : ℕ) : Circuit (Sparse.span m K p w) :=
  place (flat (Sparse.directoryBits m K p) (m*w))
    (stage (Directory.prefixSize K p) p m (page_min m K p))

theorem pageBoot_run (m K p w : ℕ) :
    run (pageBoot m K p w) (ket (zeros _)) = ket (started p K m w) := by sorry

def boot (D p m K w : ℕ) : Circuit (viewWidth D p m K w) :=
  PulseCompact.beside (total D p 0) (PulseSlot.Variable.both (pageBoot m K p w) (pageBoot m K p w))

theorem boot_run (p K m w : ℕ) (c : Frame p 0 D k) (f : Frame p 0 D l)
    (x : States k l (2^p) 1) :
    let X := loaded D p 0 (registerPair c f x)
    let a := Sparse.span m K p w
    let y := Model.clean (total D p 0) (a+a) X
    let z := idle (emptyRequests p K) (fun _ _ => zeros w) c f (m:=m) (initial x)
    run (boot D p m K w) y = z ∧ run (dagger (boot D p m K w)) z = y := by sorry

theorem boot_cost (D p m K w : ℕ) : (boot D p m K w).length = 2*m := by sorry

variable {M H P Y N : ℕ → ℕ}

theorem boot_uniform (hn : Fast N) (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) :
    let C := fun i => boot (N i) (P i) (M i) (H i) (Y i)
    Uniform parameters _ C ∧ Uniform parameters _ (fun i => dagger (C i)) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Enter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed data rotation acts in the presence of both compressed
banks, including the adjoint. Its cost depends on the data capacity and
address size, not on the number of unoccupied modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open ExteriorHaar (W route route_at unroute rawGroups)
open ExteriorFlow (Choice generator phase)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total total_fast)
open PulseSlot.Variable.Physical.Masked.Link (lifted_fast)
open ExteriorTint.Masked (frame mount mount_run enter enter_action enter_bound
  mount_uniform enter_uniform)
open ShuffleLift (slot slot_run)
open Control (flat place place_length)
open ExteriorDual
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K n D w a : ℕ}

abbrev size (a D p m K w n : ℕ) := a + viewWidth D p m K w + n

def parked (n : ℕ) (z : Bits a) (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l) (x : W k l (2^p) 1) : Space (size a D p m K w n) :=
  frame n z (idle R X c f x)

def start (a D p m K w n : ℕ) (d : Bool) (v : Choice) : Circuit (size a D p m K w n) :=
  mount a n (place (flat (total D p 0) (Sparse.span m K p w + Sparse.span m K p w))
    (enter D p 0 d v))

def wrap (a D p m K w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n)) :=
  start a D p m K w n d v ++ C ++ dagger (start a D p m K w n d v)

section
variable (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l)

theorem start_run (n : ℕ) (z : Bits a) (d : Bool) (v : Choice) (x : W k l (2^p) 1) :
    run (start a D p m K w n d v) (parked n z R X c f x) =
      input n z R X c f (route k l (ExteriorTint.basis p 0 d v) x) := by sorry

theorem end_run (n : ℕ) (z : Bits a) (d : Bool) (v : Choice) (x : W k l (2^p) 1) :
    run (dagger (start a D p m K w n d v)) (input n z R X c f x) =
      parked n z R X c f (unroute k l (ExteriorTint.basis p 0 d v) x) := by sorry

theorem wrap_defect (z : Bits a) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : W k l (2^p) 1) :
    let y := route k l (ExteriorTint.basis p 0 d v) x
    ‖run (wrap a D p m K w n d v C) (parked n z R X c f x) -
      parked n z R X c f (phase (generator k l (2^p) 1 d v) (-t) x)‖ =
    ‖run C (input n z R X c f y) -
      input n z R X c f (rawGroups k l 1 d v L t y)‖ := by sorry

theorem wrap_reverse (z : Bits a) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : W k l (2^p) 1) :
    let y := route k l (ExteriorTint.basis p 0 d v) x
    ‖run (dagger (wrap a D p m K w n d v C)) (parked n z R X c f x) -
      parked n z R X c f (phase (generator k l (2^p) 1 d v) (-t) x)‖ =
    ‖run (dagger C) (input n z R X c f y) -
      input n z R X c f (rawGroups k l 1 d v L t y)‖ := by sorry

end

theorem start_bound (a D p m K w n : ℕ) (d : Bool) (v : Choice) :
    (start a D p m K w n d v).length ≤ D*(p+41) := by sorry

theorem wrap_bound (a D p m K w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n)) :
    (wrap a D p m K w n d v C).length ≤ C.length + 2*D*(p+41) := by sorry

open DigitalPulse.Edge
variable {N P M H Y U T : ℕ → ℕ} {B : ℕ → Bool} {V : ℕ → Choice}

theorem banks_fast (hm : Fast M) (hh : Fast H) (hp : Fast P) (hy : Fast Y) :
    Fast (fun z => Sparse.span (M z) (H z) (P z) (Y z) + Sparse.span (M z) (H z) (P z) (Y z)) := by sorry

theorem start_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) (hb : Fast U)
    (hd : Fast B) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => size (T z) (N z) (P z) (M z) (H z) (Y z) (U z))
      (fun z => start (T z) (N z) (P z) (M z) (H z) (Y z) (U z) (B z) (V z)) := by sorry

theorem wrap_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) (hb : Fast U)
    (hd : Fast B) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val))
    {C : ∀ z, Circuit (size (T z) (N z) (P z) (M z) (H z) (Y z) (U z))}
    (hC : Uniform parameters _ C) :
    let R := fun z => wrap (T z) (N z) (P z) (M z) (H z) (Y z) (U z) (B z) (V z) (C z)
    Uniform parameters _ R ∧ Uniform parameters _ (fun z => dagger (R z)) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
