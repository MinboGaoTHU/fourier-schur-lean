import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Interactions.PhaseLogBounds
import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitPrimitives.WidthSubset
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Interactions.ApproximateDesigns
import Reference.AlphabetCircuits.Generators

-- Pulse Compact Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2, lines 3–5 on the entire joint word
The target on the output wires is the actual guarded continuous evolution.
One gate list suffices for all masks, inputs, times and retained grid labels.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 285000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open MeasureTheory
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def dataLeft (p : Pulse g r) (a : Fin g) (v : States k l g r) : Distribution k l r a :=
  fun y s x => takeLeft p a s x.val y v

def wireLeft {τ : ℕ} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :=
  assembled hr hb hk (address (k:=k) (l:=l) (r:=r) (a:=a)) dual y (clockWord τ t) z
    (dataLeft (k:=k) (l:=l) (chosen r hg dual y) a v)

theorem wireLeft_norm [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    ‖wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v‖ = ‖v‖ := by sorry

theorem physicalLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by sorry

theorem physicalLeft_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels k l g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by sorry

def dataRight (p : Pulse g r) (a : Fin g) (v : States k l g r) : Distribution l k r a :=
  fun y s x => takeRight p a s x.val y v

def wireRight {τ : ℕ} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :=
  assembled hr hb hk (address (k:=l) (l:=k) (r:=r) (a:=a)) dual y (clockWord τ t) z
    (dataRight (k:=k) (l:=l) (chosen r hg dual y) a v)

theorem wireRight_norm [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    ‖wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v‖ = ‖v‖ := by sorry

theorem physicalRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by sorry

theorem physicalRight_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels l k g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Digit Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent decoding of a single random-walk digit

Only the chosen row is used for each selection. The sum of the gate
counts therefore depends on the alphabet of this digit, even though the
cardinality of the design itself can be exponentially large.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control BitCircuit NandCompiler InitUniform
open scoped Classical
variable {n u b q w' r a : ℕ}

theorem select_symbols {I : Type} [DecidableEq I] (key : I → Bits r)
    (hk : Function.Injective key) (gate : I → Gate b) (s : Finset I) :
    ∃ c : Circuit (b+r), c.length ≤ s.card*(18*(r+2)^4) ∧
      ∀ (x : Space (b+r)) (j : I), split (flat b r) (run c x) (key j) =
        if j ∈ s then (gate j).act (split (flat b r) x (key j)) else split (flat b r) x (key j) := by sorry

theorem select_embedded (e : Layout w' r a) (key : Fin u → Bits r)
    (hk : Function.Injective key) (gate : Fin u → Gate b) :
    ∃ c : Circuit (b+w'), c.length ≤ u*(18*(r+2)^4) ∧
      ∀ (x : Space (b+w')) (z : Bits w') (i : Fin u),
        (splitBits e z).2 = key i →
        split (flat b w') (run c x) z = (gate i).act (split (flat b w') x z) := by sorry

def symbol (u q : ℕ) (j : Fin u) : Bits (rowWidth u q) :=
  (row (m q) (Fin.ofNat (2^(w u)) (u-1)) (Fin.ofNat (2^(w u)) j.val)).val

theorem symbol_injective (u q : ℕ) : Function.Injective (symbol u q) := by sorry

def rowWires (u q : ℕ) (i : Fin n) : Fin (rowWidth u q) ↪ Fin (seedWidth n u q) where
  toFun j := loc (Fin n) (rowWidth u q) (i,j)
  inj' _ _ h := (Prod.mk.inj ((loc (Fin n) (rowWidth u q)).injective h)).2

theorem read_symbol (i : Fin n) (e : Layout (seedWidth n u q) (rowWidth u q) a)
    (he : ∀ j, e (.inl j) = rowWires u q i j) (v : Tableaux.Word n u) :
    (splitBits e (seedCode q v)).2 = symbol u q (v i) := by sorry

def digitCost (u q : ℕ) := u*(18*(rowWidth u q+2)^4)

theorem control_digit (q : ℕ) (i : Fin n) (gate : Fin u → Gate b) :
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ digitCost u q ∧
      ∀ (x : Space (b+seedWidth n u q)) (v : Tableaux.Word n u),
        split (flat b (seedWidth n u q)) (run c x) (seedCode q v) =
        (gate (v i)).act (split (flat b (seedWidth n u q)) x (seedCode q v)) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Mixer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact two-level mixing gates

The mixing ratio is 1 to n. The second output optionally carries an i
phase. The values needed for the printer are just two square roots of
rational numbers, with no spectral choices.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Mixer
open Model Toffoli RationalPair
open scoped Classical InnerProductSpace ComplexConjugate

def keep (n : ℕ) := Real.sqrt ((n:ℝ)/(n+1))
def send (n : ℕ) := Real.sqrt (1/((n:ℝ)+1))

theorem norm_rule (n : ℕ) : (keep n : ℂ)^2 + (send n : ℂ)^2 = 1 := by sorry

def block (i j : Bits 2) (n : ℕ) (b : Bool) : Space 2 →ₗ[ℂ] Space 2 where
  toFun x := WithLp.toLp 2 fun k =>
    if k = i then (keep n : ℂ)*x i - (send n : ℂ)*x j
    else if k = j then tone b * ((send n : ℂ)*x i + (keep n : ℂ)*x j)
    else x k
  map_add' x y := by
    apply PiLp.ext
    intro k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro k
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
    split_ifs <;> ring

theorem block_at (i j : Bits 2) (n : ℕ) (b : Bool) (x : Space 2) (k : Bits 2) :
    block i j n b x k =
      if k = i then (keep n : ℂ)*x i - (send n : ℂ)*x j
      else if k = j then tone b * ((send n : ℂ)*x i + (keep n : ℂ)*x j)
      else x k := by sorry

theorem block_inner {i j : Bits 2} (h : i ≠ j) (n : ℕ) (b : Bool) (x y : Space 2) :
    ⟪block i j n b x,block i j n b y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

def mix (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) : UnitaryOn 2 :=
  ((block i j n b).isometryOfInner (block_inner h n b)).toLinearIsometryEquiv rfl

theorem mix_at (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) (x : Space 2) (k : Bits 2) :
    mix i j h n b x k = block i j n b x k := by sorry

theorem mix_basis (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) :
    mix i j h n b (basis i) =
      (keep n : ℂ) • basis i + (tone b * (send n : ℂ)) • basis j := by sorry

theorem mix_fixed (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool)
    (v : Bits 2) (hi : i ≠ v) (hj : j ≠ v) :
    mix i j h n b (basis v) = basis v := by sorry

end FourierSchur.OriginalAlphabet.Mixer

end
end

-- Original Alphabet Unary TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From a binary arity pair to a polynomial-time uniform circuit family -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Computability EffectiveLibraryTime EffectiveLibraryBits
open SmallEraseTM A2TM
open Polynomial (X eval_X)
open TMPlaceCore (cat fast_unsigned)

abbrev Header := Ix × Ix × Ix

def counters (t : ℕ × ℕ) : Header :=
  (⟨t.1.unpair.1⟩,⟨t.1.unpair.2⟩,⟨t.2⟩)

variable {w : ℕ → ℕ → ℕ} (C : ∀ n u, Circuit (w n u))

def family (k : ℕ) := C k.unpair.1 k.unpair.2

theorem load_counters (h₁ : ∀ n u, n ≤ (C n u).length) (h₂ : ∀ n u, u ≤ (C n u).length) :
    Writes (charge parameters (family C)) (query parameters) (fun t => code (counters t)) := by sorry

theorem from_counters (h₁ : ∀ n u, n ≤ (C n u).length) (h₂ : ∀ n u, u ≤ (C n u).length)
    (tape : ℕ → ℕ → ℕ → Tape)
    (ht : Fast (fun a : Header => tape a.1.val a.2.1.val a.2.2.val))
    (hw : Fast (fun a : Header => w a.1.val a.2.1.val))
    (hs : ∀ n u p, Stream p (C n u) (tape n u p)) :
    Generation.Uniform parameters (fun k => w k.unpair.1 k.unpair.2) (family C) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One controlled two-cell Young operator for all positions in the descending loop -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open Control (flat promote pack)
open GridFlagAux (turn pack_turn)
open SmallCycleControl (bits registers budget tagged mark Digit)
open SmallYoung (w d fee Distinct mag)
open BitCircuit (width)

abbrev pairBits (k : ℕ) := d (k+1) + d (k+1)
abbrev cellBank (k p : ℕ) := registers k + pairBits k + budget k p

def flagLayout (k : ℕ) : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
def readMark (k : ℕ) (b : Bits (registers k)) := b (flagLayout k (.inl 0))

theorem readMark_mark (i d : Digit k) : readMark k (mark i d) = decide (d < i) := by sorry

def cellOutput (c s : BitVec (w (k+1)) → ℝ) (q : Distinct (k+1)) : Space (pairBits k) :=
  (SmallYoung.diag c q.val : ℂ) • ket (BitCircuit.code q.val) +
    (s (mag q.val) : ℂ) • ket (BitCircuit.code q.val.swap)

def CellAction (k p : ℕ) (C : Circuit (cellBank k p))
    (c s : BitVec (w (k+1)) → ℝ) : Prop :=
  ∀ (b : Bits (registers k)) (q : Distinct (k+1)),
    run C (clean _ (budget k p) (tagged b (ket (BitCircuit.code q.val)))) =
      clean _ (budget k p) (tagged b
        (if readMark k b then cellOutput c s q else ket (BitCircuit.code q.val)))

def CellReady (k p : ℕ) (C : Circuit (cellBank k p)) : Prop :=
  C.length ≤ 22*fee (k+1) p ∧
  ∃ c s : BitVec (w (k+1)) → ℝ,
    (∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    (∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧ CellAction k p C c s

theorem cell_exists (k p : ℕ) : ∃ C, CellReady k p C := by sorry

theorem pairBits_fast : Fast pairBits := by sorry

theorem cellBank_fast {α : Type} [Data α] {u v : α → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun q => cellBank (u q) (v q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Route Place Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Readdressing one- and two-wire gates without modifying their matrices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model NandCompiler Control
variable {n m a k : ℕ}

def transport (e : Fin n ≃ Fin m) : Space n ≃ₗᵢ[ℂ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

theorem transport_apply (e : Fin n ≃ Fin m) (v : Space n) (y : Bits m) :
    transport e v y = v (y ∘ e) := by sorry

theorem transport_ket (e : Fin n ≃ Fin m) (x : Bits n) :
    transport e (ket x) = ket (x ∘ e.symm) := by sorry

theorem Wiring.transport {X A B : Type} [BitCircuit.Encoding A] [BitCircuit.Encoding B]
    {a : X → A} {b : X → B} (w : Wiring a b) (x : X) :
    PulseRoutePlace.transport w.wires (ket (BitCircuit.code (b x))) =
      ket (BitCircuit.code (a x)) := by sorry

def onGate (e : Fin n ≃ Fin m) (g : Gate n) : Gate m :=
  ⟨g.active,g.arity,g.inactive,g.wires.trans e,g.U⟩

def relabel (e : Fin n ≃ Fin m) (c : Circuit n) : Circuit m := c.map (onGate e)

theorem relabel_length (e : Fin n ≃ Fin m) (c : Circuit n) :
    (relabel e c).length = c.length := by sorry

theorem pack_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (t : Bits a) (v : Bits k) :
    pack (r.trans e) t v ∘ e = pack r t v := by sorry

theorem split_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (ψ : Space n) :
    split (r.trans e) (transport e ψ) = split r ψ := by sorry

theorem extend_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (U : UnitaryOn k) (ψ : Space n) :
    extend (r.trans e) U (transport e ψ) = transport e (extend r U ψ) := by sorry

theorem run_relabel (e : Fin n ≃ Fin m) (c : Circuit n) (ψ : Space n) :
    run (relabel e c) (transport e ψ) = transport e (run c ψ) := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Average Part
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear maps from arbitrary data amplitudes to all the initialized wires -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops PulseCoordinate Tableaux Finset
open scoped Classical Matrix
attribute [local instance 9000] space_complete
variable {k l K n b g r κ τ : ℕ}

def partMap (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K)
    (R : Input r κ τ) (i : Option (Word n (2*r))) :
    (Word n (2*r) → ℂ) →ₗ[ℂ] Space (totalWidth K r b κ τ) where
  toFun v := packetPart hr hb hn R v i
  map_add' v w := by
    cases i with
    | none =>
      simp only [packetPart]
      split
      · rw [WithLp.toLp_add,map_add]
      · simp
    | some i =>
      simp only [packetPart,SmallCycleControl.tagged,Pi.add_apply,add_smul,map_add]
      split <;> simp
  map_smul' c v := by
    cases i with
    | none =>
      simp only [packetPart,RingHom.id_apply]
      split
      · rw [WithLp.toLp_smul,map_smul]
      · simp
    | some i =>
      simp only [packetPart,SmallCycleControl.tagged,Pi.smul_apply,smul_eq_mul,
        ← smul_smul,map_smul,RingHom.id_apply]
      split <;> simp

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Selected Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent, exact walk implementation on a qubit register

The same circuit realizes all words, including in superposition. The
conjugated and inverse versions have the same cost. The predicate on
blocks is an equality for every input, including arbitrary entangled
spectators, and does not grant a gate oracle.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control QuerySegmentsConjugate HaarFinalParam PaddedPhysical
open scoped Classical
variable {I : Type} {n b u a q d s L k t : ℕ}
variable {key : I → Bits a} {c : Circuit (b+a)} {U : I → UnitaryOn b}

def Branches (key : I → Bits a) (c : Circuit (b+a)) (U : I → UnitaryOn b) : Prop :=
  ∀ (x : Space (b+a)) (z : I), split (flat b a) (run c x) (key z) =
    U z (split (flat b a) x (key z))

theorem Branches.dagger (h : Branches key c U) :
    Branches key (Model.dagger c) (fun z => (U z).symm) := by sorry

theorem Branches.mirror (h : Branches key c U) :
    Branches key (c.map gate) (fun z => mirrored (U z)) := by sorry

theorem Branches.place (h : Branches key c U) (e : Layout n b t) :
    Branches key (Control.place (QueryPhysical.wires e a) c) (fun z => extend e (U z)) := by sorry

theorem control_list (q : ℕ) (gate' : Fin u → Gate b) (p : List (Fin n)) :
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ p.length * digitCost u q ∧
      Branches (seedCode q) c (fun v : Tableaux.Word n u =>
        run (p.map fun i => gate' (v i))) := by sorry

namespace PairLibrary
variable (G : PairLibrary)

def controlCost (b n q : ℕ) := n*digitCost (G.choices b) q

theorem control_walk (n b q : ℕ) :
    ∃ c : Circuit (b+seedWidth n (G.choices b) q), c.length ≤ G.controlCost b n q ∧
      Branches (fun z => seedCode q (G.digits n b z)) c (fun z => run (G.circuit z)) := by sorry

theorem control_sampler (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let u := G.choices b
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ G.controlCost b n q ∧
      Branches (G.seedBits e hL a q) c
        (fun z => run (G.circuit (G.sampleWord e hL a z))) := by sorry

theorem control_cost (hL : 240 ≤ L) {a A : ℝ} (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) :
    let n := G.length L d a
    G.controlCost (bits L countPower d) n (seedPrecision L n A) ≤
      L^seedPower countPower * (L^3 * (18*(19*maxPrecision L A+1+2)^4)) := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Hot Bit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact single-excitation splitting and initialization -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli BinaryQFT Mixer
open DigitalPulse.Arithmetic (writeBit bit_basis)
variable {n m r : ℕ}

def vac (n : ℕ) : Bits n := fun _ => false

def hot (i : Fin n) : Bits n := fun j => decide (j = i)

theorem hot_inj (n : ℕ) : Function.Injective (hot (n:=n)) := by sorry

theorem split_hot (e : Layout n m r) (i : Fin m) :
    splitBits e (hot (e (.inl i))) = ⟨vac r,hot i⟩ := by sorry

def splitter (r : ℕ) : UnitaryOn 2 :=
  mix (hot 0) (hot 1) ((hot_inj _).ne (by decide)) r false

def spread (i j : Fin n) (h : i ≠ j) (r : ℕ) : Gate n :=
  localGate (pair i j h) (Or.inr rfl) (splitter r)

theorem spread_pair (i j : Fin n) (h : i ≠ j) (r : ℕ) :
    (spread i j h r).act (basis (hot i)) =
      (keep r : ℂ) • basis (hot i) + (send r : ℂ) • basis (hot j) := by sorry

theorem spread_off (i j : Fin n) (h : i ≠ j) (r : ℕ) (k : Fin n) (hi : i ≠ k) (hj : j ≠ k) :
    (spread i j h r).act (basis (hot k)) = basis (hot k) := by sorry

theorem initialize_hot (i : Fin n) : (writeBit i true).act (basis (vac n)) = basis (hot i) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Mixer TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A joint printer for address changes and seed rotations -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Mixer
open Model Model.Generation Toffoli RationalPair A2TM EffectiveLibraryBits SmallEraseTM
open scoped Classical

variable {α : Type} [Data α] {n p : α → ℕ}

theorem printer (i j : Bits 2) (h : i ≠ j) (b : Bool) (hn : Fast n) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ x, Accurate (mix i j h (n x) b) (A x) (p x) := by sorry

end FourierSchur.OriginalAlphabet.Mixer

end
end

-- Small Uniform Cell Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Act on the selected cells, preserving all other coordinates and the comparison bit -/
set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open Control (flat promote pack pack_promote)
open GridFlagAux (turn pack_turn)
open SmallCycleControl (bits registers budget tagged mark Digit wires)
open SmallYoung (w d fee Distinct mag Place Targets coord rest column input image grow grow_pad)
open SmallValid (Label label)
open Tableaux (FourierLabel)

def attachTag (r : ℕ) (e : Layout N n t) : Layout (r+N) (r+n) t := promote (flat r N) e

theorem slot_tag (r : ℕ) (e : Layout N n t) (z : Bits t) (b : Bits r) (x : Space n) :
    slot (attachTag r e) z (tagged b x) = tagged b (slot e z x) := by sorry

theorem local_run {r : ℕ} (e : Layout N n t) (z : Bits t) (b : Bits r)
    {C : Circuit (r+n+a)} {x y : Space n}
    (h : run C (clean _ a (tagged b x)) = clean _ a (tagged b y)) :
    run (place (grow (attachTag r e) a) C) (clean _ a (tagged b (slot e z x))) =
      clean _ a (tagged b (slot e z y)) := by sorry

def cellPlaced (e : Place (k+1) t) (p : ℕ) (C : Circuit (cellBank k p)) :
    Circuit (cycleWidth k p) := place (grow (attachTag (registers k) e) (budget k p)) C

theorem placed_column {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    {C : Circuit (cellBank k p)} {c s : BitVec (w (k+1)) → ℝ} (h : CellAction k p C c s)
    (a : Digit k) (L : FourierLabel (k+1)) :
    run (cellPlaced e p C) (clean (wires k) (budget k p)
      (tagged (mark i.succ a) (ket (BitCircuit.code (label L))))) =
    clean _ _ (tagged (mark i.succ a) (if a < i.succ then column i.castSucc i.succ c s L
      else ket (BitCircuit.code (label L)))) := by sorry

theorem cellPlaced_core {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    {C : Circuit (cellBank k p)} (h : CellReady k p C) : Core i p (cellPlaced e p C) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Route Place Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Static rewiring commutes with the clean ancillary tail and preserves defects -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model NandCompiler
open PulseCompact (defect)
variable {n m N M : ℕ}

def liftWires (e : Fin n ≃ Fin m) (a : ℕ) : Fin (n+a) ≃ Fin (m+a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)

theorem lift_join (e : Fin n ≃ Fin m) (a : ℕ) (x : Bits n) (y : Bits a) :
    join x y ∘ (liftWires e a).symm = join (x ∘ e.symm) y := by sorry

theorem transport_clean (e : Fin n ≃ Fin m) (a : ℕ) (x : Space n) :
    transport (liftWires e a) (clean n a x) = clean m a (transport e x) := by sorry

def padWires (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M) :
    Fin N ≃ Fin M :=
  (finCongr h.symm).trans ((liftWires e a).trans (finCongr j))

theorem transport_pad (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (v : Space n) :
    transport (padWires e a h j) (ReachPad hn v) = ReachPad hm (transport e v) := by sorry

theorem defect_relabel (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (c : Circuit N) (x y : Space n) :
    defect (relabel (padWires e a h j) c) hm (transport e x) (transport e y) =
      transport (padWires e a h j) (defect c hn x y) := by sorry

theorem defect_norm (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (c : Circuit N) (x y : Space n) :
    ‖defect (relabel (padWires e a h j) c) hm (transport e x) (transport e y)‖ =
      ‖defect c hn x y‖ := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Average Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear maps from arbitrary data amplitudes to all the initialized wires -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops PulseCoordinate Tableaux Finset
open scoped Classical Matrix
attribute [local instance 9000] space_complete
variable {k l K n b g r κ τ : ℕ}

def coherentMap {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (p : I → Bits m) (F : I → E →ₗ[ℂ] Space n) :
    E →L[ℂ] Space (m+n) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => join p (fun i => F i v)
       map_add' := by
         intro v w
         simp only [join,TensorCall.controlled,one_smul,map_add,Finset.sum_add_distrib]
       map_smul' := by
         intro c v
         simp only [join,TensorCall.controlled,one_smul,map_smul,RingHom.id_apply,Finset.smul_sum]
    } : E →ₗ[ℂ] Space (m+n))

def assemblyMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K) (a : Fin g)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^κ))
    (F : Word l (2*(g*r)) → ∀ s : Finset (Fin k), Spectators (letters r a) s →
      E →ₗ[ℂ] (Word s.card (2*r) → ℂ)) :
    E →L[ℂ] Space (width (Labels k l g r) + totalWidth K r b κ τ) :=
  coherentMap (n:=totalWidth K r b κ τ) (address (k:=k) (l:=l) (r:=r) (a:=a))
    (fun i => (partMap hr hb (mask_le hk i.2.1)
      (register a dual y i.2.1.card v z) i.2.2.2).comp (F i.1 i.2.1 i.2.2.1))

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Shared Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact tensor application with a shared quantum seed

Placing a controlled circuit on each letter reuses the same seed wires.
The tensor formula is proved for all product states, then used for the
matrix entries on the full, entangled two-word space.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore
open scoped Classical
variable {I J : Type} [Fintype J] {a b N : ℕ}

theorem shared_partial (L : Wires (fun _ : J => b) N) (key : I → Bits a)
    (c : J → Circuit (b+a)) (C : J → I → Circuit b)
    (h : ∀ i, Branches key (c i) (fun z => run (C i z))) (s : Finset J) :
    ∃ d : Circuit (N+a), ∃ D : I → Circuit N,
      d.length = ∑ i ∈ s, (c i).length ∧ Branches key d (fun z => run (D z)) ∧
      ∀ z (v : J → Space b), run (D z) (state L v) =
        state L (stage s v (fun i => run (C i z) (v i))) := by sorry

theorem shared_tensor (L : Wires (fun _ : J => b) N) (key : I → Bits a)
    (c : J → Circuit (b+a)) (C : J → I → Circuit b)
    (h : ∀ i, Branches key (c i) (fun z => run (C i z))) :
    ∃ d : Circuit (N+a), ∃ D : I → Circuit N,
      d.length = ∑ i, (c i).length ∧ Branches key d (fun z => run (D z)) ∧
      ∀ z (v : J → Space b), run (D z) (state L v) =
        state L (fun i => run (C i z) (v i)) := by sorry

def plainLetter (c : Circuit b) : Circuit (b+1) := place (flat b 1) c

def codedLetter (c : Circuit (b+a)) : Circuit (b+1+a) :=
  place (QueryPhysical.wires (flat b 1) a) c

def oriented {n : ℕ} (dual : Bool) (c : Circuit n) : Circuit n :=
  if dual then c.map QuerySegmentsConjugate.gate else c

theorem oriented_length (dual : Bool) {n : ℕ} (c : Circuit n) :
    (oriented dual c).length = c.length := by sorry

theorem oriented_action (dual : Bool) (c : Circuit b) :
    run (oriented dual c) =
      if dual then QuerySegmentsConjugate.mirrored (run c) else run c := by sorry

theorem Branches.orient {key : I → Bits a} {c : Circuit (b+a)} {C : I → Circuit b}
    (h : Branches key c (fun z => run (C z))) (dual : Bool) :
    Branches key (codedLetter (b:=b) (a:=a) (oriented dual c))
      (fun z => run (plainLetter (oriented dual (C z)))) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Hot Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform superposition of all letters in a single row

The final wire holds the unsent amplitude. Each of the preceding wires
gets exactly one equal share in a single two-qubit operation.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli Mixer
open DigitalPulse.Arithmetic (writeBit)
variable {u : ℕ}

def mass (r : ℕ) : ℂ := (Real.sqrt r : ℝ)

theorem mass_keep (r : ℕ) : mass (r+1) * (keep r : ℂ) = mass r := by sorry

theorem mass_send (r : ℕ) : mass (r+1) * (send r : ℂ) = 1 := by sorry

def step (i : Fin u) (r : ℕ) :=
  spread (Fin.last u) i.castSucc (Fin.castSucc_ne_last i).symm r

def chain : List (Fin u) → Circuit (u+1)
  | [] => []
  | i :: l => step i (l.length+1) :: chain l

theorem chain_length (l : List (Fin u)) : (chain l).length = l.length := by sorry

theorem chain_off (l : List (Fin u)) (i : Fin u) (hi : i ∉ l) :
    run (chain l) (basis (hot i.castSucc)) = basis (hot i.castSucc) := by sorry

theorem chain_action (l : List (Fin u)) (hl : l.Nodup) :
    mass (l.length+1) • run (chain l) (basis (hot (Fin.last u))) =
      (l.map (fun i => basis (hot i.castSucc))).sum + basis (hot (Fin.last u)) := by sorry

def prepare (u : ℕ) : Circuit (u+1) :=
  writeBit (Fin.last u) true :: chain (List.finRange u)

theorem prepare_length (u : ℕ) : (prepare u).length = u+1 := by sorry

theorem prepare_action (u : ℕ) :
    run (prepare u) (basis (vac (u+1))) =
      (mass (u+1))⁻¹ • ∑ i : Fin (u+1), basis (hot i) := by sorry

theorem unprepare_action (u : ℕ) :
    run (dagger (prepare u)) ((mass (u+1))⁻¹ • ∑ i : Fin (u+1), basis (hot i)) =
      basis (vac (u+1)) := by sorry

theorem chain_get (l : List (Fin u)) (i : ℕ) (h : i < (chain l).length) :
    (chain l)[i] = step (l[i]'(by rwa [chain_length] at h)) (l.length-i) := by sorry

theorem prepare_eq (u : ℕ) :
    prepare u = writeBit (Fin.last u) true ::
      (List.finRange u).map (fun i => step i (u-i.val)) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Ray Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit eigenvectors for the fixed gate alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model Toffoli Mixer Matrix
open scoped InnerProductSpace

def frame (t : Tag (Bits 2)) : UnitaryOn 2 :=
  if h : t.1 = t.2.1 then 1 else mix t.1 t.2.1 h 1 t.2.2

theorem balanced (i j : Bits 2) (h : i ≠ j) (b : Bool) :
    (mix i j h 1 b (basis i)).ofLp =
      (send 1 : ℂ) • (Pi.single i 1 + Pi.single j (tone b)) := by sorry

theorem frame_projector (t : Tag (Bits 2)) :
    (axis t).P = vecMulVec (frame t (basis t.1)).ofLp (star (frame t (basis t.1)).ofLp) := by sorry

theorem projector_action (t : Tag (Bits 2)) (x : Space 2) :
    (axis t).P *ᵥ x.ofLp = ((frame t).symm x t.1) • (frame t (basis t.1)).ofLp := by sorry

def atPoint (i : Bits 2) (z : ℂ) (x : Space 2) : Space 2 :=
  x + (z-1) • (x i • basis i)

theorem atPoint_apply (i : Bits 2) (z : ℂ) (x : Space 2) (k : Bits 2) :
    atPoint i z x k = if k = i then z * x k else x k := by sorry

theorem plane_action (v : Label) (x : Space 2) :
    plain v x = frame v.1
      (atPoint v.1.1 (phase (4*signed v.2)) ((frame v.1).symm x)) := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Uniform Cell Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The active pair is a contiguous field in the first tableau, in packed coordinate order -/
set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open Control (flat promote nest)
open GridFlagAux (turn)
open SmallCycleControl (bits registers budget wires)
open SmallYoung (d Place Targets grow active atCell)
open SmallLayer (after)

theorem active_value (i : Fin k) (b : Fin (pairBits k)) :
    (active i.castSucc i.succ b).val = b.val + d (k+1)*i.val := by sorry

theorem attach_left (e : Layout N n t) (r : ℕ) (i : Fin r) :
    (attachTag r e (.inl (left r n i))).val = i.val := by sorry

theorem attach_right (e : Layout N n t) (r : ℕ) (i : Fin n) :
    (attachTag r e (.inl (right r n i))).val = r+(e (.inl i)).val := by sorry

theorem grow_left (e : Layout N n t) (r : ℕ) (i : Fin n) :
    (grow e r (.inl (left n r i))).val = (e (.inl i)).val := by sorry

theorem grow_right (e : Layout N n t) (r : ℕ) (i : Fin r) :
    (grow e r (.inl (right n r i))).val = N + i.val := by sorry

abbrev CellParams := ℕ × ℕ × ℕ × ℕ

def cellAddress (p : CellParams) (j : ℕ) :=
  if j < p.1 then j else if j < p.2.1 then j+p.2.2.1 else p.2.2.2+(j-p.2.1)

def cellParams (i : Fin k) : CellParams :=
  (registers k,registers k+pairBits k,d (k+1)*i.val,wires k)

theorem cell_address_at (e : Layout N n t) (r a v : ℕ)
    (he : ∀ j, (e (.inl j)).val = j.val+v) (j : Fin (r+n+a)) :
    (grow (attachTag r e) a (.inl j)).val = cellAddress (r,r+n,v,r+N) j.val := by sorry

theorem cell_address {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    (p : ℕ) (j : Fin (cellBank k p)) :
    (grow (attachTag (registers k) e) (budget k p) (.inl j)).val =
      cellAddress (cellParams i) j.val := by sorry

theorem cellAddress_fast :
    Fast (fun z : CellParams × ℕ => cellAddress z.1 z.2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Actual wire error on all cells, including the bad component -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem guard_point_norm (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, ‖T (guardedBlock k l p b t a v) u‖ = ‖T v u‖ := by sorry

theorem averageLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := width (Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by sorry

theorem averageRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := width (Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Word Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computational coordinates for the two-set paired data register

Each physical letter has b low wires and one set wire. A conjugated
walk is used on the second word precisely in the contraction case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore NandCompiler
open HaarPair (secondUnitary)
open MPSCoordinates (index)
open scoped Classical
variable {b k l s : ℕ}

def letterIndex (e : s = 2^b) : Bits (b+1) ≃ Fin (2*s) :=
  (splitBits (flat b 1)).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr (index 1) ((index b).trans (finCongr e.symm))).trans finProdFinEquiv))

theorem letterIndex_pack (e : s = 2^b) (u : Bits 1) (x : Bits b) :
    letterIndex e (pack (flat b 1) u x) =
      finProdFinEquiv ((index 1 u : Fin 2),finCongr e.symm (index b x)) := by sorry

theorem bar_basis (x : Bits b) : QuerySegmentsConjugate.bar (ket x) = ket x := by sorry

theorem oriented_entry (dual : Bool) (c : Circuit b) (x y : Bits b) :
    run (oriented dual c) (ket x) y =
      secondUnitary (DesignWalk.asMatrix b (run c)) dual (index b y) (index b x) := by sorry

theorem letter_entry (e : s = 2^b) (dual : Bool) (c : Circuit b) (x y : Bits (b+1)) :
    run (plainLetter (oriented dual c)) (ket x) y =
      Haar.onSets (secondUnitary (PairLibrary.matrixCast e (run c)) dual)
        (letterIndex e y) (letterIndex e x) := by sorry

abbrev Site (k l : ℕ) := Fin k ⊕ Fin l
def dataSize (k l b : ℕ) := (k+l)*(b+1)

def dataWires (k l b : ℕ) : GridTensorCore.Wires (fun _ : Site k l => b+1) (dataSize k l b) :=
  (Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

abbrev WordPair (k l s : ℕ) := Tableaux.Word k (2*s) × Tableaux.Word l (2*s)

def pairIndex (k l : ℕ) (e : s = 2^b) : Bits (dataSize k l b) ≃ WordPair k l s :=
  (read (dataWires k l b)).trans ((Equiv.arrowCongr (Equiv.refl _) (letterIndex e)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _))

theorem pairIndex_left (e : s = 2^b) (x : Bits (dataSize k l b)) (i : Fin k) :
    (pairIndex k l e x).1 i = letterIndex e (read (dataWires k l b) x (.inl i)) := by sorry

theorem pairIndex_right (e : s = 2^b) (x : Bits (dataSize k l b)) (i : Fin l) :
    (pairIndex k l e x).2 i = letterIndex e (read (dataWires k l b) x (.inr i)) := by sorry

def onRight (dual : Bool) : Site k l → Bool := Sum.elim (fun _ => false) (fun _ => dual)

theorem product_ket {J : Type} [Fintype J] {N : ℕ}
    (L : GridTensorCore.Wires (fun _ : J => b) N) (x : Bits N) :
    state L (fun i => ket (read L x i)) = ket x := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet One Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A nine-gate implementation of each one-bit-controlled alphabet letter

The scalar correction is necessary on coherent superpositions of seeds.
It is applied on both values of the low data bit when the control is set.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model
open Control (pairGate flat lc address addressEquiv selective split_address
  selective_apply pairGate_run phase_gate pairGate_length selective_length)

def relative (z : ℂ) (hz : ‖z‖ = 1) : Circuit 3 :=
  pairGate lc (Control.phase z hz false true) ++
  pairGate lc (Control.phase z hz true true)

theorem relative_action (z : ℂ) (hz : ‖z‖ = 1) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (relative z hz) x) c =
      if c 0 then z • split (flat 2 1) x c else split (flat 2 1) x c := by sorry

def middle (v : Label) : Circuit 3 :=
  selective (phase (2*signed v.2)) (phase_norm _) (addressEquiv.symm v.1.1) true

theorem middle_action (v : Label) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (middle v) x) c =
      if c 0 then atPoint v.1.1 (phase (4*signed v.2)) (split (flat 2 1) x c)
      else split (flat 2 1) x c := by sorry

def controlled (v : Label) : Circuit 3 :=
  pairGate (flat 2 1) (frame v.1).symm ++ middle v ++
    pairGate (flat 2 1) (frame v.1) ++ relative (phase (-signed v.2)) (phase_norm _)

theorem controlled_length (v : Label) : (controlled v).length = 9 := by sorry

theorem controlled_action (v : Label) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (controlled v) x) c =
      if c 0 = true then gate v (split (flat 2 1) x c) else split (flat 2 1) x c := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Uniform Cell TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All controlled adjacent positions are wired by integer arithmetic from one two-cell list -/
set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (bits registers budget wires)
open SmallYoung (d Place Targets grow)

theorem pair_layout (i : Fin k) : ∃ t, ∃ e : Place (k+1) t, Targets i.castSucc i.succ e := by sorry

def idleCount (i : Fin k) := (pair_layout i).choose
def atPair (i : Fin k) : Place (k+1) (idleCount i) := (pair_layout i).choose_spec.choose

theorem atPair_targets (i : Fin k) : Targets i.castSucc i.succ (atPair i) := by sorry

def position (hk : 0 < k) (j : ℕ) : Fin k := ⟨k-1-j,by omega⟩

def allCores (hk : 0 < k) (p : ℕ) (C : Circuit (cellBank k p)) (j : ℕ) :=
  cellPlaced (atPair (position hk j)) p C

theorem allCores_valid (hk : 0 < k) {C : Circuit (cellBank k p)}
    (h : CellReady k p C) : Cores k p (allCores hk p C) := by sorry

variable {u v : ℕ → ℕ}

theorem uniform_indexedLayout {w t a : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (L : ∀ q, Layout (t q) (w q) (a q)) (d : ℕ → CellParams)
    (hc : Uniform parameters w C) (ht : Fast t) (hd : Fast d)
    (he : ∀ q j, (L q (.inl j)).val = cellAddress (d q) j.val) :
    Uniform parameters t (fun q => place (L q) (C q)) := by sorry

theorem uniform_atPair (hu : Fast u) (hv : Fast v)
    {i : ∀ q, Fin (u q)} (hi : Fast (fun q => (i q).val))
    {C : ∀ q, Circuit (cellBank (u q) (v q))}
    (hc : Uniform parameters (fun q => cellBank (u q) (v q)) C) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => cellPlaced (atPair (i q)) (v q) (C q)) := by sorry

theorem uniform_allCores (hu : Fast u) (hv : Fast v) (hk : ∀ q, 0 < u q)
    {C : ∀ q, Circuit (cellBank (u q) (v q))}
    (hc : Uniform parameters (fun q => cellBank (u q) (v q)) C) :
    Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1))
      (indexed (fun q => allCores (hk q) (v q) (C q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def costLeft (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
  let m := width (Labels k l g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costLeft_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

def costRight (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : l ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
  let m := width (Labels l k g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costRight_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Word Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From the shared walk circuit to the restricted paired physical basis change

The tensor product of the actual letter gates has the exact matrix
entries of the two simultaneous word actions. Linear extension is on
the full word register, so no separability assumption is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore NandCompiler HighestWeight WordCasimir
open HaarPair (Joint PairSpace changeLeft changeRight first second changeWord
  read_change read_first read_second secondUnitary basisChange)
open scoped Classical
variable {b k l s d : ℕ}

def pairEncode (k l : ℕ) (e : s = 2^b) :
    Joint k l (2*s) ≃ₗᵢ[ℂ] Space (dataSize k l b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairIndex k l e).symm

theorem pairEncode_apply (e : s = 2^b) (v : Joint k l (2*s)) (x : Bits (dataSize k l b)) :
    pairEncode k l e v x = v (pairIndex k l e x) := by sorry

theorem left_apply (A : Haar.Mat d) (v : Joint k l d)
    (x : Tableaux.Word k d) (y : Tableaux.Word l d) :
    changeLeft A v (x,y) = ∑ z, powerMatrix k A x z * v (z,y) := by sorry

theorem right_apply (B : Haar.Mat d) (v : Joint k l d)
    (x : Tableaux.Word k d) (y : Tableaux.Word l d) :
    changeRight B v (x,y) = ∑ z, powerMatrix l B y z * v (x,z) := by sorry

def pairedEntry (dual : Bool) (U : Haar.Group s) (y x : WordPair k l s) : ℂ :=
  powerMatrix k (Haar.onSets U.val) y.1 x.1 *
    powerMatrix l (Haar.onSets (secondUnitary U dual)) y.2 x.2

theorem paired_apply (dual : Bool) (U : Haar.Group s)
    (v : PairSpace k l s) (y : WordPair k l s) :
    (basisChange k l dual U v).val y = ∑ x, pairedEntry dual U y x * v.val x := by sorry

def tensorAction (k l : ℕ) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) : Prop :=
  ∀ v : Site k l → Space (b+1), run D (state (dataWires k l b) v) =
    state (dataWires k l b) (fun i => run (plainLetter (oriented (onRight dual i) c)) (v i))

theorem tensor_entry (e : s = 2^b) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) (h : tensorAction k l dual c D)
    (x y : Bits (dataSize k l b)) :
    run D (ket x) y = pairedEntry dual (PairLibrary.matrixCast e (run c))
      (pairIndex k l e y) (pairIndex k l e x) := by sorry

theorem tensor_physical (e : s = 2^b) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) (h : tensorAction k l dual c D) (v : PairSpace k l s) :
    run D (pairEncode k l e v.val) =
      pairEncode k l e (basisChange k l dual (PairLibrary.matrixCast e (run c)) v).val := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Physical Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single two-cell program per stage and the complete forward and reverse family -/
set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallGrowth (bankSize)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev Pieces (k L n p : ℕ) := GrowthParts k L n ×
  Circuit (cellBank k p) × PathTest k × PathTest (k+1)

def wired (hk : 0 < k) (R : Pieces k L n p) : Ingredients k L n p :=
  ⟨R.1,allCores hk p R.2.1,R.2.2⟩

def PiecesValid (hk : 0 < k) (hn : SmallGrowth.room k L ≤ n) (R : Pieces k L n p) : Prop :=
  GrowthValid hk hn R.1 ∧ CellReady k p R.2.1 ∧ PathValid k R.2.2.1 ∧ PathValid (k+1) R.2.2.2

theorem wired_valid {hk : 0 < k} {hn : SmallGrowth.room k L ≤ n}
    {R : Pieces k L n p} (h : PiecesValid hk hn R) :
    Works hk hn (wired hk R) := by sorry

theorem pieces_exist (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n)
    (p : ℕ) : ∃ R : Pieces k L n p, PiecesValid hk hn R := by sorry

def PiecesPrinted (u v w r : ℕ → ℕ) (R : ∀ q, Pieces (u q) (v q) (w q) (r q)) : Prop :=
  PrintGrowth u v w (fun q => (R q).1) ∧
  Uniform parameters (fun q => cellBank (u q) (r q)) (fun q => (R q).2.1) ∧
  PathMachine u (fun q => (R q).2.2.1) ∧
  PathMachine (fun q => u q+1) (fun q => (R q).2.2.2)

theorem wired_printed {u v w r : ℕ → ℕ} (hu : Fast u) (hr : Fast r) (hk : ∀ q, 0 < u q)
    {R : ∀ q, Pieces (u q) (v q) (w q) (r q)} (h : PiecesPrinted u v w r R) :
    Prints u v w r (fun q => wired (hk q) (R q)) := by sorry

abbrev DataLists := ∀ q j, Pieces (level q j) (timeBits q) (stageBank q j) (timeBits q)
def routed (R : DataLists) : Inputs := fun q j => wired (level_pos q j) (R q j)
def machineLists (R : DataLists) := built (runInputs (routed R))

def DataValid (R : DataLists) :=
  ∀ q j, PiecesValid (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def DataGenerated (R : DataLists) :=
  PiecesPrinted (fun z => level z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => R z.unpair.1 z.unpair.2)

theorem routed_valid {R : DataLists} (h : DataValid R) : InputsValid (routed R) := by sorry

theorem routed_generated {R : DataLists} (h : DataGenerated R) : InputsGenerated (routed R) := by sorry

theorem physical_lists : ∃ R : DataLists, DataValid R ∧ Correct (machineLists R) ∧
    Bounds (machineLists R) := by sorry

theorem generated_lists {R : DataLists} (h : DataValid R) (hu : DataGenerated R) :
    Uniform parameters work (assemble (machineLists R)) ∧
    Uniform parameters work (fun q => dagger (assemble (machineLists R) q)) ∧
    Bounds (machineLists R) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same list of gates for all sixteen Walsh pulse choices -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 265000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def groupCost (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (hl : l ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  if y.1 then costRight (k:=k) (l:=l) hr hb h U hg a dual y hl t v
  else costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v

theorem groupCost_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (groupCost hr hb h U hg a dual y hk hl t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Basis Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact controlled basis changes and their adjoints on the two-word encoding

The circuit depends on the design parameters, never on an individual
seed or input. Its action on the encoded Schur sectors is proved in
both directions, including arbitrary superpositions of the seeds.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore HaarFinalParam PaddedPhysical
open HaarPair (PairSpace basisChange)
open ShuffleLift (slot slot_block)
open scoped Classical InnerProductSpace
variable {I : Type} {a b k l s N L d : ℕ}

theorem slot_test (t : Bits a) (x : Space b) (y : Space (b+a)) :
    ⟪slot (flat b a) t x,y⟫_ℂ = ⟪x, split (flat b a) y t⟫_ℂ := by sorry

theorem Branches.slot_run {key : I → Bits a} {c : Circuit (b+a)} {U : I → UnitaryOn b}
    (h : Branches key c U) (z : I) (x : Space b) :
    run c (slot (flat b a) (key z) x) = slot (flat b a) (key z) (U z x) := by sorry

theorem encoded_tensor (k l : ℕ) (dual : Bool) (key : I → Bits a)
    (c : Circuit (b+a)) (C : I → Circuit b)
    (h : Branches key c (fun z => run (C z))) :
    ∃ f : Circuit (dataSize k l b+a), ∃ F : I → Circuit (dataSize k l b),
      f.length = (k+l)*c.length ∧ Branches key f (fun z => run (F z)) ∧
      ∀ z, tensorAction k l dual (C z) (F z) := by sorry

def register (k l : ℕ) (e : s = 2^b) (key : I → Bits a) (z : I) (v : PairSpace k l s) :
    Space (dataSize k l b+a) :=
  slot (flat _ _) (key z) (pairEncode k l e v.val)

def packets [Fintype I] (e : s = 2^b) (key : I → Bits a) (v : I → PairSpace k l s) :
    Space (dataSize k l b+a) := ∑ z, register k l e key z (v z)

theorem packets_norm [Fintype I] (e : s = 2^b) (key : I → Bits a)
    (hk : Function.Injective key) (v : I → PairSpace k l s) :
    ‖packets e key v‖^2 = ∑ z, ‖v z‖^2 := by sorry

theorem controlled_basis (k l : ℕ) (dual : Bool) (e : s = 2^b) (key : I → Bits a)
    (c : Circuit (b+a)) (C : I → Circuit b) (h : Branches key c (fun z => run (C z)))
    (U : I → Haar.Group s) (hU : ∀ z, U z = PairLibrary.matrixCast e (run (C z))) :
    ∃ f : Circuit (dataSize k l b+a), f.length = (k+l)*c.length ∧
      ∀ z (v : PairSpace k l s),
        run f (register k l e key z v) = register k l e key z (basisChange k l dual (U z) v) ∧
        run (dagger f) (register k l e key z v) =
          register k l e key z (star (basisChange k l dual (U z)) v) := by sorry

namespace PairLibrary
variable (G : PairLibrary)

theorem basis_circuit (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ f : Circuit (dataSize k l b+seedWidth n (G.choices b) q),
      f.length + (dagger f).length ≤ 2*((k+l)*G.controlCost b n q) ∧
      ∀ v : Fin D.n → PairSpace k l s,
        run f (packets e key v) = packets e key (fun z => basisChange k l dual (D.U z) (v z)) ∧
        run (dagger f) (packets e key v) =
          packets e key (fun z => star (basisChange k l dual (D.U z)) (v z)) := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Positive and negative Boolean folds on nonempty batches of path responses -/
set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (right_inj)

def positiveRow (n j : ℕ) : Circuit (testWidth n) :=
  triple (readAt n j) (accAt n j) (destAt n j)
    (separate _ _ _ _) (separate _ _ _ _) (acc_ne_dest n j)

def literal (b : Bool) (n j : ℕ) := if b then positiveRow n j else testRow n j

theorem literal_run (b : Bool) (n j : ℕ) (v : Bits (testWidth n)) :
    run (literal b n j) (ket v) = ket (Function.update v (destAt n j)
      (v (destAt n j) ^^ (decide (v (readAt n j) = b) && v (accAt n j)))) := by sorry

def foldRows (b : Bool) (n j : ℕ) := beginTest n ++ (List.range j).flatMap (literal b n)
def foldGate (b : Bool) (n : ℕ) := foldRows b n (n+1)
def matchBits (b : Bool) (x : Bits n) := decide (∀ i, x i = b)

def FoldFlag (b : Bool) (x : Bits (n+1)) (j : ℕ) (y : Bits (testWidth n)) : Prop :=
  (∀ i : Fin (n+1), y (left _ _ i) = x i) ∧
  (∀ i : Fin (1+(n+1)), i.val < n+1-j → y (right _ _ i) = false) ∧
  (y (right _ _ (current n j)) = true ↔ ∀ i : Fin (n+1), i.val < j → x i = b)

theorem first_literal (b : Bool) (x : Bits (n+1)) :
    ∃ y, run (beginTest n) (ket (join x (zeros (1+(n+1))))) = ket y ∧ FoldFlag b x 0 y := by sorry

theorem next_literal {j : ℕ} (hj : j < n+1) {b : Bool} (x : Bits (n+1)) (y : Bits (testWidth n))
    (h : FoldFlag b x j y) :
    ∃ z, run (literal b n j) (ket y) = ket z ∧ FoldFlag b x (j+1) z := by sorry

theorem folded_flag {j : ℕ} (hj : j ≤ n+1) (b : Bool) (x : Bits (n+1)) :
    ∃ y, run (foldRows b n j) (ket (join x (zeros (1+(n+1))))) = ket y ∧ FoldFlag b x j y := by sorry

theorem foldGate_sets (b : Bool) (n : ℕ) :
    Sets (matchBits b) (foldGate b n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A concrete per-group budget, with the seed and reference kept coherently -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ L c D h : ℕ} {A a C : ℝ}

universe u

def achieved (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (A C : ℝ) : Prop :=
  ∀ {I : Type u} {k l h : ℕ} (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ),
    (letI : NeZero (g*r) := chosen_nonzero hg hr
     dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
    h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
    (∀ i < h, |t i| ≤ duration L c) →
    ∀ (y : PulseChoice) (j : Fin g) (u : ℝ) (as : List (Fin g)) (hk : k ≤ K) (hl : l ≤ K),
    |u| ≤ 1 →
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op y) b u) as
    let f := groupCost hrb hb hw U (chosen_count hg) j dual y hk hl u
    let e := fun i => ∑ z, (f (V (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist (x i) (op ∘ p) t h z)))^2
    Summable e ∧ Real.sqrt (∑' i, e i) ≤ Real.exp (-A*L)

theorem achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) κ (digits (A+1) (a+degree c+2) L) ≤ N)
    {U : Circuit N} (hu : works (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (Real.exp (-(A+1)*L))) :
    achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Hot Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicitly ordered tensor products and the uniform quantum seed -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli GridTensorCore Control
open scoped Classical
variable {I : Type} {m n u N : ℕ}

def bankLayout (L : Wires (fun _ : I => m) N) (i : I) : Layout N m (slot L i).choose :=
  (slot L i).choose_spec.choose

theorem bankLayout_at (L : Wires (fun _ : I => m) N) (i : I) (j : Fin m) :
    bankLayout L i (.inl j) = L ⟨i,j⟩ := by sorry

def batch (L : Wires (fun _ : I => m) N) (c : I → Circuit m) (l : List I) : Circuit N :=
  l.flatMap (fun i => place (bankLayout L i) (c i))

theorem batch_length (L : Wires (fun _ : I => m) N) (c : I → Circuit m) (l : List I)
    (d : ℕ) (h : ∀ i, (c i).length = d) :
    (batch L c l).length = l.length*d := by sorry

theorem batch_action [Fintype I] (L : Wires (fun _ : I => m) N) (c : I → Circuit m)
    (l : List I) (h : l.Nodup) (v : I → Space m) :
    run (batch L c l) (state L v) =
      state L (fun i => if i ∈ l then run (c i) (v i) else v i) := by sorry

def rows (n m : ℕ) : Wires (fun _ : Fin n => m) (n*m) :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

theorem rows_at (i : Fin n) (j : Fin m) :
    (bankLayout (rows n m) i (.inl j)).val = j.val + m*i.val := by sorry

def seed (n u : ℕ) : Circuit (n*(u+1)) :=
  batch (rows n (u+1)) (fun _ => prepare u) (List.finRange n)

theorem seed_length (n u : ℕ) : (seed n u).length = n*(u+1) := by sorry

def label (z : Fin n → Fin m) : Bits (n*m) := (read (rows n m)).symm (fun i => hot (z i))

theorem read_label (z : Fin n → Fin m) (i : Fin n) :
    read (rows n m) (label z) i = hot (z i) := by sorry

theorem label_injective (n m : ℕ) : Function.Injective (label (n:=n) (m:=m)) := by sorry

theorem label_basis (z : Fin n → Fin m) :
    state (rows n m) (fun i => basis (hot (z i))) = basis (label z) := by sorry

theorem distribute (n m : ℕ) (a : ℂ) :
    state (rows n m) (fun _ => a • ∑ i : Fin m, basis (hot i)) =
      ∑ z : Fin n → Fin m, a ^ n • basis (label z) := by sorry

theorem seed_action (n u : ℕ) :
    run (seed n u) (basis (vac _)) =
      ∑ z : Fin n → Fin (u+1), (mass (u+1))⁻¹ ^ n • basis (label z) := by sorry

theorem seed_inverse (n u : ℕ) :
    run (dagger (seed n u))
      (∑ z : Fin n → Fin (u+1), (mass (u+1))⁻¹ ^ n • basis (label z)) = basis (vac _) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Seed Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Encoding the initialized seed, including the clean auxiliary wires

The tensoring equality is on all data vectors. The encoding starts with
zero scratch, sets the bound fields of all digits, and reverses the
entire operation on readout.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control NandCompiler GridFlagAux BitCircuit
open HaarPair (PairSpace)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {I : Type} {a b k l s n u q : ℕ}

def withSeed (v : Space b) (w : Space a) : Space (b+a) :=
  ∑ i, v i • slot (turn (flat b a)) i w

theorem withSeed_norm (v : Space b) (w : Space a) : ‖withSeed v w‖ = ‖v‖ * ‖w‖ := by sorry

theorem withSeed_sub (v : Space b) (w y : Space a) :
    withSeed v w - withSeed v y = withSeed v (w-y) := by sorry

theorem withSeed_distance (v : Space b) (w y : Space a) :
    ‖withSeed v w - withSeed v y‖ = ‖v‖ * ‖w-y‖ := by sorry

theorem withSeed_ket (v : Space b) (t : Bits a) :
    withSeed v (ket t) = slot (flat b a) t v := by sorry

theorem withSeed_clean (v : Space b) (a : ℕ) :
    withSeed v (ket (zeros a)) = clean b a v := by sorry

theorem withSeed_run (v : Space b) (w : Space a) (c : Circuit a) :
    run (place (turn (flat b a)) c) (withSeed v w) = withSeed v (run c w) := by sorry

theorem withSeed_sum [Fintype I] (v : Space b) (t : I → Bits a) (p : I → ℂ) :
    withSeed v (∑ z, p z • ket (t z)) = ∑ z, p z • slot (flat b a) (t z) v := by sorry

theorem withSeed_packets [Fintype I] (e : s = 2^b) (t : I → Bits a)
    (p : I → ℂ) (v : PairSpace k l s) :
    withSeed (pairEncode k l e v.val) (∑ z, p z • ket (t z)) =
      packets e t (fun z => p z • v) := by sorry

theorem set_start (n u q : ℕ) :
    ∃ c : Circuit (seedWidth n u q), c.length ≤ seedWidth n u q ∧
      run c (ket (zeros _)) = seedStart n u q := by sorry

theorem initialize_seed (b : ℕ) (c : Circuit (seedWidth n u q)) (w : Space (seedWidth n u q)) :
    ∃ d : Circuit (b+seedWidth n u q), d.length ≤ seedWidth n u q + c.length ∧
      ∀ v : Space b, ‖run d (clean b _ v) - withSeed v w‖ =
        ‖v‖ * ‖run c (seedStart n u q) - w‖ := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary printer for either response rule, including the all-or-some polarity -/
set_option autoImplicit false
set_option maxHeartbeats 168000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {v j : ℕ → ℕ} {f : ℕ → Bool}

theorem literal_cost (b : Bool) (n j : ℕ) :
    0 < (literal b n j).length ∧ (literal b n j).length ≤ 7 := by sorry

theorem uniform_literal (hf : Fast f) (hv : Fast v) (hj : Fast j) :
    Uniform parameters (fun q => testWidth (v q))
      (fun q => literal (f q) (v q) (j q)) := by sorry

theorem uniform_foldGate (hf : Fast f) (hv : Fast v) :
    Uniform parameters (fun q => testWidth (v q)) (fun q => foldGate (f q) (v q)) := by sorry

theorem foldGate_length (b : Bool) (n : ℕ) : (foldGate b n).length ≤ 1+(n+1)*7 := by sorry

def tailFlip (b : Bool) (n : ℕ) : Circuit (testWidth n) :=
  let g := bitNot (wire (n+1) (n+1))
  if b then [g] else [g] ++ [g]

def failure (b : Bool) (n : ℕ) := foldGate b n ++ tailFlip b n
def failed (b : Bool) (x : Bits n) := if b then !matchBits b x else matchBits b x

theorem failure_sets (b : Bool) (n : ℕ) : Sets (failed b) (failure b n) := by sorry

theorem failure_cost (b : Bool) (n : ℕ) : (failure b n).length ≤ 3+(n+1)*7 := by sorry

theorem uniform_failure (hf : Fast f) (hv : Fast v) :
    Uniform parameters (fun q => testWidth (v q)) (fun q => failure (f q) (v q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single physical implementation for all populated group inputs
The direct Fourier price in this theorem is kept separate from the
recursive call accounting of Proposition 7.1. The inputs include the
compacted registers and the selected basis of the coordinate grid.
-/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
universe u
variable {c : ℕ} {A a σ : ℝ}

def selected (σ A d F B : ℝ) (s E : ℕ) {K D L g r c : ℕ} [NeZero r] (hL : 240 ≤ L)
    (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) : Prop :=
      let b := capacity r L c
      let q := repeats L (degree c)
      let τ := digits (A+1) d L
      ∃ N, ∃ h : totalWidth K r b (2*τ) τ ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q τ τ
          (directCharge F B s E b σ (A+1) d L)) ∧
        works (capacity_room r hL c) (capacity_two (r:=r) hL c) h U g q (Real.exp (-(A+1)*L)) ∧
        ∀ C : ℝ, 128*(a+1) ≤ C →
          achieved.{u} hg hr (capacity_room r hL c) (capacity_two (r:=r) hL c) h U A C

theorem circuit_schedule (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power c:ℝ) ≤ a) :
    let d := a + (degree c:ℝ) + 2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hL : 240 ≤ L)
        (hg : g = Moments.groupCount K (bits L c D))
        (hr : r = Moments.groupSize K (bits L c D)),
      80*(a+1)+1 ≤ (L:ℝ) → (D:ℝ) ≤ Real.exp (a*L) →
      Real.exp (A+1+4*(a+1)) ≤ L → 6*((A+1+2+4*d+2)/Real.log 2 + 4) ≤ (L:ℝ) →
      selected.{u} (a:=a) σ A d F B s E hL hg hr := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Controlled TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time compilation of all fixed controlled blocks

The gate matrices, including the basis changes, the coherent scalar
correction and the two toggles, have entry printers at arbitrary precision.
The mirrored blocks use conjugate entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model Model.Generation Computability A2TM EffectiveLibraryBits SmallEraseTM
open Control (pairGate flat lc ch toggleU)
open QuerySegmentsConjugate (bar mirrored)
open TMPlaceCore (cat many fast_unsigned)
open scoped ComplexConjugate
variable {n k r : ℕ}

def Available (U : UnitaryOn k) : Prop :=
  ∃ A : Ix → Numerators k, Fast A ∧ ∀ p, Accurate U (A p) p.val

theorem Available.rational (U : UnitaryOn k) (h : ∀ i j, Gaussian (entry k U i j)) :
    Available U := by sorry

theorem Available.inverse {U : UnitaryOn k} (h : Available U) : Available U.symm := by sorry

theorem Available.conjugate {U : UnitaryOn k} (h : Available U) : Available (mirrored U) := by sorry

theorem available_frame (t : Tag (Bits 2)) : Available (frame t) := by sorry

theorem available_toggle (b : Bool) : Available (toggleU b) := by sorry

theorem available_phase {z : ℂ} (hz : ‖z‖ = 1) (h : Gaussian z) (a b : Bool) :
    Available (Control.phase z hz a b) := by sorry

def Supplied (c : Circuit n) : Prop := ∀ g ∈ c, Available g.U

theorem Supplied.pair (e : Layout n 2 r) {U : UnitaryOn 2} (h : Available U) :
    Supplied (pairGate e U) := by sorry

theorem Supplied.append {c d : Circuit n} (hc : Supplied c) (hd : Supplied d) :
    Supplied (c++d) := by sorry

theorem Supplied.orient {c : Circuit n} (hc : Supplied c) (b : Bool) :
    Supplied (oriented b c) := by sorry

theorem supplied_middle (v : Label) : Supplied (middle v) := by sorry

theorem supplied_controlled (v : Label) : Supplied (controlled v) := by sorry

def Renders (c : Circuit k) (F : (Fin k → ℕ) → ℕ → Tape) : Prop :=
  (∀ {α : Type} [Data α] {w : α → Fin k → ℕ} {p : α → ℕ},
    (∀ i, Fast (fun x => w x i)) → Small p → Fast (fun x => F (w x) (p x))) ∧
  ∀ {n r : ℕ} (e : Layout n k r) (p : ℕ),
    Stream p (Control.place e c) (F (fun i => (e (.inl i)).val) p)

theorem render_exists (c : Circuit k) (hc : Supplied c) : ∃ F, Renders c F := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Original Alphabet Hot TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for exact coherent seed preparation and erasure -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Computability Control Toffoli BinaryQFT
open SmallEraseTM A2TM EffectiveLibraryBits
open TMPlaceCore (cat)
open DigitalPulse.Arithmetic (writeBit flipBit bit_printer)
variable {n u p : ℕ}

structure Tables where
  X : Ix → Numerators 1
  S : ℕ × Ix → Numerators 2
  fx : Fast X
  fs : Fast S
  ax : ∀ q, Accurate (flipBit true) (X q) q.val
  asplit : ∀ a, Accurate (splitter a.1) (S a) a.2.val

theorem tables_exist : Nonempty Tables := by sorry

def rowTape (T : Tables) (u i p : ℕ) :=
  let offset := (u+1)*i
  recordOne (u+offset) (T.X ⟨p⟩) ++ (List.range u).flatMap (fun j =>
    recordTwo (u+offset) (j+offset) (T.S (u-j,⟨p⟩)))

theorem flip_description (T : Tables) (i : Fin n) :
    Describes p (placeGate (bankLayout (rows n (u+1)) i) (writeBit (Fin.last u) true))
      (recordOne (u+(u+1)*i.val) (T.X ⟨p⟩)) := by sorry

theorem step_description (T : Tables) (i : Fin n) (j : Fin u) :
    Describes p (placeGate (bankLayout (rows n (u+1)) i) (step j (u-j.val)))
      (recordTwo (u+(u+1)*i.val) (j.val+(u+1)*i.val) (T.S (u-j.val,⟨p⟩))) := by sorry

theorem row_stream (T : Tables) (u p : ℕ) (i : Fin n) :
    Stream p (place (bankLayout (rows n (u+1)) i) (prepare u)) (rowTape T u i.val p) := by sorry

def seedTape (T : Tables) (n u p : ℕ) := (List.range n).flatMap (fun i => rowTape T u i p)

theorem seed_stream (T : Tables) (n u p : ℕ) :
    Stream p (seed n u) (seedTape T n u p) := by sorry

theorem row_fast (T : Tables) {α : Type} [Data α] {u i p : α → ℕ}
    (hu : Small u) (hi : Small i) (hp : Small p) :
    Fast (fun x => rowTape T (u x) (i x) (p x)) := by sorry

theorem seed_fast (T : Tables) {α : Type} [Data α] {n u p : α → ℕ}
    (hn : Small n) (hu : Small u) (hp : Small p) :
    Fast (fun x => seedTape T (n x) (u x) (p x)) := by sorry

theorem seed_uniform :
    Generation.Uniform parameters (fun k => (k.unpair.1+1)*(k.unpair.2+1))
      (fun k => seed (k.unpair.1+1) k.unpair.2) := by sorry

theorem seed_inverse_uniform :
    Generation.Uniform parameters (fun k => (k.unpair.1+1)*(k.unpair.2+1))
      (fun k => dagger (seed (k.unpair.1+1) k.unpair.2)) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Interaction Layer Next Order Concrete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposed alternative to the definition of BitCircuit.loc.
There is no instance override. This file gives a separate encoding and
does not identify the previous arbitrary equivalence with the row order.
For indices of type Fin M the proposed address is b + n*i, including
when M or n is zero. For other types the original fallback is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open BitCircuit (code width Encoding)
open OriginalAlphabet
open EffectiveLibraryBits
open scoped Classical

def concreteCore {ι : Type} [Fintype ι] {m : ℕ} (n : ℕ) (h : ι = Fin m) :
    ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  let e := Equiv.cast h
  let t : Fintype.card ι = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  ((Equiv.prodCongr e (Equiv.refl (Fin n))).trans finProdFinEquiv).trans
    (finCongr (congrArg (· * n) t.symm))

def concreteLoc (ι : Type) [Fintype ι] (n : ℕ) :
    ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  if h : ∃ m : ℕ, ι = Fin m then concreteCore n (Classical.choose_spec h)
  else Fintype.equivFinOfCardEq (by simp)

theorem fin_eq_size {M m : ℕ} (h : Fin M = Fin m) : M = m := by sorry

theorem chosen_size {M : ℕ} (h : ∃ m : ℕ, Fin M = Fin m) :
    Classical.choose h = M := by sorry

theorem concreteCore_fin {M m n : ℕ} (h : Fin M = Fin m) (i : Fin M) (b : Fin n) :
    (concreteCore n h (i,b)).val = b.val + n*i.val := by sorry

theorem concreteLoc_fin {M n : ℕ} (i : Fin M) (b : Fin n) :
    (concreteLoc (Fin M) n (i,b)).val = b.val + n*i.val := by sorry

theorem concreteLoc_rows {M n : ℕ} (i : Fin M) (b : Fin n) :
    concreteLoc (Fin M) n (i,b) =
      finCongr (congrArg (· * n) (Fintype.card_fin M).symm) (Hot.rows M n ⟨i,b⟩) := by sorry

theorem concreteLoc_other {ι : Type} [Fintype ι] (n : ℕ) (h : ¬ ∃ m : ℕ, ι = Fin m) :
    concreteLoc ι n = BitCircuit.loc ι n := by sorry

@[instance_reducible] def concreteEncoding (ι A : Type) [Fintype ι] [Encoding A] : Encoding (ι → A) where
  width := Fintype.card ι * width A
  code f j := code (f ((concreteLoc ι (width A)).symm j).1)
    ((concreteLoc ι (width A)).symm j).2
  inj := by
    intro f g h
    funext i
    apply Encoding.inj
    funext b
    simpa only [Equiv.symm_apply_apply] using congrFun h (concreteLoc ι (width A) (i,b))

theorem concreteCode_loc {ι A : Type} [Fintype ι] [Encoding A] (f : ι → A)
    (i : ι) (b : Fin (width A)) :
    (concreteEncoding ι A).code f (concreteLoc ι (width A) (i,b)) = code (f i) b := by sorry

theorem concreteCode_rows {M : ℕ} {A : Type} [Encoding A] (f : Fin M → A) :
    (concreteEncoding (Fin M) A).code f ∘
        finCongr (congrArg (· * width A) (Fintype.card_fin M).symm) =
      (GridTensorCore.read (Hot.rows M (width A))).symm (fun i => code (f i)) := by sorry

def concreteAddress (n i b : ℕ) : ℕ := b+n*i

theorem concreteAddress_eq {M n : ℕ} (i : Fin M) (b : Fin n) :
    concreteAddress n i.val b.val = (concreteLoc (Fin M) n (i,b)).val := by sorry

theorem concreteAddress_fast {α : Type} [Data α] {n i b : α → ℕ}
    (hn : Fast n) (hi : Fast i) (hb : Fast b) :
    Fast (fun q => concreteAddress (n q) (i q) (b q)) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Original Alphabet Design Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digital preparation and uncomputation of the entire data and seed part of (7.6)

The oscillator vacuum is a separate tensor factor. All the auxiliary
qubits of the seed and the letter controls are included in the norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarFinalParam HaarLoops
open PaddedPhysical (countPower)
open HaarPair (PairSpace basisChange)
open scoped Classical
variable {b k l s L d g r : ℕ} {a A : ℝ}

def seededData (dual : Bool) (D : Haar.Design s) (v : PairSpace k l s) (z : Fin D.n) :=
  basisChange k l dual (D.U z) ((Real.sqrt (D.p z):ℂ) • v)

theorem seededData_initial (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r)
    (z : Fin D.n) :
    initial g r (seededData dual D v z) =
      OpenProduct.physical (k:=k) (l:=l) (g:=g) (r:=r) dual D v z := by sorry

theorem strict_parameters (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (d : ℕ) :
    2 ≤ bits L countPower d ∧ 1 ≤ order L countPower ∧
      0 < Real.exp (-(accuracy L countPower a:ℝ)) ∧
      Real.exp (-(accuracy L countPower a:ℝ)) < 1 := by sorry

def designOverhead (L : ℕ) (A : ℝ) : ℕ :=
  L^seedPower countPower*(19*maxPrecision L A+1) +
  10^50*L^seedPower countPower*(maxPrecision L A+1)^20 +
  2*(L^seedPower countPower*(L^3*(18*(19*maxPrecision L A+1+2)^4)))

namespace PairLibrary
variable (G : PairLibrary)

def inputCost (k l L d : ℕ) (a A : ℝ) :=
  let n := G.length L d a
  let u := G.choices (bits L countPower d)
  let q := seedPrecision L n A
  seedWidth n u q + InitUniform.budget n u q +
    (k+l) * G.controlCost (bits L countPower d) n q

theorem inputCost_bound {K : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) (hk' : l ≤ K)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) (A : ℝ) :
    G.inputCost k l L d a A ≤ K*designOverhead L A := by sorry

theorem prepare_input (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a A : ℝ) :
    let b := bits L countPower d
    let n := G.length L d a
    let u := G.choices b
    let q := seedPrecision L n A
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ c : Circuit (dataSize k l b+seedWidth n u q), c.length ≤ G.inputCost k l L d a A ∧
      (dagger c).length ≤ G.inputCost k l L d a A ∧
      ∀ v : PairSpace k l s,
        let x := clean _ (seedWidth n u q) (pairEncode k l e v.val)
        let y := packets e key (seededData dual D v)
        ‖run c x - y‖ ≤ ‖v‖ * Real.exp (-(A+2)*L) ∧
        ‖run (dagger c) y - x‖ ≤ ‖v‖ * Real.exp (-(A+2)*L) := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Rectangular path-response batches with a linear reusable bank of temporary wires -/
set_option autoImplicit false
set_option maxHeartbeats 198000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

def area (m n : ℕ) := (m+1)*(n+1)
def foldRoom (m n : ℕ) := m+8+max m n
abbrev foldWidth (m n : ℕ) := area m n + (1+foldRoom m n)
def outAddr (m n : ℕ) (i : Fin (m+1)) := area m n+1+i.val

theorem rowRead_bound (n : ℕ) (i : Fin (m+1)) :
    i.val*(n+1)+(n+1) ≤ area m n := by sorry

def rowBit (n : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) : Fin (area m n) :=
  ⟨i.val*(n+1)+j.val,(Nat.add_lt_add_left j.isLt _).trans_le (rowRead_bound n i)⟩

theorem row_field (n : ℕ) (i : Fin (m+1)) :
    i.val*(n+1)+(n+1) ≤ outAddr m n i := by sorry

theorem row_scratch (n : ℕ) (i : Fin (m+1)) :
    outAddr m n i + 3 + (1+(n+1)) ≤ foldWidth m n := by sorry

def resultBit (n : ℕ) (i : Fin (m+1)) : Fin (foldWidth m n) :=
  ⟨outAddr m n i,by have := row_scratch n i; omega⟩

theorem bit_zone (n : ℕ) (i : Fin (m+1)) :
    outAddr m n i ≤ (resultBit n i).val ∧ (resultBit n i).val < outAddr m n i+3 := by sorry

def checkRow (b : Bool) (m n j : ℕ) : Circuit (foldWidth m n) :=
  probe (row_field n (item m j)) (row_scratch n (item m j))
    (resultBit n (item m j)) (bit_zone n (item m j)) (failure b n)

def checkRows (b : Bool) (m n r : ℕ) := (List.range r).flatMap (checkRow b m n)
def failures (b : Bool) (x : Bits (area m n)) (i : Fin (m+1)) :=
  failed b (x ∘ rowBit n i)

def PartialFold (b : Bool) (x : Bits (area m n)) (r : ℕ) (v : Bits (foldWidth m n)) :=
  (∀ i : Fin (area m n), v (left _ _ i) = x i) ∧
  v (wire (area m n) (foldRoom m n)) = false ∧
  (∀ i : Fin (m+1), i.val < r → v (resultBit n i) = failures b x i) ∧
  ∀ i, area m n+1+r ≤ i.val → v i = false

theorem partial_base (b : Bool) (x : Bits (area m n)) :
    PartialFold b x 0 (join x (zeros (1+foldRoom m n))) := by sorry

theorem partial_step {b : Bool} {r : ℕ} (hr : r < m+1)
    {x : Bits (area m n)} {v : Bits (foldWidth m n)} (h : PartialFold b x r v) :
    ∃ y, run (checkRow b m n r) (ket v) = ket y ∧ PartialFold b x (r+1) y := by sorry

theorem checks_run (b : Bool) (x : Bits (area m n)) {r : ℕ} (hr : r ≤ m+1) :
    ∃ y, run (checkRows b m n r) (ket (join x (zeros (1+foldRoom m n)))) =
      ket y ∧ PartialFold b x r y := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One grid precision for all three operations of Algorithm 7.2

The stored label on each oscillator axis has twice as many bits as
the clock. The forward and inverse estimates use the precision of
the physical all-cell circuit, including the rounding of (7.2).
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset UniformSpace
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1200000
open DigitalPulse.Arithmetic HaarFinalParam
variable {K D L c : ℕ} {a A : ℝ}

def clockDepth (a A : ℝ) (L c : ℕ) := digits (A+1) (a + (degree c:ℝ) + 2) L

theorem clock_bounds (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    2 ≤ clockDepth a A L c ∧
    ((2:ℝ)^clockDepth a A L c)⁻¹ ≤
      Real.exp (-(A+1+2+4*(a + (degree c:ℝ) + 2)+2)*L) := by sorry

theorem loss_clock [NeZero g] [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hA : 0 < A) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (hh : h ≤ cap L c) :
    basisLoss (2^(2*clockDepth a A L c)) g r h (duration L c) ≤ Real.exp (-(A*L)) := by sorry

theorem common_precision {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (hA : 0 < A) :
    let κ := clockDepth a A L c
    let N := 2^(2*κ)
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let ms := (univ : Finset (Axis g r)).toList
    let e := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q' (v i z)‖^2
    let f := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q' (v i z)‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ 2 * Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseGrid

end
end
