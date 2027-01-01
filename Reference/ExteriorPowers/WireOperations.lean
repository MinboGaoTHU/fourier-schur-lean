import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.ExteriorPowers.Duality
import Reference.Gaussian.RowCircuit
import Reference.Interactions.NextBandFinish
import Reference.Interactions.ShareNarrow
import Reference.Uniformity.AssemblyTM
import Reference.PulseGeneration.Flag

-- Exterior Power Wire Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Endpoints of a negative group pulse at the actual padded swap port.
The two clean circuit estimates hold for all normalized joint inputs
and all times with the very same circuit and its reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed
open OriginalAlphabet (interaction fullHamiltonian padJoint)
variable {l r b m p : ℕ} {δ : ℝ}

def preCost (l r b : ℕ) (δ : ℝ) :=
  HodgeCircuit.cost (capacity r) (r+r) r δ + Route.charge l r b

def signed (l r : ℕ) := change l (copies r) (copies r) (low r) (high r)

def atPort (hr : 0 < r) (hb : r+r ≤ b) (v : Joint l (r*r) (r+r)) :=
  Route.raw (padJoint l (r*r) (letters hr hb) (signed l r v))

theorem enter (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun v : Group l r => Route.physical v.val)
      (fun v => atPort hr hb v.val) (preCost l r (rounded b r) δ) δ := by sorry

theorem exit_port (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun v : Group l r => atPort hr hb v.val)
      (fun v => Route.physical v.val) (preCost l r (rounded b r) δ) δ := by sorry

abbrev Input (l r b : ℕ) := {v : Space l (r*r) (r+r) b //
  v.val ∈ sector l (r+r) (copies r) ∧ ‖v‖ = 1}

def source (x : Input l r b) : Group l r := ⟨x.val.val,x.property.1,x.property.2⟩

def target (t : ℝ) (x : Input l r b) : Input l r b :=
  ⟨evolution (interaction l (r*r) (r+r) b true) r (-t) x.val,by
    constructor
    · rw [← OriginalAlphabet.full_evolution,← full_eq]
      exact sector_exp x.property.1 _ _ _
    · rw [unit_flow,x.property.2]⟩

theorem target_eq (t : ℝ) (x : Input l r b) :
    (target t x).val.val =
      evolution (-(fullHamiltonian l (r*r) (r+r) true)) r t x.val.val := by sorry

theorem port_transition (hr : 0 < r) (hb : r+r ≤ b) (w : W p) (hw : |val w| ≤ 1)
    (y : Model.Bits (m+1)) (hy : Clock.active y = l) (x : Input l r b) :
    let B := rounded b r
    let U := evolution (interaction l (r*r) B B false) B (val w)
    let q := NandCompiler.join (BitCircuit.code w) y
    b ≤ B ∧ B ≤ 2*b ∧ l ≤ B^2 ∧ r*r ≤ B^2 ∧
    ∃ z : Space l (r*r) B B, ‖z‖ = 1 ∧
      atPort hr hb (source x).val = Route.raw z.val ∧
      atPort hr hb (source (target (val w) x)).val =
        Route.raw ((Model.run (Clock.gates p m) (NandCompiler.ket q) q) •
          ((fun u => U u)^[calls b r] z).val) := by sorry

end FourierSchur.ExteriorPowerWire

namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed Control GridFlagAux ShuffleLift
open OriginalAlphabet (interaction)
open Model (Bits run Circuit split)
open NandCompiler (ket join)
variable {l r b m p n k : ℕ}

def tag (q : Bits n) := slot (turn (flat n k)) q

theorem split_tag (q : Bits n) (u : Model.Space k) (i : Bits k) :
    split (flat n k) (tag q u) i = u i • ket q := by sorry

theorem run_tag (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) (u : Model.Space k) :
    let q := join (BitCircuit.code w) y
    let C := Clock.gates p m
    run (place (flat (Clock.size p m) k) C) (tag q u) =
      tag q (run C (ket q) q • u) := by sorry

theorem raw_smul (u : Joint l k b) (z : ℂ) :
    Route.raw (z • u) = z • Route.raw u := by sorry

theorem branches {I : Type} [Fintype I] (hr : 0 < r) (hb : r+r ≤ b)
    (w : I → W p) (hw : ∀ i, |val (w i)| ≤ 1)
    (y : I → Bits (m+1)) (hy : ∀ i, Clock.active (y i) = l)
    (a : I → ℂ) (x : I → Input l r b) :
    let B := rounded b r
    let k := BitCircuit.width (Route.Pair l (r*r) B)
    let U := fun i => evolution (interaction l (r*r) B B false) B (val (w i))
    let q := fun i => join (BitCircuit.code (w i)) (y i)
    let C := place (flat (Clock.size p m) k) (Clock.gates p m)
    C.length = (m+1)*(p+2) ∧
    ∃ z : I → Space l (r*r) B B, (∀ i, ‖z i‖ = 1) ∧
      (∀ i, atPort hr hb (source (x i)).val = Route.raw (z i).val) ∧
      run C (∑ i, a i • tag (q i) (Route.raw ((fun u => U i u)^[calls b r] (z i)).val)) =
        ∑ i, a i • tag (q i) (atPort hr hb (source (target (val (w i)) (x i))).val) := by sorry

end FourierSchur.ExteriorPowerWire

namespace FourierSchur.ExteriorPowerWire
variable {l r b n : ℕ} {δ : ℝ} {I : Type} [Fintype I]

/-- Branch labels can remain in coherent superposition while the complement
is applied. The error is independent of the number of occupied branches. -/
theorem enter_controlled (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (q : I → Model.Bits n) (hq : Function.Injective q) (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    Close (fun f : I → Input l r b => ∑ i, a i • tag (q i) (Route.physical (source (f i)).val))
      (fun f => ∑ i, a i • tag (q i) (atPort hr hb (source (f i)).val))
      (preCost l r (rounded b r) δ) δ := by sorry

theorem exit_controlled (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (q : I → Model.Bits n) (hq : Function.Injective q) (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1)
    (t : I → ℝ) :
    Close (fun f : I → Input l r b =>
        ∑ i, a i • tag (q i) (atPort hr hb (source (target (t i) (f i))).val))
      (fun f => ∑ i, a i • tag (q i) (Route.physical (source (target (t i) (f i))).val))
      (preCost l r (rounded b r) δ) δ := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Small Uniform Chronology Mask TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary addresses and workspace for the flagged probability computation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

theorem axial_width_fast (hL : Fast L₀) : Fast (fun q => YoungRotation.work (L₀ q)) := by sorry

theorem axialFee_fast (hL : Fast L₀) : Fast (fun q => axialFee (L₀ q)) := by sorry

theorem axialPort_fast (hl : Fast l) (he : Fast e) (hL : Fast L₀) :
    TableBits (fun q => axialPort (l q) (e q) (L₀ q)) := by sorry

theorem axialRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hL : Fast L₀) (hs : TableBits S) :
    TableRows (fun q => axialRows (l q) (e q) (f q) (L₀ q) (S q)) := by sorry

theorem maskedFee_fast (hL : Fast L₀) : Fast (fun q => maskedFee (L₀ q)) := by sorry

theorem maskedPort_fast (hl : Fast l) (hL : Fast L₀) :
    TableBits (fun q => maskedPort (l q) (L₀ q)) := by sorry

theorem maskedRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g)
    (hL : Fast L₀) (hs : TableBits S) :
    TableRows (fun q => maskedRows (l q) (e q) (f q) (g q) (L₀ q) (S q)) := by sorry

theorem axial_cost_fast : Fast YoungRotation.cost := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Masked Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single pair reflection including the identity branch -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

def maskWire (q : Fin n) (u : ℕ) := left (n+1) u (left n 1 q)
theorem mask_ne (q : Fin n) (u : ℕ) : maskWire q u ≠ spinTarget n u := by sorry

theorem mask_at (q : Fin n) (u : ℕ) (x : BitVec n) (b : Bool) :
    plain u x b (maskWire q u) = code x q := by sorry

theorem mask_safe (h : a+w ≤ n) (q : Fin n) (L : ℕ) :
    Live (n+2) (maskedFee L) (maskedRows (n+2) n w q.val L (fun j => a+j)) := by sorry

def maskedTurn (h : a+w ≤ n) (q : Fin n) (L : ℕ) :=
  [pairedSign _ _ (mask_ne q (YoungRotation.cost L))] ++
    polar (masked_space L) (mask_safe h q L) (masked_before (n+2) L)

theorem maskedTurn_length (h : a+w ≤ n) (q : Fin n) (L : ℕ) :
    L ≤ (maskedTurn h q L).length ∧ (maskedTurn h q L).length ≤ YoungRotation.cost L := by sorry

def axialCos (L : ℕ) (x : BitVec w) := Real.cos (2*val (angleEval (probability L x)))
def axialSin (L : ℕ) (x : BitVec w) := Real.sin (2*val (angleEval (probability L x)))

theorem axial_accuracy {p : ℕ} (hw : w ≤ L) (hp : p+1 ≤ L) (x : BitVec w) :
    |axialCos L x - YoungRotation.cosine x| ≤ ((2:ℝ)^p)⁻¹ ∧
    |axialSin L x - YoungRotation.sine x| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem mask_input (h : a+w ≤ n) (q : Fin n) (L : ℕ) (r : BitVec n) (x : BitVec w)
    (hx : AtBits (observe (code r)) a (code x))
    (hr : AtBits v 0 (code r)) (hz : FixedPair v n)
    (ht : Runs (n+2) (maskedFee L) (maskedRows (n+2) n w q.val L (fun j => a+j)) v) :
    Stores v (maskedPort (n+2) L) (maskedWord L (code r q) x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The signed second diagonal entry and the exact identity on an unset flag -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

def axialResult {M : ℕ} (p : Bool → Bits M) (L : ℕ) (x : BitVec w) (b : Bool) :=
  ((if b then -axialCos L x else axialCos L x : ℝ) : ℂ) • ket (p b) +
    (axialSin L x : ℂ) • ket (p (!b))

theorem youngAction_run (h : a+w ≤ n) (q : Fin n) (L : ℕ) (r : BitVec n) (x : BitVec w)
    (hx : AtBits (observe (code r)) a (code x)) (b : Bool) :
    run (maskedTurn h q L) (ket (plain (YoungRotation.cost L) r b)) =
      if code r q then axialResult (plain (YoungRotation.cost L) r) L x b
      else ket (plain (YoungRotation.cost L) r b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform binary printer for the flagged Young rotation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

variable {A W D : ℕ → ℕ} {J : ∀ q, Fin (D q)}

theorem maskedTurn_small (hA : Fast A) (hW : Fast W) (hD : Fast D) (hJ : Fast (fun q => (J q).val))
    (hL : Small L₀) (h : ∀ q, A q+W q ≤ D q) :
    Uniform parameters (fun q => D q+1+YoungRotation.cost (L₀ q))
      (fun q => maskedTurn (h q) (J q) (L₀ q)) := by sorry

theorem maskedTurn_print (hA : Fast A) (hW : Fast W) (hD : Fast D) (hJ : Fast (fun q => (J q).val))
    (hL : Fast L₀) (h : ∀ q, A q+W q ≤ D q) :
    Uniform parameters (fun q => D q+1+YoungRotation.cost (L₀ q))
      (fun q => maskedTurn (h q) (J q) (L₀ q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Plus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exchanging the cells and computing the two axial sums -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

abbrev coordSpan (k : ℕ) := bits k+bits k
abbrev distanceSpan (k : ℕ) := bits k+2
def cellFlip (k : ℕ) (X : ℕ → ℕ) := joinAt (coordSpan k) (beyond (coordSpan k) X) X

theorem cellFlip_safe (hx : Accepts n (pairBits k) X) :
    Accepts n (pairBits k) (cellFlip k X) := by sorry

theorem cellFlip_read {q : Pair (k+1)} (hx : Reads v X (code q)) :
    Reads v (cellFlip k X) (code q.swap) := by sorry

theorem reads_distance {j : Fin (k+1)} (hz : FixedPair v z) (hx : Reads v X (code j)) :
    Stores v (zeroHigh z (bits k) X) (SmallYoung.wide j) := by sorry

def cellAddRows (n z k : ℕ) (X : ℕ → ℕ) :=
  sumRows n (zeroHigh z (bits k) (beyond (bits k) (beyond (coordSpan k) X)))
    (zeroHigh z (bits k) X)

theorem cellAdd_safe (hz : z < n) (hx : Accepts n (pairBits k) X) :
    Live n (sumFee (distanceSpan k)) (cellAddRows n z k X) := by sorry

theorem cellAdd_run {q : Pair (k+1)} (hz : FixedPair v z) (hx : Reads v X (code q))
    (h : Runs n (sumFee (distanceSpan k)) (cellAddRows n z k X) v) :
    Stores v (sumWord n) (SmallYoung.plus q) := by sorry

theorem coordSpan_fast : Fast coordSpan := by sorry

theorem distanceSpan_fast : Fast distanceSpan := by sorry

theorem cellFlip_fast (hK : Fast K) (hs : TableBits S) :
    TableBits (fun q => cellFlip (K q) (S q)) := by sorry

theorem cellAddRows_fast (hl : Fast l) (he : Fast e) (hK : Fast K) (hs : TableBits S) :
    TableRows (fun q => cellAddRows (l q) (e q) (K q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Absolute difference and orientation, with the same comparison bit for both choices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {w : ℕ}
def gapPrice (w : ℕ) := 1+7*w+(diffFee w+(diffFee w+4*w))
def gapSign (n w : ℕ) := n+7*w
def gapStart (n w : ℕ) := n+(1+7*w)
def gapPort (n w : ℕ) := moved (gapStart n w+diffFee w+diffFee w)
def gapRows (n z w : ℕ) (X Y : ℕ → ℕ) :=
  let a := gapStart n w
  let b := a+diffFee w
  concatAt (1+7*w) (compareRows n X Y)
    (concatAt (diffFee w) (diffRows a z w Y X)
      (concatAt (diffFee w) (diffRows b z w X Y)
        (moveRows (b+diffFee w) (gapSign n w) (diffWord a w) (diffWord b w))))

theorem gapSign_before (n w : ℕ) : gapSign n w < n+gapPrice w := by sorry

theorem gapPort_before (n w : ℕ) : Accepts (n+gapPrice w) w (gapPort n w) := by sorry

theorem gapRows_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (gapPrice w) (gapRows n z w X Y) := by sorry

theorem gapRows_run {x y : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (gapPrice w) (gapRows n z w X Y) v) :
    v (gapSign n w) = x.ult y ∧ Stores v (gapPort n w) (if x.ult y then y-x else x-y) := by sorry

theorem gapPrice_fast (he : Fast e) : Fast (fun q => gapPrice (e q)) := by sorry

theorem gapSign_fast (hl : Fast l) (he : Fast e) : Fast (fun q => gapSign (l q) (e q)) := by sorry

theorem gapStart_fast (hl : Fast l) (he : Fast e) : Fast (fun q => gapStart (l q) (e q)) := by sorry

theorem gapPort_fast (hl : Fast l) (he : Fast e) : TableBits (fun q => gapPort (l q) (e q)) := by sorry

theorem gapRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => gapRows (l q) (f q) (e q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Canonical order and axial gap of a pair, with explicit output addresses -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

theorem move_reads {x y : Bits m} (hx : Reads v X x) (hy : Reads v Y y)
    (h : Runs n (4*m) (moveRows n c X Y) v) :
    Reads v (moved n) (if v c then x else y) := by sorry

def cellSortFee (k : ℕ) := sumFee (distanceSpan k)+(sumFee (distanceSpan k)+
  (gapPrice (distanceSpan k)+4*pairBits k))
def gapBase (n k : ℕ) := n+sumFee (distanceSpan k)+sumFee (distanceSpan k)
def cellSide (n k : ℕ) := gapSign (gapBase n k) (distanceSpan k)
def cellMag (n k : ℕ) := gapPort (gapBase n k) (distanceSpan k)
def cellOrder (n k : ℕ) := moved (gapBase n k + gapPrice (distanceSpan k))

def cellSortRows (n z k : ℕ) (X : ℕ → ℕ) :=
  let w := distanceSpan k
  let a := n+sumFee w
  let b := gapBase n k
  concatAt (sumFee w) (cellAddRows n z k X)
    (concatAt (sumFee w) (cellAddRows a z k (cellFlip k X))
      (concatAt (gapPrice w) (gapRows b z w (sumWord n) (sumWord a))
        (moveRows (b+gapPrice w) (cellSide n k) (cellFlip k X) X)))

theorem cellSort_before (n k : ℕ) :
    cellSide n k < n+cellSortFee k ∧ Accepts (n+cellSortFee k) (distanceSpan k) (cellMag n k) ∧
      Accepts (n+cellSortFee k) (pairBits k) (cellOrder n k) := by sorry

theorem cellSort_safe (hz : z+2 ≤ n) (hx : Accepts n (pairBits k) X) :
    Live n (cellSortFee k) (cellSortRows n z k X) := by sorry

theorem cellSort_run {q : Pair (k+1)} (hz : FixedPair v z) (hx : Reads v X (code q))
    (h : Runs n (cellSortFee k) (cellSortRows n z k X) v) :
    v (cellSide n k) = side q ∧ Stores v (cellMag n k) (mag q) ∧
      Reads v (cellOrder n k) (code (order q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Sort TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing both axial sums, the comparison, differences and ordered pair -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

theorem cellSortFee_fast : Fast cellSortFee := by sorry

theorem gapBase_fast (hl : Fast l) (hK : Fast K) :
    Fast (fun q => gapBase (l q) (K q)) := by sorry

theorem cellSide_fast (hl : Fast l) (hK : Fast K) :
    Fast (fun q => cellSide (l q) (K q)) := by sorry

theorem cellMag_fast (hl : Fast l) (hK : Fast K) :
    TableBits (fun q => cellMag (l q) (K q)) := by sorry

theorem cellOrder_fast (hl : Fast l) (hK : Fast K) :
    TableBits (fun q => cellOrder (l q) (K q)) := by sorry

theorem cellSortRows_fast (hl : Fast l) (he : Fast e) (hK : Fast K) (hs : TableBits S) :
    TableRows (fun q => cellSortRows (l q) (e q) (K q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ordered two-cell encoding with the original comparison register copied intact -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def headSize (k : ℕ) := registers k+pairBits k
def axialSize (k : ℕ) := headSize k+distanceSpan k
def frameSize (k : ℕ) := axialSize k+1
def pairHead (r : Bits (registers k)) (q : Pair (k+1)) : Bits (headSize k) :=
  join r (code q)
def frameHead (r : Bits (registers k)) (q : Pair (k+1)) : Bits (axialSize k) :=
  join (pairHead r (order q)) (code (mag q))
def frameBits (r : Bits (registers k)) (q : Pair (k+1)) : Bits (frameSize k) :=
  join (frameHead r q) (fun _ : Fin 1 => side q)

def headTap (k j : ℕ) := registers k + j
def frameBase (k : ℕ) := headSize k+2
def frameFee (k : ℕ) := 2+cellSortFee k
def frameRows (k : ℕ) :=
  concatAt 2 firstPair (cellSortRows (frameBase k) (headSize k) k (headTap k))
def framePort (k : ℕ) :=
  joinAt (axialSize k) (joinAt (headSize k)
    (joinAt (registers k) id (cellOrder (frameBase k) k)) (cellMag (frameBase k) k))
      (fun _ => cellSide (frameBase k) k)

theorem headTap_safe (k : ℕ) : Accepts (headSize k) (pairBits k) (headTap k) := by sorry

theorem headTap_read (h : AtBits v 0 (pairHead r q)) :
    Reads v id r ∧ Reads v (headTap k) (code q) := by sorry

theorem frameRows_safe (k : ℕ) : Live (headSize k) (frameFee k) (frameRows k) := by sorry

theorem framePort_before (k : ℕ) :
    Accepts (headSize k+frameFee k) (frameSize k) (framePort k) := by sorry

theorem frameRows_run (hx : AtBits v 0 (pairHead r q))
    (h : Runs (headSize k) (frameFee k) (frameRows k) v) :
    Reads v (framePort k) (frameBits r q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Unframe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uncomputing the original orientation from the ordered pair and flag -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def unframeFee (k : ℕ) := 4*pairBits k
def unframeRows (k : ℕ) :=
  moveRows (frameSize k) (axialSize k) (cellFlip k (headTap k)) (headTap k)
def unframePort (k : ℕ) := joinAt (registers k) id (moved (frameSize k))

theorem head_le_frame (k : ℕ) : headSize k ≤ frameSize k := by sorry

theorem unframeRows_safe (k : ℕ) : Live (frameSize k) (unframeFee k) (unframeRows k) := by sorry

theorem unframePort_before (k : ℕ) :
    Accepts (frameSize k+unframeFee k) (headSize k) (unframePort k) := by sorry

theorem unframeRows_run (hx : AtBits v 0 (frameBits r q))
    (h : Runs (frameSize k) (unframeFee k) (unframeRows k) v) :
    Reads v (unframePort k) (pairHead r q) := by sorry

theorem frameBits_swap (r : Bits (registers k)) (q : Distinct (k+1)) :
    frameBits r q.val.swap = join (frameHead r q.val) (fun _ : Fin 1 => !side q.val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Frame TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing the forward and reverse two-cell frame tables -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem headSize_fast : Fast headSize := by sorry

theorem axialSize_fast : Fast axialSize := by sorry

theorem frameSize_fast : Fast frameSize := by sorry

theorem frameBase_fast : Fast frameBase := by sorry

theorem frameFee_fast : Fast frameFee := by sorry

theorem unframeFee_fast : Fast unframeFee := by sorry

theorem headTap_fast (hK : Fast K) : TableBits (fun q => headTap (K q)) := by sorry

theorem frameRows_fast (hK : Fast K) : TableRows (fun q => frameRows (K q)) := by sorry

theorem literalTable : TableBits (fun _ : ℕ => id) := by sorry

theorem framePort_fast (hK : Fast K) : TableBits (fun q => framePort (K q)) := by sorry

theorem unframeRows_fast (hK : Fast K) : TableRows (fun q => unframeRows (K q)) := by sorry

theorem unframePort_fast (hK : Fast K) : TableBits (fun q => unframePort (K q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fitting both orientation changes and the signed rotation into the cell bank -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open SmallYoung (fee preprocessing)

def cellPrecision (k p : ℕ) := distanceSpan k + (p+1) + 1

theorem cell_fee_eq (k p : ℕ) :
    fee (k+1) p = preprocessing (k+1) + YoungRotation.cost (cellPrecision k p) + preprocessing (k+1) := by sorry

theorem cellFrame_charge (k : ℕ) :
    12*frameFee k+frameSize k + (12*unframeFee k+headSize k) + frameSize k <
      preprocessing (k+1) := by sorry

theorem cell_budget (k p : ℕ) : 22*fee (k+1) p ≤ budget k p := by sorry

theorem cell_house (k p : ℕ) : preprocessing (k+1)+YoungRotation.cost (cellPrecision k p) ≤ cellBank k p := by sorry

theorem cell_span (k p : ℕ) : headSize k + frameSize k ≤ cellBank k p := by sorry

theorem frame_window (k p : ℕ) :
    Windows (cellBank k p) 0 (headSize k) (headSize k) (frameSize k)
      (headSize k+frameSize k) (frameFee k) := by sorry

theorem unframe_window (k p : ℕ) :
    Windows (cellBank k p) 0 (frameSize k) (frameSize k) (headSize k)
      (frameSize k+headSize k) (unframeFee k) := by sorry

theorem rotation_fits (k p : ℕ) :
    axialSize k+1+YoungRotation.cost (cellPrecision k p) ≤ cellBank k p := by sorry

theorem cellPrecision_fast (hK : Fast K) (hP : Fast P) :
    Fast (fun q => cellPrecision (K q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An explicit reversible change of basis for a two-cell reflection -/
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def frameGate (k p : ℕ) :=
  windowEmit (frame_window k p) (frameRows_safe k) (framePort_before k)
def unframeGate (k p : ℕ) :=
  windowEmit (unframe_window k p) (unframeRows_safe k) (unframePort_before k)
def cellBridge (k p : ℕ) :=
  frontBridge (cell_span k p) (frameGate k p) (unframeGate k p)

theorem head_pos (k : ℕ) : 0 < headSize k := by sorry

theorem cellBridge_length (k p : ℕ) : (cellBridge k p).length ≤ SmallYoung.preprocessing (k+1) := by sorry

theorem cell_head_fits (k p : ℕ) : headSize k ≤ cellBank k p := by sorry

theorem cell_frame_fits (k p : ℕ) : frameSize k ≤ cellBank k p := by sorry

theorem clean_bridge {F G : Circuit N} {x : Bits n} {y : Bits m} (h : n+m ≤ N)
    (ha : 0<n) (hb : n ≤ N) (hc : m ≤ N) (hd : n+m+t ≤ N) (he : m+n+u ≤ N)
    (hf : Transfer F 0 n (n+m) t x y) (hg : Transfer G 0 m (m+n) u y x) :
    run (frontBridge h F G) (ReachPad hb (ket x)) = ReachPad hc (ket y) := by sorry

theorem undo_action {D : Circuit N} {x y : Space N} (h : run D x = y) :
    run (dagger D) y = x := by sorry

theorem cellBridge_run (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (cellBridge k p) (ReachPad (cell_head_fits k p) (ket (pairHead r q))) =
      ReachPad (cell_frame_fits k p) (ket (frameBits r q)) := by sorry

theorem cellBridge_inverse (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (dagger (cellBridge k p)) (ReachPad (cell_frame_fits k p) (ket (frameBits r q))) =
      ReachPad (cell_head_fits k p) (ket (pairHead r q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Bridge TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary printing of the reversible frame change and its inverse -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem frameGate_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => frameGate (K q) (P q)) := by sorry

theorem unframeGate_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => unframeGate (K q) (P q)) := by sorry

theorem cellBridge_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => cellBridge (K q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Embedding the flagged rotation immediately after the ordered pair -/
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open GridFlagAux (bitvec code_bitvec)
open COneRotation (plain)

def cellControl (k : ℕ) : Fin (axialSize k) :=
  ⟨bits k,by unfold axialSize headSize registers;omega⟩

theorem axis_window (k : ℕ) : headSize k + distanceSpan k ≤ axialSize k := by sorry

def cellSpin (k p : ℕ) := widen (rotation_fits k p)
  (maskedTurn (axis_window k) (cellControl k) (cellPrecision k p))

theorem cellSpin_length (k p : ℕ) : (cellSpin k p).length ≤ YoungRotation.cost (cellPrecision k p) := by sorry

theorem cellSpin_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => cellSpin (K q) (P q)) := by sorry

theorem frameHead_mark (r : Bits (registers k)) (q : Pair (k+1)) :
    frameHead r q (cellControl k) = readMark k r := by sorry

theorem frameHead_mag (r : Bits (registers k)) (q : Pair (k+1)) :
    AtBits (observe (frameHead r q)) (headSize k) (code (mag q)) := by sorry

theorem plain_fits (x : Bits n) (b : Bool) (h : n+1+u ≤ N) (hn : n+1 ≤ N) :
    ReachPad h (ket (plain u (bitvec _ x) b)) =
    ReachPad hn (ket (join x (fun _ : Fin 1 => b))) := by sorry

theorem frame_fit_alt (k p : ℕ) : axialSize k+1 ≤ cellBank k p := by sorry

theorem plain_frame (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) (b : Bool) :
    ReachPad (rotation_fits k p) (ket (plain (YoungRotation.cost (cellPrecision k p))
      (bitvec (axialSize k) (frameHead r q)) b)) =
    ReachPad (frame_fit_alt k p) (ket (join (frameHead r q) (fun _ : Fin 1 => b))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Widen
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The padded controlled reflection on an arbitrary bit string -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open GridFlagAux (bitvec code_bitvec)
open COneRotation (plain)

def preket (h : n ≤ N) (x : Bits n) := ReachPad h (ket x)

theorem widened_action {w L : ℕ} (h : a+w ≤ n) (j : Fin n) (r : Bits n) (x : BitVec w)
    (hx : AtBits (observe r) a (code x)) (b : Bool) (hh : n+1+YoungRotation.cost L ≤ N)
    (hn : n+1 ≤ N) :
    run (widen hh (maskedTurn h j L)) (preket hn (join r (fun _ : Fin 1 => b))) =
      if r j then ((if b then -axialCos L x else axialCos L x : ℝ) : ℂ) •
        preket hn (join r (fun _ : Fin 1 => b)) +
        (axialSin L x : ℂ) • preket hn (join r (fun _ : Fin 1 => !b))
      else preket hn (join r (fun _ : Fin 1 => b)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Spin Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Mark and order are spectators while orientation is reflected -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def reflectedState {M : ℕ} (p : ℕ) (q : Distinct (k+1))
    (f : Pair (k+1) → Space M) :=
  (SmallYoung.diag (axialCos (cellPrecision k p)) q.val : ℂ) • f q.val +
      (axialSin (cellPrecision k p) (mag q.val) : ℂ) • f q.val.swap

def frameState (r : Bits (registers k)) (p : ℕ) (q : Pair (k+1)) :=
  preket (frame_fit_alt k p) (frameBits r q)
def headState (r : Bits (registers k)) (p : ℕ) (q : Pair (k+1)) :=
  preket (cell_head_fits k p) (pairHead r q)

theorem spin_raw (k p : ℕ) (x : Bits (axialSize k)) (b : Bool) (d : BitVec (distanceSpan k))
    (hd : AtBits (observe x) (headSize k) (code d)) :
    run (cellSpin k p) (preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b))) =
      if x (cellControl k) then ((if b then -axialCos (cellPrecision k p) d
          else axialCos (cellPrecision k p) d : ℝ) : ℂ) •
        preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b)) +
        (axialSin (cellPrecision k p) d : ℂ) • preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => !b))
      else preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b)) := by sorry

theorem spin_marked (k p : ℕ) (r : Bits (registers k)) (q : Distinct (k+1)) :
    run (cellSpin k p) (preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val))) =
      if frameHead r q.val (cellControl k) then
        ((if side q.val then -axialCos (cellPrecision k p) (mag q.val) else axialCos (cellPrecision k p) (mag q.val) : ℝ) : ℂ) • preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val)) +
        (axialSin (cellPrecision k p) (mag q.val) : ℂ) • preket (frame_fit_alt k p)
          (join (frameHead r q.val) (fun _ : Fin 1 => !side q.val))
      else preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val)) := by sorry

theorem frameState_eq (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    frameState r p q = preket (frame_fit_alt k p)
      (join (frameHead r q) (fun _ : Fin 1 => side q)) := by sorry

theorem frameState_swapped (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    frameState r p q.val.swap = preket (frame_fit_alt k p)
      (join (frameHead r q.val) (fun _ : Fin 1 => !side q.val)) := by sorry

theorem cellSpin_run (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    run (cellSpin k p) (frameState r p q.val) =
      if readMark k r then reflectedState p q (frameState r p) else frameState r p q.val := by sorry

def actualCell (k p : ℕ) :=
  cellBridge k p ++ cellSpin k p ++ dagger (cellBridge k p)

theorem actualCell_length (k p : ℕ) : (actualCell k p).length ≤ SmallYoung.fee (k+1) p := by sorry

theorem actualCell_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => actualCell (K q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Conjugating the signed reflection by the orientation change -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem preket_eq {x : Bits n} {y : Bits m} (hn : n ≤ N) (hm : m ≤ N)
    (he : n=m) (hx : HEq x y) : preket hn x = ReachPad hm (ket y) := by sorry

theorem bridge_states (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (cellBridge k p) (headState r p q) = frameState r p q := by sorry

theorem bridge_states_back (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (dagger (cellBridge k p)) (frameState r p q) = headState r p q := by sorry

theorem actualCell_run (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    run (actualCell k p) (headState r p q.val) =
      if readMark k r then reflectedState p q (headState r p) else headState r p q.val := by sorry

theorem clean_tagged (r : Bits n) (x : Bits m) (t : ℕ) :
    clean _ t (tagged r (ket x)) = preket (Nat.le_add_right (n+m) t) (join r x) := by sorry

theorem headState_tagged (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    clean (headSize k) (budget k p) (tagged r (ket (code q))) = headState r p q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Discharging the full controlled cell condition at the original precision and price -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem actualCell_action (k p : ℕ) :
    CellAction k p (actualCell k p) (axialCos (cellPrecision k p)) (axialSin (cellPrecision k p)) := by sorry

theorem actualCell_ready (k p : ℕ) : CellReady k p (actualCell k p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Components
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All stage components of A.7, generated by one binary machine -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

open SmallCornersBits (cap)

def directParts (hk : 0 < k) (hn : SmallGrowth.room k m ≤ n) (p : ℕ) : StageParts k n p :=
  ⟨actualAddress hk hn,
    actualMap hk (replacement_fits hn),
    allCores hk p (actualCell k p),
    rawChecker k,rawChecker (k+1)⟩

theorem directParts_valid (hk : 0 < k) (hc : cap k ≤ 2^m) (hn : SmallGrowth.room k m ≤ n)
    (p : ℕ) : PartsValid hn (directParts hk hn p) := by sorry

theorem directParts_print {M : ℕ → ℕ} (hK : Fast K) (hM : Fast M)
    (hW : Fast W) (hP : Fast P) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (M q) ≤ W q) :
    PrintedParts K W P (fun q => directParts (h q) (hn q) (P q)) := by sorry

def directComponents : Components := fun q j =>
  directParts (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q)) (timeBits q)

theorem directComponents_valid : ComponentsValid directComponents := by sorry

theorem directComponents_print : ComponentsPrinted directComponents := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology A7
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Uniform symmetric-group Fourier circuits in both directions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallQFT (accuracy)
open SmallDigits (precision)

def generatedQFT := assemble (built directComponents)

theorem generatedQFT_dyadic (hn : 2 ≤ n) (D : ℕ) :
    let q := request n D
    work q = allot n D ∧
    ((generatedQFT q).length : ℝ) ≤ SmallCost.gates n (precision n D) ∧
    SmallQFT.Action n (work q) (generatedQFT q) (((2:ℝ)^D)⁻¹) := by sorry

theorem generatedQFT_forward : Uniform parameters work generatedQFT := by sorry

theorem generatedQFT_inverse : Uniform parameters work (fun q => dagger (generatedQFT q)) := by sorry

/-- The degree and accuracy exponent are encoded by the binary request
    map.  The machine takes a second, independent argument for the
    precision of the individual matrix entries.  The accuracy, gate
    count and space bounds refer to the very same generated lists. -/
theorem lemma_A_7 :
    Fast (fun a : ℕ × ℕ => request a.1 a.2) ∧ Fast work ∧
    Uniform parameters work generatedQFT ∧
    Uniform parameters work (fun q => dagger (generatedQFT q)) ∧
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
      let i := request n (accuracy δ)
      (work i:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
      ((generatedQFT i).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
      ((dagger (generatedQFT i)).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
      SmallQFT.Action n (work i) (generatedQFT i) δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coset conversion, deleting or reinserting the last image -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel)
variable {K M : ℕ → ℕ} {down : Bool}

def cosetAdd (z : ℕ) (down : Bool) := if down then (fun _ : ℕ => z+1) else fixedWord z 1
def cosetFee (w : ℕ) := (1+7*w)+(sumFee w+4*w)
def cosetOut (n w : ℕ) := moved (n+(1+7*w)+sumFee w)
def cosetRows (n z w : ℕ) (down : Bool) (X Y : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n X Y)
    (concatAt (sumFee w) (sumRows (n+(1+7*w)) X (cosetAdd z down))
      (moveRows (n+(1+7*w)+sumFee w) (n+7*w) X (sumWord (n+(1+7*w)))))

theorem cosetAdd_safe (hz : z+2 ≤ n) (w : ℕ) (down : Bool) : Accepts n w (cosetAdd z down) := by sorry

theorem cosetAdd_run (hz : FixedPair v z) (w : ℕ) (down : Bool) :
    Stores v (cosetAdd z down) (if down then (-1 : BitVec w) else 1) := by sorry

theorem coset_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) (down : Bool) :
    Live n (cosetFee w) (cosetRows n z w down X Y) := by sorry

theorem coset_before (n w : ℕ) : Accepts (n+cosetFee w) w (cosetOut n w) := by sorry

theorem coset_run {x y : ℕ} (hz : FixedPair v z) (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (h₁ : x < 2^w) (h₂ : y < 2^w) (h : Runs n (cosetFee w) (cosetRows n z w down X Y) v) :
    Stores v (cosetOut n w) (if x < y then BitVec.ofNat w x
      else BitVec.ofNat w x + (if down then -1 else 1)) := by sorry

theorem coset_lower (d : Digit k) (j : Fin k) (hkw : k < 2^w)
    (hz : FixedPair v z) (hx : Encodes v w X (d.succAbove j).val) (hy : Encodes v w Y d.val)
    (h : Runs n (cosetFee w) (cosetRows n z w true X Y) v) :
    Encodes v w (cosetOut n w) j.val := by sorry

theorem coset_raise (d : Digit k) (j : Fin k) (hkw : k < 2^w)
    (hz : FixedPair v z) (hx : Encodes v w X j.val) (hy : Encodes v w Y d.val)
    (h : Runs n (cosetFee w) (cosetRows n z w false X Y) v) :
    Encodes v w (cosetOut n w) (d.succAbove j).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Deleting one image from every remaining column in parallel -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel)
variable {K M : ℕ → ℕ} {down : Bool}

def cosetBatch (w k : ℕ) := 2+cosetFee w*k
def cosetBank (n w : ℕ) (down : Bool) (b : ℕ) (Y : ℕ → ℕ) :=
  concatAt 2 firstPair (tile (cosetFee w) (fun i =>
    cosetRows (n+2+cosetFee w*i) n w down (wordAt b w i) Y))
def cosetTaps (n w : ℕ) := fun i => cosetOut (n+2+cosetFee w*i) w

theorem cosetBank_safe (hb : b+k*w ≤ n) (hy : Accepts (n+2) w Y) (down : Bool) :
    Live n (cosetBatch w k) (cosetBank n w down b Y) := by sorry

theorem cosetTaps_before (n w k : ℕ) : Available (n+cosetBatch w k) k w (cosetTaps n w) := by sorry

theorem cosetAdd_fast (hl : Fast l) (down : Bool) :
    TableBits (fun q => cosetAdd (l q) down) := by sorry

theorem cosetFee_fast (hl : Fast l) : Fast (fun q => cosetFee (l q)) := by sorry

theorem cosetOut_fast (hl : Fast l) (he : Fast e) : TableBits (fun q => cosetOut (l q) (e q)) := by sorry

theorem cosetRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (down : Bool) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => cosetRows (l q) (f q) (e q) down (S q) (T q)) := by sorry

theorem cosetBank_fast (hl : Fast l) (he : Fast e) (down : Bool) (hf : Fast f)
    (ht : TableBits T) :
    TableRows (fun q => cosetBank (l q) (e q) down (f q) (T q)) := by sorry

theorem cosetTaps_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => cosetTaps (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ordered image lists and the physical split register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open LabelConversion (Packed)

def imageStore (w : ℕ) (g : Perm k) : Packed k (BitVec w) :=
  ⟨fun i => BitVec.ofNat w (g i).val⟩
def imageBits (w : ℕ) (g : Perm k) : Bits (k*w) := code (imageStore w g)
def splitBits (w : ℕ) (g : Perm (k+1)) : Bits (registers k+k*w) :=
  join (off (Errors.removeDigit k g).1) (imageBits w (Errors.removeDigit k g).2)

theorem as_nat_tap {x : ℕ} :
    Reads v X (code (BitVec.ofNat w x)) ↔ Encodes v w X x := by sorry

theorem imageRead {g : Perm k} (h : AtBits v b (imageBits w g)) (i : Fin k) :
    Encodes v w (wordAt b w i.val) (g i).val := by sorry

theorem imageBuild {g : Perm k} {A : DataBank}
    (h : ∀ i : Fin k, Encodes v w (A i.val) (g i).val) :
    Reads v (interleave w A) (imageBits w g) := by sorry

theorem coset_head_fit (k : ℕ) : k < 2^bits k := by sorry

theorem grow_digit (d : Digit k) (hz : FixedPair v z) (hd : Encodes v (bits k) X d.val) :
    Encodes v w (zeroHigh z (bits k) X) d.val := by sorry

theorem coset_width (h : bits k ≤ w) : k < 2^w := by sorry

def lastImage (k w : ℕ) := wordAt 0 w k
def splitRows (k w : ℕ) := cosetBank ((k+1)*w) w true 0 (lastImage k w)
def splitTaps (k w : ℕ) :=
  joinAt (registers k) (joinAt (bits k) (lastImage k w) (fun _ => (k+1)*w))
    (interleave w (cosetTaps ((k+1)*w) w))

theorem splitRows_safe (k w : ℕ) :
    Live ((k+1)*w) (cosetBatch w k) (splitRows k w) := by sorry

theorem splitTaps_before (h : bits k ≤ w) :
    Accepts ((k+1)*w+cosetBatch w k) (registers k+k*w) (splitTaps k w) := by sorry

theorem splitRows_run {g : Perm (k+1)} (h : bits k ≤ w)
    (hx : AtBits v 0 (imageBits w g))
    (hr : Runs ((k+1)*w) (cosetBatch w k) (splitRows k w) v) :
    Reads v (splitTaps k w) (splitBits w g) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reconstructing each image from the last digit and the recursive permutation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

def reinsert (k w : ℕ) := zeroHigh (registers k+k*w) (bits k) id
def restoreRows (k w : ℕ) :=
  cosetBank (registers k+k*w) w false (registers k) (reinsert k w)
def mergeTaps (k w : ℕ) :=
  interleave w (fun i => if i<k then cosetTaps (registers k+k*w) w i else reinsert k w)

theorem reinsert_before (k w : ℕ) : Accepts (registers k+k*w+2) w (reinsert k w) := by sorry

theorem restoreRows_safe (k w : ℕ) :
    Live (registers k+k*w) (cosetBatch w k) (restoreRows k w) := by sorry

theorem mergeTaps_before (k w : ℕ) :
    Accepts (registers k+k*w+cosetBatch w k) ((k+1)*w) (mergeTaps k w) := by sorry

theorem restoreRows_run {g : Perm (k+1)} (h : bits k ≤ w)
    (hx : AtBits v 0 (splitBits w g))
    (hr : Runs (registers k+k*w) (cosetBatch w k) (restoreRows k w) v) :
    Reads v (mergeTaps k w) (imageBits w g) := by sorry

theorem imageSpan_fast (hl : Fast l) (he : Fast e) : Fast (fun q => (l q+1)*e q) := by sorry

theorem splitSpan_fast (hl : Fast l) (he : Fast e) : Fast (fun q => registers (l q)+l q*e q) := by sorry

theorem cosetBatch_fast (hl : Fast l) (he : Fast e) : Fast (fun q => cosetBatch (e q) (l q)) := by sorry

theorem splitRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => splitRows (l q) (e q)) := by sorry

theorem splitTaps_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => splitTaps (l q) (e q)) := by sorry

theorem reinsert_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => reinsert (l q) (e q)) := by sorry

theorem restoreRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => restoreRows (l q) (e q)) := by sorry

theorem mergeTaps_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => mergeTaps (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A reusable reversible change of register from two directed wire tables -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

structure WireRule (n m t : ℕ) where
  rows : ℕ → Step
  taps : ℕ → ℕ
  live : Live n t rows
  before : Accepts (n+t) m taps

def WireRule.Maps (r : WireRule n m t) (x : Bits n) (y : Bits m) :=
  ∀ v, AtBits v 0 x → Runs n t r.rows v → Reads v r.taps y

def WireRule.Printed (r : ∀ q, WireRule (l q) (e q) (f q)) :=
  TableRows (fun z : ℕ => (r z.unpair.1).rows) ∧ TableBits (fun z : ℕ => (r z.unpair.1).taps)

theorem ruleWin (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) :
    Windows N 0 n n m (n+m) t := by sorry

def wireGate (r : WireRule n m t) (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) :=
  windowEmit (ruleWin hn hm hw) r.live r.before

def wireBridge (r : WireRule n m t) (s : WireRule m n t) (hn : 0<n) (hm : 0<m)
    (hw : n+m+t < N) :=
  frontBridge (show n+m ≤ N by omega) (wireGate r hn hm hw)
    (wireGate s hm hn (by omega))

theorem wireBridge_fee (r : WireRule n m t) (s : WireRule m n t) (hn : 0<n) (hm : 0<m)
    (hw : n+m+t < N) :
    let C := wireBridge r s hn hm hw
    1 ≤ C.length ∧ C.length ≤ 24*t+n+2*m := by sorry

theorem wireBridge_run {x : Bits n} {y : Bits m} {r : WireRule n m t} {s : WireRule m n t}
    (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) (ha : n ≤ N) (hb : m ≤ N)
    (hr : r.Maps x y) (hs : s.Maps y x) :
    run (wireBridge r s hn hm hw) (ReachPad ha (ket x)) = ReachPad hb (ket y) := by sorry

theorem wireGate_print {r : ∀ q, WireRule (l q) (e q) (f q)}
    (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hr : WireRule.Printed r)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<e q) (hw : ∀ q, l q+e q+f q < g q) :
    Uniform parameters g (fun q => wireGate (r q) (hn q) (hm q) (hw q)) := by sorry

theorem wireBridge_print {r : ∀ q, WireRule (l q) (e q) (f q)}
    {s : ∀ q, WireRule (e q) (l q) (f q)}
    (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hr : WireRule.Printed r)
    (hs : WireRule.Printed s) (hn : ∀ q, 0<l q) (hm : ∀ q, 0<e q)
    (hw : ∀ q, l q+e q+f q < g q) :
    Uniform parameters g (fun q => wireBridge (r q) (s q) (hn q) (hm q) (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A printed reversible row of the image-to-coset encoder -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

def takeLast (h : bits k ≤ w) : WireRule ((k+1)*w) (registers k+k*w) (cosetBatch w k) :=
  ⟨splitRows k w,splitTaps k w,splitRows_safe k w,splitTaps_before h⟩
def putLast (k w : ℕ) : WireRule (registers k+k*w) ((k+1)*w) (cosetBatch w k) :=
  ⟨restoreRows k w,mergeTaps k w,restoreRows_safe k w,mergeTaps_before k w⟩

def splitRoom (n : ℕ) :=
  (n+1)*bits n + (registers n+n*bits n) + cosetBatch (bits n) n + 1

theorem splitRoom_fast : Fast splitRoom := by sorry

theorem split_mono (h : k ≤ n) : bits k ≤ bits n := by sorry

theorem splitRoom_bound (h : k ≤ n) :
    (k+1)*bits n + (registers k+k*bits n) + cosetBatch (bits n) k < splitRoom n := by sorry

theorem coset_input_pos (hn : 0<n) (k : ℕ) : 0 < (k+1)*bits n := by sorry

theorem coset_output_pos (k w : ℕ) : 0 < registers k+k*w := by sorry

def peelGate (hn : 0<n) (h : k ≤ n) :=
  wireBridge (takeLast (split_mono h)) (putLast k (bits n))
    (coset_input_pos hn _) (coset_output_pos _ _) (splitRoom_bound h)

theorem peelGate_run (hn : 0<n) (h : k ≤ n)
    (ha : (k+1)*bits n ≤ splitRoom n) (hb : registers k+k*bits n ≤ splitRoom n) (g : Perm (k+1)) :
    run (peelGate hn h) (ReachPad ha (ket (imageBits (bits n) g))) =
      ReachPad hb (ket (splitBits (bits n) g)) := by sorry

theorem peelGate_fee (hn : 0<n) (h : k ≤ n) :
    1 ≤ (peelGate hn h).length ∧ (peelGate hn h).length ≤ SmallConvert.rowCost n := by sorry

theorem peelGate_print (hl : Fast l) (he : Fast e) (hn : ∀ q, 0<l q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => splitRoom (l q)) (fun q => peelGate (hn q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padded lists, left-to-right concatenation and passive digits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux Control

def basisPad (N : ℕ) (x : Bits n) := ket (Reach.zeroFill N x)

theorem basisPad_eq (h : n≤N) (x : Bits n) : basisPad N x = ReachPad h (ket x) := by sorry

theorem basisPad_read {x : Bits n} {y : Bits m}
    (h : n=m) (e : AtBits (observe x) 0 y) (N : ℕ) : basisPad N x = basisPad N y := by sorry

theorem basisPad_assoc (x : Bits n) (y : Bits m) (z : Bits k) (N : ℕ) :
    basisPad N (join (join x y) z) = basisPad N (join x (join y z)) := by sorry

theorem basisPad_empty (x : Bits n) (N : ℕ) :
    basisPad N (join (zeros 0) x) = basisPad N x := by sorry

theorem basisPad_trailing (x : Bits n) (m N : ℕ) :
    basisPad N (join x (zeros m)) = basisPad N x := by sorry

theorem carryWiden_run (c : Circuit k) (h : t+k ≤ N)
    (x : Bits n) (y : Bits m) (z : Bits t) (ha : n ≤ k) (hb : m ≤ k)
    (hc : run c (ReachPad ha (ket x)) = ReachPad hb (ket y)) :
    run (widen h (SchurControl.carry t c)) (basisPad N (join z x)) = basisPad N (join z y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One ascending stream for all inverse coset conversions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallDigits (size digits)
open SchurControl (carry)
variable {q j : ℕ}

def peelRoom (q : ℕ) := SmallDigits.size (degree q)+splitRoom (degree q)

theorem peelRoom_fast : Fast peelRoom := by sorry

theorem peelFits (q j : ℕ) : offset q j+splitRoom (degree q) ≤ peelRoom q := by sorry

theorem deg_pos (q : ℕ) : 0 < degree q := by sorry

theorem lev_le (q j : ℕ) : level q j ≤ degree q := by sorry

def unpeel (q j : ℕ) := widen (peelFits q j)
  (carry (offset q j) (dagger (peelGate (deg_pos q) (lev_le q j))))

def peel (q : ℕ) := dagger (rowRange (unpeel q) (count q))

theorem unpeel_fee (q j : ℕ) :
    1 ≤ (unpeel q j).length ∧ (unpeel q j).length ≤ SmallConvert.rowCost (degree q) := by sorry

theorem peel_fee (q : ℕ) : (peel q).length ≤ degree q*SmallConvert.rowCost (degree q) := by sorry

theorem peel_print : Uniform parameters peelRoom peel := by sorry

theorem unpeel_row (q j : ℕ) (z : Bits t) (ht : t=offset q j) (g : Perm (level q j+1)) :
    run (unpeel q j) (basisPad (peelRoom q) (join z (splitBits (bits (degree q)) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by sorry

theorem unpeel_at (hj : j < count q) (z : Bits t) (ht : t=offset q j) (g : Perm (j+2)) :
    run (unpeel q j) (basisPad (peelRoom q) (join z (splitBits (bits (degree q)) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The generated list implements the recursive coset code on every permutation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallDigits (digits)
open SchurControl (carry)
variable {q j : ℕ}

theorem singleImage (w : ℕ) (g : Perm 1) : imageBits w g = zeros (1*w) := by sorry

theorem coset_size_mono (hk : 1≤k) (h : k≤n) : SmallDigits.size k ≤ SmallDigits.size n := by sorry

theorem unpeel_range (hj : j ≤ count q) (z : Bits t) (ht : t=prewidth (degree q) (j+1))
    (g : Perm (j+1)) :
    run (rowRange (unpeel q) j) (basisPad (peelRoom q) (join z (digits (j+1) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by sorry

theorem peel_run (q : ℕ) (g : Perm (degree q)) :
    run (peel q) (basisPad (peelRoom q) (imageBits (bits (degree q)) g)) =
      basisPad (peelRoom q) (digits (degree q) g) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Frame Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Addressing the common image and tableau records at arbitrary capacity -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def recordFrame (h : k≤n) (p : Fin k → Fin 4 → Fin k) : FourierCode.Frame n :=
  ⟨⟨k,Nat.lt_succ_of_le h⟩,p⟩
def records (h : k≤n) (p : Fin k → Fin 4 → Fin k) : Bits (W n) :=
  FourierCode.pack n _ (fields (recordFrame h p))
def portField (n i j : ℕ) := wordAt 0 (bits n) (j+4*i+1)

theorem record_bit (h : k≤n) (p : Fin k → Fin 4 → Fin k)
    (i : Fin (n*4+1)) (j : Fin (bits n)) :
    records h p (finProdFinEquiv (i,j)) = (fields (recordFrame h p) i).val.testBit j.val := by sorry

theorem portField_safe {i₀ j₀ : ℕ} (hi : i₀<n) (hj : j₀<4) (h : w ≤ bits n) :
    Accepts (W n) w (portField n i₀ j₀) := by sorry

theorem portField_read {p : Fin k → Fin 4 → Fin k} {h : k≤n} (hw : w ≤ bits n)
    (hx : AtBits v 0 (records h p)) (i : Fin k) (j : Fin 4) :
    Encodes v w (portField n i.val j.val) (p i j).val := by sorry

theorem portField_fast (hl : Fast l) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => portField (l q) (e q) (f q)) := by sorry

theorem recordSize_fast : Fast W := by sorry

theorem records_read {p : Fin k → Fin 4 → Fin k} {h : k≤n} {A : DataBank}
    (ha : ∀ i : Fin (n*4+1), Encodes v (bits n) (A i.val) (fields (recordFrame h p) i).val) :
    Reads v (interleave (bits n) A) (records h p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Frame Write
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing a padded packet from its length and four component vectors -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def recordSlot (k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) (a : ℕ) :=
  if a=0 then fixedWord z k
  else if (a-1)/4 < k then D ((a-1)/4) ((a-1)%4) else fixedWord z 0

def recordTaps (n k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) :=
  interleave (bits n) (recordSlot k z D)

theorem recordTaps_safe (hd : ∀ i < k, ∀ j < 4, Accepts (z+2) (bits n) (D i j)) :
    Accepts (z+2) (W n) (recordTaps n k z D) := by sorry

theorem recordSlot_succ (k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) (i : Fin n) (j : Fin 4) :
    recordSlot k z D (finProdFinEquiv (i,j)).succ.val =
      if i.val < k then D i.val j.val else fixedWord z 0 := by sorry

theorem recordTaps_run {p : Fin k → Fin 4 → Fin k} (h : k≤n) (hz : FixedPair v z)
    (hd : ∀ i : Fin k, ∀ j : Fin 4, Encodes v (bits n) (D i.val j.val) (p i j).val) :
    Reads v (recordTaps n k z D) (records h p) := by sorry

theorem recordTaps_fast {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (ha : ∀ {i j : ℕ → ℕ}, Fast i → Fast j → TableBits (fun q => A q (i q) (j q))) :
    TableBits (fun q => recordTaps (l q) (e q) (f q) (A q)) := by sorry

theorem zeroHigh_nat {x : ℕ} (hx : x < 2^w) (hz : FixedPair v z) (h : Encodes v w X x) (d : ℕ) :
    Encodes v d (zeroHigh z w X) x := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A segmented affine sweep. A cut selects the current seed word;
otherwise the previous inclusive value is inherited. A single input bit
is then added without overflow. Both exclusive and inclusive prefixes
remain addressable, including when the first or last segment is a singleton. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)

def walkStep (w : ℕ) := 4*w + sumFee w
def walkCount (m w : ℕ) := walkStep w * m
def walkBase (n w i : ℕ) := n + walkStep w*i
def excl (n w i : ℕ) := moved (walkBase n w i)
def incl (n w i : ℕ) := sumWord (walkBase n w i + 4*w)
def prev (n z w i : ℕ) := if i=0 then fixedWord z 0 else incl n w (i-1)
def stepBit (z b : ℕ) := zeroHigh z 1 (fun _ => b)
def walkRows (n z w : ℕ) (C B : ℕ → ℕ) (S : DataBank) :=
  tile (walkStep w) (fun i =>
    concatAt (4*w) (moveRows (walkBase n w i) (C i) (S i) (prev n z w i))
      (sumRows (walkBase n w i + 4*w) (excl n w i) (stepBit z (B i))))

section
variable {n z w m b i x y : ℕ} {C B X Y : ℕ → ℕ} {S : DataBank} {v : ℕ → Bool}

theorem stepBit_run (hz : FixedPair v z) (b w : ℕ) :
    Encodes v w (stepBit z b) (if v b then 1 else 0) := by sorry

theorem walk_add (hx : Encodes v w X x) (hy : Encodes v w Y y) (h : x+y < 2^w)
    (hr : Runs n (sumFee w) (sumRows n X Y) v) :
    Encodes v w (sumWord n) (x+y) := by sorry

theorem walk_next (n w i : ℕ) : walkBase n w (i+1) = walkBase n w i + walkStep w := by sorry

theorem incl_next (n w i : ℕ) :
    Accepts (walkBase n w (i+1)) w (incl n w i) := by sorry

theorem prev_before (hz : z+2 ≤ n) (w i : ℕ) :
    Accepts (walkBase n w i) w (prev n z w i) := by sorry

theorem walk_before (n m w : ℕ) :
    Available (n+walkCount m w) m w (excl n w) ∧
    Available (n+walkCount m w) m w (incl n w) := by sorry

theorem walk_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n) (hb : ∀ i<m, B i < n)
    (hs : Available n m w S) : Live n (walkCount m w) (walkRows n z w C B S) := by sorry

theorem walk_run (hz : FixedPair v z) (hr : Runs n (walkCount m w) (walkRows n z w C B S) v)
    (s p t : Fin m → ℕ) (hs : ∀ i : Fin m, Encodes v w (S i.val) (s i))
    (ha : ∀ i : Fin m, t i = p i + (if v (B i.val) then 1 else 0))
    (ht : ∀ i, t i < 2^w) (hc : v (C 0) = true)
    (h₀ : ∀ i : Fin m, i.val = 0 → p i = s i)
    (hn : ∀ i j : Fin m, i.val+1 = j.val → p j = if v (C j.val) then s j else t i)
    (i : Fin m) :
    Encodes v w (excl n w i.val) (p i) ∧ Encodes v w (incl n w i.val) (t i) := by sorry

end

section
variable {n z m w i b : ℕ → ℕ} {C B : ℕ → ℕ → ℕ} {S : ℕ → DataBank}

theorem walkStep_fast (hw : Fast w) : Fast (fun q => walkStep (w q)) := by sorry

theorem walkCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => walkCount (m q) (w q)) := by sorry

theorem walkBase_fast (hn : Fast n) (hw : Fast w) (hi : Fast i) :
    Fast (fun q => walkBase (n q) (w q) (i q)) := by sorry

theorem excl_fast (hn : Fast n) (hw : Fast w) : BinaryBank (fun q => excl (n q) (w q)) := by sorry

theorem incl_fast (hn : Fast n) (hw : Fast w) : BinaryBank (fun q => incl (n q) (w q)) := by sorry

theorem prev_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hi : Fast i) :
    TableBits (fun q => prev (n q) (z q) (w q) (i q)) := by sorry

theorem stepBit_fast (hz : Fast z) (hb : Fast b) :
    TableBits (fun q => stepBit (z q) (b q)) := by sorry

theorem walkRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hc : TableBits C) (hb : TableBits B) (hs : BinaryBank S) :
    TableRows (fun q => walkRows (n q) (z q) (w q) (C q) (B q) (S q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Frame Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary generation and exact conversion of the padded image-list register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def tapRule (h : Accepts (n+2) m X) : WireRule n m 2 :=
  ⟨firstPair,X,firstPair_safe _,h⟩

theorem tapRule_print {A : ℕ → ℕ → ℕ} (h : ∀ q, Accepts (l q+2) (e q) (A q))
    (ha : TableBits (fun z : ℕ => A z.unpair.1)) :
    WireRule.Printed (fun q => tapRule (h q)) := by sorry

def imageCols (g : Perm k) (i : Fin k) (j : Fin 4) :=
  if j=0 then g i else ⟨0,Nat.zero_lt_of_lt i.isLt⟩
def readImages (n k : ℕ) := interleave (bits k) (fun i => portField n i 0)
def emitImage (k i j : ℕ) := if j=0 then
  zeroHigh (k*bits k) (bits k) (wordAt 0 (bits k) i) else fixedWord (k*bits k) 0
def emitImages (n k : ℕ) := recordTaps n k (k*bits k) (emitImage k)

theorem readImages_safe (h : k≤n) : Accepts (W n+2) (k*bits k) (readImages n k) := by sorry

theorem emitImages_safe (n k : ℕ) : Accepts (k*bits k+2) (W n) (emitImages n k) := by sorry

theorem readImages_run (h : k≤n) (g : Perm k) :
    (tapRule (readImages_safe h)).Maps (records h (imageCols g)) (imageBits (bits k) g) := by sorry

theorem emitImages_run (h : k≤n) (g : Perm k) :
    (tapRule (emitImages_safe n k)).Maps (imageBits (bits k) g) (records h (imageCols g)) := by sorry

theorem imageSize_fast : Fast (fun k => k*bits k) := by sorry

theorem readImages_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => readImages (l q) (e q)) := by sorry

theorem emitImages_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => emitImages (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Tally
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix counts and group leaders for the actual stable permutation.
The second sweep reads the inclusive counts in reverse order and
broadcasts the final count of each equal-key segment to every member. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open QueryScan (bits Input here perm pair before through freq)
open EffectiveLibraryBinary (nat_sub)

def reverseWords (m : ℕ) (Y : DataBank) : DataBank := fun i => Y (m-1-i)
def widenIndex (z m : ℕ) (J : DataBank) : DataBank :=
  fun i => zeroHigh z (SmallValid.bits (m+1)) (J i)

def namesRows (n z m : ℕ) (C : ℕ → ℕ) (J : DataBank) :=
  walkRows n z (bits m) C (fun _ => z) (widenIndex z m J)

def tallyCount (m : ℕ) := walkCount m (bits m) + walkCount m (bits m)
def tallyRows (n z m : ℕ) (C D B : ℕ → ℕ) :=
  concatAt (walkCount m (bits m)) (walkRows n z (bits m) C B (fun _ => fixedWord z 0))
    (walkRows (n+walkCount m (bits m)) z (bits m) D (fun _ => z)
      (reverseWords m (incl n (bits m))))
def totals (n m : ℕ) := reverseWords m (excl (n+walkCount m (bits m)) (bits m))

section
variable {n z m w a : ℕ} {C D B : ℕ → ℕ} {J Y : DataBank} {v : ℕ → Bool}

theorem reverseWords_safe (hy : Available n m w Y) : Available n m w (reverseWords m Y) := by sorry

theorem reverseWords_at (Y : DataBank) (i : Fin m) :
    reverseWords m Y i.val = Y i.rev.val := by sorry

theorem names_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n)
    (hj : Available n m (SmallValid.bits (m+1)) J) :
    Live n (walkCount m (bits m)) (namesRows n z m C J) := by sorry

theorem tally_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n) (hd : ∀ i<m, D i < n)
    (hb : ∀ i<m, B i < n) : Live n (tallyCount m) (tallyRows n z m C D B) := by sorry

theorem tally_before (n m : ℕ) :
    Available (n+tallyCount m) m (bits m) (excl n (bits m)) ∧
    Available (n+tallyCount m) m (bits m) (totals n m) := by sorry

theorem tally_fits {t : ℕ} (ht : t ≤ m) : t < 2^bits m := by sorry

theorem names_run (q : Input m a) (hz : FixedPair v z) (hc : v (C 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hr : Runs n (walkCount m (bits m)) (namesRows n z m C J) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (pair q (perm q i)).val := by sorry

theorem tally_forward (q : Input m a) (b : Bool) (hz : FixedPair v z) (hc : v (C 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hb : ∀ i : Fin m, v (B i.val) = decide ((q (perm q i)).2 = b))
    (hr : Runs n (walkCount m (bits m))
      (walkRows n z (bits m) C B (fun _ => fixedWord z 0)) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (before q (perm q i) b) ∧
    Encodes v (bits m) (incl n (bits m) i.val) (through q (perm q i) b) := by sorry

theorem tally_run (q : Input m a) (b : Bool) (hz : FixedPair v z)
    (hc : v (C 0) = true) (hd : v (D 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hback : ∀ i j : Fin m, i.val+1 = j.val →
      v (D j.val) = decide (here q j.rev < here q i.rev))
    (hb : ∀ i : Fin m, v (B i.val) = decide ((q (perm q i)).2 = b))
    (hr : Runs n (tallyCount m) (tallyRows n z m C D B) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (before q (perm q i) b) ∧
    Encodes v (bits m) (totals n m i.val) (freq q (perm q i) b) := by sorry

end

section
variable {n z m : ℕ → ℕ} {C D B : ℕ → ℕ → ℕ} {J Y : ℕ → DataBank}

theorem scanBits_fast (hm : Fast m) : Fast (fun q => bits (m q)) := by sorry

theorem reverseWords_fast (hm : Fast m) (hy : BinaryBank Y) :
    BinaryBank (fun q => reverseWords (m q) (Y q)) := by sorry

theorem widenIndex_fast (hz : Fast z) (hm : Fast m) (hj : BinaryBank J) :
    BinaryBank (fun q => widenIndex (z q) (m q) (J q)) := by sorry

theorem namesRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hc : TableBits C)
    (hj : BinaryBank J) : TableRows (fun q => namesRows (n q) (z q) (m q) (C q) (J q)) := by sorry

theorem tallyCount_fast (hm : Fast m) : Fast (fun q => tallyCount (m q)) := by sorry

theorem tallyRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hc : TableBits C)
    (hd : TableBits D) (hb : TableBits B) :
    TableRows (fun q => tallyRows (n q) (z q) (m q) (C q) (D q) (B q)) := by sorry

theorem totals_fast (hn : Fast n) (hm : Fast m) :
    BinaryBank (fun q => totals (n q) (m q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, line 8. The packed physical layout orders letters by
their position and then little-endian bits. Two read tables resize both
words, preserving their length fields. A missing high bit reads a physical
zero, so this works in both directions on the common alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model SmallUniform
open BitCircuit (width code)
open LabelConversion (Packed)
open HalfRoute (Side)
variable {M d j a z : ℕ} {v : ℕ → Bool}

abbrev headBits (M : ℕ) := Nat.clog 2 (M+1)
abbrev sideBits (M d : ℕ) := headBits M + M * Nat.clog 2 d
abbrev pairBits (M d : ℕ) := sideBits M d + sideBits M d

abbrev Block (M d : ℕ) := Fin (M+1) × Packed M (Fin d)
abbrev PairBlock (M d : ℕ) := Block M d × Block M d

def packedSide (x : Side M d) : Block M d := (x.1,⟨x.2⟩)
def packed (x : HalfRoute.Layout M d) : PairBlock M d :=
  (packedSide x.1,packedSide x.2)

def sideTaps (M d j z a : ℕ) : ℕ → ℕ :=
  joinAt (headBits M) (fun i => a+i)
    (interleave (Nat.clog 2 j)
      (fun i => zeroHigh z (Nat.clog 2 d) (wordAt (a+headBits M) (Nat.clog 2 d) i)))

def pairTaps (M d j : ℕ) : ℕ → ℕ :=
  joinAt (sideBits M j) (sideTaps M d j (pairBits M d) 0)
    (sideTaps M d j (pairBits M d) (sideBits M d))

theorem side_safe (h : a + sideBits M d ≤ z) (j : ℕ) :
    Accepts (z+2) (sideBits M j) (sideTaps M d j z a) := by sorry

theorem pair_safe (M d j : ℕ) : Accepts (pairBits M d+2) (pairBits M j) (pairTaps M d j) := by sorry

theorem packed_digit (x : Fin M → Fin d)
    (h : AtBits v a (code (Packed.mk x))) (i : Fin M) :
    Encodes v (Nat.clog 2 d) (wordAt a (Nat.clog 2 d) i.val) (x i).val := by sorry

theorem read_side {x : Side M d} {y : Side M j}
    (hl : x.1 = y.1) (he : ∀ i, (x.2 i).val = (y.2 i).val)
    (hz : FixedPair v z) (h : AtBits v a (code (packedSide x))) :
    Reads v (sideTaps M d j z a) (code (packedSide y)) := by sorry

def rule (M d j : ℕ) := tapRule (pair_safe M d j)

theorem read_pair {x : HalfRoute.Layout M d} {y : HalfRoute.Layout M j}
    (h₁ : x.1.1 = y.1.1) (h₂ : ∀ i, (x.1.2 i).val = (y.1.2 i).val)
    (h₃ : x.2.1 = y.2.1) (h₄ : ∀ i, (x.2.2 i).val = (y.2.2 i).val) :
    (rule M d j).Maps (code (packed x)) (code (packed y)) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Recovering both packed tableau paths from the four fields of each entry -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def gatherPath (n k j : ℕ) :=
  interleave (rawStride k) (fun i => joinAt (SmallValid.bits k)
    (portField n i j) (portField n i (j+1)))
def gatherLabel (n k : ℕ) := joinAt (pathSpan k) (gatherPath n k 0) (gatherPath n k 2)

theorem coordBits_le (h : k≤n) : SmallValid.bits k ≤ bits n := by sorry

theorem gatherPath_safe (h : k≤n) (j : ℕ) (hj : j<3) :
    Accepts (W n+2) (pathSpan k) (gatherPath n k j) := by sorry

theorem gatherLabel_safe (h : k≤n) : Accepts (W n+2) (labelBits k) (gatherLabel n k) := by sorry

theorem gatherPath_read {p : Fin k → Fin 4 → Fin k} {h : k≤n}
    (hx : AtBits v 0 (records h p)) (j : ℕ) (hj : j<3) (P : Path k)
    (hx₁ : ∀ i, p i ⟨j,by omega⟩ = (P.data i).1)
    (hx₂ : ∀ i, p i ⟨j+1,by omega⟩ = (P.data i).2) :
    Reads v (gatherPath n k j) (code P) := by sorry

theorem gatherLabel_run (h : k≤n) (L : FourierLabel k) :
    (tapRule (gatherLabel_safe h)).Maps (records h (FourierCode.coords L)) (code (label L)) := by sorry

theorem gatherPath_fast (hl : Fast l) (he : Fast e) (j : ℕ) :
    TableBits (fun q => gatherPath (l q) (e q) j) := by sorry

theorem gatherLabel_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => gatherLabel (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end
