import Reference.SparsePulses.SampleFull
import Reference.AlphabetCircuits.ScheduleTM
import Reference.SparsePulses.PlaceProgram
import Reference.PulseCircuits.Run
import Reference.PulseGeneration.EdgePhysical
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.SparsePulses.BridgeTrajectory

-- Original Alphabet Bank Outer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One generated time tape for the whole original-alphabet contraction

This tape contains an inner G.1 word for each outer linear-generator
call. Repetitions of the same inner word can read the same stored cells.
The outer and inner indices are both computed inside the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.Contraction
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (Printable parameters)
open Clock (Aux)
open GridPrinter (fmul fadd)
open PaddedPhysical (countPower invert)

def outerCount (R a : ℝ) (x : ℕ) := Outer.length (level x) (R+1) (a+1)
def cells (R a : ℝ) (x : ℕ) := outerCount R a x * count x
def width (R B a : ℝ) (x : ℕ) := cells R a x * (ticks B a x+2)

theorem outer_pos (R a : ℝ) (x : ℕ) : 0 < outerCount R a x := by sorry

theorem cells_pos (R a : ℝ) (x : ℕ) : 0 < cells R a x := by sorry

theorem cells_fast (R a : ℝ) : Fast (cells R a) := by sorry

def main (q : Aux) := q.2.unpair.1
def ordinal (q : Aux) := q.2.unpair.2
def inner (q : Aux) := ordinal q % count (main q)
def outer (q : Aux) := ordinal q / count (main q)
def inputAux (q : Aux) : Aux := (q.1,Digit.tag (pulse (main q) 0) (main q).unpair.2)

theorem main_fast : Fast main := by sorry

theorem ordinal_fast : Fast ordinal := by sorry

theorem inner_fast : Fast inner := by sorry

theorem outer_fast : Fast outer := by sorry

theorem input_fast : Fast inputAux := by sorry

def target (A C R B a : ℝ) (q : Aux) :=
  let y := Outer.time (Digit.level q) (R+1) (a+1) (Digit.input A C (inputAux q)) (outer q)
  duration (Digit.level q) (invert true y) (PaddedTime.scale y (Digit.pulses B a q)) (inner q)

theorem printable (A C R B a : ℝ) : Printable (target A C R B a) := by sorry

def outerTime (A C R a : ℝ) (x u : ℕ) :=
  Outer.time (level x) (R+1) (a+1) (padded A C x) u

def time (A C R B a : ℝ) (x i : ℕ) :=
  Digit.time B a true (pulse x (i%count x)) (outerTime A C R a x (i/count x))

theorem exact_input (A C : ℝ) (x i : ℕ) :
    Digit.input A C (inputAux (⟨offset x⟩,Nat.pair x i)) = padded A C x := by sorry

theorem target_at (A C R B a : ℝ) (x i : ℕ) :
    target A C R B a (⟨offset x⟩,Nat.pair x i) = time A C R B a x i := by sorry

theorem generated (A C R B a : ℝ) :
    ∃ Q : ∀ x, Circuit (width R B a x),
    Generation.Uniform parameters (width R B a) Q ∧
    Generation.Uniform parameters (width R B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (cells R a x) (ticks B a x)
      (fun i => time A C R B a x i.val) (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.Contraction

end
end

-- Pulse Slot Physical Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Attach the printed header before the common stable sort, and use its adjoint on return. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord RoutingCircuit
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {k l p w b κ τ : ℕ} {Y : Type} [Encoding Y]

def reorder (F : Words k l p w → Y) : Prop :=
  Reach (fun i => ket (code (F i))) (fun i => ket (code i)) (width Y)

theorem ordered (k l p w : ℕ) : reorder (fun i : Words k l p w => i) := by sorry

theorem reversed (k l p w : ℕ) : reorder (fun i : Words k l p w => i.swap) := by sorry

theorem fee (a c m τ : ℕ) :
    c+(a+m+width (Header τ)+(2*(τ+2)+4)) ≤
      192*(2+0)+3*(a+c+(width (Header τ)+a+m)) := by sorry

theorem load_ket (F : Words k l p w → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (fun i : Cells p w κ × Words k l p w => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (arrange b (controls dual y v i.1,i.2))))
      (loadCost Y k l p w b κ τ) := by sorry

theorem load (F : Words k l p w → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (bare (κ:=κ) F) (batch b dual y v) (loadCost Y k l p w b κ τ) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Physical Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse header preparation uses the very same literal time gates as
the dense sort. The orientation flag sits between the table and the data. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler
open OriginalAlphabet.PulseAddress
open PulseSparseBridge (Basis preset setupPrice)
open HaarDynamics (PulseChoice)
open PulseCompact (beside beside_length)
variable {τ n : ℕ} {I : Type}

theorem flag (side : Bool) (x : I → Bits n) :
    Reach (fun i => ket (x i)) (fun i => ket (join (code side) (x i))) (n+1+1) := by sorry

theorem setup (p m k l κ : ℕ) (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (side : Bool) :
    Reach (fun i : Basis p m k l κ => ket (code i))
      (fun i => ket (code (preset (header dual q v) side i))) (setupPrice p m k l κ τ) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Error and total number of physical clock cells

Each clock is bounded before rounding, including the nested linear and
quartic contraction path. The binary request does not contain any
chronological index or any pulse coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model SmallEraseTM PaddedPhysical
open HaarFinalParam (duration_range)
open PulseCompact (clock)
open PulseSlot.Signed (weights)
variable {x u : ℕ}

def dimension (x : ℕ) := (Binary.raw (pulse x 0)).2.2.2.1
def domain (x : ℕ) := Binary.g (pulse x 0)*Binary.r (pulse x 0)

theorem domain_eq (x : ℕ) :
    domain x = 2^HaarFinalParam.bits (level x) countPower (dimension x) := by sorry

theorem adjusted (A C : ℝ) (x : ℕ) :
    |padded A C x| ≤ ((domain x:ℕ):ℝ)/dimension x := by sorry

theorem count_bound (hl : 240 ≤ level x) : count x ≤ level x ^ countPower := by sorry

theorem as_trace (B a : ℝ) (dual : Bool) (x i : ℕ) (y : ℝ) :
    Digit.time B a dual (pulse x i) y = PulseGrid.traceTimes (level x) dual y
      (PaddedTime.scale y (repetitions (level x) (accuracy B a+1) a)) i := by sorry

theorem bounded (B a : ℝ) (dual : Bool) {y : ℝ} (hl : 240 ≤ level x)
    (hd : 1 ≤ dimension x) (hy : |y| ≤ ((domain x:ℕ):ℝ)/dimension x) (i : ℕ) :
    |Digit.time B a dual (pulse x i) y| ≤ 1 := by sorry

namespace Contraction

def power (R a : ℝ) := exponent (R+1) (a+1) + QueryPulse.expn 1 + countPower

theorem outer_bound (A C R a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x)
    (hu : u < outerCount R a x) :
    |outerTime A C R a x u| ≤ ((domain x:ℕ):ℝ)/dimension x := by sorry

theorem time_bound (A C R B a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x)
    (i : Fin (cells R a x)) : |time A C R B a x i.val| ≤ 1 := by sorry

theorem cells_bound (R a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x) :
    cells R a x ≤ level x ^ power R a := by sorry

end Contraction

def Ready (n m : ℕ) (t : Fin n → ℝ) (Q : Circuit (n*(m+2))) : Prop :=
  n*(m+2) ≤ Q.length ∧ Q.length ≤ n*(2*(m+2)) ∧
  ∃ s : Fin n → ℝ, (∀ i, |s i| ≤ 1 ∧ clock m (s i) = s i ∧
      |s i-t i| ≤ ((2:ℝ)^m)⁻¹) ∧
    run Q (blank n m) = loaded n m s ∧ run (dagger Q) (loaded n m s) = blank n m

theorem Ready.of_prepared {n m : ℕ} {t : Fin n → ℝ} {Q : Circuit (n*(m+2))}
    (hp : Prepared n m t Q) (ht : ∀ i, |t i| ≤ 1) : Ready n m t Q := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Play Before
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The precise uniform clock gate list is run before either physical sort. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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

theorem beforeLeft (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) k l p w b κ τ) := by sorry

theorem beforeRight (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) l k p w b κ τ) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Gate Bridge Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge.Printed
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Raw start local_circuit rowWidth first second first_sparse second_sparse
  Controls control rate)
open PulseSlot (Header)
variable {p m k l K B κ τ M N t T : ℕ}

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (ordinary p l K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by sorry

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (other p k K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by sorry

end FourierSchur.PulseSparseBridge.Printed

end
end

-- Original Alphabet Bank Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From the binary problem size to every signed-time digit

Flat chronological ordering uses the inner G.1 index fastest, then the
outer contraction (where present), then the retained-time bit. No digit
or pulse address is part of the input to this machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model A2TM EffectiveLibraryBits
open SmallEraseTM (parameters Printable)
open GridPrinter (fadd fmul)
open GridPrinter.Request (parse parse_fast)
open Hot.Actual (pair_nat)
open Clock (Aux)
open PaddedPhysical (countPower)
variable {R a : ℝ} {dual : Bool} {x : ℕ}

def row (x h : ℕ) := Nat.pair x h
def off (x : ℕ) := (parse x).2.2.2.2
def L (x : ℕ) := off x+1
def d (x : ℕ) := (parse x).2.2.2.1
def p (A C : ℝ) (x : ℕ) := timePrecision (L x) A C
def digits (A C : ℝ) (x : ℕ) := p A C x + 1 + 2
def stride (R a : ℝ) (dual : Bool) (x : ℕ) :=
  if dual then Contraction.cells R a (row x 0) else count (row x 0)
def cells (A C R a : ℝ) (dual : Bool) (x : ℕ) := digits A C x * stride R a dual x
def ticks (B a : ℝ) (x : ℕ) := slope B a * L x
def width (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  cells A C R a dual x * (ticks B a x+2)

theorem row_level (x h : ℕ) : level (row x h) = L x := by sorry

theorem row_offset (x h : ℕ) : offset (row x h) = off x := by sorry

theorem row_dim (x h : ℕ) : dimension (row x h) = d x := by sorry

theorem row_count (x h : ℕ) : count (row x h) = count (row x 0) := by sorry

theorem row_cells (R a : ℝ) (x h : ℕ) :
    Contraction.cells R a (row x h) = Contraction.cells R a (row x 0) := by sorry

theorem off_fast : Fast off := by sorry

theorem L_fast : Fast L := by sorry

theorem digits_fast (A C : ℝ) : Fast (digits A C) := by sorry

theorem stride_pos (R a : ℝ) (dual : Bool) (x : ℕ) : 0 < stride R a dual x := by sorry

theorem stride_fast (R a : ℝ) (dual : Bool) : Fast (stride R a dual) := by sorry

theorem cells_fast (A C R a : ℝ) (dual : Bool) : Fast (cells A C R a dual) := by sorry

theorem cells_pos (A C R a : ℝ) (dual : Bool) (x : ℕ) : 0 < cells A C R a dual x := by sorry

def digit (R a : ℝ) (dual : Bool) (x i : ℕ) := i / stride R a dual x
def slot (R a : ℝ) (dual : Bool) (x i : ℕ) := i % stride R a dual x
def recode (R a : ℝ) (dual : Bool) (z : ℕ) :=
  Nat.pair (row z.unpair.1 (digit R a dual z.unpair.1 z.unpair.2))
    (slot R a dual z.unpair.1 z.unpair.2)

theorem recode_fast (R a : ℝ) (dual : Bool) : Fast (recode R a dual) := by sorry

def value (A C R B a : ℝ) (dual : Bool) (x i : ℕ) :=
  let z := row x (digit R a dual x i)
  let j := slot R a dual x i
  if dual then Contraction.time A C R B a z j else time A C B a false z j

def data (A C R B a : ℝ) (dual : Bool) (q : Aux) :=
  let z := lifted (recode R a dual) q
  if dual then Contraction.target A C R B a z else target A C B a false z

theorem printable (A C R B a : ℝ) (dual : Bool) : Printable (data A C R B a dual) := by sorry

theorem slot_lt (R a : ℝ) (dual : Bool) (x i : ℕ) :
    slot R a dual x i < stride R a dual x := by sorry

theorem digit_lt (A C : ℝ) (i : Fin (cells A C R a dual x)) :
    digit R a dual x i.val < digits A C x := by sorry

theorem data_at (A C R B a : ℝ) (dual : Bool) (x i : ℕ) :
    data A C R B a dual (⟨off x⟩,Nat.pair x i) = value A C R B a dual x i := by sorry

theorem value_bound (A C R B a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (i : ℕ) : |value A C R B a dual x i| ≤ 1 := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full dense group scan with the clock present through both routing passes. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by sorry

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The tape cells indexed by the actual finite evolution

The lookup uses signed digit, outer generator and chronological G.1 index.
In the swap case there is exactly one outer generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseSlot.Signed (weights)
open PulseGrid (traceLabels traceTimes)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def outer (R a : ℝ) (dual : Bool) (x : ℕ) :=
  if dual then Outer.length (L x) (R+1) (a+1) else 1

theorem stride_eq (R a : ℝ) (dual : Bool) (x : ℕ) :
    stride R a dual x = outer R a dual x * total (L x) := by sorry

theorem block_lt {h t u v : ℕ} (hh : h < t) (hu : u < v) : h*v+u < t*v := by sorry

theorem block_div {u v : ℕ} (h : ℕ) (hu : u < v) : (h*v+u)/v = h := by sorry

theorem slot_valid (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    u.val*total (L x)+i.val < stride R a dual x := by sorry

def address (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    Fin (cells A C R a dual x) :=
  ⟨h.val*stride R a dual x + (u.val*total (L x)+i.val),block_lt h.isLt (slot_valid u i)⟩

theorem unpack (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    digit R a dual x (address h u i).val = h.val ∧
    slot R a dual x (address h u i).val = u.val*total (L x)+i.val := by sorry

def inputTime (h : Fin (digits A C x)) :=
  weights (p A C x) h * ((2^bits (L x) countPower (d x):ℕ):ℝ) / d x

def angle (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :=
  if dual then Outer.time (L x) (R+1) (a+1) (inputTime h) u.val else inputTime h

theorem row_padded (h : Fin (digits A C x)) :
    padded A C (row x h.val) = inputTime h := by sorry

theorem outer_entry (h : Fin (digits A C x)) (u : Fin (outer R a true x)) :
    (sequence (L x) (R+1) (a+1) (inputTime h))[u.val]? =
      some (Outer.label (Outer.switch (L x) u.val),angle h u) := by sorry

theorem inner_entry (h : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (i : Fin (total (L x))) :
    (traceLabels (L x) dual (angle h u) i.val,
      value A C R B a dual x (address h u i).val) =
      (choice (L x) i.val,traceTimes (L x) dual (angle h u)
        (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a+1) a)) i.val) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Original Alphabet Bank Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Total resource bound for packing and erasing all retained-time words -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model SmallEraseTM
open PaddedPhysical (countPower)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def power (R a : ℝ) (dual : Bool) := if dual then Contraction.power R a else countPower
def rate (A C : ℝ) := 2*⌈A+1+(4*C+2)⌉₊
def price (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  ((rate A C+3)*(slope B a+2)) * L x ^ (power R a dual+2)

theorem stride_bound (R a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x) :
    stride R a dual x ≤ L x ^ power R a dual := by sorry

theorem plus_le (x k c : ℕ) : k*L x+c ≤ (k+c)*L x := by sorry

theorem width_bound (A C R B a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x) :
    width A C R B a dual x ≤ price A C R B a dual x := by sorry

theorem length_bound {Q : Circuit (width A C R B a dual x)}
    (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (hq : Q.length ≤ cells A C R a dual x * (2*(ticks B a x+2))) :
    Q.length + (dagger Q).length ≤ 4*price A C R B a dual x := by sorry

theorem generated (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width A C R B a dual x),
    Generation.Uniform parameters (width A C R B a dual) Q ∧
    Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (Q x)) ∧
    ∀ x, 240 ≤ L x → 1 ≤ d x →
      (Q x).length + (dagger (Q x)).length ≤ 4*price A C R B a dual x ∧
      Ready (cells A C R a dual x) (ticks B a x)
        (fun i => value A C R B a dual x i.val) (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The grid acts on the ideal real-time trajectory in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All signed-time inputs of the physical tensor evolution

One machine prints a gate list from the five binary fields k,l,K,D,L-1.
The quantitative conclusion simultaneously matches every local tensor,
including the two sign-bit occurrences and the nested contraction loops. -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open Model SmallEraseTM HaarDynamics HaarPulse PulseCoordinate PulseCompact
open PaddedPhysical (repetitions countPower)
open PulseGrid (traceTimes traceLabels)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def targetTime (B a' : ℝ) (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :=
  traceTimes (L x) dual (angle h u)
    (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a'+1) a'))

def Reads (A C R B a : ℝ) (dual : Bool) (x : ℕ)
    (s : Fin (cells A C R a dual x) → ℝ) : Prop :=
  ∀ (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))),
    let z := s (address h u i)
    let t := targetTime B a h u i.val
    |z| ≤ 1 ∧ clock (ticks B a x) z = z ∧ |z-t| ≤ ((2:ℝ)^ticks B a x)⁻¹ ∧
    traceLabels (L x) dual (angle h u) i.val = choice (L x) i.val ∧
    ∀ (g r b n q : ℕ) (op : PulseChoice → Pulse g r) (j : Fin g) (v : Point g r),
      let P := op (choice (L x) i.val)
      n ≤ b^2 → v ∉ bad P (q/2) → ∀ w : V n (2*r),
        ‖applyTensor n P j (clock (ticks B a x) z) v w - applyTensor n P j t v w‖ ≤
          ‖w‖ * ((b:ℝ)^2 * (((2:ℝ)^ticks B a x)⁻¹ * (q/2)))

theorem reads {s : Fin (cells A C R a dual x) → ℝ}
    (hs : ∀ i, |s i| ≤ 1 ∧ clock (ticks B a x) (s i) = s i ∧
      |s i-value A C R B a dual x i.val| ≤ ((2:ℝ)^ticks B a x)⁻¹) :
    Reads A C R B a dual x s := by sorry

def Runs (A C R B a : ℝ) (dual : Bool) (x : ℕ) (Q : Circuit (width A C R B a dual x)) : Prop :=
  let n := cells A C R a dual x
  let m := ticks B a x
  Q.length + (dagger Q).length ≤ 4*price A C R B a dual x ∧
  ∃ s, Reads A C R B a dual x s ∧ run Q (blank n m) = loaded n m s ∧
      run (dagger Q) (loaded n m s) = blank n m

theorem algorithm (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width A C R B a dual x),
    Generation.Uniform parameters (width A C R B a dual) Q ∧
    Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (Q x)) ∧
    ∀ x, 240 ≤ L x → 1 ≤ d x → Runs A C R B a dual x (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The prefix uses the true durations of earlier pulses and the printed clock of this one. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

theorem table_run (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (sample t : ℝ) :
    let op := chosen r (chosen_count hg) dual y
    let T := guardedBlock k l op b t
    let E := fun j as v => PulseCompact.Program.groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample t (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b t x)
      E g (routingPrice K k l L c D b κ τ U.length) := by sorry

theorem table_prefix (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (sample s : ℝ) :
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ routingPrice K k l L c D b κ τ U.length ∧
      ∀ (_ : PulseCompact.Program.Resolution τ sample s) {A C : ℝ}, PulseCompact.Program.achieved.{u} hg hr hrb hb hw U A C →
      ∀ {I : Type u} {h : ℕ} (dist : Haar.Design (g*r)) (x : I → States k l g r)
        (p : ℕ → PulseChoice) (t : ℕ → ℝ),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      (∀ i < h, |t i| ≤ duration L c) →
      let op := chosen r (chosen_count hg) dual
      let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
      let f := inBasisCells κ k l (op y)
      let R := groupedPulse k l (op y) b s
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Attaching the printed pulse tape to an arbitrary physical data vector

The joint state occupies ordinary contiguous wires. All ancillary bits,
including the entire tape, are initially clean. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Model Control
open NandCompiler (ket zeros)
open Retained (front)
open PulseAddress.Bank (blank loaded)
variable {n w m r p : ℕ}

def attach (v : Space n) (u : Space w) : Space (n+w) :=
  (split (front n w)).symm (WithLp.toLp 2 (fun b => v b • u))

theorem attach_at (v : Space n) (u : Space w) (b : Bits n) :
    split (front n w) (attach v u) b = v b • u := by sorry

theorem clean_at (v : Space n) (w : ℕ) (b : Bits n) :
    split (front n w) (clean n w v) b = v b • ket (zeros w) := by sorry

theorem run_load (v : Space n) (Q : Circuit w) {u : Space w}
    (hu : run Q (ket (zeros w)) = u) :
    run (place (front n w) Q) (ReachPad (Nat.le_add_right n w) v) = attach v u := by sorry

theorem clean_blank (r m : ℕ) : blank r m = ket (zeros (r*(m+2))) := by sorry

def together (p : ℕ) (F : Circuit n) (Q : Circuit w) : Circuit (p+(n+w)) :=
  place (front p (n+w)) (PulseGrid.extendCircuit (Nat.le_add_right n w) F) ++
    place (front p (n+w)) (place (front n w) Q)

theorem cost (p : ℕ) (F : Circuit n) (Q : Circuit w) :
    (together p F Q).length = F.length + Q.length := by sorry

theorem act (p : ℕ) (F : Circuit n) (Q : Circuit w) (v y : Space n) (u : Space w)
    (hf : run F v = y) (hu : run Q (ket (zeros w)) = u) :
    let E := front p (n+w)
    let a := ReachPad (Nat.le_add_right n w) v
    ∀ t, (∀ ψ, split E ψ t = a → split E (run (together p F Q) ψ) t = attach y u) ∧
      (∀ ψ, split E ψ t = attach y u → split E (run (dagger (together p F Q)) ψ) t = a) := by sorry

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Pulse Slot Play Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological dense product for clocks decoded from actual gate lists. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open DigitalPulse HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

theorem dense_track [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (haL : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) (2*clockDepth a A L c) τ ≤ N) (U : Circuit N)
    (hU : PulseCompact.Program.achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (hh : h ≤ cap L c)
    (ht : ∀ i < h, |t i| ≤ duration L c) (sample : ℕ → ℝ)
    (hc : ∀ i < h, PulseCompact.Program.Resolution τ (sample i) (t i)) :
    let κ := 2*clockDepth a A L c
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      (V.length:ℝ) ≤ h*(perPulse K k l g r L c D κ τ U.length:ℝ) ∧
      ∀ {I : Type u} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z))
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Select State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent reading beside the design seed and the two physical words -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control
open NandCompiler (left right separate ket join join_left join_right zeros expand clean_ket)
open ShuffleLift (slot slot_ket slot_block)
open Retained (front)
open GridTensorCore (read read_at)
open PulseCompact (clockWord)
variable {p m n τ r : ℕ}

def control (m : ℕ) (j : Fin n → Fin p) (i : Fin n) := left p (m+n) (j i)
def source (p m n : ℕ) (i : Fin n) := right p (m+n) (right m n i)
theorem distinct (m : ℕ) (j : Fin n → Fin p) (i : Fin n) :
    control m j i ≠ source p m n i := by sorry

def select (m : ℕ) (hn : 1 ≤ n) (j : Fin n → Fin p) :=
  program hn (distinct m j)
def enabled (j : Fin n → Fin p) (t : Bits p) (w : Bits n) : Bits n :=
  fun i => t (j i) && w i

def prepared (t : Bits p) (w : Bits n) (v : Space m) :=
  slot (front p (m+n)) t (slot (flat m n) w v)
def active (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (v : Space m) :=
  slot (flat (p+(m+n)) n) (enabled j t w) (prepared t w v)

theorem prepared_ket (t : Bits p) (w : Bits n) (b : Bits m) :
    prepared t w (ket b) = ket (join t (join b w)) := by sorry

theorem select_ket (hn : 1 ≤ n) (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (b : Bits m) :
    run (select m hn j) (clean _ n (prepared t w (ket b))) =
      active j t w (ket b) := by sorry

theorem select_run (hn : 1 ≤ n) (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (v : Space m) :
    run (select m hn j) (clean _ n (prepared t w v)) = active j t w v := by sorry

theorem attach_ket (w : Bits n) (v : Space m) :
    Tape.attach v (ket w) = slot (flat m n) w v := by sorry

def words (τ : ℕ) (s : Fin r → ℝ) : Bits (r*(τ+2)) :=
  (read (Hot.rows r (τ+2))).symm (fun i => BitCircuit.code (clockWord τ (s i)))

theorem read_words (s : Fin r → ℝ) (i : Fin r) (b : Fin (τ+2)) :
    words τ s (Hot.rows r (τ+2) ⟨i,b⟩) = BitCircuit.code (clockWord τ (s i)) b := by sorry

theorem loaded_ket (τ : ℕ) (s : Fin r → ℝ) :
    PulseAddress.Bank.loaded r τ s = ket (words τ s) := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Tape Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reusing the binary size fields of the retained signed query

The clock accuracy is strengthened once, by a constant depending only on
the fixed target exponents. The grouping bound is the total number of
letters in the two physical words. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters key parse parse_fast parse_key)
open PulseAddress (accuracy accuracy_large slope)
open PulseAddress.Bank
open TMPlaceCore (cat fast_unsigned)
open Retained
open PaddedPhysical (countPower)
variable {k l L d j : ℕ} {A C a : ℝ} {dual : Bool}

def request (x : Input) := key (x.1,x.2.1,x.1+x.2.1,x.2.2.2.1,x.2.2.1-1)
def inner (A : ℝ) := A+1+3
def outer (A a : ℝ) := PulseAddress.accuracy (inner A) a-3
def tapeWidth (A C a : ℝ) (dual : Bool) := All.width A C (outer A a) (inner A) a dual
def work (A C a : ℝ) (dual : Bool) (x : Input) := tapeWidth A C a dual (request x)
def price (A C a : ℝ) (dual : Bool) (x : Input) :=
  All.price A C (outer A a) (inner A) a dual (request x)

theorem accurate (A a : ℝ) :
    A+1 ≤ outer A a ∧ outer A a+1+1+1 = PulseAddress.accuracy (inner A) a := by sorry

theorem level (hL : 1 ≤ L) : All.L (request (k,l,L,d,j)) = L := by sorry

theorem dimension (k l L d j : ℕ) : All.d (request (k,l,L,d,j)) = d := by sorry

theorem sync (A C : ℝ) (hL : 1 ≤ L) :
    All.p A C (request (k,l,L,d,j)) = Timed.precision A C (k,l,L,d,j) := by sorry

theorem request_fast : Fast request := by sorry

theorem size_fast (A C a : ℝ) (dual : Bool) : Fast (tapeWidth A C a dual) := by sorry

theorem work_fast (A C a : ℝ) (dual : Bool) : Fast (work A C a dual) := by sorry

abbrev Loader (A C a : ℝ) (dual : Bool) := ∀ x, Circuit (work A C a dual x)
def Runs (A C a : ℝ) (dual : Bool) (x : Input) (Q : Circuit (work A C a dual x)) :=
  All.Runs A C (outer A a) (inner A) a dual (request x) Q

theorem loaded (A C a : ℝ) (dual : Bool) :
    ∃ Q : Loader A C a dual,
      Generation.Uniform parameters _ Q ∧
      ∀ x : Input, 240 ≤ x.2.2.1 → 1 ≤ x.2.2.2.1 → Runs A C a dual x (Q x) := by sorry

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Original Alphabet Tape Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated preparation and reset with the local evolution tape

A single reversible physical program loads the design seed, acts on the two
words and sets every clock. Its inverse restores the entire workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Model Control Retained
open GridPrinter.Request (Input parameters)
open PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (bits cut cut_pos)
variable {k l L d j : ℕ} {A C a : ℝ} {dual flip : Bool}

def width (A C a : ℝ) (dual : Bool) (x : Input) :=
  Timed.clock A C x + (Opening.width a x + work A C a dual x)

def gates (A C a : ℝ) (dual flip : Bool) (Q : Loader A C a dual) (x : Input) :
    Circuit (width A C a dual x) :=
  together (Timed.clock A C x) (RawShuffle.program a dual flip x) (Q x)

theorem uniform (flip : Bool) {Q : Loader A C a dual}
    (hQ : Generation.Uniform parameters _ Q) :
    Generation.Uniform parameters _ (gates A C a dual flip Q) := by sorry

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  2*((if flip then parityCost x.1 (Opening.b x) else 0) +
    VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a) + 4*price A C a dual x

theorem cost_total (flip : Bool) (x : Input) (hl : 240 ≤ x.2.2.1) (Q : Loader A C a dual)
    (he : Runs A C a dual x (Q x)) :
    (gates A C a dual flip Q x).length + (dagger (gates A C a dual flip Q x)).length ≤
      budget A C a dual flip x := by sorry

def index (A C a : ℝ) (dual : Bool) (x : Input) :=
  All.cells A C (outer A a) a dual (request x)
def depth (A a : ℝ) (x : Input) := All.ticks (inner A) a (request x)

def Endpoint (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (width A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  let E := front (Timed.clock A C x) (Timed.registers a (work A C a dual) x)
  let hw := Timed.wireRoom e hj a (work A C a dual) k l
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (index A C a dual x) → ℝ,
    All.Reads A C (outer A a) (inner A) a dual (request x) s ∧
    ∀ (v : State k l j d) t,
      let start := ReachPad hw (Timed.initial v)
      let y := attach (Timed.encoded e hL hj a dual flip v)
        (PulseAddress.Bank.loaded _ (depth A a x) s)
      (∀ ψ, split E ψ t = start → split E (run V ψ) t = y) ∧
      (∀ ψ, split E ψ t = y → split E (run (dagger V) ψ) t = start)

theorem endpoint (flip : Bool) (Q : Loader A C a dual) (hL : 240 ≤ L) (hj : j ≤ d)
    (he : Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    Endpoint A C a dual flip k l hL hj (gates A C a dual flip Q (k,l,L,d,j)) := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (width A C a dual x),
      Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Endpoint A C a dual flip k l hL hj (V (k,l,L,d,j)) := by sorry

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Original Alphabet Select Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the two physical control addresses from binary problem sizes

An addressed word uses the signed parameter digit, repeated for every
outer and inner pulse and for all bits of its local fixed-point clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parse parse_fast parameters key parse_key change_width)
open PulseAddress (fdiv)
open PulseAddress.Bank
open Retained
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)

def pin (p i : ℕ) : Fin (2*p+4) :=
  if h : i < p+1 then ⟨i,by omega⟩ else Fin.last (2*p+3)

theorem pin_eq (p : ℕ) (i : Fin (p+1+2)) :
    pin p i.val = PulseSlot.Signed.addresses p i := by sorry

theorem pin_fast {p i : ℕ → ℕ} (hp : Fast p) (hi : Fast i) :
    Fast (fun z => (pin (p z) (i z)).val) := by sorry

def retained (A C a : ℝ) (dual : Bool) (x : Input) (i : Fin (Tape.work A C a dual x)) :
    Fin (Timed.clock A C x) :=
  pin (Timed.precision A C x)
    (All.digit (Tape.outer A a) a dual (Tape.request x) (i.val/(Tape.depth A a x+2)))

theorem work_pos (A C a : ℝ) (dual : Bool) (x : Input) : 1 ≤ Tape.work A C a dual x := by sorry

theorem width_fast (A C a : ℝ) (dual : Bool) : Fast (Tape.width A C a dual) := by sorry

theorem depth_fast (A a : ℝ) : Fast (Tape.depth A a) := by sorry

def width (A C a : ℝ) (dual : Bool) (x : Input) :=
  Tape.width A C a dual x + Tape.work A C a dual x

def gates (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (width A C a dual x) :=
  select (Opening.width a x) (work_pos A C a dual x) (retained A C a dual x)

theorem hs (A C a : ℝ) (dual : Bool) (z : ℕ) : 1 ≤ Tape.work A C a dual (parse z) := by sorry

def c (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  control (Opening.width a (parse z)) (retained A C a dual (parse z))
def r (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  source (Timed.clock A C (parse z)) (Opening.width a (parse z)) (Tape.work A C a dual (parse z))

theorem control_at {m n p : ℕ} (j : Fin n → Fin p) (i : Fin n) :
    (control m j i).val = (j i).val := by sorry

theorem fast_c (A C a : ℝ) (dual : Bool) :
    Fast (addr (hs A C a dual) (c A C a dual)) := by sorry

theorem fast_r (A C a : ℝ) (dual : Bool) :
    Fast (addr (hs A C a dual) (r A C a dual)) := by sorry

theorem parse_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform SmallEraseTM.parameters (fun z => width A C a dual (parse z))
      (fun z => gates A C a dual (parse z)) := by sorry

theorem gates_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width A C a dual) (gates A C a dual) := by sorry

theorem gates_length (A C a : ℝ) (dual : Bool) (x : Input) :
    (gates A C a dual x).length = Tape.work A C a dual x * 5 := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Pulse Slot Gate Rotate Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls localCost)
open PulseSlot (Header header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ U.length V.length) := by sorry

end FourierSchur.PulseSparseRotate.Printed

end
end

-- Original Alphabet Select Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Each disabled pulse receives the signed zero word

The positive digits and both occurrences of the sign are read from
their physical addresses. The inactive local times have zero error. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseCompact (clockWord clock)
open GridTensorCore (read read_at)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def take (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) (i : Fin (Tape.index A C a dual x)) :=
  if t (pin (Timed.precision A C x)
    (All.digit (Tape.outer A a) a dual (Tape.request x) i.val)) then s i else 0

theorem bit_zero (τ : ℕ) (b : Fin (τ+2)) :
    BitCircuit.code (clockWord τ 0) b = false := by sorry

theorem rows_div {n w : ℕ} (i : Fin n) (b : Fin w) :
    (Hot.rows n w ⟨i,b⟩).val / w = i.val := by sorry

theorem enabled_words (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :
    enabled (retained A C a dual x) t (words (Tape.depth A a x) s) =
      words (Tape.depth A a x) (take A C a dual x t s) := by sorry

theorem taken (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ)
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    take A C a dual x t s (All.address h u i) =
      if t (pin (Timed.precision A C x) h.val) then s (All.address h u i) else 0 := by sorry

theorem sync_pin (A C : ℝ) {k l L d j : ℕ} (hL : 1 ≤ L)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j)))) :
    ∃ i : Fin (Timed.precision A C (k,l,L,d,j)+1+2), i.val = h.val ∧
      pin (Timed.precision A C (k,l,L,d,j)) h.val =
        PulseSlot.Signed.addresses (Timed.precision A C (k,l,L,d,j)) i := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single generated forward and reverse loader for the signed query

The original clean work space is extended by exactly one extra time tape.
Each controlled read uses a five-gate Toffoli decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run)
open NandCompiler (ket zeros)
open PulseAddress.Bank
variable {A C a : ℝ} {dual flip : Bool} {n p m : ℕ}

theorem together_slot (F : Circuit m) (Q : Circuit n) (t : Bits p) (v y : Space m) (u : Space n)
    (hf : run F v = y) (hu : run Q (ket (zeros n)) = u) :
    run (Tape.together p F Q) (slot (front p (m+n)) t (ReachPad (Nat.le_add_right m n) v)) =
      slot (front p (m+n)) t (Tape.attach y u) := by sorry

def load (A C a : ℝ) (dual flip : Bool) (Q : Tape.Loader A C a dual) (x : Input) :
    Circuit (width A C a dual x) :=
  List.append (α:=Gate (width A C a dual x))
    (Timed.extend (Tape.work A C a dual) (Tape.gates A C a dual flip Q) x) (gates A C a dual x)

theorem load_uniform (flip : Bool) {Q : Tape.Loader A C a dual}
    (hQ : Generation.Uniform parameters _ Q) :
    Generation.Uniform parameters _ (load A C a dual flip Q) := by sorry

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  Tape.budget A C a dual flip x + 10*Tape.work A C a dual x

theorem cost (flip : Bool) (x : Input) (hl : 240 ≤ x.2.2.1) (Q : Tape.Loader A C a dual)
    (he : Tape.Runs A C a dual x (Q x)) :
    (load A C a dual flip Q x).length + (dagger (load A C a dual flip Q x)).length ≤
      budget A C a dual flip x := by sorry

def result (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) (y : Space (Opening.width a x)) :=
  slot (flat (Tape.width A C a dual x) (Tape.work A C a dual x))
    (words (Tape.depth A a x) (take A C a dual x t s))
    (prepared t (words (Tape.depth A a x) s) y)

theorem load_run (Q : Tape.Loader A C a dual) (x : Input)
    (v y : Space (Opening.width a x)) (s : Fin (Tape.index A C a dual x) → ℝ)
    (hv : run (RawShuffle.program a dual flip x) v = y)
    (hs : run (Q x) (blank (Tape.index A C a dual x) (Tape.depth A a x)) =
      loaded (Tape.index A C a dual x) (Tape.depth A a x) s)
    (t : Bits (Timed.clock A C x)) :
    let n := Tape.work A C a dual x
    let m := Opening.width a x
    let F := front (Timed.clock A C x) (m+n)
    run (load A C a dual flip Q x) (clean _ n (slot F t (ReachPad (Nat.le_add_right m n) v))) =
      result A C a dual x t s y := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selected local clocks drive the physical tensor

The inactive branch is compared directly to the zero-duration operation.
The same estimates as for an active branch hold uniformly in the time bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open Model HaarDynamics HaarPulse PulseCoordinate PulseCompact Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {A C a : ℝ} {dual : Bool} {x : Input}

def Controls (A C a : ℝ) (dual : Bool) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ) : Prop :=
  ∀ (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))),
    let z := take A C a dual x t s (All.address h u i)
    let τ := Tape.depth A a x
    let v := if t (pin (Timed.precision A C x) h.val)
      then All.targetTime (Tape.inner A) a h u i.val else 0
    |z| ≤ 1 ∧ clock τ z = z ∧ |z-v| ≤ ((2:ℝ)^τ)⁻¹ ∧
    ∀ (g r b n q : ℕ) (op : PulseChoice → Pulse g r) (j : Fin g) (y : Point g r),
      let P := op (PulseGrid.traceLabels (All.L (Tape.request x)) dual (All.angle h u) i.val)
      n ≤ b^2 → y ∉ bad P (q/2) → ∀ w : V n (2*r),
        ‖applyTensor n P j (clock τ z) y w - applyTensor n P j v y w‖ ≤
          ‖w‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)))

theorem zero_clock (τ : ℕ) : clock τ 0 = 0 := by sorry

theorem controls {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : All.Reads A C (Tape.outer A a) (Tape.inner A) a dual (Tape.request x) s) :
    Controls A C a dual x s := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual physical controls for every signed-time digit of the original words

The printer is independent of the time, amplitude vector, represented
state and reference system. It receives just k,l,L,D,j and precision.
The gate count includes both directions of every auxiliary computation. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot)
open PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
variable {k l L d j : ℕ} {A C a : ℝ} {dual flip : Bool}

def start (A C a : ℝ) (dual : Bool) (hj : j ≤ d)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :
    Space (width A C a dual (k,l,L,d,j)) :=
  let x := (k,l,L,d,j)
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  let E := front (Timed.clock A C x) (Opening.width a x + Tape.work A C a dual x)
  let hw := RawShuffle.room k l e (hj.trans (RawShuffle.space_ready e))
    (Nat.le_add_right _ (Opening.seed a x))
  let init := ReachPad (Nat.le_add_right (Opening.width a x) (Tape.work A C a dual x))
    (ReachPad hw (Timed.initial v))
  clean _ (Tape.work A C a dual x) (slot E t init)

def output (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :
    Space (width A C a dual (k,l,L,d,j)) :=
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  result A C a dual (k,l,L,d,j) t s (Timed.encoded e hL hj a dual flip v)

theorem single (Q : Tape.Loader A C a dual) (hL : 240 ≤ L) (hj : j ≤ d) (flip : Bool)
    (he : Tape.Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    let x := (k,l,L,d,j)
    ∃ s : Fin (Tape.index A C a dual x) → ℝ, Controls A C a dual x s ∧
    ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
      run (load A C a dual flip Q x) (start A C a dual hj t v) =
        output A C a dual flip hL hj s t v := by sorry

def Implements (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (width A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Controls A C a dual x s ∧
  ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
    (v : I → State k l j d) (μ : I → ℂ),
    let ψ := ∑ i, μ i • start A C a dual hj (t i) (v i)
    let φ := ∑ i, μ i • output A C a dual flip hL hj s (t i) (v i)
    run V ψ = φ ∧ run (dagger V) φ = ψ

theorem linear {n : ℕ} {I : Type} [Fintype I] (V : Circuit n) (f g : I → Space n)
    (μ : I → ℂ) (h : ∀ i, run V (f i) = g i) :
    run V (∑ i, μ i • f i) = ∑ i, μ i • g i ∧
    run (dagger V) (∑ i, μ i • g i) = ∑ i, μ i • f i := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (width A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Commands
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The static physical commands of the original-alphabet evolution

Each pulse has six Boolean wires. Four go to the digital Header, one
specifies the grid basis, and one requests the outer parity conjugation.
The last bit is always zero on the swap path. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (bitNot)
open PulseAddress
open Clock (circuit digit rows)
open HaarDynamics (PulseChoice)
open NandCompiler (ket zeros)
variable {n : ℕ}

theorem digit_eq (i : Fin n) (b : Bool) : digit i b = [bitNot i] ++ Field.write i (!b) := by sorry

theorem digit_uniform (i : Fin n) {b : ℕ → Bool} (hb : Fast b) :
    Generation.Uniform parameters (fun _ => n) (fun z => digit i (b z)) := by sorry

theorem rows_uniform {v : ℕ → Bits n} (hv : ∀ i, Fast (fun z => v z i))
    (l : List (Fin n)) (hl : l ≠ []) :
    Generation.Uniform parameters (fun _ => n) (fun z => rows (v z) l) := by sorry

def flags (dual : Bool) (q : PulseChoice) (parity : Bool) : Bits 6 :=
  ![q.1,dual,q.2.1,q.2.2.2,q.2.2.1,parity]

theorem flags_fast (dual : Bool) {q : ℕ → PulseChoice} {parity : ℕ → Bool}
    (hq : Fast q) (hp : Fast parity) (i : Fin 6) :
    Fast (fun z => flags dual (q z) (parity z) i) := by sorry

theorem flags_uniform (dual : Bool) {q : ℕ → PulseChoice} {parity : ℕ → Bool}
    (hq : Fast q) (hp : Fast parity) :
    Generation.Uniform parameters (fun _ => 6)
      (fun z => circuit (flags dual (q z) (parity z))) := by sorry

def header {τ : ℕ} (f : Bits 6) (v : BitVec (τ+2)) : PulseSlot.Header τ :=
  (f 0,f 1,f 2,f 3,v)

theorem signal {τ : ℕ} (dual : Bool) (q : PulseChoice) (parity : Bool) (v : BitVec (τ+2)) :
    header (flags dual q parity) v = PulseSlot.header dual q v ∧
    flags dual q parity 4 = q.2.2.1 ∧ flags dual q parity 5 = parity := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Original Alphabet Commands Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One generated Boolean command array for every nested pulse -/
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 980000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model EffectiveLibraryBits PulseAddress
open SmallEraseTM (parameters)
open GridTensorCore (read state)
open NandCompiler (ket zeros)
open HaarDynamics (PulseChoice)
open PulseAddress.Bank
variable {A C R a : ℝ} {dual : Bool} {x : ℕ}

def mode (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  choice (All.L x) (All.slot R a dual x i % total (All.L x))

def switch (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  if dual then Outer.switch (All.L x) (All.slot R a dual x i / total (All.L x)) else false

def entry (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  flags dual (mode R a dual x i) (switch R a dual x i)

theorem exact_entry (h : Fin (All.digits A C x)) (u : Fin (All.outer R a dual x))
    (i : Fin (total (All.L x))) :
    entry R a dual x (All.address h u i).val =
      flags dual (PulseGrid.traceLabels (All.L x) dual (All.angle h u) i.val)
        (if dual then Outer.switch (All.L x) u.val else false) := by sorry

theorem slot_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => All.slot R a dual z.unpair.1 z.unpair.2) := by sorry

theorem mode_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => mode R a dual z.unpair.1 z.unpair.2) := by sorry

theorem switch_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => switch R a dual z.unpair.1 z.unpair.2) := by sorry

def width (A C R a : ℝ) (dual : Bool) (x : ℕ) := All.cells A C R a dual x * 6
def gates (A C R a : ℝ) (dual : Bool) :=
  Bank.circuit (All.cells A C R a dual)
    (W:=fun _ => 6) (fun x i => Clock.circuit (entry R a dual x i))

theorem uniform (A C R a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width A C R a dual) (gates A C R a dual) := by sorry

theorem cost (A C R a : ℝ) (dual : Bool) (x : ℕ) :
    (gates A C R a dual x).length ≤ All.cells A C R a dual x * 12 := by sorry

def contents (A C R a : ℝ) (dual : Bool) (x : ℕ) : Bits (width A C R a dual x) :=
  (read (Hot.rows (All.cells A C R a dual x) 6)).symm
    (fun i => entry R a dual x i.val)

theorem read_at (A C R a : ℝ) (dual : Bool) (x : ℕ) (i : Fin (All.cells A C R a dual x)) :
    read (Hot.rows (All.cells A C R a dual x) 6) (contents A C R a dual x) i =
      entry R a dual x i.val := by sorry

theorem ket_miss {n : ℕ} {x y : Bits n} (h : y ≠ x) : ket x y = 0 := by sorry

theorem run_gates (A C R a : ℝ) (dual : Bool) (x : ℕ) :
    run (gates A C R a dual x) (ket (zeros (width A C R a dual x))) =
      ket (contents A C R a dual x) := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Original Alphabet Commands TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint uniform generation of the amplitudes, signed clocks and commands -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Model.Generation Control Retained EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parse key parse_fast parse_key parameters)
open PulseAddress.Bank
open TMPlaceCore (fast_unsigned cat)
open NandCompiler (ket zeros)
open ShuffleLift (slot)
variable {A C a : ℝ} {dual : Bool}

def extra (A C a : ℝ) (dual : Bool) (x : Input) := Tape.index A C a dual x * 6
def size (A C a : ℝ) (dual : Bool) (x : Input) :=
  Select.width A C a dual x + extra A C a dual x
def stage (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (extra A C a dual x) :=
  gates A C (Tape.outer A a) a dual (Tape.request x)
def staticBits (A C a : ℝ) (dual : Bool) (x : Input) : Bits (extra A C a dual x) :=
  contents A C (Tape.outer A a) a dual (Tape.request x)

theorem extra_fast (A C a : ℝ) (dual : Bool) : Fast (extra A C a dual) := by sorry

theorem dynamic_fast (A C a : ℝ) (dual : Bool) : Fast (Select.width A C a dual) := by sorry

theorem stage_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (stage A C a dual) := by sorry

def combine (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input) :
    Circuit (size A C a dual x) :=
  Timed.extend (extra A C a dual) V x ++
    Timed.beside (Select.width A C a dual) (stage A C a dual) x

theorem combined_uniform {V : ∀ x, Circuit (Select.width A C a dual x)}
    (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (combine A C a dual V) := by sorry

theorem combined_cost (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input) :
    (combine A C a dual V x).length ≤ (V x).length + Tape.index A C a dual x*12 := by sorry

def endState (A C a : ℝ) (dual : Bool) (x : Input) :=
  slot (flat (Select.width A C a dual x) (extra A C a dual x)) (staticBits A C a dual x)

theorem combined_run (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input)
    {v w : Space (Select.width A C a dual x)} (h : run (V x) v = w) :
    run (combine A C a dual V x) (clean _ (extra A C a dual x) v) =
      endState A C a dual x w := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Pulse Slot Gate Sample Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (finish rowWidth)
open HaarDynamics (PulseChoice)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

theorem circuit (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l (2*u)),
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt (t+1) * (‖vacuum (2*u) v - x 0‖ + ∑ i ∈ range t,
            digitalError K f g U V P dual (y i) (s i)
              (words (wordGate p k l (y i)) (x i)) (words (wordGate p k l (y i)) (x (i+1)))) +
            ‖vacuum (2*u) w - x t‖ := by sorry

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

universe ι

theorem assemble (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) (hu : 0 < u) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} {d : ℕ} (v w : I → Fin d → DataState p k l)
        (x z : ℕ → I → Fin d → W k l (2^p) 1)
        (a b : ℝ) (α δ γ β : ℕ → ℝ),
        CoherentBound (fun i q => vacuum (2*u) (v i q) - sample P k l p false (x 0 i q)) a →
        CoherentBound (fun i q => vacuum (2*u) (w i q) - sample P k l p false (x t i q)) b →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x j i q)) (α j)) →
        (∀ j < t, CoherentBound (fun i q => comparison p K f g U V dual (y j) (s j)
          (x j i q) (z j i q)) (δ j)) →
        (∀ j < t, CoherentBound (fun i q => wave (2*u) p k l (y j) (z j i q) -
          wave (2*u) p k l (y j) (x (j+1) i q)) (γ j)) →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x (j+1) i q)) (β j)) →
        CoherentBound (fun i q => defect C e (raw (v i q)) (raw (w i q)))
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by sorry

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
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

theorem trace (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (hu : u = clockDepth a A L c)
    (hT : T = L^(degree c)) (hh : t ≤ cap L c)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (ht : ∀ i < t, |time i| ≤ duration L c)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x w : I → States k l (2^p) 1)
        (δ : ℕ → ℝ) (η : ℝ),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
        HasSum (fun i => ‖x i‖^2) 1 → HasSum (fun i => ‖w i‖^2) 1 →
        (∀ j < t, ReferenceError p K L c f g U V dual y time s dist x j (δ j)) →
        CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false
          (atStep dual dist x y time t i z) -
          samplePrepared (2*u) k l (2^p) 1 false dual dist (w i) z) η →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by sorry

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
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

theorem once (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Sparse Sample Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Price of a stable row, including both copies of the read-only controls -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

def rowPrice (K k t b u q : ℕ) (P : ℝ) :=
  fullPrice K (2^widthN (k+t*K)) 2 1 b (2*u) u + ⌈entry K 1 b q u P⌉₊ +
    2*width (Signals 1 (2*u) u)

def rowAllowance {X : Type} [CommSemiring X] (r : X) :=
  r*(100000*shiftAllowance r) + r*entryAllowance r + 2*(r+6+4*r)

theorem count_clog (hs : K < 2^p) (b : ℕ) :
    Nat.clog 2 (K+b^2+1) ≤ 1+p+b^2 := by sorry

theorem row_bound (hs : K < 2^p) (hk : k ≤ K) (hb : 0 < b)
    (hR : 1+p+t+b^2 ≤ R) (hu : 2*u ≤ R) (q : ℕ) (P : ℝ) :
    rowPrice K k t b u q P ≤ rowAllowance R + (22*q)*⌈P⌉₊ := by sorry

def gaussianAllowance {X : Type} [CommSemiring X] (r : X) :=
  8*(3*1500^8*(r+3)^9) + 4*(r^2+3*r+2)

theorem gaussian_bound (hu : 2*u ≤ R) : localCost u ≤ gaussianAllowance R := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Gate Sample Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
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

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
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
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2))
    (href : ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    finiteTrajectory.{ι} hg hr k l A C
      (repetitions L (A+1) a * (K*allPrice p K t T u τ U.length V.length)) dual y := by sorry

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Sparse Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit charge for the two protected sparse ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute
open PulseSparseSample (rowPrice allPrice)
open scoped Classical
variable {K k t u b N q : ℕ} {P : ℝ}

theorem sparse_price_mono (p K t T u τ : ℕ) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    allPrice p K t T u τ a b ≤ allPrice p K t T u τ c d := by sorry

theorem sparse_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) u ≤ N) (U : Circuit N)
    (hU : (U.length:ℝ) ≤ entry K 1 b q u P) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) u ≤ M, ∃ V : Circuit M,
      V.length ≤ PulseSparseSample.rowPrice K k t b u q P ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factoring all layout and Gaussian costs from the controlled matrix calls -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

def slotsAllowance {X : Type} [CommSemiring X] (r : X) := 1+4*(2+r)*r^2

def sortAllowance {X : Type} [CommSemiring X] (r : X) :=
  600000*(slotsAllowance r * (r+2+2*(1+r+slotsAllowance r)) * (1+r+slotsAllowance r)^2) +
    802000*(r+1)*((r+1+4*r+(1+r+r)) * (1+r+r)^2)

def wiresAllowance {X : Type} [CommSemiring X] (r : X) :=
  (r*(r+1) + (r+(1+r+r+1))) + r*(1+r+r+r)

def routeAllowance {X : Type} [CommSemiring X] (r : X) :=
  sortAllowance r + 3*(2*(r+8+(r+1)+wiresAllowance r) + r*(2*(r+2+4*r)+r+6))

def setupAllowance {X : Type} [CommSemiring X] (r : X) :=
  192*4 + 3*(r+7 + 2*(r*(r+1+4*r)+((r+1)+(r+1))))

def endAllowance {X : Type} [CommSemiring X] (r : X) :=
  192*2 + 3*(2*((r+1)+(r+1)) + r*(r+1+4*r))

def sparseGates {X : Type} [CommSemiring X] (r : X) :=
  2*endAllowance r + r*(2*(r+1) +
    (2*setupAllowance r +
      (2*routeAllowance r + r*(22*(2*gaussianAllowance r + rowAllowance r)))))

def sparseCalls {X : Type} [CommSemiring X] (r q : X) :=
  r*(r*(22*(22*q)))

theorem route_bound (hs : K < 2^p) (hR : 1+p+t+(2*T)^2 ≤ R)
    (hT : T ≤ R) (hu : 2*u ≤ R) :
    routeRate p (Nat.clog 2 K) t T (2*u) u ≤ routeAllowance R := by sorry

theorem ports_bound (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hR : 1+p+t+(2*T)^2 ≤ R) (hT : T ≤ R) (ht : 0 < T) (hu : 2*u ≤ R)
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    allPrice p K t T u u m n ≤ sparseGates R + sparseCalls R q * ⌈P⌉₊ := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual polynomials for sparse non-call gates, matrix-call weights and alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open Polynomial
open PulseGrid (wordAllowance loadAllowance evolutionReady size_parameters)
open HaarFinalParam (power bits)
open HaarDynamics (chosen_count)
open DigitalPulse (repeats)
variable {D c d : ℕ}

def envelope {X : Type} [CommSemiring X] (c d : ℕ) (x : X) :=
  1+x^2+x^c+x^d+(2*x^d)^2

def gateRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  x^n * sparseGates (envelope c d x)

def callRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  x^n * sparseCalls (envelope c d x) (2*x^d)

def weightRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  callRule n c d x * (2*x^d)^2

def wordExponent (a A : ℝ) :=
  countPower+4+smallPower ((A+1)+1) (a+1)*4

def gatePolynomial (a A : ℝ) : Polynomial ℕ :=
  gateRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def callPolynomial (a A : ℝ) : Polynomial ℕ :=
  callRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def weightPolynomial (a A : ℝ) : Polynomial ℕ :=
  weightRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def alphabetRule {X : Type} [CommSemiring X] (d : ℕ) (x : X) := 2*x^d

def alphabetPolynomial : Polynomial ℕ := alphabetRule (HaarFinalParam.degree countPower) X

theorem eval_gate_rule (n c d L : ℕ) :
    (gateRule n c d (X : Polynomial ℕ)).eval L = gateRule n c d L := by sorry

theorem eval_call_rule (n c d L : ℕ) :
    (callRule n c d (X : Polynomial ℕ)).eval L = callRule n c d L := by sorry

theorem eval_weight_rule (n c d L : ℕ) :
    (weightRule n c d (X : Polynomial ℕ)).eval L =
      (callRule n c d (X : Polynomial ℕ)).eval L * (2*L^d)^2 := by sorry

theorem eval_gate (a A : ℝ) (L : ℕ) :
    (gatePolynomial a A).eval L =
      gateRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) L := by sorry

theorem eval_call (a A : ℝ) (L : ℕ) :
    (callPolynomial a A).eval L =
      callRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) L := by sorry

theorem eval_weight (a A : ℝ) (L : ℕ) :
    (weightPolynomial a A).eval L = (callPolynomial a A).eval L *
      (2*L^HaarFinalParam.degree countPower)^2 := by sorry

theorem eval_alphabet_rule (d L : ℕ) :
    (alphabetRule d (X : Polynomial ℕ)).eval L = alphabetRule d L := by sorry

theorem eval_alphabet (L : ℕ) :
    alphabetPolynomial.eval L = alphabetRule (HaarFinalParam.degree countPower) L := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate and weighted call ledger of the repeated sparse evolution -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open PulseGrid (evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (power bits cap)
open DigitalPulse (repeats)
variable {D : ℕ}
set_option maxHeartbeats 2800000

theorem charge_mul {a b c d e f : ℕ} (h : a ≤ b+c*d) :
    e*(f*a) ≤ f*(e*b)+(f*(e*c))*d := by sorry

theorem charge
    (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L))
    (ht : t ≤ cap L countPower) (hT : T = L^degree countPower)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hq : q = repeats L (degree countPower))
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    let calls := K * (callPolynomial a A).eval L
    repetitions L (A+1) a * (K * allPrice p K t T u u m n) ≤
        K*(gatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*(2*T)^2 ≤ K*(weightPolynomial a A).eval L ∧
      D*(2*T) ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse block evolution, with the actual protected row gates in both orientations.
The count includes the two changes of basis and the full physical gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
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

def sparsePrice (K L : ℕ) (a A P : ℝ) :=
  K*(gatePolynomial a A).eval L + (K*(callPolynomial a A).eval L)*⌈P⌉₊

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : (W₀.length:ℝ) ≤ entry K 1 (capacity 1 L countPower) (repeats L (degree countPower)) u P)
    (ha₀ : achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Account
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Weighted polynomial bill including the exact design walk, uncomputation and parity -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open PulseGrid (evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (power bits cap)
open DigitalPulse (repeats)
variable {D : ℕ}
set_option maxHeartbeats 2800000
open OriginalAlphabet (seedPower bill bits_upper parity_bound)
open OriginalAlphabet.VacuumGrid (walkPrice)
open Polynomial hiding degree

def totalRule {X : Type} [CommSemiring X] (b s : ℕ) (g x : X) :=
  x^b * (2*((x^2+1)*(4*(x^2+1)^4)) + (2*(19*(x^s*x^3)) + g))

def totalGatePolynomial (a A : ℝ) : Polynomial ℕ :=
  totalRule (bill A a) (seedPower countPower) (gatePolynomial a (A+1+1+1)) X

def factorRule {X : Type} [CommSemiring X] (b : ℕ) (g x : X) := x^b*g

def totalCallPolynomial (a A : ℝ) : Polynomial ℕ :=
  factorRule (bill A a) (callPolynomial a (A+1+1+1)) X

def totalWeightPolynomial (a A : ℝ) : Polynomial ℕ :=
  factorRule (bill A a) (weightPolynomial a (A+1+1+1)) X

theorem eval_total_rule (b s L : ℕ) (g : Polynomial ℕ) :
    (totalRule b s g X).eval L = totalRule b s (g.eval L) L := by sorry

theorem eval_factor_rule (b L : ℕ) (g : Polynomial ℕ) :
    (factorRule b g X).eval L = L^b*g.eval L := by sorry

theorem eval_total_gate (a A : ℝ) (L : ℕ) :
    (totalGatePolynomial a A).eval L =
      totalRule (bill A a) (seedPower countPower) ((gatePolynomial a (A+1+1+1)).eval L) L := by sorry

theorem eval_total_call (a A : ℝ) (L : ℕ) :
    (totalCallPolynomial a A).eval L =
      L^bill A a * (callPolynomial a (A+1+1+1)).eval L := by sorry

theorem eval_total_weight (a A : ℝ) (L : ℕ) :
    (totalWeightPolynomial a A).eval L =
      L^bill A a * (weightPolynomial a (A+1+1+1)).eval L := by sorry

theorem combine_prices {a b c d e f g y z : ℕ} (h₁ : a ≤ d*e) (h₂ : b ≤ d*f)
    (h₃ : c ≤ d*g+(d*y)*z) (m : ℕ) :
    m*(2*a + (2*b+c)) ≤ d*(m*(2*e+(2*f+g))) + (d*(m*y))*z := by sorry

theorem specific_charge
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : OriginalAlphabet.RationalPair.library.constant ≤ L)
    (ht : 80*(a+1)+1 ≤ L)
    (hm : m ≤ K*(gatePolynomial a (A+1+1+1)).eval L +
      (K*(callPolynomial a (A+1+1+1)).eval L)*⌈P⌉₊) :
    let calls := K*(totalCallPolynomial a A).eval L
    let b := 2*L^degree countPower
    specificPrice k l L D m a A ≤ K*(totalGatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*b^2 ≤ K*(totalWeightPolynomial a A).eval L ∧
      D*b ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse evolution uses the emitted samples for every registered pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : (W₀.length:ℝ) ≤ entry K 1 (capacity 1 L countPower) (repeats L (degree countPower)) u P)
    (ha₀ : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution u (sample j)
         (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Sparse Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The constants work across the sparse range, both signs and all allowed times. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

def sparseUnit (L : ℕ) (a A σ F B : ℝ) (s E : ℕ) :=
  directCharge F B s E (capacity 1 L countPower) σ
    (quality ((A+1)+1) a countPower + 1) (a + (degree countPower:ℝ) + 2) L

theorem sparse_schedule (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ evolutionThreshold a A, ∀ (K D p : ℕ) (hs : K < 2^p) (hK : 0 < K)
        (hg : 2^p = Moments.groupCount K (bits L countPower D))
        (hr : 1 = Moments.groupSize K (bits L countPower D)),
        (D:ℝ) ≤ Real.exp (a*L) → (K:ℝ) ≤ Real.exp (a*L) → 1 ≤ D →
        ∀ (C : ℝ), 128*(a+1) ≤ C →
        ∀ (k l : ℕ), k ≤ K → l ≤ K →
        ∀ (dual : Bool) (y : ℝ), |y| ≤ ((2^p*1:ℕ):ℝ)/D →
        PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C
          (sparsePrice K L a A (sparseUnit L a A σ F B s E)) dual y := by sorry

def sparseThreshold (a A : ℝ) := max (evolutionThreshold a (A+1+1+1)) ((2*bill A a)^2)

def sparseOriginal (K k l L D : ℕ) (a A σ F B : ℝ) (s E : ℕ) :=
  PulseSparseSample.specificPrice k l L D
    (sparsePrice K L a (A+1+1+1) (sparseUnit L a (A+1+1+1) σ F B s E)) a A

theorem sparse_original (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ sparseThreshold a A, ∀ (K D : ℕ),
        K < 2^bits L countPower D → 0 < K →
        (D:ℝ) ≤ Real.exp (a*L) → (K:ℝ) ≤ Real.exp (a*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (x : ℝ), |x| ≤ 1 →
        specific k l j D dual x (sparseOriginal K k l L D a A σ F B s E) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parity, preparation, and time controls in a polynomial budget -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower)
open Polynomial
open scoped Classical
variable {k l K L D g r n B t b P q G F : ℕ} {A a : ℝ}

def dressAllowance {X : Type} [CommSemiring X] (z : X) :=
  2*((z^2+1)*(4*(z^2+1)^4))

theorem parity_allowance (hk : k ≤ K) (hb : b ≤ L^2) :
    2*parityCost k b ≤ K*dressAllowance L := by sorry

def outer (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  X^(bill A a)*(dressAllowance X + P)

def outerWeight (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  X^(bill A a)*P

theorem eval_outer (A a : ℝ) (P : Polynomial ℕ) (L : ℕ) :
    (outer A a P).eval L = L^(bill A a)*(dressAllowance L + P.eval L) := by sorry

theorem eval_weight (A a : ℝ) (P : Polynomial ℕ) (L : ℕ) :
    (outerWeight A a P).eval L = L^(bill A a)*P.eval L := by sorry

theorem outer_price (A a : ℝ) (N W : Polynomial ℕ) (hk : k ≤ K)
    (hb : bits L countPower D ≤ L^2)
    (h : blockPrice k l g r L D n a (A+1+1) ≤ K*N.eval L + q*P)
    (hw : q*b^2 ≤ K*W.eval L) :
    let calls := L^(bill A a)*q
    restrictedPrice k l g r L D n a A ≤ K*(outer A a N).eval L + calls*P ∧
      calls*b^2 ≤ K*(outerWeight A a W).eval L := by sorry

def scalePoly (p : Polynomial ℕ) : Polynomial ℕ := (X^2+2)*22*p

theorem scale_coeff (hp : t ≤ L^2) (h : n ≤ K*G+q*P) (hw : q*b^2 ≤ K*F) :
    (t+2)*(22*n) ≤ K*((L^2+2)*22*G)+((t+2)*22*q)*P ∧
    ((t+2)*22*q)*b^2 ≤ K*((L^2+2)*22*F) := by sorry

theorem scaled_price (N W : Polynomial ℕ) (hp : t ≤ L^2)
    (h : n ≤ K*N.eval L+q*P) (hw : q*b^2 ≤ K*W.eval L) :
    (t+2)*(22*n) ≤ K*(scalePoly N).eval L+((t+2)*22*q)*P ∧
    ((t+2)*22*q)*b^2 ≤ K*(scalePoly W).eval L := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lifting the padded costs through the full parity sequence on the input words -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {K k l g r L D : ℕ} {A C : ℝ}

def parityBudget (A C : ℝ) :=
  outer A (growth C) (chargePolynomial (growth C) (A+1+1))

def parityWeight (A C : ℝ) :=
  outerWeight A (growth C) (weightPolynomial (growth C) (A+1+1))

def totalCalls (A C : ℝ) (g L : ℕ) :=
  L^(bill A (growth C)) * (L^blockDegree (growth C) (A+1+1) *
    controlled g (repeats L (degree countPower)))

def unitBound (b L : ℕ) (A C σ F B : ℝ) (s E : ℕ) :=
  let a := growth C
  let Q := quality (A+1+1+1+1+1) a countPower
  ⌈directCharge F B s E b σ (Q+1) (a+degree countPower+2) L⌉₊

theorem parity_costs (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : blockThreshold (growth C) (A+1+1) ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let calls := totalCalls A C g L
    let price := unitBound b L A C σ F B s E
    originalPrice K k l g r L D A C σ F B s E ≤ K*(parityBudget A C).eval L + calls*price ∧
    calls*b^2 ≤ K*(parityWeight A C).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Resources
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Charges through every retained time bit and the rescaled contraction sequence -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {K k l j g r L D : ℕ} {A C σ : ℝ}

def finalThreshold (A C : ℝ) :=
  max (Retained.threshold A C) (blockThreshold (growth C) (A+1+1+1+1))

def gatePoly (A C : ℝ) := scalePoly (parityBudget (A+1+1) C)
def weightPoly (A C : ℝ) := scalePoly (parityWeight (A+1+1) C)
def count (A C : ℝ) (g L : ℕ) :=
  (timePrecision L A C+2)*22*totalCalls (A+1+1) C g L

theorem retained_cost (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : finalThreshold A C ≤ L) (hD₀ : 1 ≤ D)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let calls := count A C g L
    let price := unitBound b L (A+1+1) C σ F B s E
    Retained.price K k l g r L D A C σ F B s E ≤ K*(gatePoly A C).eval L + calls*price ∧
    (∑ _ : Fin calls, b^2) ≤ K*(weightPoly A C).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
    calls*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Original words and a retained time in the same circuit, with the dense cost estimate

The price uses the direct physical implementation. In the dense range we
split off the coefficient of its unit charge and bound its weighted sum.
The estimates do not assert a uniform printer for the resulting family.
-/
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {A C σ : ℝ}
universe u

theorem retained_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∃ P Q R : Polynomial ℕ, ∃ A' : ℝ, 0 < A' ∧
      ∀ L ≥ finalThreshold A C, ∀ (K D : ℕ),
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let g := Moments.groupCount K (bits L countPower D)
        let r := Moments.groupSize K (bits L countPower D)
        let p := timePrecision L A C
        let b := capacity r L countPower
        let price := unitBound b L (A+1+1) C σ F B s E
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
          Retained.correct.{u} k l j D L A C dual hw V ∧
          V.length ≤ Retained.price K k l g r L D A C σ F B s E ∧
          (2^bits L countPower D ≤ K →
            ∃ m : ℕ, V.length ≤ K*P.eval L + m*price ∧
              (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
              (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L ∧
              m*Real.exp (-A'*L) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the substituted tensor implementation through the full grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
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

theorem dense_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : rowTensor r L a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D) :
    finiteTrajectory.{ι} hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 P 0 0) dual grid y := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the substituted tensor implementation through parity correction and the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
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

theorem original_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1) :
    specific k l j D dual x (originalPrice K k l g r L D A C 0 0 P 0 0) (Real.exp (-A*L)) := by sorry

theorem retained_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*(gatePoly A C).eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Play Substitute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the emitted clock run to the same tensor service at its declared accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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

theorem dense_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : rowTensor r L a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    finiteTrajectory.{ι} hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 P 0 0) dual grid y := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Padded Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

def sector (k l s : ℕ) : Submodule ℂ (HaarPair.PairSpace k l s) where
  carrier := {x | SetZero x}
  zero_mem' := by intro _ _ h; exact (h rfl).elim
  add_mem' := by
    intro x y hx hy u v h
    by_cases hx' : x.val (u,v) = 0
    · exact hy u v (fun he => h (by simp [hx',he]))
    · exact hx u v hx'
  smul_mem' := fun c _ hx => SetZero.smul hx c

def signal (k l : ℕ) (e : s = 2^d) (x : sector k l s) :=
  pairEncode k l e x.val.val

def move (k l s D : ℕ) (dual : Bool) (z : ℝ) (x : sector k l s) : sector k l s :=
  ⟨QueryPrecision.evolution (blockHamiltonian k l s dual) s (z*s/D) x.val,
    SetZero.evolution x.property dual (z*s/D)⟩

theorem move_zero (dual : Bool) (x : sector k l s) : move k l s D dual 0 x = x := by sorry

theorem move_add (dual : Bool) (x y : ℝ) (v : sector k l s) :
    move k l s D dual (x+y) v = move k l s D dual x (move k l s D dual y v) := by sorry

theorem move_norm (dual : Bool) (z : ℝ) (x : sector k l s) :
    ‖move k l s D dual z x‖ = ‖x‖ := by sorry

theorem move_bound (e : s = 2^d) (dual : Bool) (z : ℝ) (V : Circuit M) (hw : dataSize k l d ≤ M)
    (h : ∀ v : HaarPair.PairSpace k l s, SetZero v → ‖v‖ = 1 →
      ‖defect V hw (pairEncode k l e v.val) (pairEncode k l e
        (QueryPrecision.evolution (blockHamiltonian k l s dual) s (z*s/D) v).val)‖ ≤ δ)
    (v : sector k l s) :
    ‖defect V hw (signal k l e v) (signal k l e (move k l s D dual z v))‖ ≤ ‖v‖ * δ := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Slot Padded Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

theorem entry_norm (k l s : ℕ) (a : Bool) (i j : Fin s) :
    ‖blockEntry k l s a i j‖ ≤ (s:ℝ)+(2*s:ℕ) := by sorry

theorem block_norm (k l : ℕ) (hL : 240 ≤ L) (dual : Bool)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) :
    ‖blockHamiltonian k l s dual‖ ≤ Real.exp ((4*(a+1)+2)*L) := by sorry

theorem scaled_move (hs : 0 < s) (dual : Bool) (z : ℝ) (v : sector k l s) :
    (move k l s D dual z v).val =
      QueryPrecision.evolution (blockHamiltonian k l s dual) D z v.val := by sorry

theorem move_precision (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d) (hs : (s:ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : sector k l s) :
    ‖signal k l e (move k l s D dual (digitalTime L A (a+1) z) v) -
      signal k l e (move k l s D dual z v)‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Padded

end
end
