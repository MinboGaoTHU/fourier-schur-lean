import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.PulseGeneration.EdgePhysical
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.SparsePulses.PlaceProgram
import Reference.Gaussian.Sign
import Reference.PulseCircuits.Run
import Reference.AlphabetCircuits.HotControl
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.AlphabetCircuits.Generators
import Reference.AlphabetCircuits.GridSurround
import Reference.Gaussian.StatePreparation

-- Original Alphabet Schedule TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A polynomial-time binary machine for random access to the G.1 schedule

Both natural input fields are binary. The machine does not take the
number of rounds, a table of labels or a list of times as input. The
fixed tree expansion is hardwired, as are the universal exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open Computability EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryBinary
open A2TM HaarDynamics
open GridPrinter (fadd fmul)
open TMDiv (nat_mod nat_div)
variable {α : Type} [Data α] {i n J j : α → ℕ} {q : α → Bool}

theorem flip_fast (hq : Fast q) : Fast (fun x => !(q x)) := by sorry

theorem fast_mark (t : List (Mark PulseChoice)) : Fast (readMark t) := by sorry

theorem fast_iterations : Fast iterations := by sorry

theorem fast_size : Fast size := by sorry

theorem fast_block : Fast block := by sorry

theorem fast_total : Fast total := by sorry

theorem fast_first : Fast startsAtOne := by sorry

theorem fast_reverse (hn : Fast n) (hi : Fast i) :
    Fast (fun x => reverseIndex (n x) (i x)) := by sorry

theorem fast_endpoint (hq : Fast q) (hn : Fast n) (hi : Fast i) :
    Fast (fun x => endpoint (q x) (n x) (i x)) := by sorry

theorem fdiv (hi : Fast i) (hn : Fast n) : Fast (fun x => i x / n x) := by sorry

theorem fmod (hi : Fast i) (hn : Fast n) : Fast (fun x => i x % n x) := by sorry

theorem fast_item (hJ : Fast J) (hj : Fast j) (hi : Fast i) :
    Fast (fun x => item (J x) (j x) (i x)) := by sorry

theorem fast_decode : Fast (fun x : ℕ × ℕ => decode x.1 x.2) := by sorry

def choice (L i : ℕ) := (decode L i).2.2.2.2.1

theorem fast_choice : Fast (fun x : ℕ × ℕ => choice x.1 x.2) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selecting a generated subroutine by a computed bit

The generator is output sensitive. On an empty branch the expensive
subroutine sees only a fixed dummy size, and the output has the true
width followed by zero gates. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex binary_k)
open EffectiveLibraryScan (read poly_read)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X eval_add eval_C)
variable {N : ℕ → ℕ} {D : ∀ x, Circuit (N x)} {test : ℕ → Bool}

def guard (test : ℕ → Bool) (D : ∀ x, Circuit (N x)) (x : ℕ) :=
  if test x then D x else []

theorem guard_uniform (ht : Fast test) (hn : Fast N)
    (hd : Generation.Uniform parameters N D) :
    Generation.Uniform parameters N (guard test D) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Raw Extension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padding the canonical binary input on one common physical width -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model PulseRoutePlace VacuumGrid
open HaarPair (Joint)
variable {k l j s b m n u v u' v' a M : ℕ}

theorem room (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) :
    letters k l j ≤ M := by sorry

theorem packed_data (e : s = 2^b) (h : j ≤ s) (a : ℕ) (x : Joint k l j) :
    PulseRoutePlace.transport (wires (k+l) a (extra_eq e h))
      (clean _ a (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x))) =
    ReachPad (room k l e h (Nat.le_add_right _ a)) (original x) := by sorry

theorem wires_eq (h : u+v = n) (h' : u'+v' = n) (he : u = u') :
    wires m a h = wires m a h' := by sorry

theorem norm_relabel {r d : ℕ} (e : Equiv.Perm (Fin M))
    (h : r ≤ M) (h' : d ≤ M) (x y : Space r) (u v : Space d) (C : Circuit M)
    (hx : PulseRoutePlace.transport e (ReachPad h' u) = ReachPad h x)
    (hy : PulseRoutePlace.transport e (ReachPad h' v) = ReachPad h y) :
    ‖PulseCompact.defect (relabel e C) h x y‖ = ‖PulseCompact.defect C h' u v‖ := by sorry

theorem norm_clean {r d : ℕ} (e : Equiv.Perm (Fin (d+a)))
    (h : r ≤ d+a) (x y : Space r) (u v : Space d) (C : Circuit (d+a))
    (hx : PulseRoutePlace.transport e (clean _ a u) = ReachPad h x)
    (hy : PulseRoutePlace.transport e (clean _ a v) = ReachPad h y) :
    ‖PulseCompact.defect (relabel e C) h x y‖ =
    ‖PulseCompact.defect C (Nat.le_add_right d a) u v‖ := by sorry

theorem absorb (e : s = 2^b) (h : j ≤ s) (a : ℕ) (x y : Joint k l j)
    (C : Circuit (dataSize k l b + a)) :
    ‖PulseCompact.defect (relabel (wires (k+l) a (extra_eq e h)) C)
      (room k l e h (Nat.le_add_right _ a)) (original x) (original y)‖ =
    ‖PulseCompact.defect C (Nat.le_add_right _ a)
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x))
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) y))‖ := by sorry

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Sparse Bridge Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Equality of all coherent errors, including leakage into non-code and work states

The reference kernel is indexed by full occupation words. No dimension
factor, expansion by an l¹ bound, or postselection is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (support)
open PulseCompact (defect)
variable {p m k l K κ N r : ℕ} {A : Kernel p k l κ}
variable {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}

def act (A : Kernel p k l κ) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun j => ∑ i, x i * A i j

theorem act_apply (A : Kernel p k l κ) (x : Vec p k l κ) (j : Dense p k l κ) :
    act A x j = ∑ i, x i * A i j := by sorry

theorem act_small (ha : Growth K A) {x : Vec p k l κ} (hx : Small r x) :
    Small (r+K) (act A x) := by sorry

theorem coherent (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    coeff e C (encode m x) (encode m y) = ⟪y,act A x⟫_ℂ := by sorry

def gap (A : Kernel p k l κ) (x y : Vec p k l κ) :=
  Real.sqrt (‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2)

theorem error_square (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by sorry

theorem transfer_error (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖ = gap A x y := by sorry

theorem leakage (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) :
    ‖defect C e (encode m x) (encode m (act A x))‖^2 =
      ‖x‖^2 - ‖act A x‖^2 := by sorry

theorem contraction (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) : ‖act A x‖ ≤ ‖x‖ := by sorry

theorem transfer_split (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖^2 =
      ‖act A x-y‖^2 + (‖x‖^2 - ‖act A x‖^2) := by sorry

theorem project_inner (y : Vec p k l κ) {z : Vec p k l κ} (hz : Small m z) :
    ⟪project m y,z⟫_ℂ = ⟪y,z⟫_ℂ := by sorry

theorem transfer_full (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (y : Vec p k l κ) :
    ‖defect C e (encode m x) (storeVec m y)‖^2 + ‖y-project m y‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Branch semantics and cost for the signed fixed-point query -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos
open Model Control
open Printer (Operates assemble)
open PulseSlot.Signed (addresses weights decode)
variable {ι : Type} {p N : ι → ℕ}

theorem run_piece {C : ∀ x : Item p, Circuit (N x.1+1)}
    {U : ∀ x : Item p, UnitaryOn (N x.1)} (h : Operates C U) (x : Item p) (ψ t) :
    split (front (2*p x.1+4) (N x.1)) (run (piece C x) ψ) t =
    if t (addresses (p x.1) x.2) then U x (split (front (2*p x.1+4) (N x.1)) ψ t)
    else split (front (2*p x.1+4) (N x.1)) ψ t := by sorry

theorem action {C : ∀ x : Item p, Circuit (N x.1+1)}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (table C x) ψ) t =
      run (selected (fun i => V ⟨x,i⟩) (t ∘ addresses (p x)) (List.finRange (p x+1+2)))
        (split (front (2*p x+4) (N x)) ψ t) := by sorry

theorem reverse {C : ∀ x : Item p, Circuit (N x.1+1)}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (dagger (table C x)) ψ) t =
      run (dagger (selected (fun i => V ⟨x,i⟩) (t ∘ addresses (p x)) (List.finRange (p x+1+2))))
        (split (front (2*p x+4) (N x)) ψ t) := by sorry

theorem rotation {C : ∀ x : Item p, Circuit (N x.1+1)}
    (R : ∀ x, ℝ → UnitaryOn (N x)) (h₀ : ∀ x v, R x 0 v = v)
    (hadd : ∀ x a b v, R x (a+b) v = R x a (R x b v))
    (h : Operates C (fun x => R x.1 (weights (p x.1) x.2))) (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (table C x) ψ) t =
      R x (decode (p x) t) (split (front (2*p x+4) (N x)) ψ t) := by sorry

theorem length (C : ∀ x : Item p, Circuit (N x.1+1)) (x : ι) :
    (table C x).length = ∑ i : Fin (p x+1+2), (C ⟨x,i⟩).length := by sorry

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end

-- Original Alphabet Signed Phase TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A signed query phase from the binary precision alone -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos.Phase
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_le)
open Printer (binary unit full request)
open GridPrinter (fadd)
open Hot.Actual (pair_nat)
open TMPlaceCore (fast_unsigned cat)
open PulseSlot.Signed (weights)

abbrev Row := Item (id : ℕ → ℕ)

def slot (z : Row) : Retained.Phase.Item :=
  ⟨z.1,⟨min z.2.val (z.1+1),by exact Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

theorem signed_weight (z : Row) :
    weight (slot z).1 (slot z).2 = weights z.1 z.2 := by sorry

def step (z : Row) := Retained.Phase.step (slot z)
def toUnit (w : ℕ) :=
  let p := w.unpair.1.unpair.1
  Nat.pair (Nat.pair p p) (min w.unpair.2 (p+1))

theorem fast_unit : Fast toUnit := by sorry

def call (s : Tape) := unsigned (toUnit (TMParse.number s)) ++ TMParse.rest s

theorem poly_call : Poly call := by sorry

theorem step_uniform :
    Generation.Uniform (binary (unit Retained.Phase.tag (count id))) (fun _ => 2) step := by sorry

def program (p : ℕ) : Circuit (2*p+4+1) :=
  table (p:=id) (N:=fun _ => 1) step p

def rekey (s : Tape) :=
  unsigned (Nat.pair (TMParse.number s) (TMParse.number s+1)) ++ TMParse.rest s

theorem poly_rekey : Poly rekey := by sorry

theorem uniform :
    Generation.Uniform SmallEraseTM.parameters (fun p => 2*p+4+1) program := by sorry

theorem inverse_uniform :
    Generation.Uniform SmallEraseTM.parameters (fun p => 2*p+4+1) (fun p => dagger (program p)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Twos.Phase

end
end

-- Original Alphabet Schedule Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact common precision and repetition count, on binary inputs

Choose a fixed stronger accuracy exponent once so that the real ceiling
in the physical budget reduces to multiplication by a fixed integer.
This avoids evaluating a real ceiling at variable multiples of log 2. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarFinalParam PulseGrid
open Computability EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open Hot.Actual (fast_cut)
open EffectiveLibraryBinary (nat_le)

def intercept (a : ℝ) :=
  quality 0 a countPower + 1 + 2 + 4*(a + (degree countPower:ℝ) + 2) + 2

def slope (A a : ℝ) := ⌈(A+2+intercept a)/Real.log 2⌉₊ + 1

def accuracy (A a : ℝ) := slope A a * Real.log 2 - intercept a - 2

theorem accuracy_large (A a : ℝ) : A ≤ accuracy A a := by sorry

theorem clock_eq (A a : ℝ) (L : ℕ) :
    clockDepth a (quality ((accuracy A a+1)+1) a countPower) L countPower = slope A a * L := by sorry

theorem digits_eq (A a : ℝ) (L : ℕ) :
    wordBits a ((accuracy A a+1)+1) L = 2*(slope A a*L) := by sorry

theorem digits_pos (A a : ℝ) {L : ℕ} (hL : 0 < L) :
    0 < wordBits a ((accuracy A a+1)+1) L := by sorry

theorem fast_digits (A a : ℝ) : Fast (wordBits a ((accuracy A a+1)+1)) := by sorry

theorem fast_rounds (A a : ℝ) :
    Fast (fun L => repetitions L (accuracy A a+1) a) := by sorry

theorem small_clog : Small (Nat.clog 2) := by sorry

variable {α : Type} [Data α] {L K d b : α → ℕ}
theorem small_width (hL : Fast L) (hd : Fast d) :
    Small (fun x => bits (L x) countPower (d x)) := by sorry

theorem small_group (hK : Fast K) (hb : Small b) :
    Small (fun x => Moments.groupBits (K x) (b x)) := by sorry

theorem fast_groups (hK : Fast K) (hb : Small b) :
    Fast (fun x => Moments.groupCount (K x) (b x)) := by sorry

theorem fast_rank (hK : Fast K) (hb : Small b) :
    Fast (fun x => Moments.groupSize (K x) (b x)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Agreement with the physical label and time functions used by 7.4 -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics PulseGrid HaarTail GridSymbol
open FourierSchur.Pulse
variable {L i : ℕ}

theorem output (dual : Bool) (y : ℝ) (hi : i < total L) :
    backwards firstChoice (reverseWord (schedule L dual y)) i =
      neg (evaluate L (invert dual y) (decode L i)) := by sorry

theorem eval_label (L : ℕ) (v : Bool) (x : Code) :
    (evaluate L v x).1 = x.2.2.2.2.1 := by sorry

theorem trace_choice (dual : Bool) (y : ℝ) (hi : i < total L) :
    traceLabels L dual y i = choice L i := by sorry

def duration (L : ℕ) (v : Bool) (u : ℝ) (i : ℕ) :=
  (evaluate L v (decode L i)).2 * u

theorem trace_duration (dual : Bool) (y u : ℝ) (hi : i < total L) :
    traceTimes L dual y u i = duration L (invert dual y) u i := by sorry

theorem pulse_pair (dual : Bool) (y u : ℝ) (hi : i < (schedule L dual y).length) :
    (traceLabels L dual y i,traceTimes L dual y u i) =
    (choice L i,duration L (invert dual y) u i) := by sorry

theorem same_labels (a b : Bool) (x y : ℝ) (hi : i < total L) :
    traceLabels L a x i = traceLabels L b y i := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing the four fixed fields of a routed digital-pulse request

The clock and all sample cells need not be classical or blank. The same
four gates work for every clock word and every pair of sample blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open Model BitCircuit Toffoli SmallUniform
open NandCompiler (ket join left right join_left join_right bits_ext separate left_inj right_inj)
open HaarDynamics PulseSlot
variable {n m τ : ℕ}

theorem flip_l (i : Fin n) (x : Bits n) (y : Bits m) :
    flipAt (left n m i) (join x y) = join (flipAt i x) y := by sorry

theorem flip_r (i : Fin m) (x : Bits n) (y : Bits m) :
    flipAt (right n m i) (join x y) = join x (flipAt i y) := by sorry

theorem flip_bool (b : Bool) : flipAt 0 (code b) = code (!b) := by sorry

def write (i : Fin n) (b : Bool) : Circuit n := if b then [bitNot i] else []

theorem write_run (i : Fin n) (b : Bool) (x y : Bits n) (h : flipAt i x = y) :
    run (write i b) (ket x) = ket (if b then y else x) := by sorry

theorem write_cost (i : Fin n) (b : Bool) : (write i b).length ≤ 1 := by sorry

abbrev N (τ m : ℕ) := width (Header τ) + m

def a₀ (τ m : ℕ) : Fin (N τ m) := left _ m (left 1 _ 0)
def a₁ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (left 1 _ 0))
def a₂ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (right 1 _ (left 1 _ 0)))
def a₃ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (right 1 _ (right 1 _ (left 1 _ 0))))

def cell (a b c d : Bool) (v : BitVec (τ+2)) (x : Bits m) : Bits (N τ m) :=
  join (join (code a) (join (code b) (join (code c) (join (code d) (code v))))) x

theorem cell_eq (a b c d : Bool) (v : BitVec (τ+2)) (x : Bits m) :
    cell a b c d v x = join (code (a,b,c,d,v)) x := by sorry

def stage (τ m : ℕ) (dual : Bool) (q : PulseChoice) : Circuit (N τ m) :=
  write (a₀ τ m) q.1 ++ write (a₁ τ m) dual ++ write (a₂ τ m) q.2.1 ++ write (a₃ τ m) q.2.2.2

theorem cost (τ m : ℕ) (dual : Bool) (q : PulseChoice) : (stage τ m dual q).length ≤ 4 := by sorry

theorem fill (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (x : Bits m) :
    run (stage τ m dual q) (ket (cell false false false false v x)) =
      ket (cell q.1 dual q.2.1 q.2.2.2 v x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Field

end
end

-- Original Alphabet Raw Opening
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From the ordinary binary input to the design packets and back

The low bits of every original letter are consecutive and in increasing
order. The clean tail supplies every additional bit for the enlarged
alphabet, the set flags and the coherent design seed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model PulseRoutePlace
open PaddedPhysical (countPower)
open RationalPair (library)
open GridPrinter.Request (Input parameters)
open Opening (seed dressed)
variable {k l L d j s n : ℕ}

theorem space_ready (e : s = 2^HaarFinalParam.bits L countPower d) : d ≤ s := by sorry

theorem exact_bits (k l : ℕ) (hj : j ≤ d) :
    bits (k,l,L,d,j) = BitCircuit.width (Fin j) := by sorry

theorem both (C : Circuit n) (w : Equiv.Perm (Fin n)) (x y z : Space n)
    (hs : PulseRoutePlace.transport w x = z) (hc : run C x = y) :
    run (relabel w C) z = PulseRoutePlace.transport w y ∧
      run (dagger (relabel w C)) (PulseRoutePlace.transport w y) = z := by sorry

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (a : ℝ) (dual flip : Bool) (v : HaarPair.Space k l j d) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let h := hj.trans (space_ready e)
    let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
    let start := ReachPad (room k l e h (Nat.le_add_right _ (seed a x))) (original v.val)
    let target := PulseRoutePlace.transport (perm a x)
      (packets e (Hot.key e hL a) (seededData dual D (Opening.dressed h flip hv)))
    let C := program a dual flip x
    run C start = target ∧ run (dagger C) target = start := by sorry

theorem charge (a : ℝ) (dual flip : Bool) (x : Input) (hb : 1 ≤ Opening.b x) :
    (program a dual flip x).length ≤
      (if flip then parityCost x.1 (Opening.b x) else 0) +
        VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a := by sorry

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Sparse Bridge Ref
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The dense comparison register

One row is assigned to every logical address, including all the
oscillators in the vacuum. Its width is never charged to the sparse
algorithm. All labels, even nonzero dormant ones, can be retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Frame Modes Requests support occupied blocked domain request)
open PulseSparsePlace (Live signal recover recover_signal read)
open PulseSlot (Header Signals)
open PulseRoute (Source mask slots sparse)
open PulseRoutePlace (DataRow)
variable {p m k l K B κ τ M : ℕ}

abbrev Reference (p m k l B κ τ : ℕ) :=
  Live (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m B) (2^p)

def full (m K B : ℕ) (c : Header τ) (z : Modes p (4*κ)) (v : Source p 0 l)
    (x : Source p 0 k) : Reference p m k l B κ τ :=
  (((fun a => decide (a ∈ occupied (request K x)),mask x),fun a => signal c (z a)),
    v,saved B (request K x) x,fun a =>
      if a ∈ occupied (request K x) then subword m B a x else (0,fun _ => 0))

theorem full_agree (m K B : ℕ) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) :
    Agree (full m K B c z v x) (full m K B c w v' y) ↔
      v = v' ∧ Compatible B (request K x) z w x y := by sorry

theorem recover_word (q : Requests p K) {x y : Source p 0 k}
    (hm : mask x = mask y) (hs : saved B q x = saved B q y)
    (hp : ∀ a ∈ occupied q, subword m B a x = subword m B a y) : x = y := by sorry

theorem full_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (fun i : Dense p k l κ => full m K B c i.1 i.2.2 i.2.1) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact action of the generated phase on the existing query register

The result holds before fixing a branch of the input state. In
particular there is no promise of a classical or separable clock. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos.Phase
open Model Control BinaryQFT ElementaryFixed BitCircuit
open PulseSlot.Signed (decode weights decode_quant decode_fixed)
open Retained.Phase (freq)
variable {p : ℕ} {x : ℝ}

theorem operates : Printer.Operates (p:=count id) (N:=fun _ : ℕ => 1) step
    (fun z => wave freq (weights z.1 z.2)) := by sorry

theorem length (p : ℕ) : (program p).length = p+3 := by sorry

theorem run_program (p : ℕ) (ψ : Space (2*p+4+1)) (t : Bits (2*p+4)) :
    split (front (2*p+4) 1) (run (program p) ψ) t =
      wave freq (decode p t) (split (front (2*p+4) 1) ψ t) := by sorry

theorem run_inverse (p : ℕ) (ψ : Space (2*p+4+1)) (t : Bits (2*p+4)) :
    split (front (2*p+4) 1) (run (dagger (program p)) ψ) t =
      wave freq (-(decode p t)) (split (front (2*p+4) 1) ψ t) := by sorry

theorem encoded (p : ℕ) (ψ : Space (2*p+4+1)) (hx : |x| ≤ 1) :
    split (front (2*p+4) 1) (run (program p) ψ) (code (quant p x)) =
      wave freq (QueryPrecision.time p x) (split (front (2*p+4) 1) ψ (code (quant p x))) := by sorry

theorem fixed (ψ : Space (2*p+4+1)) (w : W p) (hw : |val w| ≤ 1) :
    split (front (2*p+4) 1) (run (program p) ψ) (code w) =
      wave freq (val w) (split (front (2*p+4) 1) ψ (code w)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Twos.Phase

end
end

-- Original Alphabet Schedule Real TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arithmetic for pulse times on a binary finite-alphabet machine

A one-bit approximation already supplies a polynomially bounded exponent
for the size of each intermediate quantity. Thus the precision loss in a
fixed product does not require another input parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
variable {α : Type} [Data α] {f g : α → ℝ} {n : α → ℕ} {b : α → Bool}

theorem natural (hn : Fast n) : Exact (fun i => (n i:ℝ)) := by sorry

theorem exact_bound (hf : Exact f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by sorry

theorem bound (hf : Printable f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by sorry

theorem mul (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i * g i) := by sorry

theorem pow (hf : Printable f) (k : ℕ) :
    Printable (fun i => f i ^ k) := by sorry

theorem neg (hf : Printable f) : Printable (fun i => -f i) := by sorry

theorem add (hf : Printable f) (hg : Printable g) : Printable (fun i => f i + g i) := by sorry

theorem branch (hb : Fast b) (hf : Printable f) (hg : Printable g) :
    Printable (fun i => if b i then f i else g i) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The binary size record for a physical G.1 pulse

The six numeric fields are k, l, K, D, L-1 and the chronological index.
The computed fields include the two group dimensions, the common clock,
the exact number of repetitions and the physical mode choice. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd)
open GridPrinter.Request (Input parse key parse_key parse_fast)
open PaddedPhysical (countPower repetitions)
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open HaarDynamics (PulseChoice)

def request (k l K d L₀ i : ℕ) := Nat.pair (key (k,l,K,d,L₀)) i
def raw (z : ℕ) := parse z.unpair.1
def L (z : ℕ) := (raw z).2.2.2.2+1
def b (z : ℕ) := bits (L z) countPower (raw z).2.2.2.1
def g (z : ℕ) := Moments.groupCount (raw z).2.2.1 (b z)
def r (z : ℕ) := Moments.groupSize (raw z).2.2.1 (b z)
def κ (A a : ℝ) (z : ℕ) := PulseGrid.wordBits a ((accuracy A a+1)+1) (L z)
def times (A a : ℝ) (z : ℕ) := repetitions (L z) (accuracy A a+1) a
def index (z : ℕ) := z.unpair.2
def address (z : ℕ) := (L z,index z)
def which (z : ℕ) : PulseChoice := choice (address z).1 (address z).2
def grid (A a : ℝ) (z : ℕ) : Input :=
  ((raw z).1,(raw z).2.1,g z-1,r z-1,κ A a z-1)

theorem read (k l K d L₀ i : ℕ) :
    raw (request k l K d L₀ i) = (k,l,K,d,L₀) ∧
    index (request k l K d L₀ i) = i := by sorry

theorem sizes (A a : ℝ) (z : ℕ) :
    GridPrinter.Request.groups (grid A a z) = g z ∧
    GridPrinter.Request.rank (grid A a z) = r z ∧
    GridPrinter.Request.precision (grid A a z) = κ A a z := by sorry

theorem raw_fast : Fast raw := by sorry

theorem L_fast : Fast L := by sorry

theorem b_small : A2TM.Small b := by sorry

theorem g_fast : Fast g := by sorry

theorem r_fast : Fast r := by sorry

theorem κ_fast (A a : ℝ) : Fast (κ A a) := by sorry

theorem times_fast (A a : ℝ) : Fast (times A a) := by sorry

theorem address_fast : Fast address := by sorry

theorem which_fast : Fast which := by sorry

theorem count_fast : Fast (fun z => total (L z)) := by sorry

theorem grid_fast (A a : ℝ) : Fast (grid A a) := by sorry

theorem key_fast : Fast key := by sorry

def width (A a : ℝ) (z : ℕ) := GridPrinter.Request.width (grid A a z)

theorem width_fast (A a : ℝ) : Fast (width A a) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A physical clock register loader

Each bit uses either one X or two cancelling X gates. The resulting
stream has length between n and 2n, including when the signed time or
every data bit happens to vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model BitCircuit SmallUniform Toffoli
open NandCompiler (ket zeros)
variable {n : ℕ}

def digit (i : Fin n) (b : Bool) : Circuit n :=
  if b then [bitNot i] else [bitNot i,bitNot i]

theorem digit_run (i : Fin n) (b : Bool) (x : Bits n) :
    run (digit i b) (ket x) = ket (if b then flipAt i x else x) := by sorry

def rows (v : Bits n) (l : List (Fin n)) : Circuit n := l.flatMap (fun i => digit i (v i))
def circuit (v : Bits n) := rows v (List.finRange n)

theorem rows_run (v : Bits n) (l : List (Fin n)) (h : l.Nodup) (x : Bits n) :
    run (rows v l) (ket x) = ket (fun i => if i ∈ l then x i ^^ v i else x i) := by sorry

theorem xor_run (v x : Bits n) :
    run (circuit v) (ket x) = ket (fun i => x i ^^ v i) := by sorry

theorem prepare (v : Bits n) :
    run (circuit v) (ket (zeros n)) = ket v ∧
    run (dagger (circuit v)) (ket v) = ket (zeros n) := by sorry

theorem length (v : Bits n) : n ≤ (circuit v).length ∧ (circuit v).length ≤ 2*n := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Pulse Sparse Bridge Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact dense implementation of the logical matrix with the same work bits -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Modes Requests support occupied request)
open PulseSparsePlace (rowWidth Live signal sweep Controls)
open PulseSlot (Header Signals)
open PulseRoute (Source)
open PulseRoutePlace (DataRow)
variable {p m k l K B κ τ M : ℕ}

theorem addresses_eq (q : Requests p K) :
    addresses q = (List.finRange (2^p)).filter (fun a => decide (a ∈ occupied q)) := by sorry

theorem full_trace (m K B : ℕ) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) (hm : PulseRoute.mask x = PulseRoute.mask y) :
    trace (full m K B c z v x) (full m K B c w v' y) (List.finRange (2^p)) =
      (addresses (request K x)).map (fun a =>
        (addressPort m B c z x a,addressPort m B c w y a)) := by sorry

def referenceProgram (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (D : Circuit (M+1)) :
    Circuit (width (Reference p m k l B κ τ) + (M - rowWidth k m B κ τ)) :=
  sweep (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m B) h D (List.finRange (2^p))

theorem full_entry (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) :
    entry (Nat.le_add_right _ _) (referenceProgram p l h D)
      (full m K B c z v x) (full m K B c w v' y) =
      if v = v' then rowKernel K h U c z w x y else 0 := by sorry

def before (m K B : ℕ) (c : Header τ) (i : Dense p k l κ) :=
  full m K B c i.1 i.2.2 i.2.1

def after (m K B : ℕ) (c : Header τ) (i : Dense p k l κ) :=
  full m K B c i.1 i.2.1 i.2.2

theorem before_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (before (κ:=κ) (p:=p) (k:=k) (l:=l) m K B c) := by sorry

theorem after_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (after (κ:=κ) (p:=p) (k:=k) (l:=l) m K B c) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Passing from the generated list to the physical query bound

The row printer may depend on sizes, fractional precision and digit
position. The outer printer only reads a binary size code. Its output
is the same circuit used in the query bound, including the two reads
of the most significant bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos
open Computability Model Control PulseCompact VacuumGrid
open PulseSlot.Signed (addresses weights decode duration decoded)
open Printer (Operates binary full unit)
open scoped Classical Real
variable {ι : Type} {p N : ι → ℕ} {k l j d L : ℕ} {δ : ℝ}
variable {C : ∀ x : Item p, Circuit (N x.1+1)}

theorem bound {E : Type} [NormedAddCommGroup E] {n : ℕ}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (f : E → Space n) (hw : n ≤ N x)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (hV : ∀ i v, ‖defect (V ⟨x,i⟩) hw (f v) (f (T (weights (p x) i) v))‖ ≤ ‖v‖ * δ)
    (u : Bits (2*p x+4)) (v : E) (ψ : Space (2*p x+4+N x))
    (hψ : split (front (2*p x+4) (N x)) ψ u = ReachPad hw (f v)) :
    ‖split (front (2*p x+4) (N x)) (run (table C x) ψ) u -
      ReachPad hw (f (T (decode (p x) u) v))‖ ≤ ‖v‖ * (((p x+3:ℕ):ℝ)*δ) := by sorry

theorem implements (V : ∀ x : Item p, Circuit (N x.1))
    (h : Operates C (fun x => run (V x))) (x : ι)
    (dual : Bool) (hw : rawBits k l j ≤ N x) (A : ℝ) (hL : 240 ≤ L) (hp : p x+3 ≤ L^2)
    (hV : ∀ i (v : State k l j d), ‖defect (V ⟨x,i⟩) hw (data v)
      (data (evolution k l j d dual (weights (p x) i) v))‖ ≤ ‖v‖ * Real.exp (-(A+1)*L)) :
    PulseSlot.Signed.query (p x) k l j d dual hw (table C x) (Real.exp (-A*L)) := by sorry

theorem cost (x : ι) (B : ℕ) (hc : ∀ i, (C ⟨x,i⟩).length ≤ B) :
    (table C x).length ≤ (p x+3)*B := by sorry

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end

-- Original Alphabet Schedule Sine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual Chebyshev vertex and shifted grid-sample computation -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits A2TM SmallEraseTM GridSymbol
open GridPrinter (fadd)
open scoped Real
variable {α : Type} [Data α] {L j m : α → ℕ} {e : α → Bool} {w : α → ℝ}

theorem vertex_index {L : ℕ} (hL : 1 ≤ L) (i : ℕ) :
    (decode L i).1+1 ≤ 2*L := by sorry

theorem angle_bound {L j : ℕ} (hL : 1 ≤ L) (hj : j+1 ≤ 2*L) :
    |π * ((j+1:ℕ):ℝ)/(2*L)| ≤ 4 := by sorry

theorem vertex_printable (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hf : Fast j) (hj : ∀ i, j i+1 ≤ 2*L i) :
    Printable (fun i => vertex (L i) (j i)) := by sorry

theorem no_lower_clip (L : ℕ) (x : ℝ) : GridCutoff.g L (max (-1) x) = GridCutoff.g L x := by sorry

theorem sample_printable (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (he : Fast e) (hm : Fast m) (hw : Printable w) :
    Printable (fun i => GridCutoff.g (L i) (arg (e i) (m i) (w i))) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Basis-change circuits selected by the physical G.1 address

The incoming grid basis can be fixed independently of the address.
The outgoing one is computed from the actual chronological schedule,
including reversal and every commutator round. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open TMPlaceCore (fast_unsigned cat)
open SmallEraseTM (parameters)
open GridPrinter.Request (switchGates)

def base (A a : ℝ) (z : ℕ) : Circuit (width A a z) := GridPrinter.Request.gates (grid A a z)

theorem base_uniform (A a : ℝ) :
    Generation.Uniform parameters (width A a) (base A a) := by sorry

def actionBit (z : ℕ) := (which z).2.2.1
theorem bit_fast : Fast actionBit := by sorry

def front (A a : ℝ) (d : Bool) (z : ℕ) : Circuit (width A a z) :=
  switchGates d (actionBit z) (grid A a z)

theorem front_true (b : Bool) (x : GridPrinter.Request.Input) :
    switchGates true b x = if !b then dagger (GridPrinter.Request.gates x) else [] := by sorry

theorem uniform (A a : ℝ) (d : Bool) :
    Generation.Uniform parameters (width A a) (front A a d) := by sorry

theorem inverse_uniform (A a : ℝ) (d : Bool) :
    Generation.Uniform parameters (width A a) (fun z => dagger (front A a d z)) := by sorry

theorem switch_label (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    actionBit z = (PulseGrid.traceLabels (L z) dual y (index z)).2.2.1 := by sorry

theorem programmed (A a : ℝ) (d dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    front A a d z = switchGates d (PulseGrid.traceLabels (L z) dual y (index z)).2.2.1
      (grid A a z) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Load TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A Definition 2.1 loader and eraser for a computed clock

The only machine input is a binary integer with numeric problem fields.
The charge of the gate stream itself pays for the unary scale L. Neither
the desired clock value nor any gate descriptions are request fields. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary SmallEraseTM SmallUniform A2TM Toffoli
open TMPlaceCore (cat fast_unsigned)
variable {α : Type} [Data α] {n : α → ℕ} {v : α → ℤ} {p : α → Ix}

def load (n : ℕ) (v : ℤ) : Circuit n := circuit (BitCircuit.code (BitVec.ofInt n v))

def emitDigit (A : Numerators 1) (i : ℕ) (b : Bool) : Tape :=
  if b then recordOne i A else recordOne i A ++ recordOne i A

def emit (A : Numerators 1) (n : ℕ) (v : ℤ) :=
  (List.range n).flatMap (fun i => emitDigit A i ((BitVec.ofInt n v).toNat.testBit i))

theorem emit_stream {p : ℕ} {A : Numerators 1} (h : Accurate (perm (flipPerm 0)) A p)
    (n : ℕ) (v : ℤ) : Stream p (load n v) (emit A n v) := by sorry

theorem fast_word (hn : Small n) (hv : Fast v) :
    Fast (fun x => (BitVec.ofInt (n x) (v x)).toNat) := by sorry

theorem fast_emit {A : Ix → Numerators 1} (hA : Fast A) (hn : Small n) (hv : Fast v)
    (hp : Fast p) : Fast (fun x => emit (A (p x)) (n x) (v x)) := by sorry

abbrev Aux := Ix × ℕ
def feed (L : ℕ → ℕ) (z : ℕ) : Aux := (⟨L z⟩,z)

theorem uniform {L : ℕ → ℕ} {n : Aux → ℕ} {v : Aux → ℤ}
    (hl : Fast L) (hn : Small n) (hv : Fast v) (h : ∀ z, L z ≤ n (feed L z)) :
    Generation.Uniform parameters (fun z => n (feed L z))
      (fun z => load (n (feed L z)) (v (feed L z))) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Pulse Sparse Bridge Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Coherent physical comparison with an all-oscillator circuit

The same elementary controlled gate can be used on all logical rows in
the mathematical reference. Its gate count plays no role in the hardware
bound. The diagonal coefficient includes all modes and both data words.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (Header)
variable {p m k l K B κ τ M N : ℕ} {R : Type} [Encoding R]

def amplitudes (f : Dense p k l κ → R) (x : Vec p k l κ) : Space (width R) :=
  ∑ i, x i • ket (code (f i))

theorem amplitudes_norm {f : Dense p k l κ → R} (hf : Function.Injective f)
    (x : Vec p k l κ) : ‖amplitudes f x‖ = ‖x‖ := by sorry

theorem amplitudes_sub (f : Dense p k l κ → R) (x y : Vec p k l κ) :
    amplitudes f (x-y) = amplitudes f x - amplitudes f y := by sorry

theorem dense_square {f : Dense p k l κ → R} (hf : Function.Injective f)
    (h : width R ≤ N) (C : Circuit N) (A : Kernel p k l κ)
    (hc : ∀ i j, entry h C (f i) (f j) = A i j) (x y : Vec p k l κ) :
    ‖defect C h (amplitudes f x) (amplitudes f y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by sorry

def Realizes (A : Kernel p k l κ) (f : Dense p k l κ → R)
    (h : width R ≤ N) (C : Circuit N) : Prop :=
  Function.Injective f ∧ ∀ i j, entry h C (f i) (f j) = A i j

theorem Realizes.error {A : Kernel p k l κ} {f : Dense p k l κ → R}
    {h : width R ≤ N} {C : Circuit N} (hc : Realizes A f h C) (x y : Vec p k l κ) :
    ‖defect C h (amplitudes f x) (amplitudes f y)‖ = gap A x y := by sorry

theorem reference_first (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) :
    Realizes (ordinary p l K h U c) (before m K B c) (Nat.le_add_right _ _)
      (referenceProgram p l h D) := by sorry

theorem reference_second (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) :
    Realizes (other p k K h U c) (after m K B c) (Nat.le_add_right _ _)
      (referenceProgram p k h D) := by sorry

theorem exact_transfer {A : Kernel p k l κ} {f : Dense p k l κ → R}
    {h : width R ≤ M} {D : Circuit M} (hd : Realizes A f h D)
    {e : width (Basis p m k l κ) ≤ N} {C : Circuit N} (hc : Represents m K A e C)
    {r : ℕ} {x y : Vec p k l κ} (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖ =
      ‖defect D h (amplitudes f x) (amplitudes f y)‖ := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the time field from the same five input sizes

The fractional precision is the linear function prescribed by the
operator-norm error estimate. Extra width, when present, is computed by
a fixed binary algorithm on the same input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters tag parse key parse_fast parse_key)
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Printer (request binary unit full)
variable {A C : ℝ} {P N W : Input → ℕ}

def precision (A C : ℝ) (x : Input) := timePrecision x.2.2.1 A C
def clock (A C : ℝ) (x : Input) := 2*precision A C x+4

theorem precision_fast (A C : ℝ) : Fast (precision A C) := by sorry

theorem clock_fast (A C : ℝ) : Fast (clock A C) := by sorry

theorem precision_le {x : Input} (hL : 1 ≤ x.2.2.1) (h : coefficient A C+1 ≤ x.2.2.1) :
    precision A C x + 3 ≤ x.2.2.1^2 := by sorry

def phase (A C : ℝ) (x : Input) : Circuit (clock A C x+1) :=
  Twos.Phase.program (precision A C x)

theorem phase_uniform (A C : ℝ) :
    Generation.Uniform parameters (fun x => clock A C x+1) (phase A C) := by sorry

theorem phase_inverse (A C : ℝ) :
    Generation.Uniform parameters (fun x => clock A C x+1) (fun x => dagger (phase A C x)) := by sorry

theorem rows_uniform {D : ∀ x : Twos.Item P, Circuit (N x.1+1)}
    (hp : Fast P) (hd : Generation.Uniform (binary (unit tag (Twos.count P))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters (fun x => 2*P x+4+N x) (Twos.table D) := by sorry

def beside (W : Input → ℕ) (F : ∀ x, Circuit (N x)) (x : Input) :=
  place (front (W x) (N x)) (F x)

theorem beside_uniform {F : ∀ x, Circuit (N x)}
    (hW : Fast W) (hN : Fast N) (h : Generation.Uniform parameters N F) :
    Generation.Uniform parameters (fun x => W x+N x) (beside W F) := by sorry

def extend (W : Input → ℕ) (F : ∀ x, Circuit (N x)) (x : Input) :=
  PulseGrid.extendCircuit (Nat.le_add_right (N x) (W x)) (F x)

theorem extend_uniform {F : ∀ x, Circuit (N x)}
    (hW : Fast W) (hN : Fast N) (h : Generation.Uniform parameters N F) :
    Generation.Uniform parameters (fun x => N x+W x) (extend W F) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Duration TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the signed G.1 coefficient, with both fourth-root rescalings

The caller gives an exact rational retained time. The machine evaluates
the sign, the two square roots, the Chebyshev vertex, the envelope, the
commutator coefficients and the outward/returning sign. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
variable {α : Type} [Data α] {L i N : α → ℕ} {c w y : α → ℝ} {v b e : α → Bool}

theorem scale_printable (hy : Exact y) (hn : Fast N) :
    Printable (fun a => PaddedTime.scale (y a) (N a)) := by sorry

theorem invert_fast (hd : Fast b) (hy : Exact y) :
    Fast (fun a => invert (b a) (y a)) := by sorry

theorem shape_printable (hv : Fast v) (hw : Printable w) (hc : Printable c) :
    Printable (fun a => shape (v a) (1+w a) (c a)) := by sorry

theorem value_printable (hc : Printable c) (hb : Fast b) (he : Fast e) :
    Printable (fun a => value (c a) (b a) (e a)) := by sorry

theorem second (L : ℕ) (v : Bool) (x : Code) :
    let w := vertex L x.1
    let c := shape v (1+w) (GridCutoff.g L (arg x.2.2.1 x.2.1 w))
    let t := value c x.2.2.2.2.2.1 x.2.2.2.2.2.2 * w
    (evaluate L v x).2 = if x.2.2.2.1 then -t else t := by sorry

theorem eval_printable {u : α → Code} (hl : Small L) (hp : ∀ a, 1 ≤ L a)
    (hv : Fast v) (hu : Fast u) (hj : ∀ a, (u a).1+1 ≤ 2*L a) :
    Printable (fun a => (evaluate (L a) (v a) (u a)).2) := by sorry

theorem actual_printable (hl : Small L) (hp : ∀ a, 1 ≤ L a) (hi : Fast i)
    (hd : Fast b) (hy : Exact y) (hn : Fast N) :
    Printable (fun a => duration (L a) (invert (b a) (y a))
      (PaddedTime.scale (y a) (N a)) (i a)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Switch Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The printed grid switch on the actual physical spaces -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Model GridPrinter.Request
open PulseGrid PulseCoordinate PulseCompact HaarLoops HaarPulse HaarPulse.Pulse
open HaarQuadrature HaarDynamics FockUnitary
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed

theorem price (A a : ℝ) (d : Bool) (z : ℕ) :
    (front A a d z).length ≤ 4*g z*r z*r z*(κ A a z ^ 2 + 3*κ A a z + 2) := by sorry

def DigitalAction (x : Input) (d q : Bool) (C : Circuit (GridPrinter.Request.width x)) : Prop :=
  let W := digitalWires (GridPrinter.Request.precision x) x.1 x.2.1 (groups x) (rank x)
  let U := gridDFTList (2^GridPrinter.Request.precision x) (States x.1 x.2.1 (groups x) (rank x)) (axesOrder x)
  ∀ v, run C (packGrid x (W v)) = packGrid x (W (switch U d q v))

def InitialAction (x : Input) (d q : Bool) (C : Circuit (GridPrinter.Request.width x)) : Prop :=
  ∀ v : W x.1 x.2.1 (groups x) (rank x),
  let f := fun b => packGrid x (initialGrid (GridPrinter.Request.precision x) x.1 x.2.1 (groups x) (rank x) b v)
  let err := ‖changeDefect (k:=x.1) (l:=x.2.1) (2^GridPrinter.Request.precision x) (axesOrder x) d q v‖
  ‖run C (f d) - f q‖ = err ∧ ‖run (dagger C) (f q) - f d‖ = err

theorem switch_action (x : Input) (d q : Bool) {C : Circuit (GridPrinter.Request.width x)}
    (h : C = switchGates d q x) : DigitalAction x d q C ∧ InitialAction x d q C := by sorry

theorem physical (A a : ℝ) (d dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    let x := grid A a z
    let q := (traceLabels (L z) dual y (index z)).2.2.1
    DigitalAction x d q (front A a d z) ∧ InitialAction x d q (front A a d z) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Pulse Sparse Bridge Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Cost of the clean sparse call on one common data and oscillator register

Header and orientation are compiled constants. Their installation and
erasure are included, even when the two pulse directions alternate.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Raw start local_circuit rowWidth first second first_sparse second_sparse
  Controls control rate)
open PulseSlot (Header)
variable {p m k l K B κ τ M N t T : ℕ}

theorem basis_width (p m k l κ : ℕ) :
    width (Basis p m k l κ) = m*(p+1+4*κ) + (k*(p+1)+l*(p+1)) := by sorry

theorem raw_width (p m k l κ τ : ℕ) :
    width (Raw p m k l κ τ) = τ+7 + width (Basis p m k l κ) := by sorry

def setupRate (p t κ τ : ℕ) :=
  192*4 + 3*(τ+7 + 2*(t*(p+1+4*κ)+((p+1)+(p+1))))

theorem setup_bound (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (p t κ τ : ℕ) :
    setupPrice p (t*K) k l κ τ ≤ K*setupRate p t κ τ := by sorry

def Compared (A : Kernel p k l κ) : Prop :=
  ∃ (R : Type) (_ : Encoding R) (N : ℕ) (h : width R ≤ N) (D : Circuit N)
    (f : Dense p k l κ → R), Realizes A f h D

def Compiled (m K : ℕ) (A : Kernel p k l κ) (n : ℕ) : Prop :=
  Growth K A ∧ Compared A ∧ ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
    C.length ≤ n ∧ Represents m K A e C

theorem Compiled.mono {A : Kernel p k l κ} {n b : ℕ} (hc : Compiled m K A n) (hn : n ≤ b) :
    Compiled m K A b := by sorry

def overhead (p d t T κ τ r : ℕ) := 2*setupRate p t κ τ + rate p d t T κ τ r

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (c : Header τ) :
    Compiled (t*K) K (ordinary p l K h U c)
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by sorry

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (c : Header τ) :
    Compiled (t*K) K (other p k K h U c)
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Ends
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparing and erasing the design on the shared signed query register

The placement leaves the entire clock and all extra work wires in
place. Preparation, adjoint and their cost use the original binary
input sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters)
open Opening (seed width)
open PulseGrid (extend_length extend_action)
open PaddedPhysical (countPower)
open RationalPair (library)
open RawShuffle (space_ready room original perm)
variable {s k l L d j p m n w : ℕ} {W : Input → ℕ}

def registers (a : ℝ) (W : Input → ℕ) (x : Input) := width a x+W x

def setup (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (x : Input) :
    Circuit (clock A C x + registers a W x) :=
  beside (clock A C) (Timed.extend W (RawShuffle.program a dual flip)) x

theorem uniform (A C a : ℝ) (dual flip : Bool) (hw : Fast W) :
    Generation.Uniform parameters (fun x => clock A C x+registers a W x)
      (setup A C a dual flip W) := by sorry

theorem inverse_uniform (A C a : ℝ) (dual flip : Bool) (hw : Fast W) :
    Generation.Uniform parameters (fun x => clock A C x+registers a W x)
      (fun x => dagger (setup A C a dual flip W x)) := by sorry

theorem base_uniform (A C a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (fun x => clock A C x+width a x)
      (setup A C a dual flip (fun _ => 0)) ∧
    Generation.Uniform parameters (fun x => clock A C x+width a x)
      (fun x => dagger (setup A C a dual flip (fun _ => 0) x)) := by sorry

theorem length (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (x : Input) :
    (setup A C a dual flip W x).length = (Opening.gates a dual flip x).length := by sorry

theorem split_inv (e : Layout n m p) (F : Circuit m) (ψ : Space n) (u : Bits p) :
    split e (run (dagger (place e F)) ψ) u = run (dagger F) (split e ψ u) := by sorry

theorem placed (F : Circuit m) (x y : Space m) (h : run F x = y)
    (p w : ℕ) (u : Bits p) :
    let E := front p (m+w)
    let T := place E (PulseGrid.extendCircuit (Nat.le_add_right m w) F)
    let i := Nat.le_add_right m w
    (∀ ψ, split E ψ u = ReachPad i x → split E (run T ψ) u = ReachPad i y) ∧
    (∀ ψ, split E ψ u = ReachPad i y → split E (run (dagger T) ψ) u = ReachPad i x) := by sorry

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (A C a : ℝ) (dual flip : Bool)
    (W : Input → ℕ) (v : HaarPair.Space k l j d) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let h := hj.trans (space_ready e)
    let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
    let i := Nat.le_add_right (width a x) (W x)
    let start := ReachPad i (ReachPad (room k l e h (Nat.le_add_right _ (seed a x))) (original v.val))
    let target := ReachPad i (PulseRoutePlace.transport (perm a x)
      (packets e (Hot.key e hL a) (seededData dual D (Opening.dressed h flip hv))))
    let T := setup A C a dual flip W x
    let E := front (clock A C x) (registers a W x)
    ∀ u, (∀ ψ, split E ψ u = start → split E (run T ψ) u = target) ∧
      (∀ ψ, split E ψ u = target → split E (run (dagger T) ψ) u = start) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A computable signed clock with the physical one-ulp bound

The floor of a general real is not used by the machine. It rounds a
sufficiently accurate rational and clips at the two physical endpoints.
The stored value is exactly fixed by the existing digital clock map. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open PulseCompact (clock clockWord)
variable {α : Type} [Data α] {n : α → ℕ} {z : α → ℤ} {t : α → ℝ}

def limit (n : ℕ) (z : ℤ) := min (max (-((2:ℤ)^n)) z) ((2:ℤ)^n)

theorem limit_fast (hn : Small n) (hz : Fast z) :
    Fast (fun x => limit (n x) (z x)) := by sorry

theorem limit_range (n : ℕ) (z : ℤ) : |limit n z| ≤ 2^n := by sorry

theorem limit_accurate {n : ℕ} {t : ℝ} {z : ℤ} (ht : |t| ≤ 1)
    (hz : AccurateReal t z n) : AccurateReal t (limit n z) n := by sorry

def read (n : ℕ) (z : ℤ) := (z:ℝ)/2^n

theorem word (n : ℕ) (z : ℤ) : clockWord n (read n z) = BitVec.ofInt (n+2) z := by sorry

theorem fixed {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) :
    |read n z| ≤ 1 ∧ clock n (read n z) = read n z := by sorry

theorem machine (hn : Small n) (ht : Printable t) :
    ∃ v : α → ℤ, Fast v ∧ ∀ x,
      |v x| ≤ 2^(n x) ∧ (|t x| ≤ 1 → |read (n x) (v x) - t x| ≤ ((2:ℝ)^n x)⁻¹) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Decoding the additional two-generator contraction sequence

This is the outer linear G.1 word in the original alphabet reduction.
Its exponents, seed length and sample step differ from those of the
inner quartic word. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open GridSymbol
open FourierSchur.Pulse
variable {i J L : ℕ}

def zeta (L : ℕ) := ((L:ℝ)^(gridExponent 5))⁻¹
def iterations (L : ℕ) := 2*(L^2 * L^(gridExponent 5))^2
def vertex (L j : ℕ) := scale L (j+1) (zeta L)
def size (J : ℕ) := J*2
def block (J : ℕ) := size J + size J
def total (L : ℕ) := (2*L-1)*block (iterations L)

theorem iterations_eq (L : ℕ) : steps L 1 (zeta L) = iterations L := by sorry

def arg (e : Bool) (m : ℕ) (w : ℝ) := max (-1) ((if e then 1 else 0) -
  (m+1:ℝ)*w*(1+w))

def amplitude (L : ℕ) (e : Bool) (m : ℕ) (w : ℝ) :=
  (1+w)*w*GridCutoff.g L (arg e m w)*(1/2)

def seed (L : ℕ) := linearSeed (GridCutoff.g L)
  (QueryPulse.signal profiles amplitudes) (indices 2)
def seeds (L : ℕ) (e : Bool) (w : ℝ) (m : ℕ) : Word (Fin 2) :=
  [(0,amplitude L e m w),(1,amplitude L e m w)]
def segment (L J : ℕ) (w : ℝ) (e : Bool) : Word (Fin 2) :=
  gridWord (seed L) J 1 0 (if e then 1 else 0) w

theorem segment_eq (L J : ℕ) (w : ℝ) (e : Bool) :
    segment L J w e = (List.range J).flatMap (seeds L e w) := by sorry

theorem seeds_len (L : ℕ) (e : Bool) (w : ℝ) (m : ℕ) :
    (seeds L e w m).length = 2 := by sorry

theorem segment_len (L J : ℕ) (w : ℝ) (e : Bool) :
    (segment L J w e).length = size J := by sorry

def label (b : Bool) : Fin 2 := if b then 1 else 0
def side (j : ℕ) := decide (j%2=1)

theorem segment_at (L : ℕ) (w : ℝ) (e : Bool) (hi : i < size J) :
    (segment L J w e)[i]? = some (label (side i),amplitude L e (i/2) w) := by sorry

def roundWord (L j : ℕ) :=
  let G := segment L (iterations L) (vertex L j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

theorem expansion (L : ℕ) (y : ℝ) :
    program L y = DuhamelTangent.scaled y
      ((List.range (2*L-1)).flatMap (roundWord L)).reverse := by sorry

theorem round_len (L j : ℕ) : (roundWord L j).length = block (iterations L) := by sorry

theorem count (L : ℕ) (y : ℝ) : (program L y).length = total L := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Charging the mass that lies outside a moving capacity cut

This estimate applies to any intermediate dense targets. They need
not lie in the subspace of modes reachable by the discrete gates.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
variable {p m k l K κ N M r : ℕ} {A : Kernel p k l κ}
variable {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}

theorem Compared.square (hc : Compared A) (x y : Vec p k l κ) :
    gap A x y ^ 2 = ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by sorry

theorem Compared.left (hc : Compared A) (z x y : Vec p k l κ) :
    gap A z y ≤ ‖z-x‖ + gap A x y := by sorry

def tail (r : ℕ) (x : Vec p k l κ) := ‖x-project r x‖

theorem decompose (r : ℕ) (x : Vec p k l κ) :
    ‖project r x‖^2 + tail r x ^ 2 = ‖x‖^2 := by sorry

theorem step_charge (hc : Represents m K A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (x y : Vec p k l κ) :
    ‖defect C e (encode m (project r x)) (encode m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A x y)^2 := by sorry

theorem budget_step {n D d L t s a : ℝ}
    (hn : 0 ≤ n) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (htL : t ≤ L) (hD : D^2 ≤ n * (L^2 - t^2))
    (h : d^2 + s^2 ≤ (t+a)^2) :
    s ≤ L+a ∧ (D+d)^2 ≤ (n+1) * ((L+a)^2 - s^2) := by sorry

theorem merge (a : ℕ) {h : a ≤ N} {j : a ≤ M} (U : Circuit N) (V : Circuit M) :
    ∃ W : Circuit (max N M), W.length = U.length + V.length ∧
      ∀ x y z : Space a,
        ‖defect W (h.trans (le_max_left N M)) x z‖ ≤ ‖defect U h x y‖ + ‖defect V j y z‖ := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One opening, an entire signed time table and one closing

The query width and the size of every control field are shared by the
three printed lists. Only the two outer lists contain the preparation
and uncomputation, even when a sign bit is read twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters tag)
open Printer (binary unit)
open PaddedPhysical (countPower)
open RationalPair (library)
open RawShuffle (space_ready room original perm)
variable {s k l L d j n p : ℕ} {A C a : ℝ} {dual flip : Bool} {W : Input → ℕ}

def wrap (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ)
    (U : ∀ x, Circuit (clock A C x+registers a W x)) (x : Input) :=
  setup A C a dual flip W x ++ U x ++ dagger (setup A C a dual flip W x)

theorem wrap_uniform {U : ∀ x, Circuit (clock A C x+registers a W x)}
    (dual flip : Bool) (hw : Fast W)
    (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters _ (wrap A C a dual flip W U) := by sorry

abbrev Row (A C : ℝ) := Twos.Item (precision A C)
abbrev Local (A C a : ℝ) (W : Input → ℕ) :=
  ∀ z : Row A C, Circuit (registers a W z.1+1)

def gates (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (D : Local A C a W) :=
  wrap A C a dual flip W (Twos.table (p:=precision A C) (N:=registers a W) D)

variable {D : Local A C a W}

theorem generated (dual flip : Bool) (hw : Fast W)
    (hd : Generation.Uniform (binary (unit tag (Twos.count (precision A C)))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters _ (gates A C a dual flip W D) := by sorry

theorem inverse_generated (dual flip : Bool) (hw : Fast W)
    (hd : Generation.Uniform (binary (unit tag (Twos.count (precision A C)))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters _ (fun x => dagger (gates A C a dual flip W D x)) := by sorry

theorem cost (dual flip : Bool) (x : Input) (B : ℕ) (hb : 1 ≤ Opening.b x)
    (hc : ∀ i, (D ⟨x,i⟩).length ≤ B) :
    (gates A C a dual flip W D x).length ≤
      2*((if flip then parityCost x.1 (Opening.b x) else 0) +
        VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a) +
      (precision A C x+3)*B := by sorry

def encoded (e : s = 2^HaarFinalParam.bits L countPower d) (hL : 240 ≤ L)
    (hj : j ≤ d) (a : ℝ) (dual flip : Bool) (v : State k l j d) :
    Space (Opening.width a (k,l,L,d,j)) :=
  let h := hj.trans (space_ready e)
  let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
  PulseRoutePlace.transport (perm a (k,l,L,d,j))
    (packets e (Hot.key e hL a)
      (seededData dual (library.sampler e hL a) (Opening.dressed h flip hv)))

theorem split_error (E : Layout (p+n) n p) (F : Circuit n) (U : Circuit (p+n))
    (ψ : Space (p+n)) (t : Bits p) (y : Space n) :
    ‖split E (run (place E F ++ U ++ dagger (place E F)) ψ) t - y‖ =
      ‖split E (run U (run (place E F) ψ)) t - run F y‖ := by sorry

theorem raw_error (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ)
    (U : ∀ x, Circuit (clock A C x+registers a W x)) (v : State k l j d) :
    let x := (k,l,L,d,j)
    let h := hj.trans (space_ready e)
    let i : Opening.width a x ≤ registers a W x := Nat.le_add_right _ _
    let hw := room k l e h (Nat.le_add_right _ (Opening.seed a x))
    let E := front (clock A C x) (registers a W x)
    ∀ ψ t, ‖split E (run (wrap A C a dual flip W U x) ψ) t -
      ReachPad (hw.trans i) (original v.val)‖ =
      ‖split E (run (U x) (run (setup A C a dual flip W x) ψ)) t -
        ReachPad i (encoded e hL hj a dual flip v)‖ := by sorry

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A complete signed pulse clock and its inverse, including physical precision -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model A2TM EffectiveLibraryBits SmallEraseTM
open PulseCompact (clock clockWord)
open NandCompiler (ket zeros)

def Prepared (n : ℕ) (t : ℝ) (C : Circuit (n+2)) : Prop :=
  n+2 ≤ C.length ∧ C.length ≤ 2*(n+2) ∧
  ∃ s : ℝ, |s| ≤ 1 ∧ clock n s = s ∧
    (|t| ≤ 1 → |s-t| ≤ ((2:ℝ)^n)⁻¹) ∧
    run C (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n s)) ∧
    run (dagger C) (ket (BitCircuit.code (clockWord n s))) = ket (zeros (n+2))

theorem ready {n : ℕ} {v : ℤ} {t : ℝ} (hr : |v| ≤ 2^n)
    (he : |t| ≤ 1 → |read n v - t| ≤ ((2:ℝ)^n)⁻¹) :
    Prepared n t (load (n+2) v) := by sorry

theorem generate {L : ℕ → ℕ} {n : Aux → ℕ} {t : Aux → ℝ}
    (hl : Fast L) (hn : Small n) (ht : Printable t) (h : ∀ z, L z ≤ n (feed L z)) :
    ∃ C : ∀ z, Circuit (n (feed L z)+2),
      Generation.Uniform parameters _ C ∧
      Generation.Uniform parameters _ (fun z => dagger (C z)) ∧
      ∀ z, Prepared (n (feed L z)) (t (feed L z)) (C z) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Chronological addressing of all padded contractions, including every repeated word -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open FourierSchur.Pulse
variable {i j L n : ℕ}

abbrev Code := ℕ × ℕ × Bool × Bool × Bool

def item (J j i : ℕ) : Code :=
  let r := reverseIndex (size J) i
  (j,r/2,endpoint (startsAtOne j) (size J) i,returning (size J) i,side r)

def decode (L i : ℕ) : Code :=
  let z := total L-1-i
  let J := iterations L
  item J (z/block J) (z%block J)

def amp (L : ℕ) (x : Code) := amplitude L x.2.2.1 x.2.1 (vertex L x.1)
def factor (L : ℕ) (x : Code) := if x.2.2.2.1 then -(amp L x) else amp L x
def pair (L : ℕ) (x : Code) := (label x.2.2.2.2, factor L x)

theorem factor_eq (L : ℕ) (x : Code) :
    pair L x = reflect x.2.2.2.1 (label x.2.2.2.2, amp L x) := by sorry

theorem round_at (L j : ℕ) (hi : i < block (iterations L)) :
    (roundWord L j)[i]? = some (pair L (item (iterations L) j i)) := by sorry

theorem program_at (y : ℝ) (hi : i < total L) :
    (program L y)[i]? =
      some (label (decode L i).2.2.2.2, factor L (decode L i)*y) := by sorry

theorem copies_eq (u : Word (Fin 2)) (n : ℕ) :
    copies u n = (List.range n).flatMap (fun _ => u) := by sorry

def length (L : ℕ) (A C : ℝ) := rounds L A C * total L
def slot (L i : ℕ) := decode L (i%total L)
def time (L : ℕ) (A C y : ℝ) (i : ℕ) := factor L (slot L i)*(y/rounds L A C)
def switch (L i : ℕ) := (slot L i).2.2.2.2

theorem length_eq (L : ℕ) (A C y : ℝ) : (sequence L A C y).length = length L A C := by sorry

theorem sequence_at (A C y : ℝ) (hi : i < length L A C) :
    (sequence L A C y)[i]? = some (label (switch L i),time L A C y i) := by sorry

theorem amplitude_nonneg (L : ℕ) (x : Code) : 0 ≤ amp L x := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A single physical circuit for every dense trajectory

At step i the comparison uses capacity r+iK where r is the initial
reserve. Both the common circuit and its gate count are independent of
the chosen amplitudes and intermediate targets.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open Finset
variable {p m k l K κ N r t : ℕ}

def costAlong (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :=
  ∑ i ∈ range t, gap (A i) (x i) (x (i+1))

theorem cost_succ (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :
    costAlong A x (t+1) = costAlong A x t + gap (A t) (x t) (x (t+1)) := by sorry

theorem cost_nonneg (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :
    0 ≤ costAlong A x t := by sorry

def Track (r K t : ℕ) (A : ℕ → Kernel p k l κ)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ x : ℕ → Vec p k l κ, Small r (x 0) →
    (tail (r+t*K) (x t) ≤ costAlong A x t ∧
      ‖defect C e (encode m (x 0)) (encode m (project (r+t*K) (x t)))‖^2 ≤
        (t:ℝ) * (costAlong A x t ^ 2 - tail (r+t*K) (x t) ^ 2)) ∧
    ((∀ i, i ≤ t → Small (r+i*K) (x i)) →
      ‖defect C e (encode m (x 0)) (encode m (x t))‖ ≤ costAlong A x t)

theorem track_base (m r K : ℕ) (A : ℕ → Kernel p k l κ) :
    Track r K 0 A (le_refl (width (Basis p m k l κ))) [] := by sorry

theorem trajectory (r K t m : ℕ) (A : ℕ → Kernel p k l κ) (n : ℕ → ℕ)
    (hm : r + t*K ≤ m) (hc : ∀ i < t, Compiled m K (A i) (n i)) :
    ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
      C.length ≤ ∑ i ∈ range t, n i ∧ Track r K t A e C := by sorry

theorem Track.projected {A : ℕ → Kernel p k l κ} {e : width (Basis p m k l κ) ≤ N}
    {C : Circuit N} (hc : Track r K t A e C) (x : ℕ → Vec p k l κ)
    (hx : Small r (x 0)) :
    ‖defect C e (encode m (x 0)) (encode m (project (r+t*K) (x t)))‖ ≤
      Real.sqrt t * costAlong A x t := by sorry

theorem Track.endpoint {A : ℕ → Kernel p k l κ} {e : width (Basis p m k l κ) ≤ N}
    {C : Circuit N} (hc : Track r K t A e C) (x : ℕ → Vec p k l κ)
    (hx : Small r (x 0)) (hy : Small (r+t*K) (x t)) :
    ‖defect C e (encode m (x 0)) (encode m (x t))‖ ≤
      Real.sqrt t * costAlong A x t := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Amplitude and reference error for the emitted gate list -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Model Control PulseCompact
open PaddedPhysical (countPower)
open GridPrinter.Request (Input)
open PulseSlot.Signed (weights decode duration decoded)
open RawShuffle (original space_ready letters room)
open scoped Classical Real
variable {s k l L d j : ℕ} {A C a δ : ℝ} {W : Input → ℕ} {D : Local A C a W}

theorem wireRoom (e : s = 2^HaarFinalParam.bits L countPower d) (hj : j ≤ d)
    (a : ℝ) (W : Input → ℕ) (k l : ℕ) :
    letters k l j ≤ registers a W (k,l,L,d,j) := by sorry

def initial (v : State k l j d) := original v.val

theorem result (dual : Bool) (t : ℝ) (v : State k l j d) :
    initial (evolution k l j d dual t v) =
      original (QueryPrecision.evolution (fullHamiltonian k l j dual) d t v.val) := by sorry

abbrev Family (A C a : ℝ) (W : Input → ℕ) :=
  ∀ z : Row A C, Circuit (registers a W z.1)

def localError (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (k l : ℕ) (dual flip : Bool)
    (V : Family A C a W) (δ : ℝ) : Prop :=
  let x := (k,l,L,d,j)
  let hw : Opening.width a x ≤ registers a W x := Nat.le_add_right _ _
  let f := fun v : State k l j d => encoded e hL hj a dual flip v
  ∀ i v, ‖defect (V ⟨x,i⟩) hw (f v)
    (f (evolution k l j d dual (weights (precision A C x) i) v))‖ ≤ ‖v‖ * δ

theorem accumulated (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hδ : 0 ≤ δ) (he : localError e hL hj k l dual flip V δ) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, split E ψ t = ReachPad hw (initial v) →
    ‖split E (run (gates A C a dual flip W D x) ψ) t -
      ReachPad hw (initial (evolution k l j d dual (decode (precision A C x) t) v))‖ ≤
        ‖v‖ * (((precision A C x+3:ℕ):ℝ)*δ) := by sorry

theorem query (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, (v ≠ 0 → |PulseSlot.Signed.duration (precision A C x) t| ≤ 1) →
      split E ψ t = ReachPad hw (initial v) →
      ‖split E (run (gates A C a dual flip W D x) ψ) t -
        ReachPad hw (initial (evolution k l j d dual (PulseSlot.Signed.duration (precision A C x) t) v))‖ ≤
        ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The charged physical clock in the tensor evolution estimate

This version consumes the actual output of the time loader. No exact
comparison with the real floor map at a discontinuity is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open NandCompiler (ket zeros)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {g r b n q τ : ℕ} {s t : ℝ}

theorem tensor_bound (p : Pulse g r) (a : Fin g) (u : Point g r)
    (he : |s-t| ≤ ((2:ℝ)^τ)⁻¹) (hn : n ≤ b^2) (hz : u ∉ bad p (q/2))
    (v : V n (2*r)) :
    ‖applyTensor n p a s u v - applyTensor n p a t u v‖ ≤
      ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))) := by sorry

def Acts (τ : ℕ) (t : ℝ) (C : Circuit (τ+2)) : Prop :=
  ∃ s : ℝ, |s| ≤ 1 ∧ clock τ s = s ∧ |s-t| ≤ ((2:ℝ)^τ)⁻¹ ∧
    run C (ket (zeros (τ+2))) = ket (code (clockWord τ s)) ∧
    run (dagger C) (ket (code (clockWord τ s))) = ket (zeros (τ+2)) ∧
    ∀ (g r b n q : ℕ) (p : Pulse g r) (a : Fin g) (u : Point g r),
      n ≤ b^2 → u ∉ bad p (q/2) → ∀ v : V n (2*r),
        ‖applyTensor n p a (clock τ s) u v - applyTensor n p a t u v‖ ≤
          ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)))

theorem acts {C : Circuit (τ+2)} (hc : Prepared τ t C) (ht : |t| ≤ 1) : Acts τ t C := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A machine for the outer angle factor and the parity-conjugation bit -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open GridPrinter (fadd fmul)
open GridSymbol
open scoped Real
variable {α : Type} [Data α] {i j L J : α → ℕ}

theorem fast_iterations : Fast iterations := by sorry

theorem fast_size : Fast size := by sorry

theorem fast_block : Fast block := by sorry

theorem fast_total : Fast total := by sorry

theorem fast_rounds (A C : ℝ) : Fast (fun L => rounds L A C) := by sorry

theorem fast_length (A C : ℝ) : Fast (fun L => length L A C) := by sorry

theorem fast_item (hJ : Fast J) (hj : Fast j) (hi : Fast i) :
    Fast (fun x => item (J x) (j x) (i x)) := by sorry

theorem fast_decode (hL : Fast L) (hi : Fast i) : Fast (fun x => decode (L x) (i x)) := by sorry

theorem fast_slot (hL : Fast L) (hi : Fast i) : Fast (fun x => slot (L x) (i x)) := by sorry

theorem fast_switch (hL : Fast L) (hi : Fast i) :
    Fast (fun x => switch (L x) (i x)) := by sorry

theorem vertex_index {L : ℕ} (hL : 1 ≤ L) (i : ℕ) : (decode L i).1+1 ≤ 2*L := by sorry

theorem vertex_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hf : Fast j) (hj : ∀ x, j x+1 ≤ 2*L x) :
    Printable (fun x => vertex (L x) (j x)) := by sorry

theorem amp_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x) (hi : Fast i) :
    Printable (fun x => amp (L x) (slot (L x) (i x))) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# All retained occupation digits, with one common unitary convention

A digit is not reset on reuse. Zero is sent to the prepared four-axis
Gaussian. The other columns of the same preparation circuit give a
complete orthonormal basis, including when the data are entangled.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (unfuse fuse)
open PulseSparsePlace (signal fields recover recover_signal lanes Planes withRow
  withRow_apply rotate rotate_run rotate_length rowWidth fourier localVacuum)
open PulseRoutePlace (DataRow)
open PulseCompact (gridBits defect)
open PulseSlot (Header)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
variable {k m B κ τ M u : ℕ}

def digitBits (x : Word (4*κ)) : Bits (gridBits 1 1 κ) :=
  code (fields (unfuse x) false,fields (unfuse x) true) ∘ lanes κ

theorem digit_inj (κ : ℕ) : Function.Injective (digitBits (κ:=κ)) := by sorry

theorem digit_zero (κ : ℕ) : digitBits (κ:=κ) 0 = zeros _ := by sorry

def digitEquiv (κ : ℕ) : Word (4*κ) ≃ Bits (gridBits 1 1 κ) :=
  Equiv.ofBijective digitBits (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨digit_inj _,?_⟩
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [gridBits,width_function,PulseGrid.axes]
    change 2^(4*κ) = 2^(4*(1*1)*1*κ)
    simp)

theorem digit_row (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    withRow (κ:=κ) c x (ket (digitBits a)) = ket (code (signal c a,x)) := by sorry

def column (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : Word (4*κ)) :=
  run (P ++ fourier κ q) (ket (digitBits a))

theorem column_inner (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    ⟪column P q a,column P q b⟫_ℂ = if a = b then 1 else 0 := by sorry

def rowChange (k m B τ : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :=
  rotate k m B κ τ (P ++ fourier κ q)

theorem retained (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    run (rowChange k m B τ P q) (ket (code (signal c a,x))) =
      withRow (κ:=κ) c x (column P q a) := by sorry

theorem returned (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    run (dagger (rowChange k m B τ P q)) (withRow (κ:=κ) c x (column P q a)) =
      ket (code (signal c a,x)) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retained time query on arbitrary reference systems

The attributed physical width, gate count, family of generated lists
and error estimate all refer to the same program. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Model PulseCompact Control
open PaddedPhysical (countPower)
open GridPrinter.Request (Input)
open RawShuffle (original letters)
open scoped Classical Real
universe u
variable {s k l L d j : ℕ} {A C a : ℝ} {W : Input → ℕ} {D : Local A C a W}

theorem reference (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let p := precision A C x
    let hw := wireRoom e hj a W k l
    ∀ (I : Type u) (v : I → Bits (2*p+4) → State k l j d),
      (∀ i b, v i b ≠ 0 → |PulseSlot.Signed.duration p b| ≤ 1) →
      HasSum (fun i => ∑ b, ‖v i b‖^2) 1 →
      let y := fun i b => evolution k l j d dual (PulseSlot.Signed.duration p b) (v i b)
      let errors := fun i => ‖defect (gates A C a dual flip W D x)
        (Nat.add_le_add_left hw (clock A C x)) (input initial (v i)) (input initial (y i))‖^2
      Summable errors ∧ √(∑' i, errors i) ≤ Real.exp (-A*L) := by sorry

theorem physical (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, (v ≠ 0 → |PulseSlot.Signed.duration (precision A C x) t| ≤ 1) →
      split E ψ t = ReachPad hw (original v.val) →
      ‖split E (run (gates A C a dual flip W D x) ψ) t -
        ReachPad hw (original (QueryPrecision.evolution (fullHamiltonian k l j dual) d
          (PulseSlot.Signed.duration (precision A C x) t) v.val))‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Outer Duration
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Timing the inner quartic pulses of every outer contraction

The cutoff may vanish exactly. No numerical zero test on a computed real
is needed: the sign is determined from a rational and the known reversal
bit. When the envelope is zero the entire inner duration vanishes for
either choice of the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
variable {α : Type} [Data α] {i j L N : α → ℕ} {y m : α → ℝ}

def signed (L : ℕ) (A C y : ℝ) (i : ℕ) :=
  if (slot L i).2.2.2.1 then -(y/rounds L A C) else y/rounds L A C

theorem time_eq (L : ℕ) (A C y : ℝ) (i : ℕ) :
    time L A C y i = amp L (slot L i)*signed L A C y i := by sorry

theorem exact_signed (hl : Fast L) (hi : Fast i) (hy : Exact y) (A C : ℝ) :
    Exact (fun x => signed (L x) A C (y x) (i x)) := by sorry

theorem sign_rule {m : ℝ} (hm : 0 ≤ m) (L i N : ℕ) (dual : Bool) (y : ℝ) :
    duration L (invert dual (m*y)) (PaddedTime.scale (m*y) N) i =
    duration L (invert dual y) (Real.sqrt (Real.sqrt (m*(|y|/N)))) i := by sorry

theorem inner_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hi : Fast i) (hy : Exact y) (hn : Fast N) (hm : Printable m)
    (hm' : ∀ x, 0 ≤ m x) (dual : Bool) :
    Printable (fun x => duration (L x) (invert dual (m x*y x))
      (PaddedTime.scale (m x*y x) (N x)) (i x)) := by sorry

theorem printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hi : Fast i) (hj : Fast j) (hy : Exact y) (hn : Fast N) (A C : ℝ) :
    Printable (fun x => duration (L x) (invert true (time (L x) A C (y x) (j x)))
      (PaddedTime.scale (time (L x) A C (y x) (j x)) (N x)) (i x)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The digital gate in one reusable oscillator basis, including arbitrary correlations -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (signal withRow rowWidth localCost localVacuum fourier fourier_cost rotate_length
  Aligned InBasis conjugate groupCost digital Local)
open PulseRoutePlace (DataRow)
open PulseCompact (gridBits totalWidth defect)
open PulseSlot (Header)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
variable {k m K B κ τ M N u b : ℕ}

def Gaussian (u : ℕ) (P : Circuit (gridBits 1 1 (2*u))) : Prop :=
  P.length ≤ prepPrice u 1 1 ∧ ‖run P (ket (zeros _)) - bank (2*u) 1 1‖ ≤ prepError u 1 1

theorem gaussian (hu : 2 ≤ u) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P := by sorry

theorem Gaussian.vacuum {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) (q : Bool) :
    ‖column P q 0 - localVacuum (2*u) q‖ ≤ prepError u 1 1 := by sorry

theorem Gaussian.aligned {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) (q : Bool) :
    Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q (rowChange k m B τ P q) := by sorry

theorem Gaussian.length {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (k m B τ : ℕ) (q : Bool) : (rowChange k m B τ P q).length ≤ localCost u := by sorry

abbrev LocalState (k m B κ : ℕ) := EuclideanSpace ℂ (Word (4*κ) × DataRow 0 k m B)

def digits (c : Header τ) (x : LocalState k m B κ) :=
  ∑ i, x i • ket (code (signal c i.1,i.2))

def coordinates (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :=
  ∑ i, x i • withRow (κ:=κ) c i.2 (column P q i.1)

theorem coherent_retained (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :
    run (rowChange k m B τ P q) (digits c x) = coordinates P q c x := by sorry

theorem coherent_returned (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :
    run (dagger (rowChange k m B τ P q)) (coordinates P q c x) = digits c x := by sorry

def Rotation (k m : ℕ) (hb : 2 ≤ b) (P : Circuit (gridBits 1 1 (2*u))) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N)
    (e : rowWidth k m (b^2) (2*u) τ ≤ M) (W : Circuit M) : Prop :=
  ∃ V : Circuit M, InBasis (rowChange k m (b^2) τ P q) e V W ∧
    PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V

theorem Rotation.local_ok {hb : 2 ≤ b} {P : Circuit (gridBits 1 1 (2*u))} {q : Bool}
    {h : totalWidth K 1 b (2*u) τ ≤ N} {U : Circuit N}
    {e : rowWidth k m (b^2) (2*u) τ ≤ M} {W : Circuit M}
    (hw : Rotation k m hb P q h U e W) (hp : Gaussian u P) :
    Local k m hb q h U e W := by sorry

theorem Rotation.all_columns {hb : 2 ≤ b} {P : Circuit (gridBits 1 1 (2*u))} {q : Bool}
    {h : totalWidth K 1 b (2*u) τ ≤ N} {U : Circuit N}
    {e : rowWidth k m (b^2) (2*u) τ ≤ M} {W : Circuit M}
    (hw : Rotation k m hb P q h U e W) :
    ∃ V : Circuit M, PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∀ (c : Header τ) (x y : LocalState k m (b^2) (2*u)),
      ‖defect W e (digits c x) (digits c y)‖ =
        ‖defect V e (coordinates P q c x) (coordinates P q c y)‖ := by sorry

theorem local_gate (k m : ℕ) (hb : 2 ≤ b) {P : Circuit (gridBits 1 1 (2*u))}
    (hp : Gaussian u P) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      W.length ≤ groupCost k m K b u τ U.length ∧ Rotation k m hb P q h U e W := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 on all parameters of a physical sparse oscillator row

A sparse slot has exactly four axes.  All four digits lie between the
signal header and the data record.  The code below computes the offsets
from the binary widths and leaves every other wire untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}

abbrev fourWidth (k m B p τ : ℕ) := width (Header τ)+4*(p+1)+width (DataRow 0 k m B)

def fourAxis (p : ℕ) (q : Bool) : Circuit (4*(p+1)) :=
  if q then gridBank 3 p else []

def fourRow (k m B p τ : ℕ) (q : Bool) : Circuit (fourWidth k m B p τ) :=
  place (flat _ _) (SchurControl.carry (width (Header τ)) (fourAxis p q))

theorem fourWidth_eq (k m B p τ : ℕ) : fourWidth k m B p τ = rowWidth k m B (p+1) τ := by sorry

theorem fourRow_length (k m B p τ : ℕ) (q : Bool) :
    (fourRow k m B p τ q).length ≤ 4*((p+1)^2+3*(p+1)+2) := by sorry

theorem header_fast {t : ℕ → ℕ} (ht : Fast t) : Fast (fun i => width (Header (t i))) := by sorry

theorem data_fast {u v z : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hz : Fast z) :
    Fast (fun i => width (DataRow 0 (u i) (v i) (z i))) := by sorry

theorem uniform_fourAxis {v : ℕ → ℕ} (hv : Fast v) (q : Bool) :
    Generation.Uniform parameters (fun i => 4*(v i+1)) (fun i => fourAxis (v i) q) := by sorry

theorem uniform_fourRow {w u v z t : ℕ → ℕ} (hw : Fast w) (hu : Fast u) (hv : Fast v)
    (hz : Fast z) (ht : Fast t) (q : Bool) :
    Generation.Uniform parameters (fun i => fourWidth (w i) (u i) (z i) (v i) (t i))
      (fun i => fourRow (w i) (u i) (z i) (v i) (t i) q) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Signal Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An explicit CNOT list protecting all clock and signal bits of a pulse

The signal is the leading interval of the row. The copy never touches
the word registers or the workspace of the row processor. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model PulseSlot NandCompiler
open Toffoli (basis flipAt flip_other flip_same)
open SmallUniform (controlNot controlNot_action)
open Control (place flat)
open scoped InnerProductSpace
variable {M s n : ℕ}

def link (h : s ≤ M) (i : Fin s) : Gate (M+s) :=
  controlNot (left M s (Fin.castLE h i)) (right M s i) (separate M s _ i)

theorem setting (h : s ≤ M) (i : Fin s) (x : Bits M) (y : Bits s) :
    run [link h i] (ket (join x y)) =
      ket (join x (Function.update y i (y i ^^ x (Fin.castLE h i)))) := by sorry

def loc (hs : 1 ≤ s) (i : ℕ) : Fin s := ⟨min i (s-1),by omega⟩
def row (hs : 1 ≤ s) (h : s ≤ M) (i : ℕ) := [link h (loc hs i)]
def partialCopy (hs : 1 ≤ s) (h : s ≤ M) (n : ℕ) := (List.range n).flatMap (row hs h)
def program (hs : 1 ≤ s) (h : s ≤ M) := partialCopy hs h s

def upto (h : s ≤ M) (n : ℕ) (x : Bits M) : Bits s :=
  fun i => if i.val < n then x (Fin.castLE h i) else false

theorem advance (hs : 1 ≤ s) (h : s ≤ M) (hn : n < s) (x : Bits M) :
    Function.update (upto h n x) (loc hs n)
      (upto h n x (loc hs n) ^^ x (Fin.castLE h (loc hs n))) = upto h (n+1) x := by sorry

theorem partial_action (hs : 1 ≤ s) (h : s ≤ M) (hn : n ≤ s) (x : Bits M) :
    run (partialCopy hs h n) (ket (join x (zeros s))) = ket (join x (upto h n x)) := by sorry

theorem action (hs : 1 ≤ s) (h : s ≤ M) (x : Bits M) :
    run (program hs h) (ket (join x (zeros s))) = ket (join x (x ∘ Fin.castLE h)) := by sorry

theorem length (hs : 1 ≤ s) (h : s ≤ M) : (program hs h).length = s := by sorry

def protect (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :=
  program hs h ++ place (flat M s) V ++ dagger (program hs h)

theorem exact_protection (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :
    protectedRow (Fin.castLE h) V (protect hs h V) := by sorry

theorem protect_length (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :
    (protect hs h V).length = V.length+2*s := by sorry

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Sparse Bridge Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Sparse implementation of the digital addressing stage of Algorithm 7.2

One Gaussian preparation list works for all steps, also when the chosen
word and coordinate basis vary. The local digital circuit and every
signed time word are supplied once. No gate depends on input amplitudes.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth groupCost rate rate_mono)
open PulseCompact (gridBits totalWidth defect)
open PulseSlot (header)
open HaarDynamics (PulseChoice)
variable {p m k l K τ M N u t T : ℕ}

def PulseKernel (p k l m : ℕ) (hT : 0 < T) (P : Circuit (gridBits 1 1 (2*u)))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) (A : Kernel p k l (2*u)) : Prop :=
  if y.1 then
    ∃ M, ∃ e : rowWidth l m ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Rotation l m (by omega) P y.2.2.1 h U e W ∧
      A = other p k K e W (header dual y s)
  else
    ∃ M, ∃ e : rowWidth k m ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Rotation k m (by omega) P y.2.2.1 h U e W ∧
      A = ordinary p l K e W (header dual y s)

def pulseRate (p k l K t T u τ r : ℕ) :=
  overhead p (Nat.clog 2 K) t T (2*u) τ
    (max (groupCost k (t*K) K (2*T) u τ r) (groupCost l (t*K) K (2*T) u τ r))

theorem pulse (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) {P : Circuit (gridBits 1 1 (2*u))}
    (hp : Gaussian u P) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ A, PulseKernel p k l (t*K) hT P dual y s h U A ∧
      Compiled (t*K) K A (K * pulseRate p k l K t T u τ U.length) := by sorry

theorem schedule (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u)
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P ∧
      ∀ (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)),
      ∃ A : ℕ → Kernel p k l (2*u),
        (∀ i, PulseKernel p k l (t*K) hT P dual (y i) (s i) h U (A i)) ∧
        ∃ M, ∃ e : width (Basis p (t*K) k l (2*u)) ≤ M, ∃ C : Circuit M,
          C.length ≤ t*(K * pulseRate p k l K t T u τ U.length) ∧
          Track 0 K t A e C := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Move
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Readdressing an entire coherent register inside arbitrary spectator wires -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open Control (pack pack_left pack_right split_pack place_run)
open GridFlagAux (turn)
variable {a b N M : ℕ}

def embedWires (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a) : Fin N ≃ Fin M :=
  u.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin a))).trans v)

theorem embedWires_read (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a)
    (y : Bits a) (z : Bits m) :
    pack v y z ∘ embedWires e u v = pack u y (z ∘ e) := by sorry

theorem embedWires_split (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a)
    (ψ : Space N) (y : Bits a) :
    split v (transport (embedWires e u v) ψ) y = transport e (split u ψ y) := by sorry

theorem embedWires_run {e : Fin n ≃ Fin m} {C : Circuit n} {D : Circuit m}
    (h : ∀ x, run D (transport e x) = transport e (run C x))
    (u : Layout N n a) (v : Layout M m a) (ψ : Space N) :
    run (place v D) (transport (embedWires e u v) ψ) =
      transport (embedWires e u v) (run (place u C) ψ) := by sorry

theorem transport_comp {l : ℕ} (e : Fin n ≃ Fin m) (f : Fin m ≃ Fin l) (ψ : Space n) :
    transport (e.trans f) ψ = transport f (transport e ψ) := by sorry

theorem transport_dagger {e : Fin n ≃ Fin m} {C : Circuit n} {D : Circuit m}
    (h : ∀ x, run D (transport e x) = transport e (run C x)) (ψ : Space n) :
    run (dagger D) (transport e ψ) = transport e (run (dagger C) ψ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Signal TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform binary machine for protecting an arbitrary leading signal range -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_le nat_sub)
open SmallUniform (rows indexed uniform_range uniform_two print_perm binary_k)
open SmallEraseTM (parameters)
open NandCompiler (left right separate)
open Toffoli (perm cx)
open GridPrinter (fadd fmul)
variable {s M : ℕ → ℕ}

def source (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (z : ℕ) :=
  left (M z.unpair.1) (s z.unpair.1)
    (Fin.castLE (h z.unpair.1) (loc (hs z.unpair.1) z.unpair.2))

def dest (M : ℕ → ℕ) (hs : ∀ x, 1 ≤ s x) (z : ℕ) :=
  right (M z.unpair.1) (s z.unpair.1) (loc (hs z.unpair.1) z.unpair.2)

theorem loc_fast (hs : ∀ x, 1 ≤ s x) (hf : Fast s) :
    Fast (fun z : ℕ => (loc (hs z.unpair.1) z.unpair.2).val) := by sorry

theorem row_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun z => M z.unpair.1+s z.unpair.1)
      (indexed (fun x => row (hs x) (h x))) := by sorry

theorem uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => program (hs x) (h x)) := by sorry

theorem inverse_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => dagger (program (hs x) (h x))) := by sorry

theorem protect_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M)
    {F : ∀ x, Circuit (M x)} (hF : Generation.Uniform parameters M F) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => protect (hs x) (h x) (F x)) := by sorry

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Sparse Bridge Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Implicit vacuum at both boundaries of a sparse computation

The all-zero oscillator has no stored address. Building and erasing
the array of sentinel rows is charged to the physical circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (support)
open PulseSparsePlace (Matches finish state)
open PulseCompact (gridBits totalWidth defect)
open HaarDynamics (PulseChoice)
open RoutingCircuit
variable {p m k l K κ τ M N u t T : ℕ}

abbrev Words (p k l : ℕ) := HaarTail.PairWords k l (2^p) 1
abbrev Data (p k l : ℕ) := EuclideanSpace ℂ (Words p k l)

def vacuum (κ : ℕ) (v : Data p k l) : Vec p k l κ :=
  WithLp.toLp 2 fun i => if i.1 = 0 then v i.2 else 0

def raw (v : Data p k l) : Space (width (Words p k l)) :=
  ∑ i, v i • ket (code i)

def initial (m κ : ℕ) (v : Words p k l) : Basis p m k l κ :=
  compress m (0,v)

theorem vacuum_small (κ : ℕ) (v : Data p k l) : Small 0 (vacuum κ v) := by sorry

theorem vacuum_norm (κ : ℕ) (v : Data p k l) : ‖vacuum κ v‖ = ‖v‖ := by sorry

theorem vacuum_code (m κ : ℕ) (v : Data p k l) :
    encode m (vacuum κ v) = ∑ i, v i • ket (code (initial m κ i)) := by sorry

theorem initial_matches (m κ : ℕ) (v : Data p k l) :
    Matches (fun i => i) (initial m κ) (raw v) (encode m (vacuum κ v)) := by sorry

def boundary (p m k l κ : ℕ) :=
  192*(2+0+0)+3*(width (Words p k l)+width (Basis p m k l κ))

theorem vacuum_setup (p m k l κ : ℕ) :
    Reach (fun i : Words p k l => ket (code i))
      (fun i => ket (code (initial m κ i))) (boundary p m k l κ) := by sorry

def boundaryRate (p t κ : ℕ) := 192*2 + 3*(2*((p+1)+(p+1)) + t*(p+1+4*κ))

theorem boundary_bound (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (p t κ : ℕ) :
    boundary p (t*K) k l κ ≤ K*boundaryRate p t κ := by sorry

theorem wrap {A : ℕ → Kernel p k l κ} {e : width (Basis p (t*K) k l κ) ≤ M} {C : Circuit M}
    (hc : Track 0 K t A e C) :
    ∃ N, ∃ j : width (Words p k l) ≤ N, ∃ W : Circuit N,
      W.length ≤ 2*boundary p (t*K) k l κ + C.length ∧
      ∀ (v w : Data p k l) (x : ℕ → Vec p k l κ), x 0 = vacuum κ v →
        x t = vacuum κ w →
        ‖defect W j (raw v) (raw w)‖ ≤ Real.sqrt t * costAlong A x t := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact switch of the physical sparse port, including entangled inputs and dirty data wires -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open GridFlagAux (turn)

theorem four_order : ∃ f : Fin (3+1) ≃ Axis 1 1, List.ofFn f = PulseSparsePlace.order := by sorry

def fourOrder : Fin (3+1) ≃ Axis 1 1 := four_order.choose

theorem four_axis_exact (p : ℕ) (q : Bool) (x : Space (4*(p+1))) :
    run (fourier (p+1) q) (transport (gridWires p fourOrder) x) =
      transport (gridWires p fourOrder) (run (fourAxis p q) x) := by sorry

def planeMap (p : ℕ) : Fin (4*(p+1)) ≃ Fin (width (Planes (p+1))) :=
  (gridWires p fourOrder).trans (lanes (p+1))

theorem planes_exact (p : ℕ) (q : Bool) (x : Space (4*(p+1))) :
    run (relabel (lanes (p+1)) (fourier (p+1) q)) (transport (planeMap p) x) =
      transport (planeMap p) (run (fourAxis p q) x) := by sorry

def headerMap (p τ : ℕ) : Fin (width (Header τ)+4*(p+1)) ≃ Fin (width (Signals 1 (p+1) τ)) :=
  embedWires (planeMap p) (turn (flat (width (Header τ)) (4*(p+1))))
    (turn (flat (width (Header τ)) (width (Planes (p+1)))))

theorem header_exact (p τ : ℕ) (q : Bool) (x : Space (width (Header τ)+4*(p+1))) :
    run (beside (width (Header τ)) (relabel (lanes (p+1)) (fourier (p+1) q)))
      (transport (headerMap p τ) x) =
      transport (headerMap p τ) (run (SchurControl.carry (width (Header τ)) (fourAxis p q)) x) := by sorry

def portMap (k m B p τ : ℕ) : Fin (fourWidth k m B p τ) ≃ Fin (rowWidth k m B (p+1) τ) :=
  embedWires (headerMap p τ) (flat _ (width (DataRow 0 k m B))) (flat _ (width (DataRow 0 k m B)))

theorem fourRow_exact (k m B p τ : ℕ) (q : Bool) (x : Space (fourWidth k m B p τ)) :
    run (rotate k m B (p+1) τ (fourier (p+1) q)) (transport (portMap k m B p τ) x) =
      transport (portMap k m B p τ) (run (fourRow k m B p τ q) x) := by sorry

theorem fourRow_return (k m B p τ : ℕ) (q : Bool) (x : Space (fourWidth k m B p τ)) :
    run (dagger (rotate k m B (p+1) τ (fourier (p+1) q))) (transport (portMap k m B p τ) x) =
      transport (portMap k m B p τ) (run (dagger (fourRow k m B p τ q)) x) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent selection of bits with two controls per output wire

All source bits are retained. A selected word therefore admits exact
uncomputation even on a superposition of signed time registers. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model NandCompiler
open SmallUniform (triple triple_action)
open SignalCopy (loc)
variable {s N : ℕ} {c r : Fin s → Fin N}

def row (h : ∀ i, c i ≠ r i) (i : Fin s) :=
  triple (left N s (c i)) (left N s (r i)) (right N s i)
    ((left_inj N s).ne (h i)) (separate _ _ _ _) (separate _ _ _ _)

def mask (c r : Fin s → Fin N) (x : Bits N) : Bits s :=
  fun i => x (c i) && x (r i)

theorem set (h : ∀ i, c i ≠ r i) (i : Fin s) (x : Bits N) (y : Bits s) :
    run (row h i) (ket (join x y)) =
      ket (join x (Function.update y i (y i ^^ mask c r x i))) := by sorry

def part (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (n : ℕ) :=
  (List.range n).flatMap fun i => row h (loc hs i)

def program (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) := part hs h s

def upto (n : ℕ) (v : Bits s) : Bits s := fun i => if i.val < n then v i else false

theorem advance {n : ℕ} (hs : 1 ≤ s) (hn : n < s) (v : Bits s) :
    Function.update (upto n v) (loc hs n)
      (upto n v (loc hs n) ^^ v (loc hs n)) = upto (n+1) v := by sorry

theorem part_action (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (n : ℕ) (hn : n ≤ s) (x : Bits N) :
    run (part hs h n) (ket (join x (zeros s))) =
      ket (join x (upto n (mask c r x))) := by sorry

theorem action (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (x : Bits N) :
    run (program hs h) (ket (join x (zeros s))) = ket (join x (mask c r x)) := by sorry

theorem length (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) :
    (program hs h).length = s*5 := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end
