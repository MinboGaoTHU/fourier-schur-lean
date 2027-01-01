import Reference.MatrixMultiplication.RationalRank
import Reference.RowOperations.RowCutBound
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.Interactions.PriceChecked
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.PulseGeneration.Flag
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.CircuitPrimitives.PulseCompactPhysical
import Mathlib.MeasureTheory.Function.Floor

-- Original Alphabet Schedule Cutoff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial evaluator for the normalized H.3 pulse envelope

An antiderivative of the unclipped polynomial suffices between -1 and
zero. Clipping the argument before evaluating the polynomial is exact,
and the global derivative bound controls its use at a dyadic argument. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Cutoff
open GridCutoff Finset Set

def summand (n k : ℕ) (x : ℝ) :=
  ((-1:ℝ)^k*(n.choose k:ℝ)) * (1+2*x)^(2*k+1) / (2*((2*k+1:ℕ):ℝ))

def primitive (n : ℕ) (x : ℝ) := ∑ k ∈ range (n+1), summand n k x

theorem summand_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (summand n k) ((-((1+2*x)^2))^k * (n.choose k:ℝ)) x := by sorry

theorem primitive_deriv (L : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) :
    HasDerivAt (primitive (degree L)) (density L x) x := by sorry

theorem integrated (L : ℕ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) :
    (∫ x in (-1:ℝ)..t, density L x) = primitive (degree L) t - primitive (degree L) (-1) := by sorry

theorem formula (L : ℕ) (x : ℝ) :
    g L x = (primitive (degree L) 0 - primitive (degree L) (-1))⁻¹ *
      (primitive (degree L) (min (max (-1) x) 0) - primitive (degree L) (-1)) := by sorry

theorem lipschitz {L : ℕ} (hL : 1 ≤ L) (x y : ℝ) :
    |g L x - g L y| ≤ (10*(L:ℝ))*|x-y| := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Cutoff

end
end

-- Original Alphabet Schedule Cutoff TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform polynomial-time machine for the normalized envelope

The degree is computed from the scale L. There is no advice containing
the normalizing integral or the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Cutoff
open GridCutoff EffectiveLibraryBits A2TM SmallEraseTM
variable {α : Type} [Data α] {n k L : α → ℕ} {x : α → ℝ}

theorem exact_summand (hn : Small n) (hk : Small k) (hx : Exact x) :
    Exact (fun i => summand (n i) (k i) (x i)) := by sorry

theorem exact_primitive (hn : Small n) (hx : Exact x) :
    Exact (fun i => primitive (n i) (x i)) := by sorry

theorem exact_clip (hx : Exact x) : Exact (fun i => min (max (-1) (x i)) 0) := by sorry

theorem exact_g (hL : Small L) (hp : ∀ i, 1 ≤ L i) (hx : Exact x) :
    Exact (fun i => g (L i) (x i)) := by sorry

theorem error_scale (m p : ℕ) : (m:ℝ)*err (p+m) ≤ err p := by sorry

theorem printable_g (hL : Small L) (hp : ∀ i, 1 ≤ L i) (hx : Printable x) :
    Printable (fun i => g (L i) (x i)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Cutoff

end
end

-- Original Alphabet Schedule Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Addressing the two levels of the actual G.1 sequence -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical
open FourierSchur.Pulse
variable {α ι : Type} {n i r : ℕ}

theorem row_size (D : ℕ → List α) (hD : ∀ x, (D x).length = r) (n : ℕ) :
    ((List.range n).flatMap D).length = n*r := by sorry

theorem row_at (D : ℕ → List α) (hD : ∀ x, (D x).length = r) (hi : i < n*r) :
    ((List.range n).flatMap D)[i]? = (D (i/r))[i%r]? := by sorry

def neg (t : ι × ℝ) := (t.1,-t.2)

theorem reversed_size (w : Word ι) : (reverseWord w).length = w.length := by sorry

theorem reversed_at (w : Word ι) (hi : i < w.length) :
    (reverseWord w)[i]? = (w[w.length-1-i]?).map neg := by sorry

theorem reverse_append (u v : Word ι) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by sorry

theorem reverse_twice (u : Word ι) : reverseWord (reverseWord u) = u := by sorry

theorem backwards_at (j : ι) (w : Word ι) (hi : i < w.length) :
    some (backwards j w i) = w[w.length-1-i]? := by sorry

theorem physical_at (j : ι) (w : Word ι) (hi : i < w.length) :
    some (backwards j (reverseWord w) i) = (w[i]?).map neg := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Marks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Decoding the 128 quartic commutators without arithmetic on real amplitudes

The first flag selects the shaped pulse. The second flag negates the
duration. Neither the operator label nor these two flags depend on the
grid index, the state or the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics
open FourierSchur.Pulse
variable {ι : Type}

abbrev Mark (ι : Type) := ι × Bool × Bool

def opposite (x : Mark ι) : Mark ι := (x.1,x.2.1,!x.2.2)
def reverse (v : List (Mark ι)) := v.reverse.map opposite
def value (c : ℝ) (b a : Bool) : ℝ :=
  if a then -(if b then c else 1) else (if b then c else 1)

def render (c w : ℝ) (x : Mark ι) := (x.1,value c x.2.1 x.2.2 * w)

noncomputable def stamp : Pulse.Tree ι → Bool → Bool → List (Mark ι)
  | .letter i,b,a => [(i,b,a)]
  | .fork p q,b,a =>
      let u := stamp p b a
      let v := stamp q false false
      u ++ v ++ reverse u ++ reverse v

theorem render_reverse (v : List (Mark ι)) (c w : ℝ) :
    (reverse v).map (render c w) = reverseWord (v.map (render c w)) := by sorry

theorem render_tree (p : Pulse.Tree ι) (b a : Bool) (c w : ℝ) :
    (stamp p b a).map (render c w) = compile p (value c b a) w := by sorry

def marksOf (t : Terms) : List (Mark PulseChoice) :=
  t.flatMap (fun z => stamp z.2 true (decide (z.1 < 0)))

def marks := marksOf rawTerms

def shape (invert : Bool) (x g : ℝ) :=
  x*g*(if invert then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹)

theorem signed (z c : ℝ) (hz : |z| = 1) : value c true (decide (z < 0)) = c*z := by sorry

theorem render_all (t : Terms) (h : ∀ z ∈ t, |z.1| = 1) (g : ℝ → ℝ)
    (v : Bool) (a θ x w : ℝ) :
    bracketSeed g (PaddedPhysical.weight (if v then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹) t) a θ x w =
      (marksOf t).map (render (shape v x (g a)) w) := by sorry

theorem render_seed (g : ℝ → ℝ) (v : Bool) (a θ x w : ℝ) :
    bracketSeed g (terms v) a θ x w = marks.map (render (shape v x (g a)) w) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact grid addresses and their pulse values

The ratio at every other Chebyshev vertex is inverted. This exchanges
the two endpoints, reverses the second grid, and negates its times.
The outer algorithm later reverses the complete list once more. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics GridSymbol
open FourierSchur.Pulse
variable {ι : Type} {i J n : ℕ}

def reverseIndex (n i : ℕ) := if i < n then i else n-1-(i-n)
def endpoint (first : Bool) (n i : ℕ) := if i < n then first else !first
def returning (n i : ℕ) := decide (n ≤ i)
def reflect (r : Bool) (x : ι × ℝ) := if r then neg x else x

theorem paired (G : Bool → Word ι) (hG : ∀ e, (G e).length = n) (first : Bool)
    (hi : i < n+n) :
    (G first ++ reverseWord (G (!first)))[i]? =
    ((G (endpoint first n i))[reverseIndex n i]?).map (reflect (returning n i)) := by sorry

theorem reflected_lt (hi : i < n+n) : reverseIndex n i < n := by sorry

def zeta (L : ℕ) := ((L:ℝ)^(gridExponent 1))⁻¹
def iterations (L : ℕ) := 2*(L^2 * L^(gridExponent 1))^5

theorem iterations_eq (L : ℕ) : steps L 4 (zeta L) = iterations L := by sorry

def seed (L : ℕ) (v : Bool) := bracketSeed (GridCutoff.g L) (terms v)
def size (J : ℕ) := J*marks.length
def block (J : ℕ) := size J + size J

def arg (e : Bool) (m : ℕ) (w : ℝ) := max (-1) ((if e then 1 else 0) -
  (m+1:ℝ)*w^4*(1+w))

def seeds (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) : Word PulseChoice :=
  seed L v (arg e m w) 0 (1+w) w

def segment (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) : Word PulseChoice :=
  gridWord (seed L v) J 4 0 (if e then 1 else 0) w

theorem segment_eq (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) :
    segment L J v w e = (List.range J).flatMap (seeds L v e w) := by sorry

theorem seeds_eq (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) :
    seeds L v e w m = marks.map (render (shape v (1+w) (GridCutoff.g L (arg e m w))) w) := by sorry

theorem seeds_len (L : ℕ) (v e : Bool) (w : ℝ) (m : ℕ) :
    (seeds L v e w m).length = marks.length := by sorry

theorem segment_len (L J : ℕ) (v : Bool) (w : ℝ) (e : Bool) :
    (segment L J v w e).length = size J := by sorry

theorem segment_at (L : ℕ) (v : Bool) (w : ℝ) (e : Bool) (hi : i < size J) :
    (segment L J v w e)[i]? =
    (marks[i%marks.length]?).map
      (render (shape v (1+w) (GridCutoff.g L (arg e (i/marks.length) w))) w) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary descriptor for every actual pulse in the scheduled evolution -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics GridSymbol
open FourierSchur.Pulse
variable {L i n : ℕ}

def vertex (L j : ℕ) := scale L (j+1) (zeta L)
def startsAtOne (j : ℕ) := !(decide ((j+1)%2 = 0))
def roundWord (L : ℕ) (v : Bool) (j : ℕ) :=
  let G := segment L (iterations L) v (vertex L j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

theorem expansion (L : ℕ) (dual : Bool) (y : ℝ) :
    schedule L dual y =
      ((List.range (2*L-1)).flatMap (roundWord L (invert dual y))).reverse := by sorry

def total (L : ℕ) := (2*L-1)*block (iterations L)
theorem round_len (L : ℕ) (v : Bool) (j : ℕ) :
    (roundWord L v j).length = block (iterations L) := by sorry

theorem count (L : ℕ) (dual : Bool) (y : ℝ) :
    (schedule L dual y).length = total L := by sorry

abbrev Code := ℕ × ℕ × Bool × Bool × Mark PulseChoice

def readMark (t : List (Mark PulseChoice)) (i : ℕ) :=
  (t[i]?).getD (HaarTail.firstChoice,false,false)

def item (J j i : ℕ) : Code :=
  let r := reverseIndex (size J) i
  (j,r/marks.length,endpoint (startsAtOne j) (size J) i,returning (size J) i,
    readMark marks (r%marks.length))

def decode (L i : ℕ) : Code :=
  let z := total L-1-i
  let J := iterations L
  item J (z/block J) (z%block J)

def evaluate (L : ℕ) (v : Bool) (x : Code) : PulseChoice × ℝ :=
  let w := vertex L x.1
  let c := shape v (1+w) (GridCutoff.g L (arg x.2.2.1 x.2.1 w))
  reflect x.2.2.2.1 (render c w x.2.2.2.2)

theorem right_pos {a b h : ℕ} (hi : h < a*b) : 0 < b := by sorry

theorem sample (t : List (Mark PulseChoice)) (n : ℕ) (hn : n < t.length)
    (w c : ℝ) (r : Bool) :
    ((t[n]?).map (render c w)).map (reflect r) =
      some (reflect r (render c w (readMark t n))) := by sorry

theorem sample_value (t : List (Mark PulseChoice)) (n : ℕ) (hn : n < t.length)
    (L j m : ℕ) (v e r : Bool) :
    ((t[n]?).map (render (shape v (1+vertex L j) (GridCutoff.g L (arg e m (vertex L j))))
      (vertex L j))).map (reflect r) =
      some (evaluate L v (j,m,e,r,readMark t n)) := by sorry

theorem round_at (L j : ℕ) (v : Bool) (hi : i < block (iterations L)) :
    (roundWord L v j)[i]? = some (evaluate L v (item (iterations L) j i)) := by sorry

theorem schedule_at (dual : Bool) (y : ℝ) (hi : i < total L) :
    (schedule L dual y)[i]? = some (evaluate L (invert dual y) (decode L i)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Digital Pulse Edge TM Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Turing printers for signed half-cell shifts in the physical grid transform -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α] {n d p j i : α → ℕ}

def lineAngle (m : ℕ) (x : Bits 1) := -(Real.pi / 2^m) * (x 0).toNat
def highAngle (m : ℕ) (x : Bits 1) := Real.pi * (x 0).toNat - Real.pi / 2^(m+3)

theorem dyadic_pi (hn : Small n) :
    Printable (fun i => Real.pi / 2^(n i)) := by sorry

theorem dyadic_pi_upper (m : ℕ) : Real.pi / 2^m ≤ 4 := by sorry

theorem line_printable (hn : Small n) (x : Bits 1) :
    Printable (fun i => lineAngle (n i) x) := by sorry

theorem high_printable (hn : Small n) (x : Bits 1) :
    Printable (fun i => highAngle (n i) x) := by sorry

theorem line_bound (m : ℕ) (x : Bits 1) : |lineAngle m x| ≤ 4 := by sorry

theorem high_bound (m : ℕ) (x : Bits 1) : |highAngle m x| ≤ 4 := by sorry

theorem diagonal_printer {f : α → Bits 1 → ℝ} (hp : Small p)
    (hf : ∀ x, Printable (fun i => f i x)) (hb : ∀ i x, |f i x| ≤ 4) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate (diag (f i)) (A i) (p i) := by sorry

structure ShiftTables where
  line : Ix × Ix → Numerators 1
  high : Ix × Ix → Numerators 1
  fl : Fast line
  fh : Fast high
  al : ∀ z, Accurate (diag (lineAngle z.1.val)) (line z) z.2.val
  ah : ∀ z, Accurate (diag (highAngle z.1.val)) (high z) z.2.val

set_option maxHeartbeats 1900000
theorem shift_tables : Nonempty ShiftTables := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Serialize the exact ramp recursion and its signed top wire -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α]
variable {n m p : ℕ}

theorem describe_line (i : Fin n) (U : UnitaryOn 1)
    (A : Numerators 1) (h : Accurate U A p) :
    Describes p (localGate (oneWire i) (.inl rfl) U) (recordOne i.val A) := by sorry

theorem ramp_stream (T : ShiftTables) (w : Fin m ↪ Fin n) (f : ℕ → Tape)
    (hf : ∀ i : Fin m, f i.val = recordOne (w i).val (T.line (⟨m-i.val⟩,⟨p⟩))) :
    Stream p (ramp w (-Real.pi/2^m)) ((List.range m).flatMap f) := by sorry

def shiftTape (T : ShiftTables) (n p : ℕ) : Tape :=
  (List.range (n+1)).flatMap (fun i =>
    recordOne i (T.line (⟨n+1-i⟩,⟨p⟩))) ++ recordOne n (T.high (⟨n⟩,⟨p⟩))

theorem shift_stream (T : ShiftTables) (n p : ℕ) :
    Stream p (gridShift n) (shiftTape T n p) := by sorry

theorem shift_tape_fast {u v : α → ℕ} (T : ShiftTables) (hu : Small u) (hv : Small v) :
    Fast (fun x => shiftTape T (u x) (v x)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the physical centered DFT and its adjoint on all positive widths -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α] {n d p j i : α → ℕ}

theorem shift_input :
    Writes (charge parameters gridShift) (query parameters)
      (fun t => code (Ix.mk t.1,Ix.mk t.2)) := by sorry

theorem uniform_gridShift : Generation.Uniform parameters (fun n => n+1) gridShift := by sorry

theorem uniform_gridTransform : Generation.Uniform parameters (fun n => n+1) gridTransform := by sorry

theorem uniform_gridTransform_inverse : Generation.Uniform parameters (fun n => n+1)
    (fun n => dagger (gridTransform n)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single binary-input printer for every positive number of oscillator axes

Each axis is a contiguous register.  The rows are visited from the last
axis down to the first, exactly as in the physical grid recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Computability Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical Real
variable {α : Type} [Data α]
open SmallUniform (block block_length uniform_block uniform_range uniform_reindex)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
variable {n m p : ℕ}

theorem row_fit (n p j : ℕ) : (n-j)*(p+1)+(p+1) ≤ (n+1)*(p+1) := by sorry

def axisRow (n p j : ℕ) : Circuit ((n+1)*(p+1)) :=
  block ((n-j)*(p+1)) (row_fit n p j) (gridTransform p)

def gridBank (n p : ℕ) := (List.range (n+1)).flatMap (axisRow n p)

theorem axis_length (n p j : ℕ) : (axisRow n p j).length = (gridTransform p).length := by sorry

theorem gridBank_length (n p : ℕ) : (gridBank n p).length = (n+1)*(gridTransform p).length := by sorry

theorem gridBank_size (n p : ℕ) :
    n+1 ≤ (gridBank n p).length ∧
    (gridBank n p).length ≤ (n+1)*((p+1)^2+3*(p+1)+2) := by sorry

theorem uniform_gridBank {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Generation.Uniform parameters (fun i => (u i+1)*(v i+1))
      (fun i => gridBank (u i) (v i)) := by sorry

theorem uniform_gridBank_inverse {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Generation.Uniform parameters (fun i => (u i+1)*(v i+1))
      (fun i => dagger (gridBank (u i) (v i))) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the entire coefficient preparation and its inverse

Write k = pair (pair (r-1) (q-1)) d in binary. The precision d is
charged to the gate count. The unary counters for computing the fixed
point scalar are generated from the binary input. The requested gate
precision is independent of d.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open Model Model.Generation SmallEraseTM A2TM EffectiveLibraryBits
open EffectiveLibraryTime (Writes Poly query query_bound uniform_iff)
open EffectiveLibraryBinary (magnitude)
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open scoped Classical

def key (r q d : ℕ) := Nat.pair (Nat.pair (r-1) (q-1)) d

def specification (k d : ℕ) : Request := (k.unpair.1.unpair,⟨2*d⟩,⟨work d⟩)
def extent (k : ℕ) := work k.unpair.2 + 3
def prepare (Z : Request → ℤ) (k : ℕ) : Circuit (extent k) :=
  bank (extent k) (Z (specification k k.unpair.2)).natAbs

theorem prepare_length (Z : Request → ℤ) (k : ℕ) :
    (prepare Z k).length = extent k := by sorry

theorem fast_specification :
    Fast (fun x : ℕ × Ix => specification x.1 x.2.val) := by sorry

abbrev RecordInput := (ℕ × Ix) × Ix

def arg (t : ℕ × ℕ) : RecordInput := ((t.1,⟨t.1.unpair.2⟩),⟨t.2⟩)

theorem parse_arg (Z : Request → ℤ) :
    Writes (EffectiveLibraryTime.charge parameters (prepare Z)) (query parameters)
      (fun t => code (arg t)) := by sorry

theorem prepare_uniform {Z : Request → ℤ} (hZ : Fast Z) :
    Generation.Uniform parameters extent (prepare Z) := by sorry

theorem prepare_inverse_uniform {Z : Request → ℤ} (hZ : Fast Z) :
    Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) := by sorry

def bankWord (Z : Request → ℤ) (k : ℕ) : BitVec (extent k) :=
  BitVec.ofNat (extent k) (Z (specification k k.unpair.2)).natAbs

theorem prepared (Z : Request → ℤ) (k : ℕ) :
    let src := NandCompiler.ket (NandCompiler.zeros (extent k))
    let dst := NandCompiler.ket (BitCircuit.code (bankWord Z k))
    run (prepare Z k) src = dst ∧ run (dagger (prepare Z k)) dst = src := by sorry

theorem coefficient_cap {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    coeff r q κ ≤ 1 := by sorry

theorem word_numerator {r q κ f : ℕ} (hr : 0 < r) (hq : 0 < q)
    (z : ℤ) (hz : AccurateReal (coeff r q κ) z f) :
    (BitVec.ofNat (f+3) z.natAbs).toInt = |z| := by sorry

theorem coefficient_plan :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
        |gain r q (2*d) (work d) (bankWord Z (key r q d)).toInt - 1| ≤ ((2:ℝ)^d)⁻¹ := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Supplying and clearing the normalization register around the pulse

The coefficient is an ordinary quantum input of the modular arithmetic.
It is written by the uniformly generated bit bank and removed by its
adjoint. The arithmetic and the tensor call retain these wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit IntegerGates RoutingCircuit Model NandCompiler
open SmallCycleControl (tagged change_tag)
open ShearGatesWords
open TensorCall (InputWidth)
open scoped Classical
variable {r κ τ b f w g q t : ℕ} {P δ : ℝ}

abbrev Feed (r κ τ t : ℕ) := BitVec t × Input r κ τ

def fed (b f : ℕ) (x : Feed r κ τ t) := output b f x.1.toInt x.2

theorem fed_entry (hk : 1 ≤ κ) (ht : 1 ≤ t) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Feed r κ τ t => value x.1.toInt x.2 i j im) (40*unit κ w) := by sorry

theorem fed_cost (r b τ f : ℕ) (hk : 1 ≤ κ) (ht : 1 ≤ t) :
    HasCost (fed (r:=r) (κ:=κ) (τ:=τ) (t:=t) b f) (budget b κ τ f) := by sorry

theorem prepare_reach (Z : Request → ℤ) (k : ℕ) :
    Reach (fun _ : Unit => ket (zeros (extent k))) (fun _ => ket (code (bankWord Z k)))
      (extent k) := by sorry

theorem supply {A X : Type} [Encoding A] {n : ℕ} (Z : Request → ℤ) (k : ℕ)
    (a : X → A) (v : X → Space n) :
    Reach (fun x => tagged (join (zeros (extent k)) (code (a x))) (v x))
      (fun x => tagged (code (bankWord Z k,a x)) (v x)) (extent k) := by sorry

def bankLoad (r b κ τ f t : ℕ) :=
  loadCost (Feed r κ τ t) (Block b (f+τ+3)) (InputWidth (b^2) b) (budget b κ τ f)

theorem use_bank (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (ht : 1 ≤ t) (z : BitVec t) {e : ℕ}
    (ha : |gain r q κ f z.toInt - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (fun x : Frame g r b q κ τ => tagged (code (z,x.reg)) (x.initial hr hb))
      (fun x => tagged (code (z,x.reg)) (x.final hr hb))
      (bankLoad r b κ τ f t + P + bankLoad r b κ τ f t) δ := by sorry

def preparedPrice (r b κ τ f t : ℕ) (P : ℝ) :=
  (t:ℝ) + (bankLoad r b κ τ f t + P + bankLoad r b κ τ f t) + t

def stageIn (t : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Frame g r b q κ τ) :=
  tagged (join (zeros t) (code x.reg)) (x.initial hr hb)

def stageOut (t : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Frame g r b q κ τ) :=
  tagged (join (zeros t) (code x.reg)) (x.final hr hb)

theorem prepared_stage (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (Z : Request → ℤ) (k : ℕ) {e : ℕ}
    (ha : |gain r q κ f (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (stageIn (g:=g) (q:=q) (κ:=κ) (τ:=τ) (extent k) hr hb)
      (stageOut (extent k) hr hb) (preparedPrice r b κ τ f (extent k) P) δ := by sorry

/-- The coefficient tape and its adjoint have full Definition 2.1
    printers. The remaining computational circuit is charged separately. -/
theorem generated_stage :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
    Generation.Uniform SmallEraseTM.parameters extent (prepare Z) ∧
    Generation.Uniform SmallEraseTM.parameters extent (fun k => dagger (prepare Z k)) ∧
    ∀ (g r b q d τ : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ d → r ≤ 2^d → q ≤ 2^d →
      ∀ P δ : ℝ,
      RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
        (fun x => x.dst hb (work d+τ)) P δ →
      let k := key r q d
      (|gain r q (2*d) (work d) (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^d)⁻¹) ∧
      RoutedBoth (stageIn (g:=g) (q:=q) (κ:=2*d) (τ:=τ) (extent k) hr hb)
        (stageOut (extent k) hr hb) (preparedPrice r b (2*d) τ (work d) (extent k) P) δ := by sorry

/-- A single normalization rule works at every precision and on all
    routed registers. The gate bill includes two preparations, two
    arithmetic passes and q direct implementations of the tensor call. -/
theorem prepared_explicit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
    Generation.Uniform SmallEraseTM.parameters extent (prepare Z) ∧
    Generation.Uniform SmallEraseTM.parameters extent (fun k => dagger (prepare Z k)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      let k := key r q d
      (|gain r q (2*d) (work d) (bankWord Z k).toInt - 1| ≤ ((2:ℝ)^d)⁻¹) ∧
      RoutedBoth (stageIn (g:=g) (q:=q) (κ:=2*d) (τ:=τ) (extent k) hr hb)
        (stageOut (extent k) hr hb) (preparedPrice r b (2*d) τ (work d) (extent k)
          (q*directCharge F B s E b σ A c L)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Edge Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The rounded promise of Algorithm 7.2

The norm bound applies to the unencoded rounded padded matrix. In
particular no conclusion is drawn by testing a modular decoder, whose
integer fields could have wrapped. The two physical sign conventions
preserve the promise for every real time, including rounding ties.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

def padMatrix (e : Fin u ↪ Fin b) (t : ℝ) (q d k : ℕ) (Z : Mat u) : Mat b :=
  if k = 0 then 0 else ((t / q : ℝ) • extend e Z).map (rounded d)

theorem pulse_signed (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ) (Z : Mat u) :
    pulse e dual t q Z = signedMatrix dual ((t/q:ℝ) • extend e Z) := by sorry

theorem signed_rounded (dual : Bool) (Z : Mat b) (d : ℕ) :
    (signedMatrix dual Z).map (rounded d) = signedMatrix dual (Z.map (rounded d)) := by sorry

theorem rounded_norm (e : Fin u ↪ Fin b) (dual : Bool) (hk : 0 < k) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    ‖(pulse e dual t q Z).map (rounded d)‖ ≤ 1 := by sorry

theorem pulse_norm (e : Fin u ↪ Fin b) (dual : Bool) (hk : 0 < k) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    ‖pulse e dual t q Z‖ ≤ 1 + b * ((2:ℝ)^d)⁻¹ := by sorry

theorem pad_eq (e : Fin u ↪ Fin b) (dual : Bool) {Z : Mat u}
    (hz : ‖padMatrix e t q d k Z‖ ≤ 1) :
    decode d (pad e dual t q d k Z) = signedMatrix dual (padMatrix e t q d k Z) := by sorry

theorem pad_self (e : Fin u ↪ Fin b) {Z : Mat u} (hs : IsSelfAdjoint Z) (t : ℝ) (q d k : ℕ) :
    IsSelfAdjoint (padMatrix e t q d k Z) := by sorry

theorem pad_missing (e : Fin u ↪ Fin b) (Z : Mat u) (t : ℝ) (q d k : ℕ)
    (i j : Fin b) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    padMatrix e t q d k Z i j = 0 := by sorry

structure Group (u b q d : ℕ) where
  e : Fin u ↪ Fin b
  k : Fin (b^2+1)
  dual : Bool
  t : ℝ
  Z : Mat u
  x : V k.val u
  hs : IsSelfAdjoint Z
  hz : ‖padMatrix e t q d k.val Z‖ ≤ 1
  hx : ‖x‖ = 1

namespace Group
variable (G : Group u b q d)

def control := pad G.e G.dual G.t q d G.k.val G.Z

def Usable (H : Block b (j+3)) (ε : ℝ) : Prop :=
  (IsSelfAdjoint (decode j H) ∧ ‖decode j H‖ ≤ 1) ∧
    (0 < G.k.val → ‖decode j H - pulse G.e G.dual G.t q G.Z‖ ≤ ε)

theorem direct : G.Usable G.control (b*((2:ℝ)^d)⁻¹) := by sorry

end Group

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual powered word matrix and the operator exponential at the boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

open TensorCall (Input exactInput exactOutput)

namespace Group
variable [NeZero b] (G : Group u b q d) {H : Block b (j+3)}

theorem powered (hq : 0 < q) (h : G.Usable H ε) (hk : 0 < G.k.val) :
    ‖target j H ^ q - lifted G.e G.dual G.t G.Z‖ ≤ q * ε := by sorry

theorem word (hq : 0 < q) (h : G.Usable H ε) :
    ‖wordCall G.k.val j H ^ q - powerMatrix G.k.val (lifted G.e G.dual G.t G.Z)‖ ≤
      G.k.val * (q * ε) := by sorry

theorem embedded [NeZero u] (hq : 0 < q) (h : G.Usable H ε) :
    ‖wordCall G.k.val j H ^ q * wordInclusion G.k.val G.e -
      wordInclusion G.k.val G.e * exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z)‖ ≤
      G.k.val * (q * ε) := by sorry

omit [NeZero b] in
def initial (hb : 2 ≤ b) := TensorCall.fixedSrc hb G.k (encodeWord G.e G.x).ofLp

omit [NeZero b] in
def final (hb : 2 ≤ b) := TensorCall.fixedSrc hb G.k
  (wordInclusion G.k.val G.e *ᵥ
    (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp))

omit [NeZero b] in
def src (hb : 2 ≤ b) (H : Block b (j+3)) :=
  packet hb G.k H (encodeWord G.e G.x).ofLp

omit [NeZero b] in
def dst (hb : 2 ≤ b) (H : Block b (j+3)) :=
  packet hb G.k H (wordInclusion G.k.val G.e *ᵥ
    (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp))

omit [NeZero b] in
def input [NeZero u] (h : G.Usable H ε) : Input (b^2) b (j+3) j :=
  basisInput G.k H (encodeWord G.e G.x) ((encodeWord_norm G.e G.x).trans G.hx) h.1

omit [NeZero b] in
theorem input_eq [NeZero u] (hb : 2 ≤ b) (h : G.Usable H ε) :
    exactInput hb (G.input h) = G.src hb H := by sorry

omit [NeZero b] in
theorem output_error [NeZero u] (hb : 2 ≤ b) (hq : 0 < q) (h : G.Usable H ε) :
    ‖exactInput hb (progress (G.input h) q) - G.dst hb H‖ ≤ G.k.val * (q * ε) := by sorry

end Group

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matrix controls at the exact promise, with the same circuit repeated q times -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

open TensorCall (Input exactInput exactOutput)

variable [NeZero u]

theorem digital_call {X : Type} (hb : 2 ≤ b) (hq : 0 < q)
    (G : X → Group u b q d) (H : X → Block b (j+3)) (hε : 0 ≤ ε)
    (hH : ∀ x, (G x).Usable (H x) ε)
    (h : RoutedBoth (fun x : Input (b^2) b (j+3) j => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun x => (G x).src hb (H x)) (fun x => (G x).dst hb (H x))
      (q*B) (q*δ + (b:ℝ)^2 * (q * ε)) := by sorry

theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun G : Group u b q d => G.src hb G.control) (fun G => G.dst hb G.control)
      (q*B) (q*δ + (b:ℝ)^2 * (q * (b*((2:ℝ)^d)⁻¹))) := by sorry

theorem retained_call (hb : 2 ≤ b) (hq : 0 < q) (hδ : 0 ≤ δ)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ)
    (K : ℕ) {I : Type} [Fintype I] {n : ℕ} (p : I → Bits n) (hp : Function.Injective p) :
    let src := fun G : Group u b q d => G.src hb G.control
    let dst := fun G : Group u b q d => G.dst hb G.control
    let len := fun G : Group u b q d => G.k
    RoutedBoth (branches p (guarded K len src)) (branches p (guarded K len dst))
      (guardedCost (K+b^2) (q*B)) (q*δ + (b:ℝ)^2 * (q * (b*((2:ℝ)^d)⁻¹))) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Computing one inward coefficient for every group, without norm tests

Only the binary size inputs and the unary bit lengths enter this machine.
The displacement leaves enough room for any point in the cell, including
those whose ideal rounded matrix lies on the norm-one sphere.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain coeff coeff_pos coeff_lower coefficient_cap Request request
  prepare extent key specification bankWord prepare_uniform prepare_inverse_uniform)
open SmallEraseTM EffectiveLibraryBits
open A2TM hiding Request
open Model.Generation (AccurateReal)
open scoped Real
variable {r q κ f d : ℕ} {z : ℤ}

def slack (r d : ℕ) : ℝ := (r:ℝ)*((2:ℝ)^d)⁻¹
def denom (r d : ℕ) : ℝ := 1 + 32 * slack r d
def shift (r q κ f : ℕ) := coeff r q κ / denom r (f-(2*κ+1))

theorem denom_ge (r d : ℕ) : 1 ≤ denom r d := by sorry

theorem shift_bounds (hr : 0 < r) (hq : 0 < q) (κ f : ℕ) :
    0 < shift r q κ f ∧ shift r q κ f ≤ 1 := by sorry

theorem coefficient_machine :
    ∃ Z : Request → ℤ, Fast Z ∧ ∀ a,
      AccurateReal (shift (a.1.1+1) (a.1.2+1) a.2.1.val a.2.2.val) (Z a) a.2.2.val := by sorry

theorem bank_word (hr : 0 < r) (hq : 0 < q) {z : ℤ}
    (hz : AccurateReal (shift r q κ f) z f) :
    (BitVec.ofNat (f+3) z.natAbs).toInt = |z| := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Theory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Instantiating the tensor routine on the full closed norm promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open TensorCall (Input exactInput exactOutput)

theorem direct_accepts {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 0 < c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (b j : ℕ) (L : ℝ) (hb : 2 ≤ b), 1 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → ((j+3:ℕ):ℝ) ≤ L^c →
      RoutedBoth (fun x : Input (b^2) b (j+3) j => exactInput hb x) (fun x => exactOutput hb x)
        (directCharge F B s E b σ A c L) (Real.exp (-(A+c+2)*L)) := by sorry

theorem relax {X : Type} {n m : ℕ} {v : X → Space n} {w : X → Space m} {P η δ : ℝ}
    (h : RoutedBoth v w P η) (he : η ≤ δ) : RoutedBoth v w P δ := by sorry

theorem exact_boundary {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q K : ℕ) [NeZero u] (L : ℝ) (hb : 2 ≤ b), 0 < q → 1 ≤ L →
      (A+4*c+2)/Real.log 2 + 4 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := precision A c L
      let P := directCharge F B s E b σ A c L
      let src := fun G : Group u b q d => G.src hb G.control
      let dst := fun G : Group u b q d => G.dst hb G.control
      let len := fun G : Group u b q d => G.k
      RoutedBoth src dst (q*P) (Real.exp (-A*L)) ∧
      ∀ (I : Type) [Fintype I] (n : ℕ) (p : I → Bits n), Function.Injective p →
        RoutedBoth (branches p (guarded K len src)) (branches p (guarded K len dst))
          (guardedCost (K+b^2) (q*P)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Gain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform loading and unloading of the attenuated integer coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain coeff coeff_pos coeff_lower coefficient_cap Request request
  prepare extent key specification bankWord prepare_uniform prepare_inverse_uniform)
open SmallEraseTM EffectiveLibraryBits
open A2TM hiding Request request
open Model.Generation (AccurateReal)
open scoped Real
variable {r q κ f d : ℕ} {z : ℤ}

theorem gain_bound (hr : 0 < r) (hq : 0 < q)
    (h : AccurateReal (shift r q κ f) z f) :
    |gain r q κ f z - (denom r (f-(2*κ+1)))⁻¹| ≤
      (2*(r:ℝ)*2^κ*q)*((2:ℝ)^f)⁻¹ := by sorry

theorem gain_precision (hr : 0 < r) (hq : 0 < q) (hra : r ≤ 2^d) (hqb : q ≤ 2^d)
    (h : AccurateReal (shift r q (2*d) (work d)) z (work d)) :
    |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹ := by sorry

theorem coefficient_plan :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
        |gain r q (2*d) (work d) (bankWord Z (key r q d)).toInt - (denom r d)⁻¹| ≤
          ((2:ℝ)^d)⁻¹ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Margin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform inward displacement for the whole cell, with no real comparison -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

variable {u b k q d j : ℕ} {η ε δ B t : ℝ}

variable {r : ℕ}

theorem drift_bounds {s α : ℝ} (hs : 0 ≤ s) (hm : 256*s ≤ 1)
    (ha : |α - (1+32*s)⁻¹| ≤ s) :
    0 ≤ α ∧ α ≤ 1-27*s ∧ |α-1| ≤ 33*s := by sorry

theorem norm_safe {s α : ℝ} (hs : 0 ≤ s) (hm : 256*s ≤ 1)
    (ha : |α - (1+32*s)⁻¹| ≤ s)
    {Y Z : Mat b} (hz : ‖Z‖ ≤ 1+s) (hy : ‖Y-Z‖ ≤ 24*s)
    (hj : b*((2:ℝ)^j)⁻¹ ≤ s) :
    ‖(α • Y).map (rounded j)‖ ≤ 1 ∧ ‖(α • Y).map (rounded j) - Z‖ ≤ 100*s := by sorry

theorem grid_loss (hr : 0 < r) (d : ℕ) :
    cellError r (2^(2*d)) ≤ 12 * slack r d := by sorry

theorem round_loss (hr : 0 < r) (hb : b ≤ 2^d) (hj : 2*d ≤ j) :
    b*((2:ℝ)^j)⁻¹ ≤ slack r d := by sorry

theorem pulse_scale (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ) (t α : ℝ) (Y : Mat u) :
    pulse e dual t q (α • Y) = α • pulse e dual t q Y := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # True coordinate cells subject only to the rounded promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
variable {g r b q d τ : ℕ} {z : ℤ}

theorem time_bound (v : BitVec (τ+2)) : |(v.toInt:ℝ)/2^τ| ≤ 2 := by sorry

theorem perturb {t : ℝ} (e : Fin (2*r) ↪ Fin b) (dual : Bool)
    (hq : 0 < q) (ht : |t| ≤ 2) {Y Z : Mat (2*r)}
    (h : ‖Y-Z‖ ≤ cellError r (2^(2*d))) (hr : 0 < r) :
    ‖pulse e dual t q Y - pulse e dual t q Z‖ ≤ 24 * slack r d := by sorry

structure Frame (g r b q d τ : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  v : BitVec (τ+2)
  w : Axis g r → ZMod (2^(2*d))
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  room : 2*r ≤ b
  hu : u ∈ box w
  hz : ‖padMatrix (Fin.castLEEmb room) ((v.toInt:ℝ) / 2^τ) q (work d+τ) k.val
    (block (chosen r hg dual y) a u)‖ ≤ 1
  hx : ‖x‖ = 1

namespace Frame
variable (D : Frame g r b q d τ)

def reg : Input r (2*d) τ := register D.a D.dual D.y D.k.val D.v D.w
def op : HaarPulse.Pulse g r := chosen r D.hg D.dual D.y
def center := block D.op D.a (PulseCoordinate.midpoint D.w)

def group : Group (2*r) b q (work d+τ) where
  e := Fin.castLEEmb D.room
  k := D.k
  dual := D.op.which && D.op.dual
  t := time D.reg
  Z := block D.op D.a D.u
  x := D.x
  hs := block_self _ _ _
  hz := D.hz
  hx := D.hx

def control (z : ℤ) := output b (work d) z D.reg

theorem control_eq (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (z : ℤ) :
    D.control z = pad D.group.e D.group.dual D.group.t q (work d+τ) D.group.k.val
      (gain r q (2*d) (work d) z • D.center) := by sorry

theorem safe (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹) :
    D.group.Usable (D.control z) (100*slack r d) := by sorry

end Frame

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible construction, q physical uses, and clearing of the matrix register -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
variable {g r b q d τ : ℕ} {z : ℤ}

open Arithmetic (stageLoad Price output_cost use_clean fed fed_cost bankLoad preparedPrice
  supply extent prepare)
open SmallCycleControl (tagged)
open BitCircuit (code)
open NandCompiler (zeros join)
open TensorCall (exactInput exactOutput)
variable {P δ : ℝ}

def Accepts (hb : 2 ≤ b) (j : ℕ) (P δ : ℝ) :=
  RoutedBoth (fun x : TensorCall.Input (b^2) b (j+3) j => exactInput hb x)
    (fun x => exactOutput hb x) P δ

def margin (r b q d : ℕ) (δ : ℝ) := q*δ + (b:ℝ)^2 * (q * (100*slack r d))

theorem packet_call (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (fun x : Frame g r b q d τ => x.group.src hb (x.control z))
      (fun x => x.group.dst hb (x.control z)) (q*P) (margin r b q d δ) := by sorry

def src (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (code x.reg) (x.group.initial hb)
def dst (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (code x.reg) (x.group.final hb)

theorem clean (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (src (g:=g) (r:=r) (q:=q) (d:=d) (τ:=τ) hb) (dst hb)
      (Price r b q d τ P) (margin r b q d δ) := by sorry

theorem feed (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) {t : ℕ} (ht : 1 ≤ t) (z : BitVec t)
    (ha : |gain r q (2*d) (work d) z.toInt - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (fun x : Frame g r b q d τ => tagged (code (z,x.reg)) (x.group.initial hb))
      (fun x => tagged (code (z,x.reg)) (x.group.final hb))
      (bankLoad r b (2*d) τ (work d) t + q*P + bankLoad r b (2*d) τ (work d) t)
      (margin r b q d δ) := by sorry

def preparedIn (t : ℕ) (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (join (zeros t) (code x.reg)) (x.group.initial hb)
def preparedOut (t : ℕ) (hb : 2 ≤ b) (x : Frame g r b q d τ) :=
  tagged (join (zeros t) (code x.reg)) (x.group.final hb)

theorem supplied (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) (Z : Request → ℤ) (k : ℕ)
    (ha : |gain r q (2*d) (work d) (bankWord Z k).toInt - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+τ) P δ) :
    RoutedBoth (preparedIn (g:=g) (r:=r) (q:=q) (d:=d) (τ:=τ) (extent k) hb)
      (preparedOut (extent k) hb) (preparedPrice r b (2*d) τ (work d) (extent k) (q*P))
      (margin r b q d δ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Precision budget for a digital pulse at the closed norm boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits bits_control work_bound)

theorem fractional {A c L : ℝ} {r b q : ℕ} (hA : 0 < A) (hc : 2 ≤ c)
    (hL : 1 ≤ L) (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hbe : (b:ℝ) ≤ Real.exp (c*L)) (hqe : (q:ℝ) ≤ Real.exp (c*L)) :
    let d := digits A c L
    1 ≤ d ∧ r ≤ 2^d ∧ b ≤ 2^d ∧ q ≤ 2^d ∧ 256*slack r d ≤ 1 ∧
      q*Real.exp (-(A+c+2)*L) + (b:ℝ)^2 * (q * (100*slack r d)) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Algorithm 7.2 at the closed promise in coordinate registers

The same bank and the same two printers work for all parameter values.
Both kinds of public input are covered. The first absorbs the constant
into the arithmetic gates. The second uses and clears a physical bank.
The tensor synthesis cost is that of the direct Fourier construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits work_bound gain Request request bankWord key Price preparedPrice
  extent prepare)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)

def WithFlags {X : Type} {n : ℕ} {b : ℕ} (len : X → Fin (b^2+1))
    (v w : X → Space n) (P δ : ℝ) : Prop :=
  RoutedBoth v w P δ ∧
  ∀ (K : ℕ), RoutedBoth (guarded K len v) (guarded K len w)
      (guardedCost (K+b^2) P) δ ∧
    ∀ (I : Type) [Fintype I] (m : ℕ) (p : I → Bits m), Function.Injective p →
      RoutedBoth (branches p (guarded K len v)) (branches p (guarded K len w))
        (guardedCost (K+b^2) P) δ

theorem withFlags {X : Type} {n b : ℕ} (len : X → Fin (b^2+1))
    {v w : X → Space n} {P δ : ℝ} (hδ : 0 ≤ δ) (h : RoutedBoth v w P δ) :
    WithFlags len v w P δ := by sorry

theorem explicit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Request → ℤ, Fast Z ∧ Generation.Uniform parameters extent (prepare Z) ∧
      Generation.Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
      ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hb : 2 ≤ b), 2*r ≤ b →
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      let k := key r q d
      let P := directCharge F B s E b σ A c L
      let len := fun x : Frame g r b q d τ => x.k
      (∀ x : Frame g r b q d τ,
        x.group.Usable (x.control (bankWord Z k).toInt) (100*slack r d)) ∧
      WithFlags len (src hb) (dst hb) (Price r b q d τ P) (Real.exp (-A*L)) ∧
      WithFlags len (preparedIn (extent k) hb) (preparedOut (extent k) hb)
        (preparedPrice r b (2*d) τ (work d) (extent k) (q*P)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From the analytic half-radius cutoff to the closed promise -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work)
variable {n r b q d τ : ℕ}

theorem bound_from_grid (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (e : Fin (2*r) ↪ Fin b) {t : ℝ} (ht : |t| ≤ 1)
    {Z : Mat (2*r)} (hz : 2*‖Z‖ ≤ q) :
    ‖padMatrix e t q (work d+τ) n Z‖ ≤ 1 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical interface of the compacted word at a closed boundary -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits Price register time)
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open SmallCycleControl (tagged)
open BitCircuit (code)
open scoped Matrix
variable {g K n N r b q d τ : ℕ} {δ : ℝ}

abbrev Data (K g r b q d τ : ℕ) :=
  FlagInput (Frame g r b q d τ) K b (payloadWidth r b (2*d) τ)

def correct (hb : 2 ≤ b) (h : totalWidth K r b (2*d) τ ≤ N)
    (U : Circuit N) (g q : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Data K g r b q d τ,
    ‖run U (ReachPad h (guarded K Frame.k (src hb) x)) -
       ReachPad h (guarded K Frame.k (dst hb) x)‖ ≤ δ

theorem actual (K : ℕ) (hb : 2 ≤ b) (D : Frame g r b q d τ) :
    guarded K Frame.k (dst hb) (.inl D) =
      inlet K D.room hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a (time D.reg) D.u D.x) := by sorry

theorem amplitude {hb : 2 ≤ b} {h : totalWidth K r b (2*d) τ ≤ N} {U : Circuit N}
    (hw : correct hb h U g q δ) (hr : 2*r ≤ b) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^(2*d))) (u : Point g r) (hu : u ∈ box z)
    (hz : ‖padMatrix (Fin.castLEEmb hr) ((v.toInt:ℝ) / 2^τ) q (work d+τ) n
       (block (chosen r hg dual y) a u)‖ ≤ 1)
    (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n v z)
    let T := applyTensor n (chosen r hg dual y) a ((v.toInt:ℝ) / 2^τ) u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ ∧
    ‖run (dagger U) (ReachPad h (P (T x))) - ReachPad h (P x)‖ ≤ ‖x‖ * δ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A circuit simultaneously valid at the closed boundary and for the earlier cutoff -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work digits Price register time)
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open scoped Matrix
variable {g K n N r b q d τ : ℕ} {δ : ℝ}

theorem compatible {hb : 2 ≤ b} {h : totalWidth K r b (2*d) τ ≤ N} {U : Circuit N}
    (hw : correct hb h U g q δ) (hrb : 2*r ≤ b) (hr : 0 < r) (hq : 0 < q)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) :
    PulseCompact.works hrb hb h U g q δ := by sorry

theorem implemented {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q τ : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      let d := digits A c L
      ∃ N, ∃ h : totalWidth K r b (2*d) τ ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2)
          (Price r b q d τ (directCharge F B s E b σ A c L)) ∧
        correct hb h U g q (Real.exp (-A*L)) ∧
        PulseCompact.works hrb hb h U g q (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Quantized
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed dyadic number need not be the floor of the exact real duration. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}

def Resolution (τ : ℕ) (sample t : ℝ) : Prop :=
  |clock τ sample| ≤ 1 ∧ |clock τ sample - t| ≤ ((2:ℝ)^τ)⁻¹

theorem resolved {sample : ℝ} (hs : |sample| ≤ 1) (hf : clock τ sample = sample)
    (he : |sample-t| ≤ ((2:ℝ)^τ)⁻¹) : Resolution τ sample t := by sorry

variable {sample : ℝ}

theorem time_tensor (p : Pulse g r) (a : Fin g) (u : Point g r) (ht : Resolution τ sample t)
    (hn : n ≤ b^2) (hz : u ∉ bad p (q/2)) (v : V n (2*r)) :
    ‖applyTensor n p a (clock τ sample) u v - applyTensor n p a t u v‖ ≤
      ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))) := by sorry

open Tableaux
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem real_amplitude [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    let T := applyTensor n (chosen r hg dual y) a t u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * penalty b q τ δ := by sorry

theorem real_word [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clock fine enough for every cell, even when the requested time is small -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

def ticks (d : ℕ) := 2*d + 4

theorem midpoint_bound (i : ZMod (2^(2*d))) : |Grid.center i| ≤ 3*(2:ℝ)^d := by sorry

theorem center_bound (hr : 0 < r) (p : HaarPulse.Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (w : Axis g r → ZMod (2^(2*d))) :
    ‖block p a (PulseCoordinate.midpoint w)‖ ≤ 24 * r * (2:ℝ)^d := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Relative error for true time from the actual floor clock and a bounded grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

theorem clock_cell (hr : 0 < r) (hq : 0 < q) (e : Fin (2*r) ↪ Fin b)
    (p : HaarPulse.Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g) (dual : Bool)
    {t : ℝ} (ht : |t| ≤ 1) (w : Axis g r → ZMod (2^(2*d))) {u : Point g r} (hu : u ∈ box w) :
    ‖pulse e dual (clock (ticks d) t) q (block p a (PulseCoordinate.midpoint w)) -
      pulse e dual t q (block p a u)‖ ≤ 24 * slack r d := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The true time and its digital word enter the comparison separately -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

structure Timed (g r b q d : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  t : ℝ
  ht : |t| ≤ 1
  w : Axis g r → ZMod (2^(2*d))
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  room : 2*r ≤ b
  hu : u ∈ box w
  hz : ‖padMatrix (Fin.castLEEmb room) t q (work d+(ticks d)) k.val
    (block (chosen r hg dual y) a u)‖ ≤ 1
  hx : ‖x‖ = 1

namespace Timed
variable (D : Timed g r b q d)

def reg : Input r (2*d) (ticks d) := register D.a D.dual D.y D.k.val (clockWord (ticks d) D.t) D.w
def op : HaarPulse.Pulse g r := chosen r D.hg D.dual D.y
def center := block D.op D.a (PulseCoordinate.midpoint D.w)

def group : Group (2*r) b q (work d+(ticks d)) where
  e := Fin.castLEEmb D.room
  k := D.k
  dual := D.op.which && D.op.dual
  t := D.t
  Z := block D.op D.a D.u
  x := D.x
  hs := block_self _ _ _
  hz := D.hz
  hx := D.hx

def control (z : ℤ) := output b (work d) z D.reg

theorem control_eq (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (z : ℤ) :
    D.control z = pad D.group.e D.group.dual (clock (ticks d) D.t) q (work d+(ticks d)) D.group.k.val
      (gain r q (2*d) (work d) z • D.center) := by sorry

theorem safe (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹) :
    D.group.Usable (D.control z) (100*slack r d) := by sorry

end Timed

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resolution error for a coherent superposition of lengths and masks. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseCompact.Program
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux Finset
open ShuffleLift (slot slot_run)
open Control (flat place)
open GridFlagAux (turn)
open TensorCall (controlled controlled_norm)
open scoped Classical Matrix
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ} {I : Type} [Fintype I]
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem packet_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ sample) z
    let P := packetPart hr hb hn R
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by sorry

theorem distribute_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ sample) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ mass x * (penalty b q τ δ)^2 := by sorry

theorem assembled_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ sample) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      mass x * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible arithmetic on a signed clock and the genuine pulse coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

open Arithmetic (Price output_cost use_clean)
open SmallCycleControl (tagged)
open BitCircuit (code)
variable {P δ : ℝ}
theorem timed_packet (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+(ticks d)) P δ) :
    RoutedBoth (fun x : Timed g r b q d => x.group.src hb (x.control z))
      (fun x => x.group.dst hb (x.control z)) (q*P) (margin r b q d δ) := by sorry

def timedSrc (hb : 2 ≤ b) (x : Timed g r b q d) :=
  tagged (code x.reg) (x.group.initial hb)
def timedDst (hb : 2 ≤ b) (x : Timed g r b q d) :=
  tagged (code x.reg) (x.group.final hb)

theorem timed_clean (g : ℕ) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : Accepts hb (work d+(ticks d)) P δ) :
    RoutedBoth (timedSrc (g:=g) (r:=r) (q:=q) (d:=d) hb) (timedDst hb)
      (Price r b q d (ticks d) P) (margin r b q d δ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A gate table valid at the real duration across the entire grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work gain Request request bankWord key register Input output time controls_eq)
open HaarDynamics (PulseChoice chosen chosen_allowed)
open PulseCoordinate (Axis Point box block block_self box_error)
open PulseCompact (clockWord clock clock_bound)
variable {g r b q d τ : ℕ} {z : ℤ}

open PulseCompact HaarDynamics HaarPulse PulseCoordinate SmallCycleControl
open scoped Matrix
variable {K N κ n : ℕ} {t δ : ℝ}

def frac (κ τ : ℕ) := work (κ/2)+τ

structure CellWorks (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (g q : ℕ) (δ : ℝ) : Prop where
  cell : ∀ (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    {n : ℕ} (hn : n ≤ b^2) {t : ℝ}, |t| ≤ 1 →
    ∀ (z : Axis g r → ZMod (2^κ)) (u : Point g r), u ∈ box z →
    ‖padMatrix (Fin.castLEEmb hr) t q (frac κ τ) n (block (chosen r hg dual y) a u)‖ ≤ 1 →
    ∀ (x : V n (2*r)),
                        let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
                        let T := applyTensor n (chosen r hg dual y) a t u
                        ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ
  bypass : ∀ (j : Digit (K+b^2)), b^2 < j.val → ∀ (w : Space (payloadWidth r b κ τ)),
    run U (ReachPad h (tagged (off j) w)) = ReachPad h (tagged (off j) w)

theorem timed_actual (K : ℕ) (hb : 2 ≤ b) (D : Timed g r b q d) :
    guarded K Timed.k (timedDst hb) (.inl D) =
      inlet K D.room hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a D.t D.u D.x) := by sorry

theorem cell_gate (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b (2*d) (ticks d) ≤ N) (U : Circuit N)
    (he : ∀ x : FlagInput (Timed g r b q d) K b (payloadWidth r b (2*d) (ticks d)),
      ‖run U (ReachPad h (guarded K Timed.k (timedSrc hb) x)) -
        ReachPad h (guarded K Timed.k (timedDst hb) x)‖ ≤ δ) :
    CellWorks hr hb h U g q δ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A programmable signed time on the physical wires in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 285000
noncomputable section
namespace FourierSchur.PulseCompact.Program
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
variable {sample : ℝ}

theorem physicalLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by sorry

theorem physicalLeft_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by sorry

theorem physicalRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by sorry

theorem physicalRight_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Bad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Measurability of the actual rounded-matrix test at ties -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open HaarDynamics HaarPulse PulseCoordinate MeasureTheory
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}

/-- Real and imaginary parts are rounded as in the digital pulse.
The matrix norm is tested in the mathematical analysis only. -/
def violation (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) : Set (Point g r) :=
  {u | 1 < ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖}

theorem measurable_numerator (j : ℕ) : Measurable (numerator j) := by sorry

theorem violation_measurable (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) :
    MeasurableSet (violation hr p q j t a) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Clock Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Time precision and physical gate count for a complete table of cells -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open Arithmetic (work Price digits)
open PulseCompact

theorem clock_bound_width {A c L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) :
    ((work (digits A c L) + ticks (digits A c L) + 3:ℕ):ℝ) ≤ L^c := by sorry

theorem clock_circuit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      ∃ N, ∃ h : totalWidth K r b (2*d) (ticks d) ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2)
          (Price r b q d (ticks d) (directCharge F B s E b σ A c L)) ∧
        CellWorks hrb hb h U g q (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Integral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integrate the true ideal output with the printed time held fixed on every cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program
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
variable {sample : ℝ}

theorem averageLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Resolution τ sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by sorry

theorem averageRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Resolution τ sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by sorry

end FourierSchur.PulseCompact.Program

end
end

-- Pulse Slot Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Group defects at a supplied clock value relative to the desired real time. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program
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
variable {sample : ℝ}

def costLeft (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
  let m := width (Labels k l g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costLeft_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

def costRight (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : l ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
  let m := width (Labels l k g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costRight_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

def groupCost (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (hl : l ≤ K) (sample t : ℝ) (v : W k l g r) : ℝ :=
  if y.1 then costRight (k:=k) (l:=l) hr hb h U hg a dual y hl sample t v
  else costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v

theorem groupCost_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : Resolution τ sample t) (v : W k l g r) :
    (groupCost hr hb h U hg a dual y hk hl sample t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by sorry

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Clock Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical error for one length, charging only a nonempty failing group -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def lossPart (hr : 2*r ≤ b) (op : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g) (u : Point g r)
    (v : Word n (2*r) → ℂ) : Word n (2*r) → ℂ :=
  if u ∈ violation hr op q j t a then if 0 < n then v else 0 else 0

theorem actual_word [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v w : Word n (2*r) → ℂ) (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
    let l := lossPart hr (chosen r hg dual y) q (frac κ τ) t a u v
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Achieved
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform group bound along the ideal trajectory for every correctly rounded time word. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact.Program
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
    ∀ (y : PulseChoice) (j : Fin g) (sample u : ℝ) (as : List (Fin g)) (hk : k ≤ K) (hl : l ≤ K),
    Resolution τ sample u →
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op y) b u) as
    let f := groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample u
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

end FourierSchur.PulseCompact.Program

end
end

-- Digital Pulse Edge Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonal sum over all masks, including the empty and overflow cases -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem timed_packet_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ t) z
    let P := packetPart hr hb hn R
    let l := lossPart hr (chosen r hg dual y) q (frac κ τ) t a u v
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by sorry

def distributionLoss {a : Fin g} (hr : 2*r ≤ b) (op : Pulse g r) (q j : ℕ) (t : ℝ)
    (u : Point g r) (x : Distribution k l r a) : Distribution k l r a :=
  fun y s i => lossPart hr op q j t a u (x y s i)

theorem timed_distribute_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ t) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ PulseCompact.mass x * δ^2 +
      4 * PulseCompact.mass (distributionLoss hr (chosen r hg dual y) q (frac κ τ) t u x) := by sorry

theorem timed_assembled_error [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ t) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      PulseCompact.mass x * δ^2 +
        4 * PulseCompact.mass (distributionLoss hr (chosen r hg dual y) q (frac κ τ) t u x) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end
