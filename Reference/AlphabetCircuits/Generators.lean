import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.Interactions.NextBandFinish
import Reference.Interactions.SharePulse
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Discretization.GridCutoffKernel
import Reference.Recursion.RecursionNodeTreeCost
import Reference.PulseGeneration.Flag
import Reference.HarmonicAnalysis.GroupPulseProduct
import Reference.HarmonicAnalysis.HaarFinalTraceGroup

-- Original Alphabet Generators
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two actual generators used for the parity average

The sign appears on both ends of the first matrix. The minus sign in
the contragredient representation converts the phase i to -i. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset HaarPair PaddedPhysical
open scoped Matrix
variable {s k l j L : ℕ} {C : ℝ}

def phaseLetter (h : j ≤ s) (u : Fin 2) (i : Fin s) : ℂ :=
  if u = 0 then 1 else sign (inside h) (zeroLetter i)

theorem phase_norm (h : j ≤ s) (u : Fin 2) (i : Fin s) : ‖phaseLetter h u i‖ = 1 := by sorry

def selection (k l : ℕ) (h : j ≤ s) (u : Fin 2) : HaarTrace.Op (PairSpace k l s) :=
  if u = 0 then blockHamiltonian k l s true else conjugated k l h

theorem sandwich_self {R : Type*} [Ring R] [StarRing R] (H U : R)
    (hH : star H = H) (hU : star U = U) : star (U*H*U) = U*H*U := by sorry

theorem selection_self (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    star (selection k l h u) = selection k l h u := by sorry

theorem parity_term (h : j ≤ s) (i b : Fin s) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    let A := blockEntry k l s false b i
    let B := blockEntry k l s true b i
    U (A (B (U v))) =
      (sign (inside h) (zeroLetter b) * sign (inside h) (zeroLetter i)) • A (B v) := by sorry

theorem selection_apply (h : j ≤ s) (u : Fin 2) (v : PairSpace k l s) :
    selection k l h u v =
      ∑ i, ∑ b, (phaseLetter h u b * phaseLetter h u i) •
        blockEntry k l s false b i (blockEntry k l s true b i v) := by sorry

def skew (s : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : HaarTrace.Op H) : HaarTrace.Op H := (-Complex.I * (s:ℂ)⁻¹) • A

theorem skew_star {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℕ) (A : HaarTrace.Op H) (h : star A = A) : star (skew s A) = -skew s A := by sorry

def generators (k l : ℕ) (h : j ≤ s) (u : Fin 2) : Op (PairSpace k l s) :=
  (skew s (selection k l h u)).toLinearMap

theorem generator_ham (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    generators k l h u =
      ham (matrices k l s) (s:ℂ)⁻¹ (fun b => if b then 0 else 1) (fun b => if b then 1 else 0)
        (fun i => Complex.I * phaseLetter h u i) (phaseLetter h u) := by sorry

theorem generator_valid (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    Generator (matrices k l s) (s:ℂ)⁻¹ (generators k l h u) := by sorry

theorem contraction_uniform (k l : ℕ) (h : j ≤ s) (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) :
    DuhamelComparison.Uniform (generators k l h) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1. Replacing each chronological pulse by the grouped product

The word and its real time can vary across the retained labels and
reference coordinates. In the comparison both sides take exactly the
same signed prefix, including an empty prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}
open FourierSchur.Pulse

def firstChoice : PulseChoice := (false,false,false,false)

def groupWord (k l n L c : ℕ) (p : PulseChoice → HaarPulse.Pulse g r)
    (w : Word PulseChoice) (u : ℝ) : Module.End ℂ (Space k l g r n) :=
  (groupRun k l n L c (labels p firstChoice (reverseWord w))
    (times firstChoice (reverseWord w) u) w.length).toLinearEquiv.toLinearMap

theorem groupWord_norm (L c : ℕ) (p : PulseChoice → HaarPulse.Pulse g r)
    (w : Word PulseChoice) (u : ℝ) (x : Space k l g r n) :
    ‖groupWord k l n L c p w u x‖ = ‖x‖ := by sorry

theorem word_control {E V I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (P : E →ₗ[ℂ] V)
    (R S : I → Module.End ℂ V) (ψ : I → E) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hu : ∀ i z, ‖z‖ = 1 → ‖R i (P z) - S i (P z)‖ ≤ ε) :
    let e := fun i => R i (P (ψ i)) - S i (P (ψ i))
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ ε := by sorry

variable [NeZero g] [NeZero r]

theorem groupWord_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : States k l g r) (hn : ‖ψ‖ = 1) (w : Word PulseChoice) (u : ℝ)
    (hw : w.length ≤ L^c) (hu : |u| * charge id w ≤ duration L c) :
    let op := chosen r (chosen_count hg) dual
    let x := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    ‖groupWord k l D.n L c op w u x -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) w u x‖ ≤
        (w.length:ℝ) * (2*Real.exp (-(A*L))) := by sorry

theorem groupWord_reference {I : Type*}
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : I → States k l g r) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (w : I → Word PulseChoice) (u : I → ℝ) (m : ℕ) (hm : m ≤ L^c)
    (hw : ∀ i, (w i).length ≤ m) (hu : ∀ i, |u i| * charge id (w i) ≤ duration L c) :
    let op := chosen r (chosen_count hg) dual
    let x := fun i => prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i)
    let e := fun i => groupWord k l D.n L c op (w i) (u i) (x i) -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (w i) (u i) (x i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤
      (m:ℝ) * (2*Real.exp (-(A*L))) := by sorry

theorem groupPrefix_reference {I : Type*} {B : ℝ}
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : I → States k l g r) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (y u : I → ℝ) (hu : ∀ i, |u i| ≤ ((L:ℝ)^(smallPower B (a+1)))⁻¹) (m : ℕ) :
    let op := chosen r (chosen_count hg) dual
    let x := fun i => prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i)
    let w := fun i => (schedule L dual (y i)).take m
    let e := fun i => groupWord k l D.n L countPower op (w i) (u i) (x i) -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (w i) (u i) (x i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤
      ((min m (L^countPower):ℕ):ℝ) * (2*Real.exp (-(A*L))) := by sorry

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Devices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the entire shared phase program on the same L² clock
for every valid call of a permutation or extension batch. Both total
work and sum of squares are M times the same polynomial in L. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (ColumnRoute)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

abbrev polynomial (L t : ℕ) := L^(2*rank 1 10 t)

def Slots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, ColumnRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    Slots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by sorry

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, Slots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Global Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform rates when the precision exponent changes down the tree.
Use the original geometric scale L for the cuts. Only the terminal
and boundary synthesis uses the larger scale A*L, at most L squared. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
open Model NandCompiler RectShift
open RowRecursionBoundary (packed decoded price)
open AppendPort (Change)
open RectEncoder (Label input output)
variable {L A B : ℝ}

theorem precision_grow (ha : 1 ≤ A) (hl : 1 ≤ L) : L ≤ A*L := by sorry

theorem precision_cost (ha : 1 ≤ A) (hh : A ≤ L) (C : ℝ) (N c : ℕ) :
    C*N*(A*L)^c ≤ |C| *N*L^(2*c) := by sorry

theorem uniform_rect (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 1 ≤ d, 1 ≤ v →
    1 ≤ L → A ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data N v).has g (Real.exp (-(A*L))/80) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+C*N*L^c) (Real.exp (-(A*L))) := by sorry

theorem uniform_projected (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → A ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Move (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by sorry

theorem uniform_terminal :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ (N d v : ℕ) (L : ℝ), N = d*v → ∀ hd : 1 ≤ d,
      1 ≤ v → v ≤ d → 2 ≤ L → A ≤ L → (d:ℝ) ≤ (L^5)^2 →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (C*N*L^c) (Real.exp (-(A*L))) := by sorry

theorem uniform_small :
    ∃ b : ℕ, ∀ {A : ℝ}, 1 ≤ A → ∀ {L m W : ℕ}, 4 ≤ L → A ≤ (L:ℝ) →
    1 ≤ W → W ≤ m → m ≤ 4^L → Site.small ∈ program L m W →
    (narrow Main.data m W).has (m*(20*(L:ℝ))^b) (Real.exp (-(A*L))/80) := by sorry

end FourierSchur.RecursionNode

end
end

-- Row Circuit Generator Maximum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact common workspace, computed on binary headers without expanding
the register size in unary. Ties preserve the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_lt)

def missed (xs : List ℕ) (n : ℕ) :=
  xs.flatMap (fun k => if decide (n < k) then [false] else [])

def accepts (xs : List ℕ) (n : ℕ) := (missed xs n).head?.getD true

def winners (xs : List ℕ) :=
  xs.flatMap (fun n => if accepts xs n then [n] else [])

def largest (xs : List ℕ) := (winners xs).head?.getD 0

theorem accepts_iff (xs : List ℕ) (n : ℕ) :
    accepts xs n = true ↔ ∀ k ∈ xs, k ≤ n := by sorry

theorem largest_spec {xs : List ℕ} {n : ℕ} (hn : n ∈ xs) :
    largest xs ∈ xs ∧ ∀ k ∈ xs, k ≤ largest xs := by sorry

theorem head_fast {α : Type} [Data α] (d : α) :
    Fast (fun a : Rows α => a.vals.head?.getD d) := by sorry

theorem accepts_fast : Fast (fun z : Rows ℕ × ℕ => accepts z.1.vals z.2) := by sorry

theorem largest_fast : Fast (fun z : Rows ℕ => largest z.vals) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Streams
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate all gate descriptions of a list of subcalls. The direction
marker is read from the ticket. Each address may have its own wire count.
The time bound uses actual output lengths and the caller's clock. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open SKInput (Slot description)
open Polynomial (X eval_X)
open EffectiveLibraryInteger (tuple)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}
variable {ι β : Type} [Data β] {fee : ι → ℕ} {src : ι → Tape}
  {jobs : ι → List β} {p : ι → ℕ} {k : β → ℕ} {inv : β → Bool}

def chooseSlot {n : ℕ} (b : Bool) (f r : List (Slot n)) := if b then r else f

theorem describe_one (S T : ∀ j, List (Slot (w j)))
    (hs : Writes (charge parameters C) (query parameters) (fun t => description (S t.1) t.2))
    (ht : Writes (charge parameters (fun j => dagger (C j))) (query parameters)
      (fun t => description (T t.1) t.2))
    (hk : Fast k) (hb : Fast inv) {z : ι → β}
    (hz : Writes fee src (fun i => code (Ix.mk (p i),z i)))
    (hl : ∀ i, (C (k (z i))).length ≤ fee i) :
    Writes fee src (fun i => description (chooseSlot (inv (z i)) (S (k (z i)))
      (T (k (z i)))) (p i)) := by sorry

theorem describe_list (hu : Uniform parameters w C)
    (hk : Fast k) (hb : Fast inv)
    (hp : Writes fee src (fun i => code (Ix.mk (p i))))
    (hj : Writes fee src (fun i => code (Rows.mk (jobs i))))
    (hl : ∀ i, ∀ z ∈ jobs i, (C (k z)).length ≤ fee i) :
    ∃ S : ∀ z, List (Slot (w (k z))),
      (∀ z, (S z).map Slot.g = if inv z then dagger (C (k z)) else C (k z)) ∧
      Writes fee src (fun i => code (Rows.mk ((jobs i).map fun z => description (S z) (p i)))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Built Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Named induction stages, their resource bounds and full physical action -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open SmallGrowth (bankSize widthLayer spaceLayer costLayer errorLayer loss loss_nonneg)
open SmallLayer (before Vec calls walkCost aux firstCost goalCost err)
open SmallCycleControl (registers wires budget bits)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev StageParts (k n p : ℕ) := Circuit n × Circuit n ×
  (ℕ → Circuit (cycleWidth k p)) × PathTest k × PathTest (k+1)

def PartsValid (hn : SmallGrowth.room k L ≤ n) (R : StageParts k n p) : Prop :=
  InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 R.1 ∧
  MapPass k (SmallGrowth.fits hn).2.1 (SmallGrowth.fits hn).2.2 R.2.1 ∧
  Cores k p R.2.2.1 ∧ PathValid k R.2.2.2.1 ∧ PathValid (k+1) R.2.2.2.2

theorem stage_parts (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n)
    (p : ℕ) : ∃ R : StageParts k n p, PartsValid hn R := by sorry

def stageAt (hx : before k < registers k+n) (hy : wires k < registers k+n)
    (hc : cycleWidth k p ≤ registers k+n) (R : StageParts k n p) :
    Circuit (registers k+n+aux k (registers k+n)) :=
  boost (sweep hy.le hc (growth k R.1 R.2.1) R.2.2.1)
    (destCheck hy R.2.2.2.2) (sourceCheck hx R.2.2.2.1) (calls k)

theorem stageAt_correct (hx : before k < registers k+n) (hy : wires k < registers k+n)
    (hc : cycleWidth k p ≤ registers k+n) {hn : SmallGrowth.room k L ≤ n}
    {R : StageParts k n p} (h : PartsValid hn R) :
    (stageAt hx hy hc R).length ≤ walkCost k (registers k+n) p (SmallGrowth.cost k L) ∧
    StageExec k (stageAt hx hy hc R) (errorLayer k L p) := by sorry

def actualStage (k L p : ℕ) (R : StageParts k (bankSize k L p) p) : Circuit (spaceLayer k L p) :=
  stageAt (input_space k L p) (output_space k L p) (wiring_bound k L p) R

theorem actualStage_correct {R : StageParts k (bankSize k L p) p}
    (h : PartsValid (growth_fits k L p) R) :
    (actualStage k L p R).length ≤ costLayer k L p ∧
    StageExec k (actualStage k L p R) (errorLayer k L p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Exponential
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The routed physical group exponential is the tensor-call target -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 360000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r n : ℕ}

def tensor (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :=
  powerMatrix n (ideal (p.which && p.dual) t (block p a u))

theorem tensor_read (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r)
    (F : States k l g r →ₗ[ℂ] (Word n (2*r) → ℂ))
    (h : ∀ i j v, F (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix n) i j *ᵥ F v) (v : States k l g r) :
    F (orbit (blockAction k l p a u) t v) = tensor n p a t u *ᵥ F v := by sorry

theorem guarded_read (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (F : States k l g r →ₗ[ℂ] (Word n (2*r) → ℂ))
    (h : ∀ i j v, F (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix n) i j *ᵥ F v)
    (hf : ∀ v, F (HaarTail.routeFlag k l p b a v) = if b^2 < n then F v else 0)
    (v : States k l g r) :
    F (branch (k:=k) (l:=l) p b t a u v) =
      if b^2 < n then F v else tensor n p a t u *ᵥ F v := by sorry

open FockUnitary HaarPulse.Pulse HaarTail MeasureTheory SiteWidth
attribute [local instance 9000] HaarPulse.invariantInner

theorem routedLeft_ae (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    let F := takeLeft p a s x y
    ∀ᵐ u ∂volume, F (T (guardedBlock k l p b t a v) u) =
      if b^2 < s.card then F (T v u) else tensor s.card p a t u *ᵥ F (T v u) := by sorry

theorem routedRight_ae (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    let F := takeRight p a s x y
    ∀ᵐ u ∂volume, F (T (guardedBlock k l p b t a v) u) =
      if b^2 < s.card then F (T v u) else tensor s.card p a t u *ᵥ F (T v u) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Word-wide gather, zero padding and lossless scatter

Every address / ordinal pair occurs at most once among the input letters.
Lanes with no corresponding letter are zero. Long groups retain every
letter in the spectator register and present a blank bank to the caller.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop key_inj key_lt)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem fit_iff (B : ℕ) (q : Requests p m) (x : Source p w k) (s : Fin m) :
    fit B q x s = true ↔ (length q x s).val ≤ B := by sorry

theorem cells_at (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B) :
    cells B q x (finProdFinEquiv (s,j)) = destination q x s j := by sorry

theorem destination_iff (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B)
    (i : Fin k) : index q x i = destination q x s j ↔
    q s = some (mask x i) ∧ (length q x s).val ≤ B ∧ (position q x i).val = j.val := by sorry

theorem gathered (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) (u : Fin (m*B))
    (hu : cells B q x u = index q x i) : payload B q x u = body (x i) := by sorry

theorem bank_some (q : Requests p m) (hu : Unique q) (x : Source p w k)
    (s : Fin m) (a : Word p) (h : q s = some a) (j : Fin B) :
    (((bank B q x).2 s).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by sorry

theorem dense_body (x : Source p w k) (a : Word p) (j : Fin B) :
    (((dense B x).2 a).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by sorry

theorem bank_none (q : Requests p m) (x : Source p w k) (s : Fin m)
    (h : q s = none) (j : Fin B) : ((bank B q x).2 s).2 j = 0 := by sorry

theorem scatter (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :
    (if (back B q x i).1 then (back B q x i).2 else spill B q x i) = body (x i) := by sorry

theorem no_spill (q : Requests p m) (hu : Unique q) (x : Source p w k) (s : Fin m)
    (i : Fin k) (h : q s = some (mask x i)) (hs : (packed (mask x i) x).1.card ≤ B) :
    spill B q x i = 0 := by sorry

theorem overflow_spill (q : Requests p m) (hu : Unique q) (x : Source p w k) (i : Fin k)
    (h : B < (packed (mask x i) x).1.card) : spill B q x i = body (x i) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Graph
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint reconstruction on the closed graph and physical trajectories -/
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

theorem restore_closed {E B I : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (F : Family E) (S : E →ₗᵢ[ℂ] B) (A : B →L[ℂ] B) (P Q : I → F.poly) (a : ℝ)
    (hb : ∀ x : E, ‖A (S x)‖ ≤ ∑ i, a * (‖(P i).val x‖ + ‖(Q i).val x‖))
    (v : F.V) : ‖A (seen F S v)‖ ≤ ∑ i, a * (‖F.lift (P i) v‖ + ‖F.lift (Q i) v‖) := by sorry

theorem restore_family {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (q : Bool)
    (F : Family (Domain V g r)) (P : Bool → Axis g r → F.poly)
    (hP : ∀ b m, (P b m).val = fockMap V g r (Q b m)) (v : F.V) :
    ‖recover N (Axis g r) V (seen F (measureBasis (H:=V) (g:=g) (r:=r) q) v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N * (‖F.lift (P false m) v‖ + ‖F.lift (P true m) v‖) := by sorry

theorem restore_graph (N : ℕ) [NeZero N] (hN : Even N) (q : Bool) (v : W k l g r) :
    ‖recover N (Axis g r) (States k l g r) (basisMap k l g r q v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖qPhysical k l false m v‖ + ‖qPhysical k l true m v‖) := by sorry

theorem actual_restore [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q : Bool) (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖recover N (Axis g r) (States k l g r) (basisMap k l g r q v)‖ ≤
      basisLoss N g r h T * ‖ψ‖ := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Short-pulse implementation of the parity average by Theorem G.1

There are only two generator labels. A pulse of label zero is an actual
padded contraction. A pulse of label one is that same contraction between
the two parity operations. Their common time is the word angle. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarPair PaddedPhysical Duhamel
variable {s k l j L : ℕ} {C A y : ℝ}

def pulseFlow (k l : ℕ) (h : j ≤ s) : Flow (generators k l h) :=
  QueryFlow.flow (fun i => skew s (selection k l h i))
    (fun i => skew_star s _ (selection_self k l h i))

theorem pulse_evolution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℕ) (B : HaarTrace.Op H) (t : ℝ) (x : H) :
    QueryFlow.pulse (skew s B) t x = QueryPrecision.evolution B s t x := by sorry

theorem pulse_actual (h : j ≤ s) (i : Fin 2) (t : ℝ) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    let P := QueryPrecision.evolution (blockHamiltonian k l s true) s t
    (pulseFlow k l h).P i t v = if i = 0 then P v else U (P (U v)) := by sorry

theorem pulse_zero (h : j ≤ s) (i : Fin 2) (t : ℝ) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero ((pulseFlow k l h).P i t v) := by sorry

theorem evolve_zero (h : j ≤ s) (p : Pulse.Word (Fin 2)) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (evolve (pulseFlow k l h) p 1 v) := by sorry

def profiles (_ : Fin 2) := QueryCoefficients.Profile.constant
def amplitudes (_ : Fin 2) : ℝ := 1/2

def program (L : ℕ) (y : ℝ) := QueryPulse.word L 1 profiles amplitudes 0 y

def precision (A C : ℝ) := QueryPulse.small 1 9 A (5*C+1)

theorem program_coherent (L : ℕ) (x y : ℝ) :
    (program L x).map Prod.fst = (program L y).map Prod.fst := by sorry

theorem velocity (h : j ≤ s) (t : ℝ) (v : PairSpace k l s) :
    QueryPulse.velocity (generators k l h) profiles amplitudes 0 t v =
      skew s (averaged k l h) v := by sorry

theorem short_program (h : j ≤ s) (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) (hy : |y| ≤ ((L:ℝ)^precision A C)⁻¹)
    (v : PairSpace k l s) (hv : ‖v‖ = 1) :
    (program L y).length ≤ L^QueryPulse.expn 1 ∧
    (∀ p ∈ program L y, |p.2| ≤ 1) ∧
    ‖evolve (pulseFlow k l h) (program L y) 1 v -
      QueryPrecision.evolution (averaged k l h) s y v‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1. All rounds with individually controlled group dynamics

At every round the new error is charged on the ideal word pair and
prepared vacuum. The old error propagates isometrically. A common
subdivision works on the entire retained time interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

theorem group_word_budget (hL : 240 ≤ L) {m : ℕ} (hm : m ≤ L^c) (A : ℝ) :
    (m:ℝ) * (2*Real.exp (-((A+c+1)*L))) ≤ Real.exp (-A*L) := by sorry

theorem absorb_two (hL : 240 ≤ L) (A : ℝ) :
    2 * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

variable [NeZero g] [NeZero r]

theorem groupStep
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp ((A+countPower+1)+4*(a+1)) ≤ L)
    (y σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (ψ : States k l g r) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let op := chosen r (chosen_count hg) dual
    let e := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
    ‖groupWord k l D.n L countPower op (schedule L dual y) σ (e ψ) -
      e (orbit dual y ψ (σ^4))‖ ≤ 2 * Real.exp (-A*L) := by sorry

theorem groupLoop_budget (hL : 240 ≤ L) (A a : ℝ)
    (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L) :
    (repetitions L (A+1) a:ℝ) * (2*Real.exp (-((A+1)+1)*L)) ≤ Real.exp (-A*L) := by sorry

omit [NeZero g] [NeZero r] in
theorem seededIteration (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (n : ℕ) (hn : 0 < n)
    (T : Module.End ℂ (Space k l g r D.n)) (ht : ∀ x, ‖T x‖ = ‖x‖) (δ ε : ℝ)
    (hδ : (n:ℝ)*δ ≤ ε)
    (hstep : ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
      ‖T (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (orbit dual y x (PaddedTime.scale y n ^4))‖ ≤ δ)
    (ψ : States k l g r) (hψ : SetZero ψ) (hu : ‖ψ‖ = 1) :
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤ ε := by sorry

theorem groupLoop_unit
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (ψ : States k l g r)
    (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let n := repetitions L (A+1) a
    let σ := PaddedTime.scale y n
    let T := groupWord k l D.n L countPower (chosen r (chosen_count hg) dual) (schedule L dual y) σ
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Bands
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared schedules restricted to one prescribed band of
actual dyadic alphabet cuts and rotations at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger.Comb (BandRoute)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

def BandSlots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, BandRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem band_devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    BandSlots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by sorry

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem band_batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, BandSlots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generalize simultaneous digitized columns to sweeps by alphabet
depth. A column pays for at most two alphabet sizes per depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def PanelRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Panels (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem panel_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : PanelRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by sorry

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (ColumnRoute PanelRoute priceBound Forward)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

def DepthSlots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, ColumnRoute M d w a.D N 10 g B hd (UnitInput M d w) ∨
      PanelRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem Slots.depth (hs : Slots lib L t a) : DepthSlots lib L t a := by sorry

theorem depth_devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    DepthSlots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by sorry

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem depth_batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, DepthSlots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute the shared L² clock, both precisions and every digitized
request with one machine. The precision exponent A is an input and
may change from node to node. Only the two integer precision factors
are fixed by the chosen approximation method. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowHalvingPaid
open EffectiveLibraryBits A2TM
open RowHalvingPrint (Job Header explicitJ initBits initialWidth asIx tape tape_eq tape_fast
  decode printDigit Digital clock_error explicitJ_small initBits_small initialWidth_small
  base_fast callCode_eq callCode_length)
open RowHalvingScale (Input base calls)
open QueryPulseThreshold (callBits threshold pulseDegree callExponent)
open InitCapacity (factor)
open ElementaryFixed (val)

abbrev slotBits (L : ℕ) := callBits (L^2) (1+4+6) 1 10
abbrev stepBits (L : ℕ) := InteractionLayerLedger.digits (L^2) 10 (1+4)

def sheet (A L M r : ℕ) : Header :=
  let J := explicitJ L M r A
  (⟨initBits L A⟩,⟨initialWidth L M r A⟩,⟨J⟩,InitSchedule.size (base L r) J,
    ⟨L^2⟩,⟨stepBits L⟩,⟨slotBits L⟩)

def printJob (x : Ix × Job) : Header × TMList.Rows Digital :=
  let A := x.1.val
  let L := x.2.1.val
  let M := x.2.2.1
  let r := x.2.2.2.1
  let v := x.2.2.2.2
  (sheet A L M r,⟨tape (slotBits L) L M r v (explicitJ L M r A)⟩)

variable {α : Type} [Data α] {A L M r : α → ℕ}

theorem clock_small (hL : Small L) : Small (fun i => L i ^ 2) := by sorry

theorem slotBits_small (hL : Small L) : Small (fun i => slotBits (L i)) := by sorry

theorem stepBits_small (hL : Small L) : Small (fun i => stepBits (L i)) := by sorry

theorem sheet_fast (ha : Small A) (hl : Small L) (hm : Fast M) (hr : Fast r) :
    Fast (fun i => sheet (A i) (L i) (M i) (r i)) := by sorry

theorem printJob_fast : Fast printJob := by sorry

theorem printJob_eq (A L M r v : ℕ) :
    let out := printJob (⟨A⟩,⟨L⟩,M,r,v)
    let J := explicitJ L M r A
    out.2.vals.map (fun x => (decode x.1,x.2)) = (calls L M r v J).map (printDigit (slotBits L)) ∧
    out.2.vals.length = 2*J+4 ∧ out.1.2.2.2.2.1.val = L^2 ∧
    out.1.2.2.2.2.2.1.val = stepBits L ∧ out.1.2.2.2.2.2.2.val = slotBits L := by sorry

theorem printJob_valid {L M r v A : ℕ} {B : ℝ} (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B) (hl : 4 ≤ L)
    (hb : 16*(factor A B + 1) ≤ (L:ℝ)) (ht : threshold (1+4+6) 1 10 ≤ L^2)
    (a : Digital) (hm : a ∈ (printJob (⟨A⟩,⟨L⟩,M,r,v)).2.vals) :
    let c := decode a.1
    let N := L^2
    let p := slotBits L
    let q : ℝ := 1+4+6
    RowHalvingScale.Valid M r N c ∧
    |val (p:=p) (BitVec.ofNat (2*p+4) a.2) - c.z| ≤ ((2:ℝ)^p)⁻¹ ∧
    ∀ δ ≤ Real.exp (-callExponent q 1 10 * N),
      QueryPhysical.accuracy p M c.change.alphabet c.D δ ≤
        Real.exp (-(q+1+pulseDegree q 1 10)*N) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Global Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform ordinary gate constants for both physical extensions.
Choose the boundary decoder once, before choosing the error exponent.
Keep the order, capacities and errors of the original wire composition. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

open NandCompiler Control ShuffleLift
open RowRecursionBoundary (branches)

theorem linear_uniform (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A →
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Change M (r+2*Δ) w (by omega) t G₁ δ →
    Change M (2*Δ) v (by omega) t G₂ δ →
    Change M (2*Δ+h) v (by omega) t G₃ δ →
    Change M (r+(2*Δ+h)) w (by omega) t G₄ δ →
    0 ≤ η → Encoder M (2*Δ+h) v (by omega) E η →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

theorem assembly_uniform (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A →
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Change M (r+2*Δ) w (by omega) t G₁ δ →
    Change M (2*Δ) v (by omega) t G₂ δ →
    Change M (2*Δ+h) v (by omega) t G₃ δ →
    Change M (r+(2*Δ+h)) w (by omega) t G₄ δ →
    Encoder M (2*Δ+h) v (by omega) E δ →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (linearPrice)

theorem additive_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A → ∀ {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursionPrice

namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance linearCost Supply dimensions boundary)

theorem node_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A → ∀ {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    0 ≤ δ → 0 ≤ η →
    (∀ hx : 1 ≤ u, Encoder m u w hx U δ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η) := by sorry

end FourierSchur.RecursionNodeRows

end
end

-- Small Uniform Built Stage TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary printer for the entire amplification stage, including the reversed runs -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open SmallGrowth (bankSize widthLayer spaceLayer)
open SmallLayer (before calls aux)
open SmallCycleControl (registers wires bits)
variable {u v w L : ℕ → ℕ}

def PrintedParts (u w v : ℕ → ℕ) (R : ∀ q, StageParts (u q) (w q) (v q)) : Prop :=
  Uniform parameters w (fun q => (R q).1) ∧
  Uniform parameters w (fun q => (R q).2.1) ∧
  Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1))
    (indexed (fun q => (R q).2.2.1)) ∧
  PathMachine u (fun q => (R q).2.2.2.1) ∧
  PathMachine (fun q => u q+1) (fun q => (R q).2.2.2.2)

theorem uniform_stageAt (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hx : ∀ q, before (u q) < registers (u q)+w q)
    (hy : ∀ q, wires (u q) < registers (u q)+w q)
    (hc : ∀ q, cycleWidth (u q) (v q) ≤ registers (u q)+w q)
    {R : ∀ q, StageParts (u q) (w q) (v q)} (h : PrintedParts u w v R) :
    Uniform parameters (fun q => registers (u q)+w q+aux (u q) (registers (u q)+w q))
      (fun q => stageAt (hx q) (hy q) (hc q) (R q)) := by sorry

theorem uniform_actualStage (hu : Fast u) (hL : Fast L) (hv : Fast v)
    {R : ∀ q, StageParts (u q) (bankSize (u q) (L q) (v q)) (v q)}
    (h : PrintedParts u (fun q => bankSize (u q) (L q) (v q)) v R) :
    Uniform parameters (fun q => spaceLayer (u q) (L q) (v q))
      (fun q => actualStage (u q) (L q) (v q) (R q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The sector decomposition preserves the norm of arbitrary joint data -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTail Finset Tableaux PulseCoordinate SiteWidth
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r d m n : ℕ}

abbrev Spectators (e : Fin m ↪ Fin d) (s : Finset (Fin k)) :=
  {x : Outside s d // OutsideOnly e s x}

theorem split_sum (e : Fin m ↪ Fin d) (f : Word k d → ℝ) :
    ∑ w, f w = ∑ s : Finset (Fin k), ∑ x : Spectators e s,
      ∑ z : Word s.card m, f (insert e s x.val z) := by sorry

theorem route_mass (p : Pulse g r) (v : States k l g r) :
    ‖v‖^2 = ∑ i, ‖(routeBasis k l p v).val i‖^2 := by sorry

theorem left_mass (p : Pulse g r) (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ∑ z, ‖takeLeft p a s x.val y v z‖^2 := by sorry

theorem right_mass (p : Pulse g r) (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ∑ z, ‖takeRight p a s x.val y v z‖^2 := by sorry

theorem tensor_unitary (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :
    tensor n p a t u ∈ Matrix.unitaryGroup (Word n (2*r)) ℂ := by sorry

theorem selected_mass (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (v : Word n (2*r) → ℂ) :
    (∑ z, ‖(if b^2 < n then v else tensor n p a t u *ᵥ v) z‖^2) = ∑ z, ‖v z‖^2 := by sorry

theorem branch_norm (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (v : States k l g r) : ‖branch (k:=k) (l:=l) p b t a u v‖ = ‖v‖ := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Circuit for the shared mask, ordinal numbers and all length words

The metadata is independent of the local payloads. It may therefore be
used for both routing directions even after a group unitary has run.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Requests codeQ key stop constant cmp mux)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem key_cost (p : ℕ) : HasCost (key (p:=p)) ((p+1)*2) := by sorry

abbrev Case (p w k m : ℕ) := Requests p m × Source p w k

def raw (z : Case p w k m) := (codeQ z.1,z.2)

def summary (z : Case p w k m) :=
  (codeQ z.1,mask z.2,position z.1 z.2,length z.1 z.2)

def symbols (z : Case p w k m) := fun i => body (z.2 i)

def keys (B : ℕ) (z : Case p w k m) := (index z.1 z.2,cells B z.1 z.2)

def routed (B : ℕ) (z : Case p w k m) := bank B z.1 z.2

theorem mask_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (fun z => mask z.2) 0 := by sorry

theorem symbols_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) symbols 0 := by sorry

theorem tape_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (fun z => tape z.1 z.2) (k*((p+1)*2)) := by sorry

def summaryCost (p k m : ℕ) :=
  k*((p+1)*2) + rankCost (p+1) (k+m) + m*(4*(p+1)+9+widthN (k+m)*3)

theorem summary_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) summary (summaryCost p k m) := by sorry

def cellCost (p k m : ℕ) := 4*widthN (k+m)+16+(p+1)*3

theorem cell_cost (B : ℕ) (s : Fin m) (j : Fin B) (p w k : ℕ) :
    From (summary (p:=p) (w:=w) (k:=k) (m:=m))
      (fun z => destination z.1 z.2 s j) (cellCost p k m) := by sorry

def keysCost (p k m B : ℕ) := k*((p+1)*2) + m*B*cellCost p k m

theorem keys_cost (p w k m B : ℕ) :
    From (summary (p:=p) (w:=w) (k:=k) (m:=m)) (keys B) (keysCost p k m B) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Inverse coordinate change and joint decoding

In the unchanged basis the switch is exactly the identity. Otherwise
the same estimate covers either the centered DFT or its inverse before
the adjoint of the full box sampling map.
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
variable {M V : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]

theorem box_adjoint_bound (N : ℕ) [NeZero N] (u : SamplesOn M N V) :
    ‖ContinuousLinearMap.adjoint (boxE M N V) u‖ ≤ ‖u‖ := by sorry

def decodedDiff (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x : Bool → Field M V) :=
  ContinuousLinearMap.adjoint (boxE M N V)
    (switch (gridDFTList N V ms) q q' (boxE M N V (x q))) - x q'

theorem decodedDiff_bound (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x : Bool → Field M V) :
    ‖decodedDiff N ms q q' x‖ ≤
      ‖gridDFTList N V ms (boxE M N V (x false)) - boxE M N V (x true)‖ +
      ‖recover N M V (x q')‖ := by sorry

theorem decodedDiff_same (N : ℕ) [NeZero N] (ms : List M) (q : Bool) (x : Bool → Field M V) :
    decodedDiff N ms q q x = recover N M V (x q) := by sorry

def inverseDefect (N : ℕ) [NeZero N] (ms : List (Axis g r)) (q q' : Bool)
    (v : W k l g r) := decodedDiff (M:=Axis g r) (V:=States k l g r) N ms q q'
      (fun b => basisMap k l g r b v)

theorem actual_inverse [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' : Bool) (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖inverseDefect (k:=k) (l:=l) N ms q q' v‖ ≤ (2 * basisLoss N g r h T) * ‖ψ‖ := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Rounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single polynomial-length word of actual padded contractions

The word labels and the subdivision count do not depend on the retained
time, and every angle is in the allowed time interval of Algorithm 7.1.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarPair PaddedPhysical Duhamel HaarFinalParam
variable {s k l j L d : ℕ} {C A y : ℝ}

def copies (p : Pulse.Word (Fin 2)) : ℕ → Pulse.Word (Fin 2)
  | 0 => []
  | n+1 => p ++ copies p n

theorem copies_length (p : Pulse.Word (Fin 2)) (n : ℕ) :
    (copies p n).length = n*p.length := by sorry

theorem copies_angles (p : Pulse.Word (Fin 2)) (n : ℕ) (hp : ∀ a ∈ p, |a.2| ≤ 1) :
    ∀ a ∈ copies p n, |a.2| ≤ 1 := by sorry

theorem copies_evolve (k l : ℕ) (h : j ≤ s) (p : Pulse.Word (Fin 2)) (n : ℕ) :
    evolve (pulseFlow k l h) (copies p n) 1 = (evolve (pulseFlow k l h) p 1)^n := by sorry

def exponent (A C : ℝ) := countPower+4+precision (A+1) C
def rounds (L : ℕ) (A C : ℝ) := L^exponent A C

def sequence (L : ℕ) (A C y : ℝ) : Pulse.Word (Fin 2) :=
  copies (program L (y / rounds L A C)) (rounds L A C)

theorem coherent_labels (L : ℕ) (A C x y : ℝ) :
    (sequence L A C x).map Prod.fst = (sequence L A C y).map Prod.fst := by sorry

theorem subdivision (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (A C : ℝ) :
    0 < rounds L A C ∧ |y / rounds L A C| ≤ ((L:ℝ)^precision (A+1) C)⁻¹ := by sorry

theorem subdivision_error (hL : 240 ≤ L) (he : (2*exponent A C)^2 ≤ L) :
    (rounds L A C:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem repeat_target (h : j ≤ s) (y : ℝ) (n : ℕ) (hn : 0 < n) (v : PairSpace k l s) :
    (fun z => QueryPrecision.evolution (averaged k l h) s (y/n) z)^[n] v =
      QueryPrecision.evolution (averaged k l h) s y v := by sorry

theorem contraction_program (h : j ≤ s) (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hs : s = 2^bits L countPower d) (hs' : (s:ℝ) ≤ Real.exp (C*L))
    (hy : |y| ≤ (s:ℝ)/d) (he : (2*exponent A C)^2 ≤ L)
    (v : PairSpace k l s) (hv : ‖v‖ = 1) :
    let p := sequence L A C y
    p.length ≤ L^(exponent A C + QueryPulse.expn 1) ∧
    (∀ a ∈ p, |a.2| ≤ 1) ∧
    ‖evolve (pulseFlow k l h) p 1 v -
      QueryPrecision.evolution (averaged k l h) s y v‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Global Half
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose both halving rates before selecting the recursion depth.
The precision metadata J and b and the request list are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width boundary)
open RowRecursionChild (cap Encoder)
open GateBounds (narrow)
open Model RectShift NandCompiler

theorem rectangles_uniform (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∃ e : ℕ, ∀ A : ℝ, 1 ≤ A → ∀ {L M r v : ℕ} {g g' : ℝ}, ∀ h : Input L M r v, A ≤ (L:ℝ) →
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) →
      (narrow Main.data (rect L M r v) v).has g (Real.exp (-(A*L))/80) →
      (narrow Main.data (boundary L M r v) v).has g' (Real.exp (-(A*L))/80) →
      Encoder M (height L r) (width M r v) (le_trans (by decide) (child_fit h).1)
        (3*g+K*(rect L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) ∧
      Move (fun q : RectEncoder.Label (boundary L M r v) (2*delta L r) (width M r v) =>
            ket (RectEncoder.input q))
        (RectEncoder.output (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r))
        (3*g'+K*(boundary L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) := by sorry

end FourierSchur.RowHalvingScale

namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width retained boundary)
open RowRecursion (totalPrice)
open GateBounds (narrow)
open RowHalving (loss)
open InitCapacity (factor)
open InitSchedule (size precision fits)
open InitLaunch (Domain)

theorem ending_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L M r v J : ℕ} {g g' : ℝ} {G : Call → ℝ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      AppendPort.Extension M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v G g g' K C e c) (loss (A+1) L) := by sorry

end FourierSchur.RowHalvingScale

namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta boundary)
open InitSchedule (size precision fits)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (loss permutation charge)

theorem assembly_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A B L) a) ∧
      ∀ (G : Call → ℝ) (g g' : ℝ),
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      RoutedBoth (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (cost L M r v J b A B G g g' K C e c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowHalvingScale

namespace FourierSchur.RecursionNode
open RowRecursionChild (cap)
open RowRecursionPrice (boundary)
open RowHalvingScale (base rect calls scale Valid Call Supply tolerance cost)
open InitSchedule (size fits precision)
open GateBounds (narrow)

theorem perm_assembly_uniform :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L m W r v : ℕ} {inv : Bool},
    100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 840+5*2+(A+1+1) ≤ (L:ℝ) →
    Site.perm r v inv ∈ program L m W →
    let M := cap m r v
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
      Supply L M r v J G (tolerance A L) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
      Perm m (.perm r v inv)
        (cost L M r v J b A 2 G (F (rect L M r v) (min W (rect L M r v)))
          (F (boundary L M r v) (min W (boundary L M r v))) K C e c +
          (if inv then signCost M else 0)) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Built Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All degrees and accuracies use the same ordered stage constructor -/
set_option autoImplicit false
set_option maxHeartbeats 235000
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
open SmallCycleControl (registers wires)

abbrev stageBank (q j : ℕ) := bankSize (level q j) (timeBits q) (timeBits q)
abbrev Components := ∀ q j : ℕ, StageParts (level q j) (stageBank q j) (timeBits q)

def ComponentsValid (R : Components) : Prop :=
  ∀ q j, PartsValid (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def ComponentsPrinted (R : Components) : Prop :=
  PrintedParts (fun z => level z.unpair.1 z.unpair.2)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => R z.unpair.1 z.unpair.2)

def built (R : Components) : Stages :=
  fun q j => actualStage (level q j) (timeBits q) (timeBits q) (R q j)

theorem components_exist : ∃ R : Components, ComponentsValid R := by sorry

theorem built_correct {R : Components} (h : ComponentsValid R) : Correct (built R) := by sorry

theorem built_generated {R : Components} (h : ComponentsPrinted R) :
    GeneratedStages (built R) := by sorry

theorem built_bounds : ∃ R : Components, ComponentsValid R ∧ Bounds (built R) := by sorry

theorem complete_printer {R : Components} (h : ComponentsValid R) (hu : ComponentsPrinted R) :
    Uniform parameters work (assemble (built R)) ∧
    Uniform parameters work (fun q => dagger (assemble (built R) q)) ∧ Bounds (built R) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One matrix-failure projection for all steps of the guarded group loop
The guard changes neither the coordinate distribution nor the norm of
any measurable cell. This applies even when the guard is in superposition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseCompact
open FockUnitary HaarPulse HaarLoops HaarTail PulseCoordinate MeasureTheory HaarPulse.Pulse
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

theorem ordered_norm (p : Pulse g r) (b : ℕ) (t : ℝ) (u : Point g r) (as : List (Fin g))
    (v : States k l g r) : ‖ordered (k:=k) (l:=l) p b t u as v‖ = ‖v‖ := by sorry

theorem cut_norm_congr {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {μ : Measure X} {S : Set X} (hs : MeasurableSet S)
    (v w : Lp H 2 μ) (he : ∀ᵐ u ∂μ, ‖v u‖ = ‖w u‖) :
    ‖cutMap hs v‖ = ‖cutMap hs w‖ := by sorry

theorem prefix_mass (p : Pulse g r) (b : ℕ) (t : ℝ) (as : List (Fin g))
    (v : W k l g r) {S : Set (Point g r)} (hs : MeasurableSet S) :
    let T := basisMap k l g r p.momentum
    ‖cutMap hs (T (groupProduct (guardedBlock k l p b t) as v))‖ = ‖cutMap hs (T v)‖ := by sorry

theorem prefix_failure (p : Pulse g r) (b : ℕ) (t R : ℝ) (as : List (Fin g))
    (v : W k l g r) :
    ‖failed k l p R (groupProduct (guardedBlock k l p b t) as v)‖ = ‖failed k l p R v‖ := by sorry

theorem mass_eq {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]
    (x y : Multi I E) (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by sorry

theorem seed_failure {I : Type} [Fintype I] (p : Pulse g r) (b : ℕ) (t R : ℝ)
    (as : List (Fin g)) (v : Multi I (W k l g r)) :
    let A := failed k l p R
    let U := groupProduct (guardedBlock k l p b t) as
    ‖seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=I)
      (fun x => A (U x)) v‖ =
      ‖seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=I) A v‖ := by sorry

end FourierSchur.PulseCompact

end
end

-- Schwartz Bounds Routed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The tensor-power description immediately after (7.4), with no
length cutoff and at each point of the selected coordinate system. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open Tableaux HaarPulse HaarLoops PulseCoordinate PulseCompact
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r : ℕ}

theorem routed_left (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (t : ℝ) (f : Test k l g r) (u : Point g r) (s : Finset (Fin k))
    (x : Spectators (letters r a) s) (y : Word l (2*(g*r))) :
    PulseCompact.tensor s.card p a t u ∈ Matrix.unitaryGroup (Word s.card (2*r)) ℂ ∧
    takeLeft p a s x.val y (localPulse k l p a t f u) =
      PulseCompact.tensor s.card p a t u *ᵥ takeLeft p a s x.val y (f u) := by sorry

theorem routed_right (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (t : ℝ) (f : Test k l g r) (u : Point g r) (s : Finset (Fin l))
    (x : Spectators (letters r a) s) (y : Word k (2*(g*r))) :
    PulseCompact.tensor s.card p a t u ∈ Matrix.unitaryGroup (Word s.card (2*r)) ℂ ∧
    takeRight p a s x.val y (localPulse k l p a t f u) =
      PulseCompact.tensor s.card p a t u *ᵥ takeRight p a s x.val y (f u) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Pulse Route Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Boolean gather and scatter on a shared bank of group lanes

The data bank has m*B slots, independently of the number k of inputs.
Each direction uses one batched join. Coverage of the original positions
is computed from the same keys that will subsequently be used to scatter.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (constant mux)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ} {A : Type} [Encoding A] {u : Case p w k m → A}

def gatherCost (p w k m B : ℕ) := lookupCost (p+1+widthN (k+m)) (w+1) k (m*B)
def scatterCost (p w k m B : ℕ) := lookupCost (p+1+widthN (k+m)) (w+1) (m*B) k

theorem gather_cost (hk : From u (keys B) 0) (hx : From u symbols 0) :
    From u (fun z => payload B z.1 z.2) (gatherCost p w k m B) := by sorry

theorem scatter_cost (hk : From u (keys B) 0) (hx : From u (fun z => payload B z.1 z.2) 0) :
    From u (fun z => back B z.1 z.2) (scatterCost p w k m B) := by sorry

def tailCost (w k : ℕ) := k*(2+(w+1)*3)

theorem spill_cost (h : From u (fun z => back B z.1 z.2) 0) (hx : From u symbols 0) :
    From u (fun z => spill B z.1 z.2) (tailCost w k) := by sorry

theorem symbols_back (h : From u (fun z => back B z.1 z.2) 0)
    (hs : From u (fun z => spill B z.1 z.2) 0) : From u symbols (tailCost w k) := by sorry

theorem route_wires (hm : From u summary 0) (hs : From u (fun z => spill B z.1 z.2) 0)
    (hp : From u (fun z => payload B z.1 z.2) 0) : From u (routed B) 0 := by sorry

theorem summary_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) summary 0 := by sorry

theorem spill_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) (fun z => spill B z.1 z.2) 0 := by sorry

theorem payload_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) (fun z => payload B z.1 z.2) 0 := by sorry

theorem raw_wires (hm : From u summary 0) (hx : From u symbols 0) : From u raw 0 := by sorry

def forwardCost (p w k m B : ℕ) :=
  summaryCost p k m + keysCost p k m B + gatherCost p w k m B +
  scatterCost p w k m B + tailCost w k

def reverseCost (p w k m B : ℕ) := keysCost p k m B + scatterCost p w k m B + tailCost w k

theorem forward (p w k m B : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (routed B) (forwardCost p w k m B) := by sorry

theorem backward (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) raw (reverseCost p w k m B) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint decoding with one coherent seed and an arbitrary reference -/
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
open HaarFinalParam
section
variable [NeZero g] [NeZero r]

theorem inverse_seed_sq (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z)‖^2) ≤
      (2 * basisLoss N g r h T)^2 * ‖ψ‖^2 := by sorry

theorem inverse_reference {I : Type*} (κ : ℕ) (hκ : 2 ≤ κ)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : HasSum (fun i => ‖ψ i‖^2) 1) :
    let N := 2^(2*κ)
    let err := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i) p t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ 2 * basisLoss N g r h T := by sorry

end
variable {K D L c : ℕ} {a : ℝ}

theorem schedule_inverse {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (A : ℝ) :
    let N := 2^(2 * precision L (bitFactor a (A+1)))
    let op := chosen r (chosen_count hg) dual
    let err := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N (univ : Finset (Axis g r)).toList q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Counting the actual list of calls and the inner quartic pulses -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open PaddedPhysical HaarFinalParam
variable {L d s : ℕ} {x y : ℝ}

theorem sequence_cost (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (A C : ℝ) :
    (sequence L A C y).length ≤ L^(exponent A C + QueryPulse.expn 1) ∧
    ∀ p ∈ sequence L A C y, |p.2| ≤ 1 := by sorry

def pulseTotal (L : ℕ) (A a : ℝ) (p : Pulse.Word (Fin 2)) : ℕ :=
  (p.map (fun b => repetitions L A a * (schedule L true b.2).length)).sum

theorem pulseTotal_bound (hL : 240 ≤ L) (A a : ℝ) (p : Pulse.Word (Fin 2)) :
    pulseTotal L A a p ≤ p.length * L^(countPower+4+smallPower (A+1) (a+1)*4+countPower) := by sorry

theorem contraction_cost (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hx : |x| ≤ 1) (A a : ℝ) :
    let y := x*s/d
    let p := sequence L (A+1) (a+1) y
    (∀ b ∈ p, |b.2| ≤ 1) ∧
    pulseTotal L (A+1+1) a p ≤ L^(exponent (A+1) (a+1) + QueryPulse.expn 1 +
      (countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower)) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parity on the actual retained seed and oscillator domain

For each seed, undo its paired letter change, apply parity on word A,
then redo the paired change. This acts on the entire data-oscillator
space, including vectors that have already accumulated pulse errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarTrace HaarLoops HaarPulse HaarTail FockUnitary HaarDynamics
open scoped InnerProductSpace TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r n j k l : ℕ}

theorem unitary_of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (U : Op E)
    (hU : ∀ v w, inner ℂ (U v) (U w) = inner ℂ v w) : U ∈ unitary (Op E) := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem lift_norm (g r : ℕ) (U : Op E) (hU : U ∈ unitary (Op E))
    (v : (filtration E g r).V) : ‖liftData E g r U v‖ = ‖v‖ := by sorry

theorem lift_initial (g r : ℕ) (U : Op E) (x : E) :
    liftData E g r U ((filtration E g r).incl (initial g r x)) =
      (filtration E g r).incl (initial g r (U x)) := by sorry

def seedData (g r : ℕ) (U : Fin n → Op E) :
    Module.End ℂ (Multi (Fin n) (filtration E g r).V) where
  toFun x := WithLp.toLp 2 (fun z => liftData E g r (U z) (x z))
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem seedData_norm (g r : ℕ) (U : Fin n → Op E) (hU : ∀ z, U z ∈ unitary (Op E))
    (x : Multi (Fin n) (filtration E g r).V) : ‖seedData g r U x‖ = ‖x‖ := by sorry

def dressed (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) :
    Op (States k l g r) :=
  let B := HaarPair.basisChange k l true (D.U z)
  B * parity k l (g*r) (inside h) * star B

theorem basis_unitary (k l : ℕ) (D : Haar.Design (g*r)) (z : Fin D.n) :
    HaarPair.basisChange k l true (D.U z) ∈ unitary (Op (States k l g r)) := by sorry

theorem dressed_unitary (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) :
    dressed k l h D z ∈ unitary (Op (States k l g r)) := by sorry

theorem dressed_apply (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) (v : States k l g r) :
    dressed k l h D z (HaarPair.basisChange k l true (D.U z) v) =
      HaarPair.basisChange k l true (D.U z) (parity k l (g*r) (inside h) v) := by sorry

def seedParity (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (dressed (g:=g) (r:=r) k l h D)

theorem seedParity_norm (h : j ≤ g*r) (D : Haar.Design (g*r))
    (v : PaddedPhysical.Space k l g r D.n) : ‖seedParity k l h D v‖ = ‖v‖ := by sorry

theorem seedParity_prepare (h : j ≤ g*r) (D : Haar.Design (g*r)) (v : States k l g r) :
    seedParity k l h D (PaddedPhysical.preparation k l g r true D v) =
      PaddedPhysical.preparation k l g r true D (parity k l (g*r) (inside h) v) := by sorry

end FourierSchur.OriginalAlphabet

end
end
