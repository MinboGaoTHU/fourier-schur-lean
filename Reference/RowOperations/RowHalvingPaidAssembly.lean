import Reference.PulseGeneration.Flag
import Reference.Recursion.RecursionNodeBatch
import Reference.TensorPowers.ControlledTransform
import Reference.ExteriorPowers.MomentEstimates
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Reference.HarmonicAnalysis.GroupPulseProduct
import Reference.Interactions.LinkPlan
import Reference.Synthesis.DenseLibrary
import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowCutBound
import Reference.SchurTransform.TrimmingCost

-- Row Halving Paid Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combined physical bound for the length-by-length implementation.
Choose the halving depth before the changes, choose a common phase
program, then instantiate its actual schedules at all 2J+4 positions.
The displayed cost includes the length-selection overhead. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ decode callCode_eq)
open RowRecursionPrice (boundary changes)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library Priced)
open InteractionLayerLedger (Guard guard_priced)
open QueryPulseThreshold (callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)

theorem prices {lib : Library} {L M r v J G R : ℕ} {A B δ : ℝ}
    (hb : Devices lib L M r v J G R A B δ) : Priced (Guard lib) (22*R) := by sorry

theorem physical (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C B₀ : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let N := scale A B L
    let codes := printed L M r v A
    B₀ ≤ N → codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ N^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {G R t : ℕ} {δ : ℝ}, Devices lib L M r v J G R A B δ →
      δ ≤ Real.exp (-callExponent (power A) 1 10 * N) →
      2 ≤ t → G ≤ N^t → R ≤ N^t →
      ∃ ys : Schedules M N A, Working L M r v J N n p A ys ∧
        Priced (Guard lib) (22*R) ∧
        (Wired L M r v J N t n p A ys →
        ∃ T, Compiled (Guard lib) L M r v J (charge M N t A) (RowHalvingPaid.mass M N t A)
          (((M:ℝ)/r)*G) (allot A L) T ∧
        ∀ {g g' : ℝ},
        (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
        (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
        Certificate (Guard lib) (fun x : Domain M r v => InitWires.src x.val)
          (permutation (data h).2.2.1) (budget M L J (charge M N t A) A B g g' K C e c)
          (Real.exp (-(A:ℝ)*L)) ((2*J+4)*RowHalvingPaid.mass M N t A)
          (((M:ℝ)/r)*G) ((codes.map decode).flatMap (emit T))) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Fit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Aggregate all 2J+4 bills using the actual initialization length.
The same polynomial bounds the ordinary part and the sum of squared
tensor dimensions. Pricing individual devices yields a word of gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open QueryPhysical Model
open InitCapacity (factor)
variable {lib : Library} {X : Type} {n m S T R : ℕ} {x : X → Space n} {y : X → Space m}
  {w : List ℕ} {A B C δ ε H K : ℝ} {J b L M r q G : ℕ}

theorem Certificate.mono (h : Certificate lib x y B δ S H w) (hb : B ≤ C)
    (hs : S ≤ T) (hh : H ≤ K) (hd : δ ≤ ε) :
    Certificate lib x y C ε T K w := by sorry

theorem Certificate.priced (h : Certificate lib x y B δ S H w) (hp : Priced lib R) :
    RoutedBoth x y (B + (S:ℝ)*R) δ := by sorry

theorem total_calls (hl : 4 ≤ L) (ha : 16*(factor A B+1) ≤ (L:ℝ))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) :
    2*J+4 ≤ L^2 := by sorry

theorem amortize (hl : 4 ≤ L) (ha : 16*(factor A B+1) ≤ (L:ℝ))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L)
    (hG : G ≤ (scale A B L)^q) {g g' k c : ℝ} {i j : ℕ}
    (h : Certificate lib x y (budget M L J (M*(scale A B L)^q) A B g g' k c i j)
      δ ((2*J+4)*(M*(scale A B L)^q)) (((M:ℝ)/r)*G) w) :
    let N := scale A B L
    Certificate lib x y (M*(N:ℝ)^(q+2) + 3*(g+g') + extra M L A B k c i j)
      δ (M*N^(q+2)) (((M:ℝ)/r)*(N:ℝ)^q) w := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Guarded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3 on the actual printed schedule. Use the least fitted
alphabet, perform each paid change in order, reverse the charged guarded
extension, then remove the prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode callCode_eq decode)
open RowRecursionPrice (boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library)

open RowRecursionLedger (Under)

def guarded_budget (M L J Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  22*(2*(J:ℝ)+4)*Q + 66*(g+g') + RowHalvingScale.overhead L M A B K C e c

theorem guarded (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    ∃ b : ℕ, J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Certificate (Under lib) (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (guarded_budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F) H ((codes.map decode).flatMap (emit T)) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Print Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single finite-alphabet machine produces all execution parameters,
the exact rational requests and their digital deformations. The exponent A
and growth constant C are fixed across the family. The input contains the
unary size scale and three binary integers, with no advice about J or b. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open RowHalvingScale (Input base scale digits calls power)

open InitCapacity (factor)
open QueryPulseThreshold (callExponent pulseDegree)
open ElementaryFixed (val)

abbrev Job := Ix × ℕ × ℕ × ℕ
abbrev Header := Ix × Ix × Ix × ℕ × Ix × Ix × Ix

def header (A : ℕ) (C : ℝ) (L M r : ℕ) : Header :=
  let J := explicitJ L M r A
  (⟨initBits L A⟩,⟨initialWidth L M r A⟩,⟨J⟩,InitSchedule.size (base L r) J,
    ⟨scale A C L⟩,⟨A+1+1+4+6⟩,⟨digits A C L⟩)

def produce (A : ℕ) (C : ℝ) (x : Job) : Header × TMList.Rows Digital :=
  let L := x.1.val
  let M := x.2.1
  let r := x.2.2.1
  let v := x.2.2.2
  (header A C L M r,⟨tape (digits A C L) L M r v (explicitJ L M r A)⟩)

theorem asIx {α : Type} [Data α] {n : α → ℕ} (h : Small n) :
    Fast (fun a => Ix.mk (n a)) := by sorry

theorem header_fast {α : Type} [Data α] {L M r : α → ℕ}
    (hL : Small L) (hM : Fast M) (hr : Fast r) (A : ℕ) (C : ℝ) :
    Fast (fun i => header A C (L i) (M i) (r i)) := by sorry

theorem produce_fast (A : ℕ) (C : ℝ) : Fast (produce A C) := by sorry

theorem produce_eq (A : ℕ) (C : ℝ) (L M r v : ℕ) :
    let out := produce A C (⟨L⟩,M,r,v)
    (out.2.vals.map (fun x => (decode x.1,x.2)) =
      (calls L M r v (explicitJ L M r A)).map (printDigit (digits A C L))) ∧
    out.2.vals.length = 2*out.1.2.2.1.val + 4 ∧
    (out.1.2.2.2.2.2.1.val:ℝ) = power A := by sorry

variable {L M r v A : ℕ} {C : ℝ}

theorem bound (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hc : 0 ≤ C) :
    (initialWidth L M r A:ℝ)+1 ≤ factor A C * L ∧
    InitSchedule.size (base L r) (explicitJ L M r A) + M ≤ 2^initialWidth L M r A := by sorry

theorem produce_valid (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hc : 0 ≤ C) (hl : 4 ≤ L) (a : Digital)
    (hm : a ∈ (produce A C (⟨L⟩,M,r,v)).2.vals) :
    let c := decode a.1
    let N := scale A C L
    let p := digits A C L
    RowHalvingScale.Valid M r N c ∧
    |val (p:=p) (BitVec.ofNat (2*p+4) a.2) - c.z| ≤ ((2:ℝ)^p)⁻¹ ∧
    ∀ δ ≤ Real.exp (-callExponent (power A) 1 10 * N),
      QueryPhysical.accuracy p M c.change.alphabet c.D δ ≤
        Real.exp (-(power A+1+pulseDegree (power A) 1 10)*N) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Predicate Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Inspect all reserved qubits, including every bit after the active data -/
set_option autoImplicit false
set_option maxHeartbeats 650000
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

open SmallLayer (isWord)
open SmallBatch (word_iff clear clear_iff tail)
variable {H : ℕ}

def trailing (n N : ℕ) := N-n-1

theorem trail_eq (h : n < N) : n + (trailing n N + 1) = N := by sorry

theorem trail_le (h : n < N) : 0 + n ≤ N := by sorry

theorem trail_room (h : n < N) {H : ℕ} (hh : 16*(2*N+2)+3 ≤ H) :
    3+(trailing n N+1) ≤ H := by sorry

theorem trail_blank {v : Bits N} (h : n < N) :
    isWord (fun _ : Unit => zeros (trailing n N + 1)) (v ∘ fieldAt (trail_eq h).le) =
      clear (tail n N) v := by sorry

def paddedTest (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H)
    (T : Circuit (n+(1+a))) : Circuit (N+(1+H)) :=
  conjunction (trail_le h) (trail_eq h).le ha (trail_room h ht) T (blankTest (trailing n N))

theorem padded_sets {I : Type} {f : I → Bits n} {T : Circuit (n+(1+a))}
    (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (hT : Sets (isWord f) T) :
    Sets (isWord (SmallLayer.extend h.le ∘ f)) (paddedTest h ha ht T) := by sorry

theorem padded_bound {G : ℕ} {T : Circuit (n+(1+a))}
    (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (hT : T.length ≤ G) :
    (paddedTest h ha ht T).length ≤ SmallBatch.price G (192*(2*N+2)+1) := by sorry

theorem uniform_padded {m n' H' A : ℕ → ℕ} {T : ∀ q, Circuit (n' q+(1+A q))}
    (hT : Uniform parameters (fun q => n' q+(1+A q)) T)
    (fn' : Fast n') (fm : Fast m) (fH : Fast H')
    (h : ∀ q, n' q < m q) (ha : ∀ q, 3+A q ≤ H' q)
    (ht : ∀ q, 16*(2*m q+2)+3 ≤ H' q) :
    Uniform parameters (fun q => m q+(1+H' q))
      (fun q => paddedTest (h q) (ha q) (ht q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clean output block on the actual register of all grid labels

All selected-array wires are read using one fixed group address. The
empty test uses the retained length. The time and the five pulse bits
are ordinary inputs, and so are all coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit RoutingCircuit Model NandCompiler PulseCoordinate HaarDynamics
open ShearGatesWords ShearGatesDigits
open scoped Classical
variable {g r K κ τ b f : ℕ}

abbrev Source (K g r κ τ : ℕ) :=
  (Fin (K+1) × Bool × PulseChoice × BitVec (τ+2)) × (Axis g r → BitVec κ)

def selectGroup (a : Fin g) (x : Source K g r κ τ) : Input r κ τ :=
  register a x.1.2.1 x.1.2.2.1 x.1.1.val x.1.2.2.2 (fun i => toMod κ (x.2 i))

def charge (K : ℕ) := 2 + (width (Fin (K+1))*2+2)

theorem groupCost (K r κ τ : ℕ) (a : Fin g) :
    HasCost (selectGroup (K:=K) (r:=r) (κ:=κ) (τ:=τ) a) (charge K) := by sorry

def build (a : Fin g) (b f : ℕ) (z : ℤ) (x : Source K g r κ τ) :=
  output b f z (selectGroup a x)

def fee (K b κ τ f : ℕ) := charge K + budget b κ τ f

theorem build_cost (a : Fin g) (K r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    HasCost (build (K:=K) (r:=r) (κ:=κ) (τ:=τ) a b f z) (fee K b κ τ f) := by sorry

abbrev inWidth (K g r κ τ : ℕ) := width (Source K g r κ τ)
abbrev outWidth (b f τ : ℕ) := width (Block b (f+τ+3))

theorem clean_control (a : Fin g) (K r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    ∃ u, u ≤ 16*fee K b κ τ f ∧
      ∃ c : Circuit (inWidth K g r κ τ + outWidth b f τ + u),
        c.length ≤ 192*fee K b κ τ f + outWidth b f τ ∧
        ∀ x : Source K g r κ τ,
          let src := ket (join (join (code x) (zeros (outWidth b f τ))) (zeros u))
          let dst := ket (join (join (code x) (code (build a b f z x))) (zeros u))
          run c src = dst ∧ run (dagger c) dst = src := by sorry

open SmallCycleControl (tagged)
open GridFlagAux (bitvec code_bitvec code_pair pack_turn turn)
open ShuffleLift (slot slot_ket slot_run)
open Control (flat)

variable {A B X : Type} [Encoding A] [Encoding B] {n s : ℕ} {P δ : ℝ}

def loadCost (A B : Type) [Encoding A] [Encoding B] (n s : ℕ) :=
  192*s + 3*((width A+n) + (width A+(width B+n)))

theorem load (F : A → B) (h : HasCost F s) (a : X → A) (v : X → Space n) :
    Reach (fun i => tagged (code (a i)) (v i))
      (fun i => tagged (code (a i)) (tagged (code (F (a i))) (v i))) (loadCost A B n s) := by sorry

theorem use_clean (F : A → B) (h : HasCost F s) (a : X → A) (v w : X → Space n)
    (hu : RoutedBoth (fun i => tagged (code (F (a i))) (v i))
      (fun i => tagged (code (F (a i))) (w i)) P δ) :
    RoutedBoth (fun i => tagged (code (a i)) (v i))
      (fun i => tagged (code (a i)) (w i))
      (loadCost A B n s + P + loadCost A B n s) δ := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two graph coordinates controlling Appendix E.1

For every already-transformed subset, the position and momentum of a
fresh axis supply exactly the two Schwartz seminorms in the error estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators

open Oscillator FockFields

theorem fresh_level (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) (d : ℕ) :
    line N s m (atom v (Function.update n m d)) =
      level d (twist s n • remainder N m v n) := by sorry

theorem raise_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) :
    line N s m (fockMap V g r (create m) (atom v n)) =
      (↑(√((n m:ℝ)+1)) : ℂ) • level (n m+1) (twist s n • remainder N m v n) := by sorry

theorem lower_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) :
    line N s m (fockMap V g r (star (create m)) (atom v n)) =
      (↑(√(n m:ℝ)) : ℂ) • level (n m-1) (twist s n • remainder N m v n) := by sorry

theorem line_position (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : Domain V g r) :
    Errors.coordinate (line N s m v) = line N s m (fockMap V g r (Q false m) v) := by sorry

theorem line_momentum (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : Domain V g r) :
    derivCLM ℂ _ (line N s m v) = Complex.I • line N s m (fockMap V g r (Q true m) v) := by sorry

theorem line_estimate [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    let u := (line N s m v).toLp 2 volume
    let w := (line N (insert m s) m v).toLp 2 volume
    ‖GridOperators.D N _ (E N _ u) - E N _ w‖ +
      ‖ContinuousLinearMap.adjoint (E N _) (E N _ u) - u‖ ≤
      12 * Grid.spacing N * (‖v‖ + ‖fockMap V g r (Q false m) v‖ +
        ‖fockMap V g r (Q true m) v‖) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Proposition 7.1. Width under an arbitrary injective change of alphabet

The probe criterion for width works for an arbitrary repeated row, including
the zero row. This permits rectangular letter maps with no dimension penalty.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth HighestWeight SlotBlocks Finset
open scoped Classical Matrix

variable {k j d w : ℕ}

theorem probe_repeated {v : V k j} (hv : Width w v)
    (r : Fin k → Fin j → ℂ) (A : Finset (Fin k)) (u : Fin j → ℂ)
    (ha : w < A.card) (hr : ∀ a ∈ A, r a = u) : probe r v = 0 := by sorry

variable {X Y : Type*}

def push (e : X ↪ Y) : (X → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f y := if h : y ∈ Set.range e then f h.choose else 0
  map_add' f g := by funext y; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext y; simp only [Pi.smul_apply]; split <;> simp

theorem push_at (e : X ↪ Y) (f : X → ℂ) (x : X) : push e f (e x) = f x := by sorry

theorem push_out (e : X ↪ Y) (f : X → ℂ) (y : Y) (hy : y ∉ Set.range e) :
    push e f y = 0 := by sorry

def word (k : ℕ) (e : Fin j ↪ Fin d) : Word k j ↪ Word k d :=
  ⟨fun x => e ∘ x, fun _ _ h => funext fun a => e.injective (congrFun h a)⟩

def padWord (k : ℕ) (e : Fin j ↪ Fin d) : V k j →ₗ[ℂ] V k d :=
  (vec k d).symm.toLinearMap.comp ((push (word k e)).comp (vec k j).toLinearMap)

theorem padWord_read (e : Fin j ↪ Fin d) (v : V k j) :
    vec k d (padWord k e v) = push (word k e) (vec k j v) := by sorry

theorem padWord_width (e : Fin j ↪ Fin d) {v : V k j} (hv : Width w v) :
    Width w (padWord k e v) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Padded Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The ideal orbit in the physical seed space

The generator acts on the width-restricted word pair. The trajectory is
transported through the same retained-seed isometry used by 7.4. Its
moments therefore hold at every intermediate value of the ideal time. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam
open scoped TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r L s : ℕ} {C a : ℝ}

def preparation (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    States k l g r →ₗ[ℂ] Space k l g r D.n where
  toFun := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
  map_add' ψ φ := by
    apply PiLp.ext
    intro z
    simp only [prepare,PiLp.toLp_apply,PiLp.add_apply,
      OpenProduct.physical,retained,smul_add,map_add,initial,TensorProduct.add_tmul]
  map_smul' c ψ := by
    apply PiLp.ext
    intro z
    have he : retained D (c • ψ) z = c • retained D ψ z := smul_comm _ _ _
    simp only [prepare,PiLp.toLp_apply,PiLp.smul_apply,RingHom.id_apply,
      OpenProduct.physical,he,map_smul,initial,← TensorProduct.smul_tmul']

theorem deriv_under_linear {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : E →ₗ[ℂ] V) {f : ℝ → E} {x : E} {t : ℝ} (h : HasDerivAt f x t) :
    HasDerivAt (fun u => T (f u)) (T x) t := by sorry

def trajectory (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) (t : ℝ) :
    Space k l g r D.n :=
  prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (orbit dual y x t)

theorem trajectory_deriv (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (x : States k l g r) (t : ℝ) :
    HasDerivAt (trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y x)
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (skewBlock k l (g*r) dual y
        (orbit dual y x t))) t := by sorry

theorem trajectory_zero (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y x 0 =
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x := by sorry

theorem seeded_support {x : States k l g r} (hx : SetZero x)
    (dual : Bool) (D : Haar.Design (g*r)) (y t : ℝ) (z : Fin D.n) :
    SetZero (basisChange k l dual (D.U z) (retained D (orbit dual y x t) z)) := by sorry

theorem seeded_deriv (dual : Bool) (D : Haar.Design (g*r)) (y t : ℝ)
    (x : States k l g r) (z : Fin D.n) :
    HasDerivAt (fun u => basisChange k l dual (D.U z) (retained D (orbit dual y x u) z))
      (skewBlock k l (g*r) dual y
        (basisChange k l dual (D.U z) (retained D (orbit dual y x t) z))) t := by sorry

theorem trajectory_moment [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (y t u : ℝ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1) :
    DuhamelRemainder.Moment (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) L
      (L^countPower) (((L:ℝ)^(degree countPower))⁻¹) (Real.exp ((4*a)*L))
      ((L:ℝ)^(degree countPower)) u (trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y ψ t) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Padded Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact ideal end point of the loop of Algorithm 7.1

The target is the same exponential as in the precision estimate,
acting on the filtered pair of words. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair NormedSpace
variable {s k l : ℕ}

section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem pulse_repeat (A : E →L[ℂ] E) (t : ℝ) (n : ℕ) (x : E) :
    (fun z => QueryFlow.pulse A t z)^[n] x = QueryFlow.pulse A (n*t) x := by sorry

theorem pulse_end (A : E →L[ℂ] E) (D y : ℝ) (n : ℕ) (hn : 0 < n) (x : E) :
    (fun z => QueryFlow.pulse (((-Complex.I)*polarity y*(D:ℂ)⁻¹) • A)
      (PaddedTime.scale y n ^ 4) z)^[n] x = QueryPrecision.evolution A D y x := by sorry

end Generic

theorem orbit_end (dual : Bool) (y : ℝ) (n : ℕ) (hn : 0 < n) (x : PairSpace k l s) :
    (fun z => orbit dual y z (PaddedTime.scale y n ^ 4))^[n] x =
      QueryPrecision.evolution (blockHamiltonian k l s dual) s y x := by sorry

theorem SetZero.evolution {x : PairSpace k l s} (hx : SetZero x) (dual : Bool) (y : ℝ) :
    SetZero (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Schedule Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockWords FockCoupling Collective Finset Tableaux WordCasimir
open scoped TensorProduct

variable {k l g r d : ℕ}

def sitesL (k l : ℕ) : Finset (Sites k l) := univ.map Function.Embedding.inl
def sitesR (k l : ℕ) : Finset (Sites k l) := univ.map Function.Embedding.inr

theorem sites_disjoint (k l : ℕ) : Disjoint (sitesL k l) (sitesR k l) := by sorry

theorem site_coord {S I Y : Type} [DecidableEq S] [DecidableEq I]
    (a : S) (u v : I ⊕ I) (x : S → I ⊕ I) (y : Y) (z : Vec (FockWords.Space S I Y)) :
    act (wordSite Y a u v) z (x,y) =
      if u = x a then z (Function.update x a v,y) else 0 := by sorry

theorem merge_coord (ψ : States k l g r) (v : FockDomain.domain (HaarLoops.Joint g r))
    (x : DataWord k l g r) (y : Occupation g r) :
    merge k l g r (ψ ⊗ₜ[ℂ] v) (x,y) =
      ψ.val ((joined k l g r).symm x) * fockIn g r v y := by sorry

theorem join_updateL (x : DataWord k l g r) (a : Fin k) (j : FockBasis.Alphabet g r) :
    (joined k l g r).symm (Function.update x (.inl a) j) =
      (Function.update ((joined k l g r).symm x).1 a (full g r j),
        ((joined k l g r).symm x).2) := by sorry

theorem join_updateR (x : DataWord k l g r) (a : Fin l) (j : FockBasis.Alphabet g r) :
    (joined k l g r).symm (Function.update x (.inr a) j) =
      (((joined k l g r).symm x).1,
        Function.update ((joined k l g r).symm x).2 a (full g r j)) := by sorry

theorem merge_left (i j : FockBasis.Alphabet g r) (ψ : States k l g r)
    (v : FockDomain.domain (HaarLoops.Joint g r)) :
    merge k l g r (HaarPair.leftOp (full g r i) (full g r j) ψ ⊗ₜ[ℂ] v) =
      act (wordUnits _ (sitesL k l) i j) (merge k l g r (ψ ⊗ₜ[ℂ] v)) := by sorry

theorem merge_right (i j : FockBasis.Alphabet g r) (ψ : States k l g r)
    (v : FockDomain.domain (HaarLoops.Joint g r)) :
    merge k l g r (HaarPair.rightOp (full g r i) (full g r j) ψ ⊗ₜ[ℂ] v) =
      act (wordUnits _ (sitesR k l) i j) (merge k l g r (ψ ⊗ₜ[ℂ] v)) := by sorry

def allSites (k l : ℕ) (w : Bool) := if w then sitesR k l else sitesL k l

theorem merge_ops (w : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r
      (dataMap _ g r (HaarPair.ops k l (2*(g*r)) (g*r) w (full g r i) (full g r j)) u) =
      act (wordUnits _ (allSites k l w) i j) (merge k l g r u) := by sorry

theorem merge_base (d w : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r (HaarExpand.base k l g r d w (full g r i) (full g r j) u) =
      act ((if w then FockPhysical.representation g r (sitesR k l) d
        else FockPhysical.representation g r (sitesL k l) false) i j) (merge k l g r u) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1 on the promised subspace with all permutations expanded. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

theorem recursive_circuit (A : ℝ) (ha : 0 < A) :
    ∃ k : Rates, ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        ((program L m W).map (fun q => bill L m W (A+4) k (J q) (b q) (G q) F q)).sum
        (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Path Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Join the digit predicates to the two paths, preserving the counted scratch widths -/
set_option autoImplicit false
set_option maxHeartbeats 650000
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

open NandCompiler (left_inj right_inj Apart ZeroOn)
open SmallCycleControl (registers bits wires Digit off)
open SmallBatch (digitRoom digitPrice word_iff)
open SmallLayer (isWord before after destination pathRoom pathCost)
open SmallValid (Label label)
open Tableaux (FourierLabel)

abbrev labelBits (k : ℕ) := BitCircuit.width (Label k)
abbrev PathTest (k : ℕ) := Circuit (labelBits k + (1+pathRoom k))
def PathValid (k : ℕ) (T : PathTest k) :=
  T.length ≤ pathCost k ∧ Sets (isWord (BitCircuit.code ∘ (label (k:=k)))) T

theorem set_of_realizes {G : ℕ} {f : Bits n → Bool} (h : SmallBatch.Realizes f t G) :
    ∃ c : Circuit (n+(1+t)), c.length ≤ G ∧ Sets f c := by sorry

theorem path_witness (hk : 0 < k) : ∃ c, PathValid k c := by sorry

def firstAux (k : ℕ) := SmallBatch.room (digitRoom k) (pathRoom k)
def goalAux (k : ℕ) := SmallBatch.room (16*(2*registers k+2)) (pathRoom (k+1))

theorem left_space {a : ℕ} (h : a ≤ n) (m : ℕ) : 3+a ≤ SmallBatch.room n m := by sorry

theorem right_space (n m : ℕ) : 3+m ≤ SmallBatch.room n m := by sorry

theorem first_scratch (k : ℕ) : 3+registers k ≤ firstAux k := by sorry

theorem goal_scratch (k : ℕ) : 3+registers k ≤ goalAux k := by sorry

def firstInner (k : ℕ) (T : PathTest k) : Circuit (before k+(1+firstAux k)) :=
  conjunction (pair_left (registers k) (labelBits k)) le_rfl
    (first_scratch k) (right_space _ _) (offTest k) T

def goalInner (k : ℕ) (T : PathTest (k+1)) : Circuit (wires k+(1+goalAux k)) :=
  conjunction (pair_left (registers k) (after k)) le_rfl
    (goal_scratch k) (right_space _ _) (blankTest (bits k)) T

theorem first_inner_valid {T : PathTest k} (h : PathValid k T) :
    (firstInner k T).length ≤ SmallBatch.price (digitPrice k) (pathCost k) ∧
    Sets (isWord (SmallLayer.pair (k:=k))) (firstInner k T) := by sorry

theorem goal_inner_valid {T : PathTest (k+1)} (h : PathValid (k+1) T) :
    (goalInner k T).length ≤ SmallBatch.price (192*(2*registers k+2)+1) (pathCost (k+1)) ∧
    Sets (isWord (destination (k:=k))) (goalInner k T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Group Pulse Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Error of the product of individually controlled groups

The comparison charges the union of overflow events only once, even
on the entangled seed and reference state of a physical schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}
open HaarFinalParam

theorem groupedPulse_error (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r) :
    ‖groupedPulse k l p b t x - (p.groupH k l).U t x‖ ≤ 2 * ‖overflow k l p b x‖ := by sorry

theorem groupedPulse_seed {n : ℕ} (p : Pulse g r) (b : ℕ) (t : ℝ)
    (x : Multi (Fin n) (W k l g r)) :
    (2:ℝ)⁻¹ * ‖repeatU (Fin n) (groupedPulse k l p b t) x -
      repeatU (Fin n) ((p.groupH k l).U t) x‖ ≤ ‖diag (Fin n) (overflow k l p b) x‖ := by sorry

variable {K D L c h : ℕ} {a C A : ℝ}

theorem schedule_grouped_error {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (u : ℝ) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let e := fun i => repeatU (Fin dist.n) (groupedPulse k l (op q) (capacity r L c) u) (v i) -
      repeatU (Fin dist.n) (((op q).groupH k l).U u) (v i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ 2*Real.exp (-(A*L)) := by sorry

end FourierSchur.HaarTail

end
end

-- Digital Pulse Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compute, use and erase the group control in Algorithm 7.2

Input words are the actual signed time, pulse selectors and grid labels.
The point inside a cell occurs only in the comparison state. The exact
reversible arithmetic is undone after the repeated tensor call.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers PulseCoordinate HaarPulse HaarDynamics
open Model BitCircuit
open TensorCall (fixedSrc InputWidth)
open SmallCycleControl (tagged)
open scoped Matrix Matrix.Norms.L2Operator Classical
variable {g r b q κ f τ e : ℕ} {z : ℤ} {P δ : ℝ}

def loss (r q κ e : ℕ) : ℝ :=
  cellError r (2^κ) + ((2:ℝ)^e)⁻¹ * (q/2 + cellError r (2^κ))

theorem loss_nonneg (r q κ e : ℕ) : 0 ≤ loss r q κ e := by sorry

structure Frame (g r b q κ τ : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  v : BitVec (τ+2)
  w : Axis g r → ZMod (2^κ)
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  ht : |(v.toInt:ℝ) / 2^τ| ≤ 1
  hu : u ∈ box w
  hz : u ∉ bad (chosen r hg dual y) (q/2)
  hx : ‖x‖ = 1

namespace Frame
variable (D : Frame g r b q κ τ)

def reg : Input r κ τ := register D.a D.dual D.y D.k.val D.v D.w
def op : Pulse g r := chosen r D.hg D.dual D.y
def M : Mat (2*r) := block D.op D.a D.u

theorem bound : 2 * ‖D.M‖ ≤ q := by sorry

def group (hr : 2*r ≤ b) (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹) :
    Group (2*r) b q (loss r q κ e) where
  e := Fin.castLEEmb hr
  k := D.k
  dual := D.op.which && D.op.dual
  t := time D.reg
  Z := D.M
  Y := gain r q κ f z • block D.op D.a (PulseCoordinate.midpoint D.w)
  x := D.x
  ht := D.ht
  hz := D.bound
  hs := block_self _ _ _
  hy := by
    rw [IsSelfAdjoint,star_smul,star_trivial]
    rw [show star (block D.op D.a (PulseCoordinate.midpoint D.w)) =
      block D.op D.a (PulseCoordinate.midpoint D.w) from block_self _ _ _]
  hc := gain_matrix (box_error D.op (chosen_allowed r D.hg D.dual D.y).phase D.a D.w D.hu)
    D.bound ha
  hx := D.hx

theorem control (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹) :
    (D.group hr ha).control (f+τ) = output b f z D.reg := by sorry

theorem promise (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹)
    (hm : radius b q (f+τ) (loss r q κ e) ≤ 1/2) :
    let H := decode (f+τ) (output b f z D.reg)
    IsSelfAdjoint H ∧ ‖H‖ ≤ 1 := by sorry

def initial (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  fixedSrc hb D.k (encodeWord (Fin.castLEEmb hr) D.x).ofLp

def final (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  fixedSrc hb D.k (wordInclusion D.k.val (Fin.castLEEmb hr) *ᵥ
    (NormedSpace.exp ((-Complex.I*(time D.reg:ℂ)) •
      J D.k.val (D.op.which && D.op.dual) D.M) *ᵥ D.x.ofLp))

def src (hr : 2*r ≤ b) (hb : 2 ≤ b) := tagged (code D.reg) (D.initial hr hb)
def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) := tagged (code D.reg) (D.final hr hb)

end Frame

def stageLoad (r b κ τ f : ℕ) :=
  loadCost (Input r κ τ) (Block b (f+τ+3)) (InputWidth (b^2) b) (budget b κ τ f)

theorem cleaned (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (fun x : Frame g r b q κ τ => x.src hr hb) (fun x => x.dst hr hb)
      (stageLoad r b κ τ f + P + stageLoad r b κ τ f) δ := by sorry

/-- The coefficient precision includes the two coordinate-index fields
    and enough guard bits for r and q. -/
def work (d : ℕ) := 5*d+1

def request (r q d : ℕ) : Request := ((r-1,q-1),⟨2*d⟩,⟨work d⟩)

theorem uniform_gain :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
      |gain r q (2*d) (work d) (Z (request r q d)) - 1| ≤ ((2:ℝ)^d)⁻¹ := by sorry

variable {A c L : ℝ}

def digits (A c L : ℝ) := precision (A+2) c L

theorem bits_control (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) :
    1 ≤ digits A c L ∧ Real.exp (c*L) ≤ (2:ℝ)^digits A c L ∧
      ((2:ℝ)^digits A c L)⁻¹ ≤ Real.exp (-(A+2+4*c+2)*L) := by sorry

theorem loss_bound (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+2+4*c+2)/Real.log 2 + 4 ≤ L)
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq : (q:ℝ) ≤ Real.exp (c*L)) :
    loss r q (2*digits A c L) (digits A c L) ≤ Real.exp (-(A+2*c+2)*L) := by sorry

theorem work_bound (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (ht : τ ≤ digits A c L) :
    ((work (digits A c L) + τ + 3:ℕ):ℝ) ≤ L^c := by sorry

def Price (r b q d τ : ℕ) (P : ℝ) : ℝ :=
  stageLoad r b (2*d) τ (work d) + q*P + stageLoad r b (2*d) τ (work d)

def Implemented (g r b q d τ : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (P δ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (p : I → Bits n), Function.Injective p →
    RoutedBoth (branches p (fun x : Frame g r b q (2*d) τ => x.src hr hb))
      (branches p (fun x => x.dst hr hb)) (Price r b q d τ P) δ

theorem from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L)) (hδ : 0 ≤ δ)
    (h : let d := digits A c L
         RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    Implemented g r b q (digits A c L) τ hr hb P δ := by sorry

theorem explicit {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      Implemented g r b q (digits A c L) τ hr hb
        (directCharge F B s E b σ A c L) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Transform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The centered DFT on every oscillator axis

The estimate holds for any order in which the axes are visited once.
Each register transform is an explicit conjugate of the centered DFT
by a reindexing, leaving the data and the other axes unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators

variable {M : Type} [Fintype M] [DecidableEq M]

def axisDFT (N : ℕ) [NeZero N] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : M) : SamplesOn M N V ≃ₗᵢ[ℂ] SamplesOn M N V :=
  ((pack N V m).trans (GridOperators.D N _)).trans (pack N V m).symm

theorem pack_axis (m : M) (a : SamplesOn M N V) :
    pack N V m (axisDFT N V m a) = GridOperators.D N _ (pack N V m a) := by sorry

def gridDFTList (N : ℕ) [NeZero N] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : List M → SamplesOn M N V ≃ₗᵢ[ℂ] SamplesOn M N V
  | [] => LinearIsometryEquiv.refl _ _
  | m :: ms => (gridDFTList N V ms).trans (axisDFT N V m)

def sampleView (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :=
  averages N (fun u => view s u v)

theorem sample_end (N : ℕ) [NeZero N] (q : Bool) (v : Domain V g r) :
    sampleView N (if q then univ else ∅) v =
      boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) q v) := by sorry

variable [CompleteSpace V]

theorem axis_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    ‖axisDFT N V m (sampleView N s v) - sampleView N (insert m s) v‖ ≤
      12 * Grid.spacing N * (‖v‖ + ‖fockMap V g r (Q false m) v‖ +
        ‖fockMap V g r (Q true m) v‖) := by sorry

theorem prefix_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (v : Domain V g r) :
    ‖gridDFTList N V ms (sampleView N ∅ v) - sampleView N ms.toFinset v‖ ≤
      ∑ m ∈ ms.toFinset, 12 * Grid.spacing N * (‖v‖ +
        ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

theorem core_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ) (v : Domain V g r) :
    ‖gridDFTList N V ms (boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) false v)) -
        boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) true v)‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two-word inclusion on the simultaneous width subspace

Every coefficient, including those of entangled pairs of words, is
extended by zero in the larger alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth Collective HaarPair Finset
open scoped Classical

variable {k l j d w s : ℕ}

theorem padWord_ket (e : Fin j ↪ Fin d) (x : Word k j) :
    padWord k e (ket x) = ket (word k e x) := by sorry

theorem padWord_site (e : Fin j ↪ Fin d) (a : Fin k) (i b : Fin j) (v : V k j) :
    site a (e i) (e b) (padWord k e v) = padWord k e (site a i b v) := by sorry

theorem padWord_E (e : Fin j ↪ Fin d) (i b : Fin j) (v : V k j) :
    E k (e i) (e b) (padWord k e v) = padWord k e (E k i b v) := by sorry

def pairWords (k l : ℕ) (e : Fin j ↪ Fin d) :
    Word k j × Word l j ↪ Word k d × Word l d :=
  (word k e).prodMap (word l e)

def padJoint (k l : ℕ) (e : Fin j ↪ Fin d) : Joint k l j →ₗ[ℂ] Joint k l d where
  toFun v := WithLp.toLp 2 (push (pairWords k l e) (fun p => v p))
  map_add' x y := by
    change WithLp.toLp 2 (push _ ((fun p => x p) + (fun p => y p))) = _
    rw [map_add]; rfl
  map_smul' c x := by
    change WithLp.toLp 2 (push _ (c • (fun p => x p))) = _
    rw [map_smul]; rfl

theorem padJoint_read (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k j) (y : Word l j) :
    padJoint k l e v (word k e x,word l e y) = v (x,y) := by sorry

theorem padJoint_out (e : Fin j ↪ Fin d) (v : Joint k l j) (p : Word k d × Word l d)
    (h : p ∉ Set.range (pairWords k l e)) : padJoint k l e v p = 0 := by sorry

theorem padJoint_first (e : Fin j ↪ Fin d) (v : Joint k l j) (y : Word l j) :
    first (word l e y) (padJoint k l e v) = padWord k e (first y v) := by sorry

theorem padJoint_second (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k j) :
    second (word k e x) (padJoint k l e v) = padWord l e (second x v) := by sorry

theorem padJoint_first_out (e : Fin j ↪ Fin d) (v : Joint k l j) (y : Word l d)
    (h : y ∉ Set.range (word l e)) : first y (padJoint k l e v) = 0 := by sorry

theorem padJoint_second_out (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k d)
    (h : x ∉ Set.range (word k e)) : second x (padJoint k l e v) = 0 := by sorry

theorem padJoint_width (e : Fin j ↪ Fin d) (hw : w ≤ s) {v : Joint k l j}
    (hv : v ∈ space k l j w) : padJoint k l e v ∈ space k l d s := by sorry

def pad (k l : ℕ) (e : Fin j ↪ Fin d) (hw : w ≤ s) :
    Space k l j w →L[ℂ] Space k l d s :=
  ((padJoint k l e).restrict (p:=space k l j w) (q:=space k l d s)
    fun _ h => padJoint_width e hw h).toContinuousLinearMap

theorem pad_norm (e : Fin j ↪ Fin d) (hw : w ≤ s) (x : Space k l j w) :
    ‖pad k l e hw x‖ = ‖x‖ := by sorry

theorem pad_ops (e : Fin j ↪ Fin d) (hw : w ≤ s) (u : Bool) (i b : Fin j)
    (x : Space k l j w) :
    ops k l d s u (e i) (e b) (pad k l e hw x) =
      pad k l e hw (ops k l j w u i b x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Schedule Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarExpand HaarDynamics Fock FockCoupling Collective Finset
open scoped Matrix
variable {k l g r : ℕ}

theorem merge_raw (i : Entry g r) (q t : Bool) (u : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (HaarQuadrature.entry r q t (modes g r i)) u) =
      act (if t then star (FockLie.raw (Sites k l) q i) else FockLie.raw (Sites k l) q i)
        (merge k l g r u) := by sorry

theorem merge_field (q t a : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    let X := FockPhysical.oscillatorBlock (Sites k l) g r a q
    merge k l g r (fieldForm k l g r q t a (sums g r i) (sums g r j) u) =
      act (if t then star (X j i) else X i j) (merge k l g r u) := by sorry

theorem merge_Z (p : Pulse g r) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r (p.Z k l (full g r i) (full g r j) u) =
      act (FockBasis.phase p.phase
        (FockPhysical.oscillatorBlock (Sites k l) g r p.array p.momentum) i j)
          (merge k l g r u) := by sorry

def fockM (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] (g r : ℕ) (a : Bool) :=
  if a then FockBasis.M₂ R g r else FockBasis.M₁ R g r

theorem lift_M (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (a : Bool) (i j : FockBasis.Alphabet g r) :
    fockM R g r a i j = algebraMap ℂ R (fockM ℂ g r a i j) := by sorry

theorem chosen_M (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool) (x y : FockBasis.Alphabet g r) :
    fockM R g r a x y = algebraMap ℂ R
      ((chosen r hg d (w,a,m,c)).change.val (full g r x) (full g r y)) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Schedule Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockWords FockCoupling Collective Finset
open scoped TensorProduct
variable {k l g r : ℕ}

def injectData (k l g r : ℕ) : States k l g r →ₗ[ℂ] Vec (Archive k l g r) where
  toFun x := merge k l g r (initial g r x)
  map_add' u v := by simp only [initial,TensorProduct.add_tmul,map_add]
  map_smul' z u := by simp only [initial,← TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

theorem zero_image {ψ : States k l g r} (hψ : SetZero ψ)
    (x : DataWord k l g r) (hx : x ∈ (wordsIn k l g r ψ).support) :
    ∃ y : Sites k l → Letters g r, Sum.inl ∘ y = x := by sorry

theorem zero_embedding {ψ : States k l g r} (hψ : SetZero ψ) :
    ∃ v : WordSpace (Sites k l) (Letters g r),
      injectData k l g r ψ = embed (0 : Occupation g r) v := by sorry

theorem inject_block (w : Bool) (i j : Letters g r) (ψ : States k l g r) :
    injectData k l g r
      (blockEntry k l (g*r) w (finProdFinEquiv i) (finProdFinEquiv j) ψ) =
    act (wordUnits _ (allSites k l w) (.inl i) (.inl j)) (injectData k l g r ψ) := by sorry

theorem inject_H (d : Bool) (ψ : States k l g r) (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r ψ = embed (0 : Occupation g r) v) :
    injectData k l g r (blockHamiltonian k l (g*r) d ψ) =
    embed (0 : Occupation g r) ((if d then
      contractSum (Collective.units (sitesL k l)) (Collective.units (sitesR k l))
      else swapSum (Collective.units (sitesL k l)) (Collective.units (sitesR k l))) v) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion of the Fourier calls down to direct leaves. The output
is a finite list of actual basis-change requests with their precisions.
The list and the price expression are chosen before any circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

abbrev Request := Call × ℝ

def available (G : Request → ℝ) (r : Request) : Prop :=
  ∀ h : 1 ≤ r.1.change.alphabet,
    AppendPort.Change r.1.change.cap r.1.change.alphabet r.1.change.limit h
      (Real.exp (-Real.pi*r.1.z)) (G r) r.2

structure Deck where
  requests : List Request
  fee : (Request → ℝ) → ℝ
  ledger : (Request → ℝ) → List (ℕ × ℝ)

def emptyDeck : Deck := ⟨[],fun _ => 0,fun _ => []⟩

instance : Inhabited Deck := ⟨emptyDeck⟩

def Deck.supplied (p : Deck) (G : Request → ℝ) : Prop :=
  ∀ r ∈ p.requests, available G r

def Deck.correct (p : Deck) (L m W : ℕ) (A : ℝ) : Prop :=
  ∀ G, p.supplied G → (narrow Main.data m W).both (p.fee G) (Real.exp (-A*L))

def Deck.merge (L m W : ℕ) (A : ℝ) (k : Rates) (J b : Site → ℕ)
    (p : ℕ × ℕ → Deck) : Deck where
  requests := (program L m W).flatMap (fun q =>
    (batch L m (J q) q).map (fun a => (a,tolerance (A+4) L))) ++
    (fourierChildren L m W).flatMap (fun i => (p i).requests)
  fee G := ((program L m W).map (fun q =>
    bill L m W (A+4) k (J q) (b q) (fun a => G (a,tolerance (A+4) L))
      (fun n w => (p (n,w)).fee G) q)).sum

  ledger G := (m,((program L m W).map (fun q =>
    bill L m W (A+4) k (J q) (b q) (fun a => G (a,tolerance (A+4) L)) 0 q)).sum) ::
    (fourierChildren L m W).flatMap (fun i => (p i).ledger G)

inductive Tree (L : ℕ) : ℕ → ℕ → ℕ → ℝ → Deck → Prop
  | grow {d m W : ℕ} {A : ℝ} (k : Rates) (J b : Site → ℕ) (p : ℕ × ℕ → Deck)
      (steps : ∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q)
      (children : ∀ i ∈ fourierChildren L m W,
        Tree L d i.1 i.2 (A+7) (p i))
      (child_circuits : ∀ i ∈ fourierChildren L m W, (p i).correct L i.1 i.2 (A+7)) :
      Tree L (d+1) m W A (Deck.merge L m W A k J b p)

variable {L m W d : ℕ} {A : ℝ}

theorem child_precision (hl : 100 ≤ L) (A : ℝ) :
    Real.exp (-(A+7)*L) ≤ tolerance (A+4) L / 80 := by sorry

theorem small_children (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : m < 2^(d+1)) : ∀ i ∈ fourierChildren L m W, i.1 < 2^d := by sorry

theorem expand_all (ha : 0 < A) (hL : 1000 + 64*(A + 7*d) ≤ (L:ℝ))
    (hw : 1 ≤ W) (hw' : W ≤ m) (hd : m < 2^d)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) :
    ∃ p : Deck, Tree L d m W A p ∧ p.correct L m W A := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Sensitivity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1. Separate the recursive Fourier charges from all
nonrecursive prices. The extension uses a single copy of each request.
The terminal controlled extension in V pays a factor 22 on each request.
All lists count occurrences, including equal child sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call rect)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
variable {L m W : ℕ}

def Site.multiplier : Site → ℝ
  | .perm _ _ _ => 22
  | _ => 1

def clipped (W : ℕ) (F : ℕ → ℕ → ℝ) (i : ℕ × ℕ) : ℝ := F i.1 (min W i.1)

theorem bill_extend (L m W u s v : ℕ) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) :
    let z := boundary L (cap m s v) u v
    bill L m W A k J b G F (.extend u s v) =
      bill L m W A k J b G 0 (.extend u s v) + 3*F z (min W z) := by sorry

theorem bill_perm (L m W r v : ℕ) (inv : Bool) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) :
    let z := rect L (cap m r v) r v
    let y := boundary L (cap m r v) r v
    bill L m W A k J b G F (.perm r v inv) =
      bill L m W A k J b G 0 (.perm r v inv) +
        22*(3*F z (min W z) + 3*F y (min W y)) := by sorry

theorem bill_eq (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ) (G : Call → ℝ)
    (F : ℕ → ℕ → ℝ) (q : Site) :
    bill L m W A k J b G F q = bill L m W A k J b G 0 q +
      q.multiplier * ((q.requests L m).map (clipped W F)).sum := by sorry

theorem bill_site_le (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ) (G : Call → ℝ)
    (F : ℕ → ℕ → ℝ) (q : Site)
    (hf : ∀ i ∈ q.requests L m, 0 ≤ clipped W F i) :
    bill L m W A k J b G F q ≤ bill L m W A k J b G 0 q +
      22 * ((q.requests L m).map (clipped W F)).sum := by sorry

theorem bill_list_le (L m W : ℕ) (A : ℝ) (k : Rates) (J b : Site → ℕ)
    (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ) (xs : List Site)
    (hf : ∀ i ∈ xs.flatMap (Site.requests L m), 0 ≤ clipped W F i) :
    (xs.map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      (xs.map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum +
        22 * ((xs.flatMap (Site.requests L m)).map (clipped W F)).sum := by sorry

theorem bill_sum_le (A : ℝ) (k : Rates) (J b : Site → ℕ) (G : Site → Call → ℝ)
    (F : ℕ → ℕ → ℝ) (hf : ∀ i ∈ fourierChildren L m W, 0 ≤ F i.1 i.2) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum +
        22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Path TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform wiring and arithmetic for both tableau checks -/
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

open SmallCycleControl (registers bits wires)
open SmallBatch (digitRoom)
open SmallLayer (before after pathRoom firstRoom goalRoom)

theorem max_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => max (f q) (g q)) := by sorry

theorem labelBits_fast : Fast labelBits := by sorry

theorem before_fast : Fast before := by sorry

theorem pathRoom_fast : Fast pathRoom := by sorry

theorem digitRoom_fast : Fast digitRoom := by sorry

theorem clearRoom_fast {α : Type} [Data α] {f : α → ℕ} (hf : Fast f) :
    Fast (fun q => 16*(2*f q+2)) := by sorry

theorem firstAux_fast : Fast firstAux := by sorry

theorem goalAux_fast : Fast goalAux := by sorry

def testAux (k N : ℕ) := max (firstRoom k N) (goalRoom k N)

theorem testAux_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => testAux (f q) (g q)) := by sorry

variable {u : ℕ → ℕ}

def PathMachine (u : ℕ → ℕ) (P : ∀ q, PathTest (u q)) :=
  Uniform parameters (fun q => labelBits (u q)+(1+pathRoom (u q))) P

theorem uniform_firstInner (hu : Fast u) {P : ∀ q, PathTest (u q)} (hp : PathMachine u P) :
    Uniform parameters (fun q => before (u q)+(1+firstAux (u q)))
      (fun q => firstInner (u q) (P q)) := by sorry

theorem uniform_goalInner (hu : Fast u) {P : ∀ q, PathTest (u q+1)}
    (hp : PathMachine (fun q => u q+1) P) :
    Uniform parameters (fun q => wires (u q)+(1+goalAux (u q)))
      (fun q => goalInner (u q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Group Pulse Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Repetition count and duration

The q repetitions at duration t/q can be run under the same length
control. This identity is for the exact, continuous group dynamics,
before the quadrature grid and matrix rounding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem guardedBlock_add (k l : ℕ) (p : Pulse g r) (b : ℕ) (s t : ℝ) (a : Fin g) :
    guardedBlock k l p b (s+t) a = guardedBlock k l p b s a * guardedBlock k l p b t a := by sorry

theorem guardedBlock_pow (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (q : ℕ) :
    (guardedBlock k l p b t a)^q = guardedBlock k l p b (q*t) a := by sorry

def repeatedGroups (k l : ℕ) (p : Pulse g r) (b q : ℕ) (t : ℝ) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r :=
  groupProduct (fun a => (guardedBlock k l p b (t/q) a)^q) univ.toList

theorem repeatedGroups_eq (k l : ℕ) (p : Pulse g r) (b : ℕ) {q : ℕ} (hq : 0 < q) (t : ℝ) :
    repeatedGroups k l p b q t = groupedPulse k l p b t := by sorry

theorem repeatedGroups_error (p : Pulse g r) (b : ℕ) {q : ℕ} (hq : 0 < q) (t : ℝ)
    (x : W k l g r) :
    ‖repeatedGroups k l p b q t x - (p.groupH k l).U t x‖ ≤ 2 * ‖overflow k l p b x‖ := by sorry

end FourierSchur.HaarTail

end
end

-- Digital Pulse Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A circuit writing the pulse coefficient from zero
The circuit has one addressed gate per bit, including zero bits. The
result is the little-endian word used in the modular multipliers.
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open Model Model.Generation BinaryQFT Toffoli SmallEraseTM
open A2TM EffectiveLibraryBits EffectiveLibraryBinary
open scoped Classical
variable {n p : ℕ}

def flipBit (b : Bool) : UnitaryOn 1 :=
  if b then Flip.bitFlip else LinearIsometryEquiv.refl ℂ _

def writeBit (i : Fin n) (b : Bool) : Gate n :=
  localGate (oneWire i) (.inl rfl) (flipBit b)

def bank (n z : ℕ) : Circuit n := (List.finRange n).map (fun i => writeBit i (z.testBit i.val))

theorem bank_length (n z : ℕ) : (bank n z).length = n := by sorry

theorem bit_basis (i : Fin n) (b : Bool) (v : Bits n) :
    (writeBit i b).act (basis v) = basis (if b then flipAt i v else v) := by sorry

theorem bank_list (z : ℕ) (l : List (Fin n)) (h : l.Nodup) (v : Bits n) :
    run (l.map (fun i => writeBit i (z.testBit i.val))) (basis v) =
      basis (fun i => if i ∈ l then v i ^^ z.testBit i.val else v i) := by sorry

theorem bank_run (n z : ℕ) :
    run (bank n z) (NandCompiler.ket (NandCompiler.zeros n)) =
      NandCompiler.ket (BitCircuit.code (BitVec.ofNat n z)) := by sorry

theorem bank_unrun (n z : ℕ) :
    run (dagger (bank n z)) (NandCompiler.ket (BitCircuit.code (BitVec.ofNat n z))) =
      NandCompiler.ket (NandCompiler.zeros n) := by sorry

theorem bit_printer (b : Bool) :
    ∃ A : Ix → Numerators 1, Fast A ∧ ∀ i, Accurate (flipBit b) (A i) i.val := by sorry

theorem bit_record (i : Fin n) (b : Bool) (A : Numerators 1) (h : Accurate (flipBit b) A p) :
    Describes p (writeBit i b) (recordOne i.val A) := by sorry

theorem fast_bit {α : Type} [Data α] {x i : α → ℕ} (hx : Fast x) (hi : Small i) :
    Fast (fun a => (x a).testBit (i a)) := by sorry

def bankTape (T : Bool → Ix → Numerators 1) (n z p : ℕ) :=
  (List.range n).flatMap (fun i => recordOne i (T (z.testBit i) ⟨p⟩))

theorem bank_stream (T : Bool → Ix → Numerators 1)
    (h : ∀ b j, Accurate (flipBit b) (T b j) j.val) (n z p : ℕ) :
    Stream p (bank n z) (bankTape T n z p) := by sorry

theorem bank_fast {α : Type} [Data α] {w z p : α → ℕ}
    (T : Bool → Ix → Numerators 1) (ht : ∀ b, Fast (T b))
    (hw : Small w) (hz : Fast z) (hp : Small p) :
    Fast (fun x => bankTape T (w x) (z x) (p x)) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Flagged Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Using the clean group circuit under the retained capacity flag -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
variable {r b q τ : ℕ} {A c L P δ : ℝ}

theorem plain_from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (h : let d := digits A c L
         RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    RoutedBoth (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
      (fun x => x.dst hr hb) (Price r b q (digits A c L) τ P) δ := by sorry

theorem explicit_plain {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      RoutedBoth (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
        (fun x => x.dst hr hb) (Price r b q (digits A c L) τ
          (directCharge F B s E b σ A c L)) (Real.exp (-A*L)) := by sorry

theorem flagged_frame {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      RoutedBoth (guarded K (fun x : Frame g r b q (2*digits A c L) τ => x.k)
          (fun x => x.src hr hb))
        (guarded K (fun x => x.k) (fun x => x.dst hr hb))
        (guardedCost (K+b^2) (Price r b q (digits A c L) τ
          (directCharge F B s E b σ A c L))) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Graph
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Basis change on the graph domain and on actual pulse prefixes -/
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

theorem graph_sum_error {E B C I : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (F : Family E) (S T : E →ₗᵢ[ℂ] B) (A : B →L[ℂ] C) (U : C ≃ₗᵢ[ℂ] C)
    (P Q : I → F.poly) (a : ℝ)
    (hb : ∀ x : E, ‖U (A (S x)) - A (T x)‖ ≤ ∑ i, a * (‖x‖ + ‖(P i).val x‖ + ‖(Q i).val x‖))
    (v : F.V) :
    ‖U (A (seen F S v)) - A (seen F T v)‖ ≤
      ∑ i, a * (‖v‖ + ‖F.lift (P i) v‖ + ‖F.lift (Q i) v‖) := by sorry

theorem projected_error {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (F : Family (Domain V g r)) (P : Bool → Axis g r → F.poly)
    (hP : ∀ b m, (P b m).val = fockMap V g r (Q b m)) (v : F.V) :
    let A := boxE (Axis g r) N V
    let T := fun q => seen F (measureBasis (H:=V) (g:=g) (r:=r) q)
    ‖gridDFTList N V ms (A (T false v)) - A (T true v)‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖F.lift (P false m) v‖ + ‖F.lift (P true m) v‖) := by sorry

abbrev Digital (N k l g r : ℕ) := SamplesOn (Axis g r) N (States k l g r)

variable {N : ℕ} [NeZero N]

def encodeBasis (N k l g r : ℕ) [NeZero N] (q : Bool) :
    W k l g r →ₗ[ℂ] Digital N k l g r :=
  (boxE (Axis g r) N (States k l g r)).toLinearMap.comp (basisMap k l g r q).toLinearMap

theorem encodeBasis_norm (N : ℕ) [NeZero N] (q : Bool) (v : W k l g r) :
    ‖encodeBasis N k l g r q v‖ ≤ ‖v‖ := by sorry

theorem graph_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ) (v : W k l g r) :
    ‖gridDFTList N (States k l g r) ms (encodeBasis N k l g r false v) - encodeBasis N k l g r true v‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖qPhysical k l false m v‖ + ‖qPhysical k l true m v‖) := by sorry

def basisLoss (N g r h : ℕ) (T : ℝ) :=
  (Fintype.card (Axis g r):ℝ) * (12 * Grid.spacing N * (1 + 2 * spread g r h T))

theorem basisLoss_nonneg (N g r h : ℕ) (hT : 0 ≤ T) : 0 ≤ basisLoss N g r h T := by sorry

theorem actual_error [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖gridDFTList N (States k l g r) ms (encodeBasis N k l g r false v) - encodeBasis N k l g r true v‖ ≤
      basisLoss N g r h T * ‖ψ‖ := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Exponential
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Intertwining exact continuous-time evolutions between two Hilbert spaces -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarTrace NormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]

theorem exp_intertwine (P : E →L[ℂ] F) (B : Op E) (C : Op F) (h : ∀ x, C (P x) = P (B x))
    (x : E) : exp C (P x) = P (exp B x) := by sorry

theorem evolution_intertwine (P : E →L[ℂ] F) (B : Op E) (C : Op F) (h : ∀ x, C (P x) = P (B x))
    (D s x : ℝ) (hs : 0 < s) (v : E) :
    QueryPrecision.evolution C s (x*s/D) (P v) = P (QueryPrecision.evolution B D x v) := by sorry

theorem duration {D s x : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hx : |x| ≤ 1) :
    |x*s/D| ≤ s/D := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parity of letters of the first word outside the original alphabet

This is the actual tensor power of a diagonal unitary, acting on the
width-restricted space, with no action on the second word. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir HighestWeight HaarPair HaarTrace Finset
open scoped Classical Matrix
variable {k l j d w s : ℕ}

def sign (e : Fin j ↪ Fin d) (a : Fin d) : ℂ :=
  if a ∈ Set.range e then 1 else -1

theorem sign_at (e : Fin j ↪ Fin d) (a : Fin j) : sign e (e a) = 1 := by sorry

theorem sign_out (e : Fin j ↪ Fin d) (a : Fin d) (h : a ∉ Set.range e) :
    sign e a = -1 := by sorry

theorem sign_star (e : Fin j ↪ Fin d) (a : Fin d) : star (sign e a) = sign e a := by sorry

theorem sign_self (e : Fin j ↪ Fin d) (a : Fin d) : sign e a * sign e a = 1 := by sorry

theorem diagonal_self (e : Fin j ↪ Fin d) :
    (Matrix.diagonal (sign e))ᴴ = Matrix.diagonal (sign e) := by sorry

theorem diagonal_sq (e : Fin j ↪ Fin d) :
    Matrix.diagonal (sign e) * Matrix.diagonal (sign e) = 1 := by sorry

def parity (k l w : ℕ) (e : Fin j ↪ Fin d) : Op (Space k l d w) :=
  paired (Matrix.diagonal (sign e)) 1

theorem right_one (x : Space k l d w) : R 1 x = x := by sorry

theorem parity_read (e : Fin j ↪ Fin d) (x : Space k l d w) (a : Word k d) (b : Word l d) :
    (parity k l w e x).val (a,b) = (∏ t, sign e (a t)) * x.val (a,b) := by sorry

theorem parity_count (e : Fin j ↪ Fin d) (x : Space k l d w) (a : Word k d) (b : Word l d) :
    (parity k l w e x).val (a,b) =
      (-1 : ℂ) ^ (univ.filter fun t => a t ∉ Set.range e).card * x.val (a,b) := by sorry

theorem parity_squared (e : Fin j ↪ Fin d) (x : Space k l d w) :
    parity k l w e (parity k l w e x) = x := by sorry

theorem parity_inner (e : Fin j ↪ Fin d) (x y : Space k l d w) :
    inner ℂ (parity k l w e x) (parity k l w e y) = inner ℂ x y := by sorry

theorem parity_star (k l w : ℕ) (e : Fin j ↪ Fin d) :
    star (parity k l w e) = parity k l w e := by sorry

theorem parity_unitary (k l w : ℕ) (e : Fin j ↪ Fin d) :
    parity k l w e ∈ unitary (Op (Space k l d w)) := by sorry

theorem parity_pad (e : Fin j ↪ Fin d) (hw : w ≤ s) (x : Space k l j w) :
    parity k l s e (pad k l e hw x) = pad k l e hw x := by sorry

theorem parity_left (e : Fin j ↪ Fin d) (i b : Fin d) (x : Space k l d w) :
    leftOp i b (parity k l w e x) =
      (sign e i * sign e b) • parity k l w e (leftOp i b x) := by sorry

theorem parity_right (e : Fin j ↪ Fin d) (i b : Fin d) (x : Space k l d w) :
    rightOp i b (parity k l w e x) = parity k l w e (rightOp i b x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Exterior Power Wire Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact routing between the signed complement layout and the two plain
words consumed by a swap call. Both the template data and all padding
letters are erased. The translations extend linearly to entangled inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux BitCircuit RoutingCircuit GateBounds NandCompiler OriginalAlphabet
variable {X A : Type} [Encoding A] {l n j b r : ℕ}

abbrev Pair (l n d : ℕ) := Word l d × Word n d
abbrev Aux (l r : ℕ) := Word l (r+r) × HodgeMiddle.Side (capacity r) (r+r) r

def packet (x : Pair l (r*r) (r+r)) : Aux l r :=
  (x.1,(frame r).C,CosetPad.pad (k:=r*r) (frame r).hn x.2)

def inclusion (h : j ≤ b) : Fin j ↪ Fin b := ⟨Fin.castLE h,Fin.castLE_injective h⟩
def expand (h : j ≤ b) (x : Pair l n j) := pairWords l n (inclusion h) x

def fee (s : ℕ) := 7 * bits s + 9
def writeFee (r : ℕ) := 2 + capacity r * fee ((r+r)+capacity r)
def readFee (r : ℕ) := r*r * fee ((r+r)+capacity r)

theorem lift_letter (h : j ≤ b) {a : X → A} {x : X → Fin j} (hx : From a x 0) :
    From a (fun i => Fin.castLE h (x i)) (fee b) := by sorry

theorem read_letter (hj : 0 < j) (h : j ≤ b) {a : X → A} {x : X → Fin j}
    (hx : From a (fun i => Fin.castLE h (x i)) 0) : From a x (fee b) := by sorry

theorem pack_from (l r : ℕ) :
    From (id : Pair l (r*r) (r+r) → _) packet (writeFee r) := by sorry

theorem unpack_from (l : ℕ) (hr : 0 < r) :
    From packet (id : Pair l (r*r) (r+r) → _) (readFee r) := by sorry

theorem wide_from (l n : ℕ) (h : j ≤ b) :
    From (id : Pair l n j → _) (expand h) ((l+n)*fee b) := by sorry

theorem narrow_from (l n : ℕ) (hj : 0 < j) (h : j ≤ b) :
    From (expand h) (id : Pair l n j → _) ((l+n)*fee b) := by sorry

def charge (l r b : ℕ) :=
  192*(readFee r + writeFee r)+3*(BitCircuit.width (Aux l r)+BitCircuit.width (Pair l (r*r) (r+r))) +
  (192*((l+r*r)*fee b+(l+r*r)*fee b)+
    3*(BitCircuit.width (Pair l (r*r) (r+r))+BitCircuit.width (Pair l (r*r) b)))

theorem wires (l : ℕ) (hr : 0 < r) (h : r+r ≤ b) :
    Reach (fun x : Pair l (r*r) (r+r) => ket (code (packet x)))
      (fun x => ket (code (expand h x))) (charge l r b) := by sorry

end FourierSchur.ExteriorPowerWire.Route

namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux HaarPair BitCircuit OriginalAlphabet HodgeLift GridFlagAux ShuffleLift
open NandCompiler (ket)
variable {l n j b r : ℕ}

def raw (v : Joint l n j) := ∑ x, v x • ket (code x)

def physical (v : Joint l (r*r) (r+r)) :=
  joinState (fun x : Word l (r+r) => code x) (fun x => encode r (fun z => v (x,z)))

theorem packed (v : Joint l (r*r) (r+r)) :
    physical v = ∑ x, v x • ket (code (packet x)) := by sorry

theorem expanded (h : j ≤ b) (v : Joint l n j) :
    raw (padJoint l n (inclusion h) v) = ∑ x, v x • ket (code (expand h x)) := by sorry

theorem route (l : ℕ) (hr : 0 < r) (h : r+r ≤ b) :
    Reach (physical (l:=l) (r:=r)) (fun v => raw (padJoint l (r*r) (inclusion h) v))
      (charge l r b) := by sorry

theorem norm_raw (v : Joint l n j) : ‖raw v‖ = ‖v‖ := by sorry

end FourierSchur.ExteriorPowerWire.Route

namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux BitCircuit RoutingCircuit GateBounds

theorem charge_bound {r b : ℕ} (hr : 0 < r) (hb : r+r ≤ b) (l : ℕ) :
    charge l r b ≤ 10000*((l+capacity r+1)*(bits (b+capacity r)+1)) := by sorry

end FourierSchur.ExteriorPowerWire.Route

end
end

-- Schedule Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarExpand HaarDynamics Fock FockCoupling Collective Finset
open scoped Matrix
variable {k l g r : ℕ}

theorem pull_P (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool) (X : FockBasis.Full R g r)
    (i j : FockBasis.Alphabet g r) :
    let U := (chosen r hg d (w,a,m,c)).change.val
    FockBasis.change (fockM R g r a) X i j =
      ∑ x, ∑ y, (star (U (full g r x) (full g r i)) * U (full g r y) (full g r j)) • X x y := by sorry

theorem merge_pullback (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool)
    (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    let p := chosen r hg d (w,a,m,c)
    merge k l g r (pullback p.change (p.Z k l) (full g r i) (full g r j) u) =
      act (FockBasis.change (fockM _ g r a) (FockBasis.phase p.phase
        (FockPhysical.oscillatorBlock (Sites k l) g r a m)) i j) (merge k l g r u) := by sorry

theorem merge_pulse (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (i : PulseChoice)
    (u : Pulse.D k l g r) :
    merge k l g r ((-Complex.I) • (chosen r hg d i).H k l u) =
      act (fields g r (sitesL k l) (sitesR k l) d i) (merge k l g r u) := by sorry

end FourierSchur.PaddedPhysical

end
end
