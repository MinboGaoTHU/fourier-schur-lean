import Reference.Interactions.PhaseLogBounds
import Init.Data.BitVec.Bitblast
import Mathlib.Tactic.Linarith
import Reference.MatrixMultiplication.RationalRank
import Reference.Discretization.GridCutoffKernel
import Reference.Uniformity.ReversibleEvaluation
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.Foundations.GateBounds
import Reference.Uniformity.GeneratedCircuits
import Reference.RepresentationTheory.SchurEncoding
import Reference.Hecke.Reduction
import Reference.CircuitPrimitives.ElementarySeries
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Reference.RepresentationTheory.YoungClassification
import Reference.Synthesis.DenseLibrary
import Reference.Discretization.GridGroverInput
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option Elab.async true

-- Bit Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Boolean circuits for fixed-width modular addition and multiplication (§8.2).
Carry propagation uses one copy of the incoming carry. All intermediate words
in multiplication have the same width as the two inputs. -/

set_option autoImplicit false

namespace FourierSchur.BitArithmetic

open BitCircuit

abbrev Input (w : ℕ) := BitVec w × BitVec w

theorem gate {A : Type} [Encoding A] {f g : A → Bool} {s t : ℕ}
    (o : Bool → Bool → Bool) (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => o (f x) (g x)) (s + t + 1) := by sorry

theorem majority (a b c : Bool) :
    Bool.atLeastTwo a b c = ((a && b) || ((a ^^ b) && c)) := by sorry

theorem carry (w i : ℕ) (hi : i ≤ w) :
    HasCost (fun z : Input w => BitVec.carry i z.1 z.2 false) (4*i + 2) := by sorry

theorem add (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 + z.2) (8 * (w+1)^2) := by sorry

theorem multiplier_bit (w i : ℕ) :
    HasCost (fun z : Input w => z.2.getLsbD i) 2 := by sorry

theorem shift_bit (w i : ℕ) (j : Fin w) :
    HasCost (fun z : Input w => (z.1 <<< i).getLsbD j.val) 2 := by sorry

theorem partial_product (w i : ℕ) :
    HasCost (fun z : Input w => if z.2.getLsbD i then z.1 <<< i else 0) (5*w) := by sorry

theorem partial_mul (w s : ℕ) :
    HasCost (fun z : Input w => BitVec.mulRec z.1 z.2 s) (16*(w+1)^2*(s+1)) := by sorry

theorem mul (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 * z.2) (16 * (w+1)^3) := by sorry

end FourierSchur.BitArithmetic

end

-- Matrix Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 8.2. Boolean circuits for the integer block recursion

The recursive circuit has one copy of each of the R child products. Selection of
matrix entries uses wires. All arithmetic, including the final rescaling, is on
the same word width. The arithmetic hypotheses are instantiated in IntegerGates.
-/
set_option autoImplicit false
namespace FourierSchur.MatrixCircuit

open FourierSchur.Rank FourierSchur.ModularProduct FourierSchur.BitCircuit

structure Arithmetic (w K : ℕ) : Prop where
  pos : 1 ≤ K
  add : HasCost (fun z : BitVec w × BitVec w => z.1 + z.2) K
  mul : HasCost (fun z : BitVec w × BitVec w => z.1 * z.2) K

variable {A I : Type} [Encoding A] {s w n p K R v d : ℕ}

theorem sum_cost (h : Arithmetic w K) (f : I → A → BitVec w)
    (hf : ∀ i, HasCost (f i) s) (S : Finset I) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2 + S.card*(s+K)) := by sorry

theorem linear_cost [Fintype I] (h : Arithmetic w K) (a : I → ℤ) (f : I → A → BitVec w)
    (hf : ∀ i, HasCost (f i) 0) :
    HasCost (fun x => linear a (fun i => f i x)) ((2 + 4*Fintype.card I)*K) := by sorry

theorem table (f : A → Words n w) (hf : ∀ i j, HasCost (fun x => f x i j) s) :
    HasCost f (n^2 * s) := by sorry

theorem block_cost (h : Arithmetic w K) (a : ZMat v) (k : ℕ) :
    HasCost (block (k:=k) (w:=w) a) ((v^k)^2*((2+4*v^2)*K)) := by sorry

theorem merge_cost (h : Arithmetic w K) (c : Fin R → ZMat v) (k : ℕ) :
    HasCost (merge (k:=k) (w:=w) c) ((v^(k+1))^2*((2+4*R)*K)) := by sorry

def extra (v R : ℕ) : ℕ := R * (2*(2+4*v^2)) + v^2*(2+4*R)

theorem recursive_cost (h : Arithmetic w K) (a b c : Fin R → ZMat v) (k : ℕ) :
    HasCost (recursive a b c w k) (arithmetic v R (extra v R) k*K) := by sorry

theorem extend_cost (hp : 1 ≤ p) (n N w : ℕ) :
    HasCost (extend (n:=n) (p:=p) N w) (N^2*2) := by sorry

theorem scaled_cost (h : Arithmetic w K) (hv : 2 ≤ v) (hp : 1 ≤ p)
    (a b c : Fin R → ZMat v) (n : ℕ) :
    HasCost (scaled (n:=n) (p:=p) hv a b c w)
      (4*(v^Nat.clog v n)^2 + arithmetic v R (extra v R) (Nat.clog v n)*K) := by sorry

theorem square_le_arithmetic (hr : v^2 ≤ R) (c k : ℕ) :
    (v^k)^2 ≤ arithmetic v R c k := by sorry

def fullWidth (v d n p : ℕ) : ℕ := outWidth n p + d * Nat.clog v n

theorem product_cost (h : Arithmetic (fullWidth v d n p) K)
    (hv : 2 ≤ v) (hp : 1 ≤ p) (hr : v^2 ≤ R) (hd : 0 < d)
    {a b c : Fin R → ZMat v} (hid : ZIdentity d a b c) :
    HasCost (product (n:=n) (p:=p))
      (8 * arithmetic v R (extra v R) (Nat.clog v n) * K) := by sorry

theorem width_bound (hv : 2 ≤ v) (hp : 1 ≤ p) (d n : ℕ) :
    fullWidth v d n p + 1 ≤ (5+d)*(p+Nat.clog 2 n) := by sorry

end FourierSchur.MatrixCircuit

end

-- Small Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Shared clean workspace for batches of Boolean computations

Each step may read the full input at arbitrary addresses. Temporary storage
is shared by all components of a batch. Composing stages computes an
intermediate register, uses it once, then clears that register by XOR.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SmallBatch
open Model NandCompiler BitCircuit
variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {G H t u s r m D E F : ℕ} {f : A → B} {g : B → C}

/-- A clean implementation at arbitrary wire addresses. The input only
needs to be encoded and can be read repeatedly. All other addresses,
including work, are required to agree with the initial basis state. -/
def Realizes (f : A → B) (t G : ℕ) : Prop :=
  ∀ ⦃w : ℕ⦄ (a : Wires (width A) w) (b : Wires (width B) w) (h : Wires t w),
    Function.Injective b → Function.Injective h → Apart a b → Apart a h → Apart b h →
    ∃ c : Circuit w, c.length ≤ G ∧
      ∀ (x : A) (v : Bits w), v ∘ a = code x → ZeroOn h v →
        ∃ y, run c (ket v) = ket y ∧
          (∀ i, y (b i) = (v (b i) ^^ code (f x) i)) ∧ Frame b v y

theorem of_cost (hf : HasCost f D) : Realizes f (16*D) (192*D+width B) := by sorry

theorem Realizes.pad (hf : Realizes f t G) (ht : t ≤ u) : Realizes f u G := by sorry

theorem Realizes.compose (hf : Realizes f t G) (hg : Realizes g t H) :
    Realizes (fun x => g (f x)) (width B + t) (2*G+H) := by sorry

theorem Realizes.comp (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => g (f x)) (width B + (t+u)) (2*G+H) := by sorry

/-- Share the scratch bank among all outputs. A component may use only its
own destination wires, which are disjoint by the function encoding. -/
theorem batch {f : Fin s → A → B} (hf : ∀ i, Realizes (f i) t G) :
    Realizes (fun x i => f i x) t (s*G) := by sorry

/-- The actual register layout is input, XOR target, clean scratch. -/
theorem Realizes.clean (hf : Realizes f t G) :
    ∃ c : Circuit (width A + width B + t), c.length ≤ G ∧
      ∀ (x : A) (y : Bits (width B)),
        run c (ket (join (join (code x) y) (zeros t))) =
          ket (join (join (code x) (fun i => y i ^^ code (f x) i)) (zeros t)) := by sorry

def work (s r m D E F : ℕ) := s + r*m + 16*(D+E+F)

def cost (s r m D E F : ℕ) := 4*s*r*(192*D+m)+2*s*(192*E+1)+192*F+1

variable (f₀ : Fin s → Fin r → A → (Fin m → Bool))
  (g₀ : Fin s → (Fin r → Fin m → Bool) → Bool)
  (h₀ : (Fin s → Bool) → Bool)
  (hf : ∀ i j, HasCost (f₀ i j) D)
  (hg : ∀ i, HasCost (g₀ i) E)
  (hh : HasCost h₀ F)

include hf hg hh in
theorem realizes : Realizes (fun x => h₀ (fun i => g₀ i (fun j => f₀ i j x)))
    (work s r m D E F) (cost s r m D E F) := by sorry

include hf hg hh in
theorem xor : ∃ c : Circuit (width A + 1 + work s r m D E F),
    c.length ≤ cost s r m D E F ∧
      ∀ (x : A) (y : Bits 1),
        run c (ket (join (join (code x) y) (zeros (work s r m D E F)))) =
          ket (join (join (code x) (fun i => y i ^^ h₀ (fun i => g₀ i (fun j => f₀ i j x))))
            (zeros (work s r m D E F))) := by sorry

end FourierSchur.SmallBatch

end
end

-- C Build Blank Interval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Whole-site principal intervals of a system with identity blanks.
Contiguous placement of the occupied sites also preserves bandwidth. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

open CTwoSystem

variable {ι : Type} [DecidableEq ι] (e : Fin m → Fin n)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℝ)

theorem blank_entry (i j : Fin n × ι)
    (h : i.1 ∉ Set.range e ∨ j.1 ∉ Set.range e) :
    enlarged e M i j = if i = j then 1 else 0 := by sorry

theorem active_entry (he : Function.Injective e) (i j : Fin m) (u v : ι) :
    enlarged e M (e i,u) (e j,v) = M (i,u) (j,v) := by sorry

def Tridiagonal (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) : Prop :=
  ∀ i j : Fin m × ι, i.1.val+1 < j.1.val ∨ j.1.val+1 < i.1.val → M i j = 0

theorem padded_tridiagonal (he : Function.Injective e) (h : Tridiagonal M)
    {s : ℕ} (hc : ∀ i, (e i).val = s+i.val) : Tridiagonal (enlarged e M) := by sorry

variable [Fintype ι] {B : ℝ}

theorem padded_interval (he : StrictMono e) (hB : 1 ≤ B)
    (h : ∀ I, Interval I → Bounds (restrict M I) B)
    (J : Finset (Fin n)) (hJ : Interval J) :
    Bounds (restrict (enlarged e M) J) B := by sorry

theorem padded_inverse (he : StrictMono e)
    (J : Finset (Fin n)) (h : IsUnit (restrict M (active e J)).det) :
    ((restrict (enlarged e M) J)⁻¹).submatrix (paddedLayout e he.injective J ι)
      (paddedLayout e he.injective J ι) =
        pad (restrict M (active e J))⁻¹ (↥(blanks e J) × ι) := by sorry

def original (A : Band m ι) (p : Bits m) (U : Finset (Fin m)) :
    Matrix (Fin m × ι) (Fin m × ι) ℝ :=
  Matrix.of fun x y => entry A p U x.1 y.1 x.2 y.2

omit [DecidableEq ι] [Fintype ι] in
theorem original_tri (A : Band m ι) (p : Bits m) (U : Finset (Fin m)) :
    Tridiagonal (original A p U) := by sorry

theorem blank_band (A : Band m ι) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) {L : ℕ}
    (h : ∀ I, Interval I → Bounds (full A p U I) (scale L))
    (J : Finset (Fin n)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original A p U)) J) (scale L) := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restricting the global band to any interval is the direct sum
of the systems of its intersections with each occupied list. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

abbrev Local (J : Finset (Fin m)) (ι : Type) (b : Fin s.count) := ↥(cut s J b) × ι

def place (J : Finset (Fin m)) (x : Σ b, Local s J ι b) : J × ι :=
  (⟨s.ix ⟨x.1,x.2.1.val⟩,(cut_mem s J _ _).mp x.2.1.property⟩,x.2.2)

theorem place_bijective (J : Finset (Fin m)) :
    Function.Bijective (place (ι := ι) s J) := by sorry

def layout (J : Finset (Fin m)) (ι : Type) : (Σ b, Local s J ι b) ≃ J × ι :=
  Equiv.ofBijective (place s J) (place_bijective s J)

variable (A : Bands s ι) (p : Bits m) (U J : Finset (Fin m))

def segment (b : Fin s.count) : Matrix (Local s J ι b) (Local s J ι b) ℝ :=
  full (A b) (s.read p b) (cut s U b) (cut s J b)

theorem direct_sum :
    (full (fuse s A) p U J).submatrix (layout s J ι) (layout s J ι) =
      blockDiagonal' (segment s A p U J) := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Interval systems on whole sites, with arbitrary auxiliary right
sides and a uniform bound 2^(7500 L²). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFour
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ}

abbrev Vars (J : Finset (Fin m)) (L : ℕ) := J ⊕ Out J ⊕ Memory J L

def width (L : ℕ) := 3 + 2 * ((L+1)*3+1) * (degree L+1)

theorem variable_count (J : Finset (Fin m)) : Fintype.card (Vars J L) = J.card * width L := by sorry

variable (A : Sites m L) (J : Finset (Fin m))

theorem card_bound (hN : 32 ≤ size L) (hm : 2*(m:ℝ) ≤ size L) :
    (Fintype.card (Vars J L) : ℝ) ≤ budget L := by sorry

def matrix (p : Bits m) (U : Finset (Fin m)) : Matrix (Vars J L) (Vars J L) ℝ :=
  system J (collect A J) (inject A J) (direct A J) (Z (plan A (Deg L)) J) p U

theorem collect_bound : Bound (budget L) 1 (collect A J) := by sorry

theorem inject_bound : Bound (budget L) 1 (inject A J) := by sorry

theorem direct_bound : Bound (budget L) 1 (direct A J) := by sorry

theorem R_bound : Bound (budget L) 1 (R (plan A (Deg L)) J) := by sorry

theorem P_bound : Bound (budget L) 1 (P (plan A (Deg L)) J) := by sorry

theorem fixed_inverse (h : Interval J) :
    Z (plan A (Deg L)) J * P (plan A (Deg L)) J = 1 := by sorry

theorem Z_bound : Bound (budget L) 2 (Z (plan A (Deg L)) J) := by sorry

/-- Keeping the two components bundled makes the equality instance used
for determinants and inverses agree with the generic block calculation. -/
def blockDecEq (J : Finset (Fin m)) (Y : Type) [DecidableEq Y] :
    DecidableEq (J ⊕ Out J ⊕ Y) := inferInstance

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (Vars J L) :=
  blockDecEq J (Memory J L)

set_option maxHeartbeats 800000 in
theorem interval_bound (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    IsUnit (matrix A J p U).det ∧
    EuclideanLE (matrix A J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A J p U)⁻¹ ((2:ℝ)^(7500*L^2)) := by sorry

theorem approximation :
    EuclideanLE (rounded A - E A.x (shiftScale (size L))) (1/size L^80) := by sorry

/-- With zero auxiliary right sides, the lower block equations hold for the exact
moment and output columns. The upper block picks or averages each pair of rows. -/
theorem column_equations (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    matrix A J p U *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (rounded A))
        (P (plan A (Deg L)) J * inject A J)) =
      fromRows (restricted (selected p U (rounded A)) J) 0 := by sorry

end FourierSchur.CFour

namespace FourierSchur.CFour
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ} (A : Sites m L) (J : Finset (Fin m))

def site : Vars J L → Fin m
  | .inl i => i.val
  | .inr (.inl i) => i.1.val
  | .inr (.inr i) => i.1.val

def embed : Vars J L → Vars (univ : Finset (Fin m)) L
  | .inl i => .inl ⟨i.val,mem_univ _⟩
  | .inr (.inl i) => .inr (.inl (⟨i.1.val,mem_univ _⟩,i.2))
  | .inr (.inr i) => .inr (.inr (⟨i.1.val,mem_univ _⟩,i.2))

theorem embed_injective : Function.Injective (embed J (L := L)) := by sorry

theorem restriction (p : Bits m) (U : Finset (Fin m)) :
    matrix A J p U = (matrix A univ p U).submatrix (embed J) (embed J) := by sorry

theorem tridiagonal (p : Bits m) (U : Finset (Fin m)) (i j : Vars J L)
    (h : (site J i).val + 1 < (site J j).val ∨ (site J j).val + 1 < (site J i).val) :
    matrix A J p U i j = 0 := by sorry

theorem update (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V)) (i j : Vars J L)
    (hij : site J i ≠ k ∨ site J j ≠ k) :
    matrix A J p U i j = matrix A J q V i j := by sorry

end FourierSchur.CFour

end
end

-- Fock Lie
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Real degree-four Lie expression in the pulses of (7.4)

The Boolean indices of a pulse record the first or second family, the
position or momentum field, and the phase 1 or i, in that order.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockLie

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockWords FourierSchur.Collective FourierSchur.FockCoupling

def κ : ℂ := normFactor 1 * 2⁻¹

theorem κ_real : star κ = κ := by sorry

theorem κ_fourth : κ ^ 4 = (64 : ℂ)⁻¹ := by sorry

section Linear
variable {R I : Type*} [Ring R] [Algebra ℂ R] [Fintype I]

theorem lift_fields (A F Q P : I → I → R)
    (h : ∀ i j, F i j = normFactor 1 • (Q i j - Complex.I • P i j)) :
    J A F = normFactor 1 • (J A Q - Complex.I • J A P) := by sorry

variable [StarRing R] [StarModule ℂ R]

theorem two_phases (Q P : R) :
    complexPulse (κ • (fieldPulse Complex.I Q + fieldPulse 1 P))
      (κ • (fieldPulse 1 Q - fieldPulse Complex.I P)) =
      normFactor 1 • (Q - Complex.I • P) := by sorry

end Linear

variable {S : Type*} {g r : ℕ}

def raw (S : Type*) (p : Bool) (e : Entry g r) : Op (Register S g r) :=
  if p then momentumEntry r e else positionEntry r e

/-- The nonzero block after the alphabet basis change in (7.4). -/
def oriented (S : Type*) (a p : Bool) (i j : Letters g r) : Op (Register S g r) :=
  if a then
    lowerBlock walsh (fun k v => raw S p (Sum.inr (k,v) : Entry g r)) i j
  else
    upperBlock (fun u k => raw S p (Sum.inl (u,k) : Entry g r)) i j

def row (a : Bool) (i : Letters g r) : Letters g r ⊕ Letters g r :=
  if a then Sum.inr i else Sum.inl i

def channel (A : FockCoupling.Units S g r) (a p : Bool) : Op (Register S g r) :=
  J (block A (row a) (row (!a))) (oriented S a p)

def pulse (A : FockCoupling.Units S g r) (a p c : Bool) : Op (Register S g r) :=
  fieldPulse (if c then Complex.I else 1) (channel A a p)

def realPart (A : FockCoupling.Units S g r) (a : Bool) : Op (Register S g r) :=
  κ • (pulse A a false true + pulse A a true false)

def imagPart (A : FockCoupling.Units S g r) (a : Bool) : Op (Register S g r) :=
  κ • (pulse A a false false - pulse A a true true)

theorem skew_pulse (A : FockCoupling.Units S g r) (a p c : Bool) :
    star (pulse A a p c) = -pulse A a p c := by sorry

theorem skew_real (A : FockCoupling.Units S g r) (a : Bool) :
    star (realPart A a) = -realPart A a := by sorry

theorem skew_imag (A : FockCoupling.Units S g r) (a : Bool) :
    star (imagPart A a) = -imagPart A a := by sorry

theorem upper_fields (S : Type*) (i j : Letters g r) :
    upper S i j = normFactor 1 •
      (oriented S false false i j - Complex.I • oriented S false true i j) := by sorry

theorem lower_fields (S : Type*) (i j : Letters g r) :
    lower S i j = normFactor 1 •
      (oriented S true false i j - Complex.I • oriented S true true i j) := by sorry

theorem channel_fields (A : FockCoupling.Units S g r) (a : Bool) :
    J (block A (row a) (row (!a))) (if a then lower S else upper S) =
      complexPulse (realPart A a) (imagPart A a) := by sorry

theorem generator_fields (A : FockCoupling.Units S g r) :
    generator A = bracket
      (complexPulse (realPart A false) (imagPart A false))
      (complexPulse (realPart A true) (imagPart A true)) := by sorry

def quartic (A B : FockCoupling.Units S g r) : Op (Register S g r) :=
  bracket
    (bracket (realPart A false) (imagPart A true) + bracket (imagPart A false) (realPart A true))
    (bracket (realPart B false) (realPart B true) - bracket (imagPart B false) (imagPart B true)) -
  bracket
    (bracket (realPart A false) (realPart A true) - bracket (imagPart A false) (imagPart A true))
    (bracket (realPart B false) (imagPart B true) + bracket (imagPart B false) (realPart B true))

theorem degree_four (A B : FockCoupling.Units S g r) :
    (-Complex.I) • interaction A B = quartic A B := by sorry

end FourierSchur.FockLie

end
end

-- Coset Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint Fourier image in (2.6), including the sorted output register -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis FourierSchur.Canonical
noncomputable section
namespace FourierSchur.CosetJoint
variable {k d : ℕ}

abbrev Sorted := Coset.Sorted k (Fin d)

def image (x : Word k d → ℂ) (m : Sorted (k:=k) (d:=d)) :=
  Coset.fourier (action (YoungForm.young k)) (Coset.fullJ x m)

def joint (l : SchurLabel k d) (m : Sorted (k:=k) (d:=d)) :=
  if m = μ l.2.1 then Coset.column l.1 (coeff _ (vectors l.1 l.2.1)) l.2.2 else 0

theorem basis_image (l : SchurLabel k d) : image (basis l) = joint l := by sorry

def linear : (Word k d → ℂ) →ₗ[ℂ]
    (Sorted (k:=k) (d:=d) → Coset.Spectrum (SYT (k:=k))) where
  toFun := image
  map_add' x y := by
    funext m s i j
    simp [image,Coset.fullJ,Coset.J,Coset.fourier,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext m s i j
    simp [image,Coset.fullJ,Coset.J,Coset.fourier,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring

theorem superposition (a : SchurLabel k d → ℂ) :
    image (∑ l, a l • basis l) = ∑ l, a l • joint l := by sorry

theorem equation_2_6 (x : Word k d → ℂ) :
    image x = ∑ l, transform x l • joint l := by sorry

end FourierSchur.CosetJoint

end
end

-- Main
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiation with explicit physical codes and the positive Young convention.
The proof of Main.theorem_1_1 is in FourierSchur.MainResults.Theorem.
This section identifies the physical encodings and their gate bounds. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.Main

def data : GateBounds.Data where
  R := YoungForm.young
  V := fun {_ _ _} G => PositiveRefinement.canonical _ G
  F := FourierCode.code
  S := SchurCode.code

variable {n d w : ℕ}

/-- The full paper target in the reciprocal-accuracy convention. -/
def Theorem_1_1 : Prop := ∀ τ : ℝ, Rank.omega < τ → Uniform.statement data τ

theorem schur_valid (x : Word n d → ℂ) :
    (schur data n d).valid (load (SchurCode.code n d).input x)
      (load (SchurCode.code n d).output (Canonical.transform x)) := by sorry

theorem schur_basis (l : SchurLabel n d) :
    (schur data n d).valid (load (SchurCode.code n d).input (Canonical.basis l))
      (load (SchurCode.code n d).output (fun r => if r = l then 1 else 0)) := by sorry

theorem qft_valid (x : Images n → ℂ) :
    (full data n).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) := by sorry

theorem narrow_valid (x : Images n → ℂ)
    (h : ∀ l, w < width l.2.1 → qft YoungForm.young x l = 0) :
    (narrow data n w).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) := by sorry

theorem short_valid (x : Images n → ℂ)
    (h : ∀ l, w < height l.2.1 → qft YoungForm.young x l = 0) :
    (short data n w).valid (load (FourierCode.code n).input x)
      (load (FourierCode.code n).output (qft YoungForm.young x)) := by sorry

theorem theorem_1_1_of_reductions {τ : ℝ} (hτ : Rank.omega < τ)
    (h : LocalConstruction data τ) : GateTheorem data τ := by sorry

theorem instances (h : Theorem_1_1) {τ : ℝ} (hτ : Rank.omega < τ) :
    GateTheorem data τ := by sorry

theorem numerical_bounds (h : Theorem_1_1) (r : Rank.RankEstimate (9/4))
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε := by sorry

theorem fixed_dimension (h : Theorem_1_1) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by sorry

end FourierSchur.Main

end
end

-- Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Schur basis change on the two physical support subspaces

The forward and reverse graphs are characterized on arbitrary superpositions.
No circuit synthesis assumption enters these identities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open FourierSchur.Tableaux FourierSchur.Model FourierSchur.GateBounds
open FourierSchur.SchurCode
namespace FourierSchur.Physical

section General
variable {A : Type} {b : ℕ} (e : A ↪ Bits b)

def support : Submodule ℂ (Space b) where
  carrier := {x | ∀ j, j ∉ Set.range e → x j = 0}
  zero_mem' := by intro j _; simp
  add_mem' := by
    intro x y hx hy j hj
    simp only [PiLp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' := by
    intro c x hx j hj
    simp only [PiLp.smul_apply, hx j hj, smul_zero]

def read (x : Space b) : A → ℂ := fun i => x (e i)

variable [Fintype A]

theorem read_load (x : A → ℂ) : read e (load e x) = x := by sorry

theorem load_mem (x : A → ℂ) : load e x ∈ support e := by sorry

theorem load_read {x : Space b} (hx : x ∈ support e) : load e (read e x) = x := by sorry

theorem mem_iff {x : Space b} : x ∈ support e ↔ ∃! ψ, load e ψ = x := by sorry

theorem load_inner (x y : A → ℂ) : ⟪load e x, load e y⟫_ℂ = Coset.ip x y := by sorry

theorem load_add (x y : A → ℂ) : load e (x + y) = load e x + load e y := by sorry

theorem load_smul (c : ℂ) (x : A → ℂ) : load e (c • x) = c • load e x := by sorry

end General

variable {n d : ℕ}
abbrev Register (n d : ℕ) := Space (code n d).wires
abbrev Source (n d : ℕ) := support (code n d).input
abbrev Target (n d : ℕ) := support (code n d).output

def undo (y : SchurLabel n d → ℂ) : Word n d → ℂ :=
  ∑ l, y l • Canonical.basis l

theorem undo_transform (x : Word n d → ℂ) : undo (Canonical.transform x) = x := by sorry

theorem transform_undo (y : SchurLabel n d → ℂ) : Canonical.transform (undo y) = y := by sorry

theorem transform_add (x y : Word n d → ℂ) :
    Canonical.transform (x + y) = Canonical.transform x + Canonical.transform y := by sorry

theorem transform_smul (c : ℂ) (x : Word n d → ℂ) :
    Canonical.transform (c • x) = c • Canonical.transform x := by sorry

def forward (x : Register n d) : Register n d :=
  load (code n d).output (Canonical.transform (read (code n d).input x))

def backward (y : Register n d) : Register n d :=
  load (code n d).input (undo (read (code n d).output y))

theorem left_inverse {x : Register n d} (hx : x ∈ Source n d) :
    backward (n := n) (d := d) (forward (n := n) (d := d) x) = x := by sorry

theorem right_inverse {y : Register n d} (hy : y ∈ Target n d) :
    forward (n := n) (d := d) (backward (n := n) (d := d) y) = y := by sorry

theorem forward_inner {x y : Register n d} (hx : x ∈ Source n d) (hy : y ∈ Source n d) :
    ⟪forward (n := n) (d := d) x, forward (n := n) (d := d) y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

theorem backward_inner {x y : Register n d} (hx : x ∈ Target n d) (hy : y ∈ Target n d) :
    ⟪backward (n := n) (d := d) x, backward (n := n) (d := d) y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

/-- The exact equivalence of the two physical subspaces. -/
def unitary (n d : ℕ) : Source n d ≃ₗᵢ[ℂ] Target n d where
  toFun x := ⟨forward (n := n) (d := d) x.val, load_mem _ _⟩
  invFun y := ⟨backward (n := n) (d := d) y.val, load_mem _ _⟩
  left_inv x := Subtype.ext (left_inverse x.property)
  right_inv y := Subtype.ext (right_inverse y.property)
  map_add' x y := by
    apply Subtype.ext
    exact (congrArg (load (code n d).output)
      (transform_add (read (code n d).input x.val) (read (code n d).input y.val))).trans
        (load_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    exact (congrArg (load (code n d).output)
      (transform_smul c (read (code n d).input x.val))).trans (load_smul _ _ _)
  norm_map' x := by
    change ‖forward (n := n) (d := d) x.val‖ = ‖x.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      forward_inner x.property x.property]

abbrev FCode := ∀ m, GateBounds.Code (Images m) (Pairs m)
def data (F : FCode) : GateBounds.Data where
  R := YoungForm.young
  V := fun {_ _ _} => Canonical.vectors _
  S := code
  F := F

variable (F : FCode)

theorem valid_load (x : Word n d → ℂ) :
    (schur (data F) n d).valid (load (code n d).input x)
      (load (code n d).output (Canonical.transform x)) := by sorry

theorem valid_iff {x y : Register n d} :
    (schur (data F) n d).valid x y ↔
      x ∈ Source n d ∧ forward (n := n) (d := d) x = y := by sorry

theorem reverse_valid_iff {x y : Register n d} :
    (schur (data F) n d).valid x y ↔
      y ∈ Target n d ∧ backward (n := n) (d := d) y = x := by sorry

theorem preimage {y : Register n d} (hy : y ∈ Target n d) :
    ∃! x, (schur (data F) n d).valid x y := by sorry

theorem valid_inner {x y u v : Register n d}
    (h : (schur (data F) n d).valid x y) (g : (schur (data F) n d).valid u v) :
    ⟪y,v⟫_ℂ = ⟪x,u⟫_ℂ := by sorry

end FourierSchur.Physical

end
end

-- Strip Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The conditional law of actual standard refinements. The proof sums
over standard tableaux themselves. An unextendible next entry is shown to
have zero probability by minimizing the position of that cell over all
refinements with the prescribed prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
open FourierSchur.Tableaux
namespace FourierSchur.StripLaw

variable {k d : ℕ} {s : Shape k}

def pool (G : SSYT s d) (T : SYT s) (i : Fin k) : Finset (Cell s) :=
  univ.filter fun c => i ≤ T.val c ∧ G.val c = letters G i

def branch (A : Finset (Cell s)) (c : Cell s) : ℝ :=
  (A.card : ℝ)⁻¹ * ∏ b ∈ A.erase c, (1 + ((content b : ℝ) - (content c : ℝ))⁻¹)

def step (G : SSYT s d) (T : SYT s) (i : Fin k) : ℝ :=
  branch (pool G T i) (T.val.symm i)

def agree (T U : SYT s) (n : ℕ) : Prop :=
  ∀ j : Fin k, j.val < n → U.val.symm j = T.val.symm j

def fibre (G : SSYT s d) (T : SYT s) (n : ℕ) : Finset (SYT s) :=
  univ.filter fun U => Refines G U ∧ agree T U n

def prefixProb (G : SSYT s d) (T : SYT s) (n : ℕ) : ℝ :=
  ∏ j : Fin k with j.val < n, step G T j

def law (G : SSYT s d) (T : SYT s) : ℝ :=
  if Refines G T then ∏ i, step G T i else 0

theorem mem_pool (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s) :
    c ∈ pool G T i ↔ i ≤ T.val c ∧ G.val c = letters G i := by sorry

theorem next_mem (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    T.val.symm i ∈ pool G T i := by sorry

theorem mem_fibre (G : SSYT s d) (T U : SYT s) (n : ℕ) :
    U ∈ fibre G T n ↔ Refines G U ∧ agree T U n := by sorry

theorem fibre_self (G : SSYT s d) (T : SYT s) (ht : Refines G T) (n : ℕ) :
    T ∈ fibre G T n := by sorry

theorem content_separates (G : SSYT s d) (T : SYT s) (ht : Refines G T)
    (i : Fin k) : Set.InjOn (fun c => (content c : ℝ)) (pool G T i : Set (Cell s)) := by sorry

theorem branch_sum (A : Finset (Cell s)) (ha : A.Nonempty)
    (hi : Set.InjOn (fun c => (content c : ℝ)) (A : Set (Cell s))) :
    ∑ c ∈ A, branch A c = 1 := by sorry

theorem pool_eq (G : SSYT s d) (T U : SYT s) (i : Fin k) (h : agree T U i.val) :
    pool G T i = pool G U i := by sorry

theorem prefix_eq (G : SSYT s d) (T U : SYT s) (n : ℕ) (h : agree T U n) :
    prefixProb G U n = prefixProb G T n := by sorry

theorem prefix_step (G : SSYT s d) (T : SYT s) (i : Fin k) :
    prefixProb G T (i.val + 1) = step G T i * prefixProb G T i.val := by sorry

def child (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s) : Finset (SYT s) :=
  (fibre G T i.val).filter fun U => U.val.symm i = c

theorem child_eq (G : SSYT s d) (T : SYT s) (i : Fin k) (c : Cell s)
    (V : SYT s) (hv : V ∈ child G T i c) :
    child G T i c = fibre G V (i.val + 1) := by sorry

/-- At a dead branch, minimize the location of the desired cell. The
preceding entry must block a swap, producing the zero Vandermonde factor. -/
theorem blocked_witness (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) (hc : c ∈ pool G T i) (hdead : child G T i c = ∅) :
    ∃ b ∈ (pool G T i).erase c, row b = row c ∧ col b < col c ∧
      (content c : ℝ) - content b = 1 := by sorry

theorem dead_branch (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) (hc : c ∈ pool G T i) (hdead : child G T i c = ∅) :
    branch (pool G T i) c = 0 := by sorry

theorem child_sum (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (ih : ∀ V, Refines G V →
      ∑ U ∈ fibre G V (i.val + 1), law G U = prefixProb G V (i.val + 1))
    (c : Cell s) (hc : c ∈ pool G T i) :
    ∑ U ∈ child G T i c, law G U = branch (pool G T i) c * prefixProb G T i.val := by sorry

theorem fibre_sum_step (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (ih : ∀ V, Refines G V →
      ∑ U ∈ fibre G V (i.val + 1), law G U = prefixProb G V (i.val + 1)) :
    ∑ U ∈ fibre G T i.val, law G U = prefixProb G T i.val := by sorry

theorem fibre_top (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    fibre G T k = {T} := by sorry

theorem prefix_mass (G : SSYT s d) (n : ℕ) (hn : n ≤ k) :
    ∀ T, Refines G T →
    ∑ U ∈ fibre G T n, law G U = prefixProb G T n := by sorry

theorem law_sum (G : SSYT s d) : ∑ T, law G T = 1 := by sorry

def tails (G : SSYT s d) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => i ≤ j ∧ letters G i = letters G j

def denominator (G : SSYT s d) : ℝ := ∏ i, ((tails G i).card : ℝ)

theorem denominator_pos (G : SSYT s d) : 0 < denominator G := by sorry

theorem pool_card (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    (pool G T i).card = (tails G i).card := by sorry

theorem step_positions (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    step G T i = ((tails G i).card : ℝ)⁻¹ *
      ∏ j : Fin k with i < j ∧ letters G i = letters G j, Strip.factor T (i,j) := by sorry

theorem step_pos (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < step G T i := by sorry

theorem law_product (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    law G T = Strip.mass G T / denominator G := by sorry

def exactCoeff (G : SSYT s d) (T : SYT s) : ℝ :=
  Strip.raw G T / Real.sqrt (denominator G)

theorem exactCoeff_sq (G : SSYT s d) (T : SYT s) : exactCoeff G T ^ 2 = law G T := by sorry

def explicitPositive (R : YoungSystem k) (G : SSYT s d) : Positive R G where
  coeff := exactCoeff G
  positive T ht := div_pos (Strip.raw_positive G T ht) (Real.sqrt_pos.mpr (denominator_pos G))
  support T ht := by rw [exactCoeff, Strip.raw_support G T ht, zero_div]
  norm_sq := by simp_rw [exactCoeff_sq, law_sum]
  fixed := by
    intro g hg T
    simp only [exactCoeff, ← mul_div_assoc, ← Finset.sum_div]
    rw [Stabilizer.promote R (letters G) (Tuple.monotone_sort _) (Strip.raw G)
      (Strip.raw_fixed G) g hg T]

theorem coefficient_sq {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T ^ 2 = law G T := by sorry

theorem coefficient_product {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) :
    v.coeff T = ∏ i, Real.sqrt (step G T i) := by sorry

/-- The true conditional amplitude is the square root of the ratio of
squared norms on two nested spans of standard tableaux. -/
def conditional {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (i : Fin k) : ℝ :=
  Real.sqrt ((∑ U ∈ fibre G T (i.val+1), v.coeff U ^ 2) /
    ∑ U ∈ fibre G T i.val, v.coeff U ^ 2)

theorem conditional_step {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    conditional v T i = Real.sqrt (step G T i) := by sorry

theorem chain_rule {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) :
    v.coeff T = ∏ i, conditional v T i := by sorry

/-- (B.3) with rows padded to the ambient shape size. -/
theorem conditional_amplitude {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    conditional v T i = Real.sqrt (StripRows.rowProb G T i) := by sorry

/-- Product over all equal-letter strips recovers the positive tableau vector. -/
theorem positive_amplitudes {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T =
    if Refines G T then ∏ i, Real.sqrt (StripRows.rowProb G T i) else 0 := by sorry

open FourierSchur.StripRows

def rowFibre (G : SSYT s d) (T : SYT s) (i r : Fin k) : Finset (SYT s) :=
  (fibre G T i.val).filter fun U => row (U.val.symm i) = r

theorem row_realization (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i r : Fin k)
    (hr : before T i r < after G i r) :
    (rowFibre G T i r).Nonempty := by sorry

theorem before_eq (T U : SYT s) (i : Fin k) (h : agree T U i.val) :
    before T i = before U i := by sorry

theorem rowFibre_eq (G : SSYT s d) (T : SYT s) (i r : Fin k)
    (V : SYT s) (hv : V ∈ rowFibre G T i r) :
    rowFibre G T i r = fibre G V (i.val+1) := by sorry

theorem fibre_eq (G : SSYT s d) (T U : SYT s) (n : ℕ) (h : agree T U n) :
    fibre G T n = fibre G U n := by sorry

def rowAmplitude {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (i r : Fin k) : ℝ :=
  Real.sqrt ((∑ U ∈ rowFibre G T i r, v.coeff U ^ 2) /
    ∑ U ∈ fibre G T i.val, v.coeff U ^ 2)

def formula (G : SSYT s d) (T : SYT s) (i r : Fin k) : ℝ :=
  let α := before T i
  let ν := after G i
  let m := (gt G ((letters G i).val + 1)).card - i.val
  let S := activeRows G i
  Real.sqrt ((∏ j ∈ S, ((ν j : ℝ) - j.val - α r + r.val)) /
    ((m : ℝ) * ∏ j ∈ S.erase r, ((α j : ℝ) - j.val - α r + r.val)))

/-- Equation (B.3), for every available row, using the squared norms
on the prefix and its row-conditioned subspace. -/
theorem conditional_row {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i r : Fin k) (hr : before T i r < after G i r) :
    rowAmplitude v T i r = formula G T i r := by sorry

theorem row_product {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) : v.coeff T =
    if Refines G T then ∏ i, formula G T i (row (T.val.symm i)) else 0 := by sorry

theorem prefix_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < ∑ U ∈ fibre G T i.val, v.coeff U ^ 2 := by sorry

theorem row_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    (T : SYT s) (ht : Refines G T) (i r : Fin k) (hr : before T i r < after G i r) :
    0 < rowAmplitude v T i r := by sorry

/-- Lemma B.5 in the phase convention of (2.6). The first component gives
the actual ratio of prefix norms for every available row, with a nonzero
conditioning event. The second multiplies over all equal-letter strips.
No representation, vector, normalization or branching data are inputs. -/
theorem lemma_B_5 (G : SSYT s d) :
    (∀ T, Refines G T → ∀ i : Fin k,
      (0 < ∑ U ∈ fibre G T i.val, ((Canonical.vectors s G).coeff U)^2) ∧
      ∀ r, before T i r < after G i r →
        0 < rowAmplitude (Canonical.vectors s G) T i r ∧
        rowAmplitude (Canonical.vectors s G) T i r = formula G T i r) ∧
    ∀ T, (Canonical.vectors s G).coeff T =
      if Refines G T then
        ∏ a : Fin d, ∏ i : Fin k with letters G i = a, formula G T i (row (T.val.symm i))
      else 0 := by sorry

end FourierSchur.StripLaw

end
end

-- Hecke Presentation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simple modules, canonical basis, and continuous dependence in reduced-word
coordinates of the algebra itself, as well as in arbitrary matrix actions. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePresentation
open Matrix Tableaux HeckeForm HeckeUnits
open Orthogonality.TypeA
variable {k : ℕ}
abbrev Pos := Set.Ioi (0 : ℝ)

def reduced (k : ℕ) (t : Pos) : Module.Basis (Perm k) ℂ (Blocks k) :=
  HeckeReduction.reducedBasis (relations t.property k) (generated t.property k) (dimension k)

theorem reduced_apply (t : Pos) (g : Perm k) :
    reduced k t g = eval (family t.val k) (HeckeReduction.word g) := by sorry

theorem reduced_any (t : Pos) {w : List ℕ} (h : HeckeReduction.Reduced k 0 w) :
    eval (family t.val k) w = reduced k t (eval (adjacent k) w) := by sorry

theorem eval_cont (w : List ℕ) (s : Shape k) (U T : SYT s) :
    Continuous (fun t : Pos => eval (family t.val k) w s U T) := by sorry

theorem matrix_cont (b : Module.Basis (Perm k) ℂ (Blocks k)) :
    Continuous (fun t : Pos => b.toMatrix (reduced k t)) := by sorry

theorem matrix_inverse_cont (b : Module.Basis (Perm k) ℂ (Blocks k)) :
    Continuous (fun t : Pos => (reduced k t).toMatrix b) := by sorry

theorem coordinates_cont (A : Blocks k) (g : Perm k) :
    Continuous (fun t : Pos => (reduced k t).repr A g) := by sorry

theorem matrix_units_cont {s : Shape k} (U T : SYT s) (g : Perm k) :
    Continuous (fun t : Pos => (reduced k t).repr (unitBlock U T) g) := by sorry

open HeckeClassification (coordinate HasType)

def identityModel (k : ℕ) : Blocks k ≃+* Blocks k := RingEquiv.refl _

theorem simple (s : Shape k) :
    letI := coordinate SYT (identityModel k) s
    IsSimpleModule (Blocks k) (SYT s → ℂ) := by sorry

theorem inequivalent (s r : Shape k) (hne : s ≠ r) :
    letI := coordinate SYT (identityModel k) r
    ¬ HasType SYT (identityModel k) (SYT r → ℂ) s := by sorry

theorem classification (V : Type) [AddCommGroup V] [Module (Blocks k) V]
    [IsSimpleModule (Blocks k) V] : ∃! s, HasType SYT (identityModel k) V s := by sorry

theorem coordinate_action {s : Shape k} {i j : Fin k} (h : i.val + 1 = j.val)
    (t : Pos) (T U : SYT s) :
    letI := coordinate SYT (identityModel k) s
    (family t.val k i.val • (Pi.single T 1 : SYT s → ℂ)) U =
      (if U = T then (Hecke.p t.val (axial T i j) : ℂ) else 0) +
      if U.val = T.val.trans (Equiv.swap i j) then (Hecke.offDiag t.val (axial T i j) : ℂ) else 0 := by sorry

theorem orthonormal {s : Shape k} (U T : SYT s) :
    (∑ X, star ((Pi.single U 1 : SYT s → ℂ) X) * (Pi.single T 1 : SYT s → ℂ) X) =
      if U = T then 1 else 0 := by sorry

theorem coordinates_span {s : Shape k} (v : SYT s → ℂ) :
    (∑ T, v T • (Pi.single T 1 : SYT s → ℂ)) = v := by sorry

/-- Lemma D.1. The relations and the universal mapping property present
the algebra over ℂ. The last clause measures continuity in the reduced
word basis with one coordinate for each permutation. -/
theorem lemma_D_1 (k : ℕ) (t : Pos) :
    HeckeReduction.Relations k ((t.val-t.val⁻¹:ℝ):ℂ) (family t.val k) ∧
    (∀ (B : Type) [Ring B] [Algebra ℂ B] (u : ℕ → B),
      HeckeReduction.Relations k ((t.val-t.val⁻¹:ℝ):ℂ) u →
        ∃! f : Blocks k →ₐ[ℂ] B, ∀ i, f (family t.val k i) = u i) ∧
    (∀ w, HeckeReduction.Reduced k 0 w →
      eval (family t.val k) w = reduced k t (eval (adjacent k) w)) ∧
    (∀ s : Shape k, letI := coordinate SYT (identityModel k) s
      IsSimpleModule (Blocks k) (SYT s → ℂ)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module (Blocks k) V] [IsSimpleModule (Blocks k) V],
      ∃! s, HasType SYT (identityModel k) V s) ∧
    (∀ (s : Shape k) (T U : SYT s) (i j : Fin k), i.val + 1 = j.val →
      letI := coordinate SYT (identityModel k) s
      (family t.val k i.val • (Pi.single T 1 : SYT s → ℂ)) U =
        (if U = T then (Hecke.p t.val (axial T i j) : ℂ) else 0) +
        if U.val = T.val.trans (Equiv.swap i j) then (Hecke.offDiag t.val (axial T i j) : ℂ) else 0) ∧
    (∀ (s : Shape k) (U T : SYT s),
      (∑ X, star ((Pi.single U 1 : SYT s → ℂ) X) * (Pi.single T 1 : SYT s → ℂ) X) =
        if U = T then 1 else 0) ∧
    (∀ (s : Shape k) (U T : SYT s) (g : Perm k),
      Continuous (fun z : Pos => (reduced k z).repr (unitBlock U T) g)) := by sorry

end FourierSchur.HeckePresentation

end
end

-- SK Decompose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.6. Balanced special-unitary decomposition near the identity

The construction uses exactly 2^n−1 two-coordinate corrections.
For zero wires the list is empty and the determinant forces identity.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

theorem decompose_exact_count (U : UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ δ^2) :
    ∃ l : List (UnitaryOn n × UnitaryOn n),
      l.length = 2^n-1 ∧ (∀ p ∈ l, Good δ p) ∧
      ∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) := by sorry

theorem decompose (U : UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ δ^2) :
    ∃ l : List (UnitaryOn n × UnitaryOn n), l.length ≤ 2^n ∧
      (∀ p ∈ l, LinearMap.det p.1.toLinearEquiv.toLinearMap = 1 ∧
        LinearMap.det p.2.toLinearEquiv.toLinearMap = 1 ∧
        (∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4*δ) ∧
        (∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4*δ)) ∧
      (∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (2:ℝ)^n * 100 * δ^3) := by sorry

end FourierSchur.SKDecompose

end
end

-- Flag Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact arithmetic means in the clean block. A Fourier preparation
produces equal amplitudes on all binary inputs. Its adjoint takes the
mean of the phases, including all their signs. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlagFourier
open Model NandCompiler Control UniformDigitCoin
open BinaryQFT (transform transform_cost transform_entry inverse_entry sum_at)
open scoped Classical

variable {n k u : ℕ}

abbrev width (n k u : ℕ) := n+k+1+u

def state (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :=
  join (join (join x j) f) v

def zeroState (x : Bits n) (k u : ℕ) := state x (zeros k) (zeros 1) (zeros u)

def loc (n k : ℕ) : Layout (n+k) k n := (Equiv.sumComm (Fin k) (Fin n)).trans (flat n k)

def lift (n u : ℕ) (c : Circuit k) : Circuit (width n k u) :=
  place (flat _ u) (place (flat _ 1) (place (loc n k) c))

theorem lift_length (n u : ℕ) (c : Circuit k) : (lift n u c).length = c.length := by sorry

theorem lift_at (c : Circuit k) (ψ : Space (width n k u))
    (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :
    run (lift n u c) ψ (state x j f v) =
      ∑ q : Bits k, Generation.entry k (run c) j q * ψ (state x q f v) := by sorry

theorem lift_entry (c : Circuit k) (x y : Bits n) (p j : Bits k) (f g : Bits 1)
    (v r : Bits u) :
    run (lift n u c) (ket (state x p f v)) (state y j g r) =
      if y = x ∧ g = f ∧ r = v then Generation.entry k (run c) j p else 0 := by sorry

theorem number_zero (k : ℕ) : BinaryQFT.number (zeros k) = 0 := by sorry

def coeff (k : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)^k)⁻¹

theorem transform_zero (j : Bits k) :
    Generation.entry k (run (transform k)) j (zeros k) = coeff k := by sorry

theorem inverse_zero (j : Bits k) :
    Generation.entry k (run (dagger (transform k))) (zeros k) j = coeff k := by sorry

theorem coeff_sq (k : ℕ) : coeff k * coeff k = ((2:ℂ)^k)⁻¹ := by sorry

theorem spread (x : Bits n) (k u : ℕ) :
    run (lift n u (transform k)) (ket (zeroState x k u)) =
      ∑ q : Bits k, coeff k • ket (state x q (zeros 1) (zeros u)) := by sorry

def sandwich (c : Circuit (width n k u)) : Circuit (width n k u) :=
  lift n u (transform k) ++ c ++ lift n u (dagger (transform k))

theorem cost (c : Circuit (width n k u)) :
    (sandwich (n := n) (k := k) (u := u) c).length ≤ 2*(k^2+k)+c.length := by sorry

theorem mean (x : Bits n) (a : Bits k → ℂ) (c : Circuit (width n k u))
    (h : ∀ j, run c (ket (state x j (zeros 1) (zeros u))) =
      a j • ket (state x j (zeros 1) (zeros u))) (y : Bits n) (j : Bits k)
    (f : Bits 1) (v : Bits u) :
    let d := sandwich (n := n) (k := k) (u := u) c
    let out := run d (ket (zeroState x k u)) (state y j f v)
    (y ≠ x → out = 0) ∧
      (y = x → j = zeros k → f = zeros 1 → v = zeros u → out = (∑ q, a q) / (2:ℂ)^k) := by sorry

theorem join_at {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin (a+b)) :
    join x y i = if h : i.val < a then x ⟨i.val,h⟩ else y ⟨i.val-a,by omega⟩ := by sorry

def castCircuit {a b : ℕ} (h : a = b) (c : Circuit a) : Circuit b := h ▸ c

theorem cast_length {a b : ℕ} (h : a = b) (c : Circuit a) :
    (castCircuit h c).length = c.length := by sorry

def agrees {a b : ℕ} (x : Bits a) (y : Bits b) : Prop :=
  ∀ (i : Fin a) (j : Fin b), i.val = j.val → x i = y j

theorem transport {a b : ℕ} (h : a = b) (c : Circuit a) {x y : Bits a} {s t : Bits b}
    (hx : agrees x s) (hy : agrees y t) :
    run (castCircuit h c) (ket s) t = run c (ket x) y := by sorry

theorem regroup (x : Bits n) (j : Bits k) (f : Bits 1) (v : Bits u) :
    agrees (state x j f v) (join x (join (join j f) v)) := by sorry

theorem join_zero (a b : ℕ) : join (zeros a) (zeros b) = zeros (a+b) := by sorry

theorem regroup_zero (x : Bits n) (k u : ℕ) :
    agrees (zeroState x k u) (join x (zeros (k+1+u))) := by sorry

theorem project (x : Bits n) (a : Bits k → ℂ) (c : Circuit (width n k u))
    (h : ∀ j, run c (ket (state x j (zeros 1) (zeros u))) =
      a j • ket (state x j (zeros 1) (zeros u))) (y : Bits n) (t : Bits (k+1+u)) :
    let d := castCircuit (by unfold width; omega : width n k u = n+(k+1+u))
      (sandwich (n := n) (k := k) (u := u) c)
    let out := run d (ket (join x (zeros (k+1+u)))) (join y t)
    (y ≠ x → out = 0) ∧ (y = x → t = zeros (k+1+u) → out = (∑ q, a q) / (2:ℂ)^k) := by sorry

end FourierSchur.FlagFourier

end
end

-- MPS Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Grids, binary coordinates and physical sign conventions -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MPSCoordinates
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCore
open FourierSchur.ExactThree (ket ket_inner zeroBits)
open FourierSchur.BinaryQFT (number number_lt label)
open FourierSchur.Toffoli (flipAt)

variable {p q : ℕ}

def index (p : ℕ) : Bits p ≃ Fin (2^p) :=
  Equiv.ofBijective (fun x => ⟨number x,number_lt x⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => BinaryQFT.number_injective p (congrArg Fin.val h), by simp [Bits]⟩)

theorem number_sum (x : Bits p) : number x = ∑ i : Fin p, 2^i.val * (x i).toNat := by sorry

theorem number_pair (x : Bits p) (y : Bits q) :
    number (pack (flat p q) y x) = number x + 2^p * number y := by sorry

def flatten (p : ℕ) (f : ℕ → ℕ → ℂ) (j : ℕ) : ℂ :=
  f (j % (2^p)) (j / (2^p))

def line (p : ℕ) (f : ℕ → ℂ) : Space p := cell f p 0

def plane (p : ℕ) (f : ℕ → ℕ → ℂ) : Space (p+p) := cell (flatten p f) (p+p) 0

theorem line_at (x : Bits p) (f : ℕ → ℂ) : line p f x = f (number x) := by sorry

theorem plane_at (x y : Bits p) (f : ℕ → ℕ → ℂ) :
    plane p f (pack (flat p p) y x) = f (number x) (number y) := by sorry

def pairIndex (p : ℕ) : Bits (p+p) ≃ Fin (2^p) × Fin (2^p) :=
  (splitBits (flat p p)).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (index p) (index p))))

theorem pairIndex_at (x y : Bits p) :
    pairIndex p (pack (flat p p) y x) = (index p x, index p y) := by sorry

theorem line_norm_sq (p : ℕ) (f : ℕ → ℂ) :
    ‖line p f‖^2 = ∑ i : Fin (2^p), ‖f i‖^2 := by sorry

theorem plane_norm_sq (p : ℕ) (f : ℕ → ℕ → ℂ) :
    ‖plane p f‖^2 = ∑ ij : Fin (2^p) × Fin (2^p), ‖f ij.1 ij.2‖^2 := by sorry

theorem line_dist_sq (p : ℕ) (f g : ℕ → ℂ) :
    ‖line p f - line p g‖^2 = ∑ i : Fin (2^p), ‖f i - g i‖^2 := by sorry

theorem plane_dist_sq (p : ℕ) (f g : ℕ → ℕ → ℂ) :
    ‖plane p f - plane p g‖^2 =
      ∑ ij : Fin (2^p) × Fin (2^p), ‖f ij.1 ij.2 - g ij.1 ij.2‖^2 := by sorry

/-- Changing the origin by half a period is exactly one NOT gate. -/
theorem negate_bit (i : Fin p) :
    ∃ c : Circuit p, c.length ≤ 1 ∧ ∀ (ψ : Space p) (x : Bits p),
      run c ψ x = ψ (flipAt i x) := by sorry

theorem signed_index (x : Bits (p+1)) :
    (number (flipAt (Fin.last p) x) : ℤ) - ((2^(p+1) / 2 : ℕ) : ℤ) =
      Grid.signed (label (p+1) x) := by sorry

/-- This converts the unsigned ascending order of a truncated sample array
to the signed-residue convention of the Fourier transform. -/
theorem signed_line (p : ℕ) (f : ℤ → ℂ) :
    ∃ c : Circuit (p+1), c.length ≤ 1 ∧
      run c (line (p+1) (fun i => f ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))) =
        BinaryQFT.encode (p+1) (fun j => f (Grid.signed j)) := by sorry

/-- Only two NOT gates are needed on a square grid. -/
theorem signed_plane (p : ℕ) (f : ℤ → ℤ → ℂ) :
    ∃ c : Circuit (p+1+(p+1)), c.length ≤ 2 ∧ ∀ x y : Bits (p+1),
      run c (plane (p+1) (fun i j => f ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ))
        ((j:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))) (pack (flat (p+1) (p+1)) y x) =
        f (Grid.signed (label (p+1) x)) (Grid.signed (label (p+1) y)) := by sorry

end FourierSchur.MPSCoordinates

end
end

-- Duhamel Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.4. Formal pulse accuracy to vector error
Constants and the threshold on L are explicit. The radius at which
the logarithmic estimate is taken may be decreased from the radius at
which formal accuracy is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelEndpoint

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelDynkin FourierSchur.DuhamelEvaluation
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelTransfer
open FourierSchur.DuhamelPower FourierSchur.DuhamelQuartic Finset PowerSeries

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L N : ℕ} {s τ W M K ρ r Z A : ℝ}

theorem weight_mono (L : ℕ) (f : Series ι) (hr : 0 ≤ r) (hle : r ≤ ρ) :
    weight L r f ≤ weight L ρ f := by sorry

theorem discrepancy_bound (hρ : 0 < ρ) (w : Word ι) (U DU : Series ι)
    (hc : constantCoeff U = 1) (hu : weight L ρ (1-U) ≤ 1/2)
    (hd : ∀ n, coeff n (DU * U) = n • coeff n U)
    (he : weight L ρ (series w - U) ≤ 1/4) :
    discrepancy L ρ w (fun n => coeff (n+1) DU) ≤
      20 * L * weight L ρ (series w - U) := by sorry

theorem formal_transfer (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (U DU : Series ι) (hu₀ : constantCoeff U = 1)
    (hu : weight L ρ (1-U) ≤ 1/2)
    (hd : ∀ n, coeff n (DU * U) = n • coeff n U)
    (he : weight L ρ (series w - U) ≤ 1/4)
    (hmass : weight L ρ (series w - U) ≤ r^L)
    (y z : ℝ → E) (B : ℕ → End E)
    (hp : ∀ n < L, Realizes X (n+1) (coeff (n+1) DU) (B n))
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y ((∑ n ∈ range L, u^n • B n (y u)) + z u) u)
    (hb : ∀ u, |u| ≤ |s| → ‖z u‖ ≤ W*K*(|s| * K)^L)
    (h : ∀ u, |u| ≤ |s| → Moment F L N τ W M u (y u)) :
    ‖evolve F w s (y 0) - y s‖ ≤ Real.exp (-A*L) := by sorry

theorem radial_realizes (P : LieForm ι 4) (X : ι → End E) (n : ℕ) :
    Realizes X (n+1) (coeff (n+1) (radialY (P.value letter))) (term (P.value X) n) := by sorry

/-- The constant degree-four branch. The ideal path is parameterized
by physical time, and the amplitude enters as its fourth power. -/
theorem quartic_transfer (hL : 4 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (P : LieForm ι 4) (hb : 4 * ρ^4 * mass (P.value letter) ≤ 1/3)
    (he : weight L ρ (series w - ideal (P.value letter)) ≤ 1/4)
    (hmass : weight L ρ (series w - ideal (P.value letter)) ≤ r^L)
    (y : ℝ → E)
    (hy : ∀ t, HasDerivAt y (P.value X (y t)) t)
    (h : ∀ u, |u| ≤ |s| → Moment F L N τ W M u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DuhamelEndpoint

end
end

-- Duhamel Tangent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matching tangent vectors for actual and formal evolution -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelTangent

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet FourierSchur.DuhamelPower
open FourierSchur.DuhamelSeries FourierSchur.DuhamelRemainder FourierSchur.FreeWords Finset PowerSeries
open Filter Topology

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R]

def scaled (a : ℝ) (w : Word ι) : Word ι := w.map fun p => (p.1,p.2*a)

theorem cost_scaled (a : ℝ) (w : Word ι) : charge id (scaled a w) = charge id w * |a| := by sorry

theorem series_append (w v : Word ι) : series (w++v) = series v * series w := by sorry

def linear {S : Type*} [Ring S] [Algebra ℂ S] (Y : ι → S) : Word ι → S
  | [] => 0
  | (i,b)::w => linear Y w + (b:ℂ) • Y i

variable {Y : ι → End E} (F : Flow Y)

theorem evolve_append (w v : Word ι) (s : ℝ) :
    evolve F (w++v) s = evolve F v s * evolve F w s := by sorry

theorem evolve_scaled (a s : ℝ) (w : Word ι) :
    evolve F (scaled a w) s = evolve F w (s*a) := by sorry

theorem physical_deriv (w : Word ι) (v : E) :
    HasDerivAt (fun a => evolve F w a v) (linear Y w v) 0 := by sorry

variable {L : ℕ} {ρ : ℝ} (T : Series ι →ₐ[ℂ] R)

theorem projected (u v : Series ι) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (h : ∀ n ≤ L, coeff n u = coeff n v) : T u = T v := by sorry

theorem project_pulse (hT : ∀ f, ‖T f‖ = weight L ρ f) (i : ι) (b : ℝ) :
    T (pulseSeries i b) = ∑ n ∈ range (L+1),
      factor b n • T (C (letter i ^ n) * X^n) := by sorry

theorem factor_slope (b : ℝ) (n : ℕ) :
    HasDerivAt (fun a => factor (b*a) n) (if n = 1 then b else 0) 0 := by sorry

theorem pulse_tangent (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (i : ι) (b : ℝ) :
    HasDerivAt (fun a => T (pulseSeries i (b*a))) (b • T (C (letter i) * X)) 0 := by sorry

theorem pulse_zero (i : ι) : pulseSeries i 0 = 1 := by sorry

theorem scale_zero (w : Word ι) : series (scaled 0 w) = 1 := by sorry

def generator (i : ι) : Series ι := C (letter i) * X

theorem formal_deriv (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) :
    HasDerivAt (fun a => T (series (scaled a w))) (T (linear generator w)) 0 := by sorry

end FourierSchur.DuhamelTangent

end
end
