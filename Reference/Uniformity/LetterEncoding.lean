import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Interactions.PhaseLogCalls
import Reference.SchurTransform.TrimmingCircuit
import Reference.CircuitPrimitives.CapacityInput
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.WidthSubset
import Reference.Fourier.CosetCircuits
import Reference.Uniformity.GeneratedCircuits
import Reference.CircuitPrimitives.DyadicFlag
import Reference.CircuitPrimitives.ElementarySeries
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RepresentationTheory.BottomSwap
import Reference.Hecke.SuccessiveMeasurements
import Reference.Interactions.CommutatorIdentity
import Reference.Fourier.RestrictedTransform
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.CircuitPrimitives.CountPhase
import Reference.Uniformity.ReversibleEvaluation
import Reference.Interactions.ApproximateDesigns
import Reference.ExteriorPowers.MomentEstimates

-- TM Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite lookup and dispatch on the typed TM2 interface in A.6.
The alphabet and register size are fixed. Every branch is computed by
a finite machine and the selector is tested only against fixed tapes. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.TMLetter
open Computability Model.Generation Library EffectiveLibraryBits EffectiveLibraryLoop
open EffectiveLibraryTime

variable {G : Alphabet} {n : ℕ}
variable {α β ι : Type} [Data α] [Data β]

instance : Data (Letter G n) := ⟨fun a => unary (index a)⟩

theorem code_eq (a : Letter G n) : code a = unary (index a) := by sorry

theorem size_eq (a : Letter G n) : size a = index a := by sorry

theorem size_lt (a : Letter G n) : size a < Nat.card (Letter G n) := by sorry

def bound (G : Alphabet) : ℕ := ∑ i : Fin 4, Nat.card (Letter G i.val)

theorem size_bound (hn : n ≤ 3) (a : Letter G n) : size a ≤ bound G := by sorry

theorem code_injective (G : Alphabet) (n : ℕ) :
    Function.Injective (code : Letter G n → Tape) := by sorry

theorem fast_test {ι : Type} [Data ι] [DecidableEq ι]
    (hc : Function.Injective (code : ι → Tape)) (a : ι) :
    Fast (fun x : ι => decide (x = a)) := by sorry

theorem fast_vacuous [IsEmpty α] (f : α → β) : Fast f := by sorry

theorem finite_elim [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    {s : α → ι} (hs : Fast s) (f : ι → α → β) (hf : ∀ i, Fast (f i)) :
    Fast (fun x => f (s x) x) := by sorry

theorem finite_dispatch [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    (f : ι × α → β) (hf : ∀ i, Fast (fun x => f (i,x))) : Fast f := by sorry

theorem finite_map [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    (f : ι → β) : Fast f := by sorry

theorem dispatch (f : Letter G n × α → β) (hf : ∀ a, Fast (fun x => f (a,x))) : Fast f := by sorry

theorem fast_map (f : Letter G n → β) : Fast f := by sorry

theorem fast_dagger (hc : Closed G) (n : ℕ) : Fast (dagger (n := n) hc) := by sorry

/-- The same unary convention for another fixed finite alphabet. -/
structure Unary (ι : Type) where
  val : ι

instance [Finite ι] : Finite (Unary ι) :=
  Finite.of_injective Unary.val (by rintro ⟨a⟩ ⟨b⟩ e; exact congrArg Unary.mk e)

instance [Finite ι] : Data (Unary ι) :=
  ⟨fun a => unary ((Finite.equivFin ι) a.val).val⟩

theorem unary_size [Finite ι] (a : Unary ι) : size a < Nat.card ι := by sorry

theorem unary_injective (ι : Type) [Finite ι] : Function.Injective (code : Unary ι → Tape) := by sorry

theorem fast_unary_map {κ : Type} [Finite ι] [Finite κ] (f : ι → κ) :
    Fast (fun x : Unary ι => Unary.mk (f x.val)) := by sorry

end FourierSchur.TMLetter

end
end

-- TM List Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Polynomial-time tagged lists on the TM2 tape

Each record uses the escaped first field of the product encoding.
A comma ends the record. The empty list and the singleton containing
the empty tape therefore have distinct encodings.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryBits

variable {α β : Type}

structure Rows (α : Type) where
  vals : List α

def store (e : α → Tape) (xs : List α) : Tape := xs.flatMap (fun a => pack (e a) [])

def seq (xs : List Tape) : Tape := store id xs

instance [Data α] : Data (Rows α) := ⟨fun r => store code r.vals⟩

theorem store_cons (e : α → Tape) (a : α) (xs : List α) :
    store e (a :: xs) = pack (e a) (store e xs) := by sorry

theorem store_append (e : α → Tape) (xs ys : List α) :
    store e (xs ++ ys) = store e xs ++ store e ys := by sorry

theorem fast_append [Data α] :
    Fast (fun z : Rows α × Rows α => Rows.mk (z.1.vals ++ z.2.vals)) := by sorry

end FourierSchur.TMList

end
end

-- TM Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Fixed-size dyadic matrices on a TM2 tape

The matrix body is exactly the signed-numerator part of a gate record.
Each signed integer is terminated by a comma. Matrix dimensions are
fixed by the type and are absent from the tape. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMMatrix
open Computability Model Model.Generation
open EffectiveLibraryTime EffectiveLibraryScan EffectiveLibraryBits

variable {α : Type} [Data α] {n : ℕ}

def row (l : List (Bits n)) (a : Bits n → ℤ × ℤ) : Tape :=
  l.flatMap (fun j => signed (a j).1 ++ signed (a j).2)

def body (l : List (Bits n)) (A : Numerators n) : Tape :=
  l.flatMap (fun i => row (bitOrder n) (A i))

instance : Data (Numerators n) := ⟨body (bitOrder n)⟩

theorem code_eq (A : Numerators n) :
    code A = (bitOrder n).flatMap (fun i => (bitOrder n).flatMap
      (fun j => signed (A i j).1 ++ signed (A i j).2)) := by sorry

theorem entries_eq (A : Numerators n) :
    EffectiveLibraryOutput.entries A = code A ++ [Γ'.ket] := by sorry

theorem record_eq (g : Gate n) (A : Numerators g.active) :
    record g A = EffectiveLibraryOutput.heading g ++ code A ++ [Γ'.ket] := by sorry

/-- Before the first delimiter extract the current integer's bits.
The complementary mode copies everything following this delimiter,
including all subsequent commas. -/
def fieldReader (after : Bool) : Reader Bool where
  initial := false
  next b s := b || decide (s = Γ'.comma)
  emit b s := if after then (if b then [s] else [])
    else (if b || decide (s = Γ'.comma) then [] else [s])
  finish _ := []

theorem field_rest (b : Bool) (s : Tape) :
    scan (fieldReader b) true s = if b then s else [] := by sorry

theorem field_bits (b : Bool) (l : List Bool) (s : Tape) :
    scan (fieldReader b) false (l.map Γ'.bit ++ Γ'.comma :: s) =
      if b then s else l.map Γ'.bit := by sorry

theorem read_signed (b : Bool) (z : ℤ) (s : Tape) :
    read (fieldReader b) (signed z ++ s) = if b then s else code z := by sorry

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape}

theorem signed_iff (z : ι → ℤ) (s : ι → Tape) :
    Writes w x (fun a => signed (z a) ++ s a) ↔
      Writes w x (fun a => code (z a)) ∧ Writes w x s := by sorry

def Components (w : ι → ℕ) (x : ι → Tape) (p : ι → ℤ × ℤ) : Prop :=
  Writes w x (fun a => code (p a).1) ∧ Writes w x (fun a => code (p a).2)

theorem row_iff (l : List (Bits n)) (f : ι → Bits n → ℤ × ℤ) (s : ι → Tape) :
    Writes w x (fun a => row l (f a) ++ s a) ↔
      (∀ j ∈ l, Components w x (fun a => f a j)) ∧ Writes w x s := by sorry

theorem body_iff (l : List (Bits n)) (f : ι → Numerators n) (s : ι → Tape) :
    Writes w x (fun a => body l (f a) ++ s a) ↔
      (∀ i ∈ l, ∀ j, Components w x (fun a => f a i j)) ∧ Writes w x s := by sorry

theorem fields_iff (f : ι → Numerators n) (s : ι → Tape) :
    Writes w x (fun a => code (f a) ++ s a) ↔
      (∀ i j, Components w x (fun a => f a i j)) ∧ Writes w x s := by sorry

theorem writes_iff (f : ι → Numerators n) :
    Writes w x (fun a => code (f a)) ↔ ∀ i j, Components w x (fun a => f a i j) := by sorry

theorem entries_iff {u : ι → Numerators n} :
    Writes w x (fun i => EffectiveLibraryOutput.entries (u i)) ↔
      Writes w x (fun i => code (u i)) := by sorry

theorem fast_iff (f : α → Numerators n) :
    Fast f ↔ ∀ i j, Fast (fun a => f a i j) := by sorry

theorem coordinate (f : α → Numerators n) (hf : Fast f) (i j : Bits n) :
    Fast (fun a => f a i j) := by sorry

theorem assemble (f : α → Numerators n)
    (h : ∀ i j, Fast (fun a => f a i j)) : Fast f := by sorry

theorem pos_length (m : PosNum) (b : ℕ) (h : (m:ℕ) < 2^b) :
    (encodePosNum m).length ≤ b := by sorry

theorem nat_length {m b : ℕ} (h : m < 2^b) : (encodeNat m).length ≤ b := by sorry

theorem signed_length {z : ℤ} {b : ℕ} (hz : z.natAbs < 2^b) :
    (signed z).length ≤ b+2 := by sorry

theorem order_length (n : ℕ) : (bitOrder n).length = 2^n := by sorry

theorem flat_length {β : Type} (l : List β) (g : β → Tape) (c : ℕ)
    (h : ∀ a, (g a).length ≤ c) : (l.flatMap g).length ≤ l.length*c := by sorry

theorem size_le (A : Numerators n) {b : ℕ}
    (h : ∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) :
    size A ≤ (2^n)^2 * (2*(b+2)) := by sorry

end FourierSchur.TMMatrix

end
end

-- TM Multiply Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Arithmetic shifts on the binary Turing-machine representation

The list argument is a unary shift count. All numbers are little-endian.
The loops below bound tape use at *each* step by a linear polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.TMMultiplyShift
open Computability Model.Generation EffectiveLibraryBits
open FlipTM (value)
open Polynomial

theorem tail_size (s : Digits) (k : ℕ) :
    (List.tail^[k] s).length ≤ s.length := by sorry

theorem tail_value (s : Digits) (k : ℕ) :
    value (List.tail^[k] s) = value s >>> k := by sorry

theorem fast_cut : Fast (fun z : Digits × Digits => List.tail^[z.1.length] z.2) := by sorry

theorem unsigned : Fast (fun z : Digits × ℕ => z.2 >>> z.1.length) := by sorry

theorem zeros_size (k : ℕ) :
    ((List.cons false)^[k] [true]).length = k+1 := by sorry

theorem zeros_value (k : ℕ) :
    value ((List.cons false)^[k] [true]) = 2^k := by sorry

theorem power_nat : Fast (fun z : Digits => (2:ℕ)^z.length) := by sorry

end FourierSchur.TMMultiplyShift

end
end

-- TM Read Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.6, querying a printed library gate

The input is an arbitrary Boolean string. Only its length is used as the
precision. A unary pass and binary counter form the canonical request.
The finite-state postprocessor removes the fixed record header.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMReadTape
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryFrame
open EffectiveLibraryTime EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryBits EffectiveLibraryOutput Polynomial

theorem mask (a : List Bool) :
    (code a).map (fun _ => Γ'.bit false) = unary a.length := by sorry

theorem unary_count : Writes size code (fun a : List Bool => unary a.length) := by sorry

theorem binary_request : Writes size code (fun a : List Bool => request a.length) := by sorry

variable {k : ℕ} {hk : k=1 ∨ k=2} {U : UnitaryOn k} {Y : ℕ → Numerators k}

theorem fast_record (h : SKAccess.Printed hk U Y) :
    Writes size code (fun a : List Bool => unsigned k ++ record (canonical hk U) (Y a.length)) := by sorry

theorem fast_entries (h : SKAccess.Printed hk U Y) :
    Writes size code (fun a : List Bool => entries (Y a.length)) := by sorry

end FourierSchur.TMReadTape

end
end

-- Holomorphic Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Explicit forward and inverse schedules with the F.4 hypotheses discharged

The numerical constant in the analytic bound is absorbed by replacing C
with 3000 + C.  Each promised physical query is compared directly to the
real-axis connection product.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.HolomorphicClean

open Set Matrix
open FourierSchur.HolomorphicProduct FourierSchur.HolomorphicPhase
open FourierSchur.HeckeTensor FourierSchur.PhaseLogHecke
open FourierSchur.PhaseLogCalls FourierSchur.PhaseLogClean FourierSchur.PhaseLogInverse
open FourierSchur.Transport (Ω)

variable {k d : ℕ} {T : Realization k d} {P : Connections k d}
variable {A C L K h : ℝ} {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
variable [DecidableEq κ]

theorem local_change {S U : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ}
    {V : Query → Matrix κ κ ℂ} {δ : ℝ} {l : List Query} {X : Matrix ι α ℂ}
    (he : ∀ t ∈ Icc h 0, S t = U t) (hi : Inside h l) (hp : Local S J V δ l X) :
    Local U J V δ l X := by sorry

theorem matrix_data (hc : 0 ≤ C) (hk : 2 ≤ K) (hl : (P.length:ℝ) ≤ K)
    (hf : ∀ F ∈ P, Factor K F) :
    ∃ S : ℂ → Matrix (Register k d) (Register k d) ℂ, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp ((3000+C)*K^3)) ∧
      (∀ t ∈ Icc (-1:ℝ) 0, matrix P t = S t) ∧
      (∀ t ∈ Icc (-1:ℝ) 0, (S t)ᴴ * S t = 1) ∧ S 0 = 1 := by sorry

theorem basis {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0) (hn : (P.length:ℝ) ≤ K) (hf : ∀ F ∈ P, Factor K F)
    (hg : Carries T P) (hj : Jᴴ * J = 1)
    (hp : Local (matrix P) J V (Real.exp (-(A+countFactor A (3000+C) 3+3)*L))
      (schedule A (3000+C) 3 L h) (atParameter T 0)) :
    let l := schedule A (3000+C) 3 L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.HolomorphicClean

end
end

-- Init Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Logical indices and physical image lists for all retained lengths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InitLayout
open Tableaux

variable {M d : ℕ}

abbrev Index (M : ℕ) := Σ i : Fin (M+1), Perm i.val
abbrev Input (M : ℕ) := {x : Index M → ℂ // ‖WithLp.toLp 2 x‖ = 1}
abbrev Data (M : ℕ) := Fin (M+1) × CosetRoute.V M

def data (z : Index M) : Fin (M+1) × CosetRoute.V M :=
  (z.1,CosetCode.images (CosetPad.perm (Nat.le_of_lt_succ z.1.isLt) z.2))

theorem data_injective (M : ℕ) : Function.Injective (@data M) := by sorry

end FourierSchur.InitLayout

end
end

-- Init Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. The diagonal overlap with the permutation encoder in Appendix D.4 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitOverlap
open Tableaux HeckeEncoding HeckeFactor HeckePermutation Matrix InitSlots InitFlag

variable {k d : ℕ}

def factor (d : ℕ) (a : Shape k) : ℝ :=
  Real.sqrt (((d.choose k:ℝ) * Fintype.card (SYT a) / Fintype.card (SSYT a d)) *
    ((d.choose k:ℝ) * k.factorial / (d:ℝ)^k))

theorem scalar (b m f y z : ℝ) (hb : 0 ≤ b) (hm : 0 < m)
    (hf : 0 ≤ f) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (m*b) * ((Real.sqrt y)⁻¹ * ((Real.sqrt z)⁻¹ * Real.sqrt (f / m))) =
      Real.sqrt ((b*f/z) * (b*m/y)) := by sorry

theorem scale_eq (a : Shape k) :
    (k.factorial * (d.choose k:ℂ)) * (amplitude k d *
      ((Real.sqrt (Fintype.card (SSYT a d)) : ℂ)⁻¹ * scale a)) = (factor d a : ℂ) := by sorry

def diag (k d : ℕ) : Matrix (Labels k d) (Labels k d) ℂ :=
  Matrix.diagonal fun l => (factor d l.1.val : ℂ)

theorem Fourier_gram (k d : ℕ) :
    (J k d)ᴴ * clean (encode k d 1) = (Q k d)ᴴ * diag k d := by sorry

theorem overlap (k d : ℕ) :
    (J k d)ᴴ * clean (V k d) = (Q k d)ᴴ * diag k d * Q k d := by sorry

theorem height_le_size (a : Shape k) : height a ≤ k := by sorry

theorem Q_full (hd : k ≤ d) :
    (Q k d)ᴴ * Q k d = 1 := by sorry

theorem clean_iso (hd : k ≤ d) :
    (clean (V k d))ᴴ * clean (V k d) = 1 := by sorry

theorem equation_D_4 (hd : k ≤ d) :
    (J k d)ᴴ * clean (V k d) = (F k)ᴴ *
      Matrix.diagonal (fun l : FourierLabel k => (factor d l.1 : ℂ)) * F k := by sorry

end FourierSchur.InitOverlap

end
end

-- Init Uniform Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Registers for variable-length uniform word preparation -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler RoutingRecord FisherParallel UniformDigitPhase
open Fisher (raw_bits raw_join unroll)
variable {M d l : ℕ}

def w (d : ℕ) := Nat.clog 2 d
def m (b : ℕ) := UniformDigit.steps b
abbrev Digits (M d b : ℕ) := Fin M → Raw (w d + w d + w d + m b)

def row (m : ℕ) (x y : Word l) : Raw (l+l+l+m) := ⟨key x (zeros l) y (zeros m)⟩

theorem row_cost (w m : ℕ) :
    HasCost (fun z : Word w × Word w => row m z.1 z.2) 2 := by sorry

theorem unroll_row (m : ℕ) (x y : Word l) :
    unroll (row m x y) = (x,y) := by sorry

def boundDigit (d : ℕ) (k : Fin (M+1)) (i : Fin M) : Word (w d) :=
  if i.val < k.val then Fin.ofNat (2^(w d)) (d-1) else 0

def value (k : Fin (M+1)) (x : Tableaux.Word k.val d) (i : Fin M) : Word (w d) :=
  if h : i.val < k.val then Fin.ofNat (2^(w d)) (x ⟨i.val,h⟩).val else 0

def start (d b : ℕ) (k : Fin (M+1)) : Digits M d b :=
  fun i => row (m b) (boundDigit d k i) 0
def dest (b : ℕ) (k : Fin (M+1)) (x : Tableaux.Word k.val d) : Digits M d b :=
  fun i => row (m b) (boundDigit d k i) (value k x i)

end FourierSchur.InitUniform

end
end

-- Hecke Initial Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! D.5. The trace of a prefix avoiding the maximal letter evaluates
the common compression coefficient for a fixed final row. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeInitialTrace
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckePrefix Matrix
open HeckeInitial (J)
open HeckeUniform (Starts Tail Coefficient)
open AlphabetRestriction (includeWord lengths)
variable {k n d : ℕ} {t : ℝ}

theorem traceSuffix_apply (k n : ℕ) (M : Mat (k+n) d) (x y : Word k d) :
    traceSuffix k n M x y =
      ∑ z : Word n d, M (Fin.append x z) (Fin.append y z) := by sorry

theorem traceSuffix_star (k n : ℕ) (M : Mat (k+n) d) :
    (traceSuffix k n M)ᴴ = traceSuffix k n Mᴴ := by sorry

theorem character_eq (t : ℝ) (s : Shape k) (d : ℕ) :
    character s (powers (d:=d) t) = (Z s (principal t d) : ℂ) := by sorry

def density (d : ℕ) (t : ℝ) {s : Shape k} (P : SYT s) : Mat k d :=
  D k (powers t) * lift k d t (unit P P)

theorem density_trace (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    (density d t P).trace = (Z s (principal t d) : ℂ) := by sorry

theorem density_star (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    (density d t P)ᴴ = density d t P := by sorry

theorem density_owns (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    PrefixContents.Owns t ⟨s,P⟩ (density d t P) := by sorry

variable {s : Shape (k+n)} {r : Shape k}

theorem prefix_density (d : ℕ) (ht : 0 < t) {P : SYT s} {T : SYT r} (hp : Starts P T) :
    ∃ β : ℂ, traceSuffix k n (density d t P) = β • density d t T := by sorry

theorem elide (ht : 0 < t) {a : Shape k} (T : SYT a) (x : Word k d) :
    density (d+1) t T (includeWord Fin.castSucc x) (includeWord Fin.castSucc x) =
      density d t T x x := by sorry

theorem append_eq (x : Word k d) (n : ℕ) :
    Fin.append (includeWord Fin.castSucc x) (fun _ : Fin n => Fin.last d) = J n x := by sorry

def Forced (d : ℕ) (t : ℝ) (P : SYT s) : Prop :=
  ∀ x : Word (k+n) (d+1), (∀ i : Fin k, x (Fin.castAdd n i) ≠ Fin.last d) →
    (∃ j : Fin n, x (Fin.natAdd k j) ≠ Fin.last d) →
    lift (k+n) (d+1) t (unit P P) x x = 0

theorem no_max (P : SYT s) (hf : Forced (k:=k) (n:=n) d t P) (x : Word k d) :
    traceSuffix k n (density (d+1) t P) (includeWord Fin.castSucc x) (includeWord Fin.castSucc x) =
      density (d+1) t P (J n x) (J n x) := by sorry

theorem weight_append (n : ℕ) (x : Word k d) (u : ℝ) :
    Hecke.weight (fun i : Fin (d+1) => ((u ^ i.val : ℝ) : ℂ)) (J n x) =
      ((u^(d*n) : ℝ) : ℂ) * Hecke.weight (fun i : Fin d => ((u ^ i.val : ℝ) : ℂ)) x := by sorry

theorem compressed_diagonal {P : SYT s} {T : SYT r} {α : ℂ}
    (hc : Coefficient d t P P T T α) (x : Word k d) :
    density (d+1) t P (J n x) (J n x) =
      (α * (((t⁻¹^2)^(d*n) : ℝ) : ℂ)) * density d t T x x := by sorry

theorem trace_ratio (ht : 0 < t) (hr : height r ≤ d) {P : SYT s} {T : SYT r}
    (hp : Starts P T) (hf : Forced (k:=k) (n:=n) d t P) {α : ℂ}
    (hc : Coefficient d t P P T T α) :
    α * (((t⁻¹^2)^(d*n) : ℝ) : ℂ) * (Z r (principal t (d+1)) : ℂ) =
      (Z s (principal t (d+1)) : ℂ) := by sorry

def alpha (d n : ℕ) (t : ℝ) {a b : ℕ} (s : Shape a) (r : Shape b) : ℝ :=
  Z s (principal t (d+1)) / ((t⁻¹^2)^(d*n) * Z r (principal t (d+1)))

theorem coefficient (ht : 0 < t) (hr : height r ≤ d) {P Q : SYT s} {T V : SYT r}
    (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    (hf : Forced (k:=k) (n:=n) d t P) :
    Coefficient d t P Q T V (alpha d n t s r : ℂ) := by sorry

def gamma (d n : ℕ) (t : ℝ) {a b : ℕ} (s : Shape a) (r : Shape b) : ℝ :=
  (Real.sqrt (Z s (principal t (d+1))))⁻¹ * alpha d n t s r *
    (t⁻¹)^(d*n) * Real.sqrt (Z r (principal t d))

theorem gamma_pos (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d) :
    0 < gamma d n t s r := by sorry

theorem projected_column (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    {P Q : SYT s} {T V : SYT r} (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    (hf : Forced (k:=k) (n:=n) d t P) (x y : Word k d) :
    AlphabetRestriction.column t (principal t (d+1)) hs P Q (J n x) (J n y) =
      (gamma d n t s r : ℂ) * AlphabetRestriction.column t (principal t d) hr T V x y := by sorry

theorem gamma_square (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d) :
    gamma d n t s r ^ 2 =
      (Z r (principal t d) / Z r (principal t (d+1)))^2 /
      ((t⁻¹^2)^(d*n) * Z r (principal t d) / Z s (principal t (d+1))) := by sorry

theorem gamma_product (ht : 1 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    (hn : lengths s d = n) (hl : lengths r = RowCut.pad (RowCut.trunc d (lengths s))) :
    gamma d n t s r ^ 2 = ∏ i ∈ Finset.range d,
      RowCut.initialPair (t⁻¹^2) (d-i) (lengths s i) (lengths s d) := by sorry

end FourierSchur.HeckeInitialTrace

end
end

-- Rect Spec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Coordinates and signed words in the rectangular completion -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectSpec
open Tableaux

variable {k n d v : ℕ} {r : Shape k}

def rows (P : SYT r) (hd : height r ≤ d) : Word k d :=
  (HighestWeight.highest r hd).val ∘ P.val.symm

def cols (P : SYT r) (hv : width r ≤ v) : Word k v :=
  fun i => ⟨(col (P.val.symm i)).val,
    (Finset.le_sup (f:=fun a : Fin k × Fin k => a.2.val+1) (P.val.symm i).property).trans hv⟩

def schur (P : SYT r) (hd : height r ≤ d) : Word k d → ℂ :=
  Canonical.basis ⟨r,HighestWeight.highest r hd,P⟩

def full (m : Word k v) (x : Word k d) : Prop :=
  Function.Bijective (fun i => (m i,x i))

def sign (π : Perm k) : ℂ := ((Equiv.Perm.sign π:ℤ):ℂ)

abbrev Stab (m : Word k v) := {π : Perm k // m ∘ π = m}

def alt (m : Word k v) (f : Word k d → ℂ) : Prop :=
  ∀ π : Perm k, m ∘ π = m → ∀ x, f (x ∘ π) = sign π * f x

def signed (m : Word k v) (a x : Word k d) : ℂ :=
  ∑ π : Stab m, if x = a ∘ π.val then sign π.val else 0

def kernel (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (y : Word k d) (z : Word n d) : ℂ :=
  signed (Fin.append m u) (Fin.append a b) (Fin.append y z)

def factor (m : Word k v) (u : Word n v) : ℝ :=
  Real.sqrt ((Fintype.card (Stab m):ℝ) * Fintype.card (Stab u))

def hodge (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (f : Word n d → ℂ) (y : Word k d) : ℂ :=
  (∑ z, f z * kernel m u a b y z) / (factor m u:ℂ)

def suffix {α : Type} (x : Fin (k+n) → α) : Fin n → α := x ∘ Fin.natAdd k

/-- S appends the missing cells to P. T reads the entire rectangle in
column order, and C reads the original diagram in column order.
The permutation locates each T-entry in the C + suffix coordinates. -/
structure Layout (n : ℕ) (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) where
  R : Shape (k+n)
  hr : height R ≤ d
  wr : width R ≤ v
  S : SYT R
  T : SYT R
  C : SYT r
  π : Perm (k+n)
  complete : full (cols T wr) (rows T hr)
  starts : HeckeUniform.Starts S P
  cm : Monotone (fun i => col (C.val.symm i))
  tm : Monotone (cols T wr)
  sm : Monotone (suffix (k:=k) (n:=n) (cols S wr))
  columns : (Fin.append (cols C hv) (suffix (k:=k) (n:=n) (cols S wr))) ∘ π = cols T wr
  letters : (Fin.append (rows C hd) (suffix (k:=k) (n:=n) (rows S hr))) ∘ π = rows T hr
  initial : ∀ i : Fin k, rows S hr (Fin.castAdd n i) = rows P hd i

end FourierSchur.RectSpec

end
end

-- Bottom Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Prefix minimum for the largest letter -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomPrefix
open Tableaux HeckeTensor HeckeCharacter Matrix PrefixContents
open BottomSort (rowAt)

variable {m k d : ℕ} {t : ℝ} {s : Shape k}

def insert (x : Word k d) (z : Word m d) : Word k d :=
  fun i => if h : i.val < m then z ⟨i.val,h⟩ else x i

theorem insert_cast (x : Word k d) (z : Word m d) (h : m ≤ k) (i : Fin m) :
    insert x z (Fin.castLE h i) = z i := by sorry

theorem insert_self (x : Word k d) (h : m ≤ k) :
    insert x (x ∘ Fin.castLE h) = x := by sorry

theorem exchange_insert (x : Word k d) (z : Word m d) (h : m ≤ k) (i j : Fin m) :
    Hecke.exchange (Fin.castLE h i) (Fin.castLE h j) (insert x z) =
      insert x (Hecke.exchange i j z) := by sorry

variable (h : m ≤ k) (x : Word k d)

def Compatible (A : Mat k d) (B : Mat m d) : Prop :=
  ∀ f : Word k d → ℂ, (A *ᵥ f) ∘ insert x = B *ᵥ (f ∘ insert x)

theorem Compatible.mul {A U : Mat k d} {B V : Mat m d}
    (ha : Compatible x A B) (hu : Compatible x U V) :
    Compatible x (A*U) (B*V) := by sorry

theorem Compatible.add {A U : Mat k d} {B V : Mat m d}
    (ha : Compatible x A B) (hu : Compatible x U V) :
    Compatible x (A+U) (B+V) := by sorry

theorem compatible_family (t : ℝ) {i j : Fin m} (hij : i.val+1 = j.val) :
    Compatible x (family t k d (Fin.castLE h i).val) (family t m d i.val) := by sorry

theorem compatible_J (ht : 0 < t) (i : Fin m) :
    Compatible x (J d t (Fin.castLE h i)) (J d t i) := by sorry

theorem owns_column (ht : 0 < t) (P Q : SYT s) (y : Word k d) :
    Owns t ⟨_,YoungPrefix.path h P⟩
      (Matrix.of fun u (_ : Word m d) => lift k d t (unit P Q) (insert x u) y) := by sorry

theorem prefix_minimum (ht : 0 < t) (P Q : SYT s) (x y : Word k (d+1))
    (hx : BottomSupport.count (x ∘ Fin.castLE h) (Fin.last d) <
      AlphabetRestriction.lengths (YoungPrefix.shape h P) d) :
    lift k (d+1) t (unit P Q) x y = 0 := by sorry

def Matches (d : ℕ) (P : SYT s) (x : Word k (d+1)) : Prop :=
  ∀ i, x i = Fin.last d ↔ rowAt P i = d

theorem row_swap (P U : SYT s) {i j : Fin k}
    (hu : U.val = P.val.trans (Equiv.swap i j)) (a : Fin k) :
    rowAt U a = rowAt P (Equiv.swap i j a) := by sorry

theorem matched_cross (ht : 0 < t) (P U Q : SYT s) {i j : Fin k}
    (hij : i.val + 1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k (d+1))
    (hx : Matches d U x) : lift k (d+1) t (unit P Q) x y = 0 := by sorry

end FourierSchur.BottomPrefix

end
end

-- Bottom Products
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The row-pair product in (D.4)

Grouping sorted crossings by their upper row and reindexing by the two
column numbers gives the factors determined by each two-row restriction.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomProducts
open Tableaux BottomSort BottomFactors Finset

variable {k : ℕ} {s : Shape k} {d i : ℕ} {t q : ℝ}

theorem grouped (P : SYT s) (hi : i < d) (ht : 1 < t) :
    (∏ p ∈ inversions d P with (row p.2).val = i,
      Hecke.offDiag t (content p.2 - content p.1) ^ 2) =
    RowCut.crossings (t⁻¹ ^ 2) (d-i) (count i s) (count d s) (time P i) (time P d) := by sorry

theorem product_sq (P : SYT s) (d : ℕ) (ht : 1 < t) :
    product t d P ^ 2 =
    ∏ i ∈ range d, RowCut.crossings (t⁻¹ ^ 2) (d-i) (count i s) (count d s)
      (time P i) (time P d) := by sorry

def pair (q : ℝ) (d i : ℕ) (P Q : SYT s) : ℝ :=
  RowCut.pairWeight q (d-i) (count i s) (count d s)
    (time P i) (time P d) (time Q i) (time Q d)

theorem pair_count (q : ℝ) (hi : i < d) (P Q : SYT s) :
    ∃ n ≤ 2 + 4 * count i s * count d s, RowCut.Ratio q (d-i) n (pair q d i P Q) := by sorry

theorem pair_product (P Q : SYT s) (d : ℕ) (ht : 1 < t) :
    (∏ i ∈ range d, pair (t⁻¹ ^ 2) d i P Q) =
      (∏ i ∈ range d, RowCut.initialPair (t⁻¹ ^ 2) (d-i) (count i s) (count d s)) *
        product t d P ^ 2 * product t d Q ^ 2 := by sorry

theorem squared (P Q : SYT s) (d : ℕ) (ht : 1 < t) (r : ℝ)
    (hr : r ^ 2 = ∏ i ∈ range d,
      RowCut.initialPair (t⁻¹ ^ 2) (d-i) (count i s) (count d s)) :
    (r * product t d P * product t d Q)^2 = ∏ i ∈ range d, pair (t⁻¹ ^ 2) d i P Q := by sorry

end FourierSchur.BottomProducts

end
end

-- Linear Occupation Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. Precision, addressing and the success column

The lookup table contains three signed fixed-point words for each label.
Only the evaluator has to be repeated during amplification. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationOracle
open FourierSchur.Model FourierSchur.Control FourierSchur.BitCircuit
open FourierSchur.ElementaryFixed (cv C)
open FourierSchur.LinearOccupationDAG FourierSchur.LinearOccupationInput
open FourierSchur.LinearOccupationError FourierSchur.LinearOccupationSampling
open FourierSchur.LinearOccupationUniform FourierSchur.OccupationPreparation
open FourierSchur.MPSCoordinates FourierSchur.GridAmplification
open FourierSchur.GridFlagAux (code_pack bitvec bitvec_code bitvec_toNat)
open FourierSchur.ExactThree (ket zeroBits)

def radix (κ : ℕ) : ℝ := 2^(4*(κ+1))
def precision (κ : ℕ) := 1024*(κ+1)
def depth (κ : ℕ) := 64*(κ+1)
def evaluator (κ b : ℕ) : Input (2*κ) b (precision κ) → C (precision κ) :=
  program (depth κ)

def constants (κ b : ℕ) (i : Bits b) : Aux (precision κ) :=
  aux (precision κ) (step κ) (gain κ b) (bitvec b i).toNat

def value (κ b : ℕ) (i : Bits b) (j k : ℕ) : ℂ :=
  cv (evaluator κ b ((BitVec.ofNat (2*κ) j,BitVec.ofNat (2*κ) k),bitvec b i,constants κ b i))

def initial (κ b : ℕ) := uniform (2*κ) (window κ b) (midNo κ)
def image (κ b : ℕ) (i : Bits b) := plane (2*κ) (signal κ b (value κ b i))
def accuracy (κ b : ℕ) : ℝ := (4*π+1)*(error κ b + 80*step κ)+error κ b

variable {κ b : ℕ}

theorem sized (κ : ℕ) : Sized (radix κ) (precision κ) := by sorry

theorem enough (κ : ℕ) : 2*κ ≤ precision κ := by sorry

theorem bound (κ b : ℕ) : HasCost (evaluator κ b) (budget (precision κ) b (depth κ)) := by sorry

theorem gain_positive (hκ : 2 ≤ κ) (b : ℕ) : 0 < gain κ b := by sorry

theorem estimate (hκ : 2 ≤ κ) (fit : Fits κ (2^b))
    (i : Bits b) (x : Point (2*κ)) :
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i)) -
      (gain κ b:ℂ) * gridValue (step κ) (bitvec b i).toNat x‖ ≤ ((2:ℝ)^(2*κ))⁻¹ ∧
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i))‖ ≤ 1 := by sorry

theorem number_code {n : ℕ} (x : BitVec n) : BinaryQFT.number (code x) = x.toNat := by sorry

theorem image_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖image κ b i - family κ b i‖ ≤ error κ b := by sorry

theorem window_bounds (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    0 < window κ b ∧ window κ b ≤ midNo κ ∧ midNo κ + window κ b ≤ 2^(2*κ) := by sorry

theorem initialize_window (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ MPS.planeCost (2*κ) 0 ∧
      run c (ket (zeroBits (2*κ+2*κ))) = initial κ b := by sorry

theorem success (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) (x : Point (2*κ)) :
    initial κ b (code x) * (cv (evaluator κ b (x,bitvec b i,constants κ b i))/2) =
      (Real.sin (angle (count κ b)):ℂ) * image κ b i (code x) := by sorry

theorem accuracy_nonneg (κ b : ℕ) : 0 ≤ accuracy κ b := by sorry

theorem amplification_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    (4*π+1)*(error κ b + |1-‖family κ b i‖|)+error κ b ≤ accuracy κ b := by sorry

end FourierSchur.LinearOccupationOracle

end
end

-- Discrete Gaussian Main Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Success and input signs for signed one-dimensional state preparation.
The entire tail register is tested. The input sign fixes the global phase. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model SmallReflection GridGroverCircuit
open NandCompiler (ket zeros right)
variable {n t p : ℕ}

def blank (x : Bits n) : Bool := decide (x = zeros n)

def emptyTail (n t : ℕ) (x : Bits (n+t)) : Bool := blank (x ∘ right n t)

theorem tail_sign (n t : ℕ) : Marks n t (phase (emptyTail n t) true) := by sorry

theorem source_sign (ψ : Space n) :
    phase blank false ψ = Errors.rayReflection (ExactThree.ket (ExactThree.zeroBits n)) ψ := by sorry

theorem iteration (U S D : UnitaryOn n) (x : Space n) (p : ℕ) :
    (SmallAmplify.step U S D)^[p] (U x) = dynamics U S D p x := by sorry

def signal (A : Circuit (n+t)) : Space n :=
  split (Control.flat n t) (run A (ket (zeros (n+t)))) (zeros t)

theorem amplified (ht : 0 < t) (hp : 1 ≤ p) (A : Circuit (n+t))
    (v z : Space n) (δ : ℝ)
    (hs : signal A = (Real.sin (GridAmplification.angle p) : ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖(SmallAmplify.step (run A) (phase (emptyTail n t) true) (phase blank false))^[p]
        (run A (ket (zeros (n+t)))) - clean n t z‖ ≤
      (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Reflection Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The auxiliary wires used to test membership are kept outside
the two reflected subspaces. Every application of a reflection restores
these wires on the whole main register. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallReflection
open Model SmallAmplify BitCircuit SmallBatch
variable {n a b s d g t p : ℕ} {δ : ℝ} {U S D : UnitaryOn n}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X Y : E →ₗᵢ[ℂ] Space n} {f q : Bits n → Bool}

theorem ImplementsOn.pad (h : ImplementsOn U a g) (hab : a ≤ b) :
    ImplementsOn U b g := by sorry

theorem ImplementsOn.symm (h : ImplementsOn U a g) : ImplementsOn U.symm a g := by sorry

theorem ImplementsOn.trans (h : ImplementsOn U a g) (h' : ImplementsOn D a d) :
    ImplementsOn (U.trans D) a (g+d) := by sorry

theorem ImplementsOn.in_place (c : Circuit n) : ImplementsOn (run c) a c.length := by sorry

theorem ImplementsOn.walk (hu : ImplementsOn U a g) (hs : ImplementsOn S a s)
    (hd : ImplementsOn D a d) (p : ℕ) :
    ∃ C : Circuit (n+a), C.length ≤ (2*p+1)*g + p*(s+d) ∧
      ∀ x, run C (clean n a x) = clean n a ((step U S D)^[p] (U x)) := by sorry

theorem amplify (hU : ImplementsOn U a g) (hX : Range X f) (hY : Range Y q)
    (hf : Realizes f b d) (hq : Realizes q t s)
    (hd : 0 ≤ δ) (hp : 1 ≤ p) (hu : Accuracy U X Y p δ) :
    let r := max a (1 + max b t)
    ∃ c : Circuit (n+r), c.length ≤ (2*p+1)*g + p*((2*s+1)+(2*d+1)) ∧
      (∀ x, ‖run c (clean _ r (X x)) - clean _ r (Y x)‖ ≤ 8*p*δ*‖x‖) ∧
      (∀ x, ‖run (dagger c) (clean _ r (Y x)) - clean _ r (X x)‖ ≤ 8*p*δ*‖x‖) := by sorry

end FourierSchur.SmallReflection

end
end

-- Schur Wiring Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Resizing and selecting fixed-width records at a coherent cut -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open FisherParallel (Raw)
open Tableaux (Word)
open scoped Classical

variable {n a b d e : ℕ} {A X : Type} [Encoding A] {u : X → A}

def field (x : Fin d) : Raw (bits d) := ⟨code x⟩

def resize (b : ℕ) (x : Raw a) : Raw b :=
  ⟨fun j => if h : j.val < a then x.val ⟨j,h⟩ else false⟩

theorem resize_cost (a b : ℕ) : HasCost (resize (a:=a) b) (b*2) := by sorry

theorem resize_field (x : Fin d) (y : Fin e) (he : x.val = y.val) :
    resize (bits e) (field x) = field y := by sorry

theorem from_congr {B : Type} [Encoding B] {x y : X → B} {s : ℕ}
    (h : From u x s) (he : ∀ i, x i = y i) : From u y s := by sorry

theorem from_const (u : X → A) {B : Type} [Encoding B] (z : B) :
    From u (fun _ => z) 2 := by sorry

def recordCost (n b : ℕ) : ℕ := 4*bits (n+1)+9+5*b

theorem choose_field {k : X → Fin (n+1)} {r : X → Fin d} {v : X → Fin e}
    (hk : From u k 0) (hr : From u (fun x => field (r x)) 0) (i : Fin n) (z : Fin e)
    (hlo : ∀ x, i.val < (k x).val → (r x).val = (v x).val)
    (hhi : ∀ x, (k x).val ≤ i.val → z.val = (v x).val) :
    From u (fun x => field (v x)) (recordCost n (bits e)) := by sorry

def row (k : Fin (n+1)) (x : Word n d) : Fin (n+1) × (Fin n → Raw (bits d)) :=
  (k,fun i => field (x i))

theorem row_code (k : Fin (n+1)) (x : Word n d) :
    code (row k x) = join (code k) (code x) := by sorry

theorem row_width (n d : ℕ) :
    width (Fin (n+1) × (Fin n → Raw (bits d))) = bits (n+1) + n * bits d := by sorry

def overhead (n d : ℕ) := n*(bits (d+n)+bits (n+1)+1)

theorem overhead_le (n d : ℕ) (hn : 2 ≤ n) :
    bits (n+1) ≤ overhead n d ∧ n*bits d ≤ overhead n d ∧
    n*bits (d+n) ≤ overhead n d ∧ n*bits (n+1) ≤ overhead n d := by sorry

theorem record_le (n d : ℕ) {b : ℕ} (hb : b ≤ bits (d+n) + bits (n+1)) :
    n*recordCost n b ≤ 9*overhead n d := by sorry

end FourierSchur.SchurFront

end
end

-- Tensor Pair Wire Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Bidirectional table routing with length-independent entries -/
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
variable {A X : Type} [Encoding A] [Encoding X] {l a m w : ℕ}

theorem toFin (e : A ≃ Fin m) (ha : width A ≤ w) (hm : width (Fin m) ≤ w)
    (hs : m+l ≤ 8*2^w) {u : X → Fin l → A} (hu : From (fun x : X => x) u 0) :
    From (fun x : X => x) (fun x i => e (u x i)) (charge m l w) := by sorry

theorem fromFin (e : A ≃ Fin m) (ha : width A ≤ w) (hm : width (Fin m) ≤ w)
    (hs : m+l ≤ 8*2^w) {u : X → Fin l → A} (hu : From u (fun x : X => x) 0) :
    From (fun x i => e (u x i)) (fun x : X => x) (charge m l w) := by sorry

theorem forward (hl : l ≤ a^2) :
    From (fun p : Letters l a => p) joinSymbols (charge ((a+1)*a) l (span a)) := by sorry

theorem backward (hl : l ≤ a^2) :
    From (@joinSymbols l a) (fun p => p) (charge ((a+1)*a) l (span a)) := by sorry

end FourierSchur.TensorPairWire

end
end

-- Refine End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, routing the prepared keys and recording cell order -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode Model BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
variable {n d h b : ℕ}

theorem forward (f : Label n d → Keys n h → ℂ)
    (hf : Reach (fun l => ket (code (data l))) (fun l => ∑ K, f l K • ket (code (data l,K))) b) :
    Reach source (fun l => ∑ K, f l K • ket (code (RefineMatch.sorted l K))) (b+fee n d h) := by sorry

end FourierSchur.RefineEnd

end
end

-- Rect Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent subspace estimates with arbitrary multiplicities and spectators -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.RectShift
open Model Control NandCompiler GridFlagAux ShuffleLift

variable {X Y I : Type} {n m l N t : ℕ} {B C δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

/-- A single physical circuit on all finite linear combinations. The
indices need not be injective or carry a finite enumeration. -/
structure Move (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop where
  iso : ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖
  circuit : ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length:ℝ) ≤ B ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      ‖run c (ReachPad hn (∑ i, a i • x (f i))) - ReachPad hm (∑ i, a i • y (f i))‖ ≤
        δ * ‖∑ i, a i • x (f i)‖

theorem exact_move {K : ℕ} (h : Reach x y K) : Move x y K 0 := by sorry

theorem Move.symm (h : Move x y B δ) : Move y x B δ := by sorry

theorem Move.trans (h : Move x y B δ) (g : Move y z C ε) : Move x z (B+C) (δ+ε) := by sorry

theorem Move.reindex (h : Move x y B δ) (e : Y → X) :
    Move (fun j => x (e j)) (fun j => y (e j)) B δ := by sorry

theorem Move.superpose (h : Move x y B δ) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    Move (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) B δ := by sorry

def keep (u : I → Bits t) (a : I → ℂ) (j : Bits t) (i : I) : ℂ :=
  if u i = j then a i else 0

theorem norm_slots [Fintype I] (e : Layout N n t) (u : I → Bits t)
    (a : I → ℂ) (v : I → Space n) :
    ‖∑ i, a i • slot e (u i) (v i)‖^2 =
    ∑ j, ‖∑ i, keep u a j i • v i‖^2 := by sorry

def front (b : Bits t) (v : Space n) := slot (turn (flat t n)) b v

theorem front_ket (b : Bits t) (a : Bits n) : front b (ket a) = ket (join b a) := by sorry

theorem Move.left (h : Move x y B δ) (hd : 0 ≤ δ) (b : X → Bits t) :
    Move (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) B δ := by sorry

theorem scale {s : Space n} {u : Space m} (hn : n ≤ N) (hm : m ≤ N) (c : Circuit N)
    (hi : ‖s‖ = ‖u‖)
    (h : ∀ z : ℂ, ‖z • s‖ = 1 →
      ‖run c (ReachPad hn (z • s)) - ReachPad hm (z • u)‖ ≤ δ) :
    ‖run c (ReachPad hn s) - ReachPad hm u‖ ≤ δ * ‖s‖ := by sorry

theorem group [Fintype I] [Fintype X] (f : I → X) (a : I → ℂ) (x : X → Space n) :
    ∑ j, (∑ i, if j = f i then a i else 0) • x j = ∑ i, a i • x (f i) := by sorry

abbrev UnitVec (X : Type) [Fintype X] :=
  {a : X → ℂ // ∑ i, ‖a i‖^2 = 1}

theorem normalized [Fintype X]
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (h : Routed (fun a : UnitVec X => ∑ i, a.val i • x i)
      (fun a => ∑ i, a.val i • y i) B δ) :
    Move x y B δ := by sorry

end FourierSchur.RectShift

end
end

-- Routed Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bidirectional implementation with a single gate budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model
variable {X : Type} {n m : ℕ} {δ ε B C : ℝ} {x : X → Space n} {y : X → Space m}

def RoutedBoth (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ B ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
      ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ

theorem Routed.mono (h : Routed x y B δ) (hc : B ≤ C) (he : δ ≤ ε) :
    Routed x y C ε := by sorry

theorem Routed.both (h : Routed x y B δ) : RoutedBoth x y B δ := by sorry

theorem Routed.symm (h : Routed x y B δ) : Routed y x B δ := by sorry

end FourierSchur

end
end

-- Small Young Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. A fixed adjacent pair is addressed directly in the row-column
array of the first tableau. All remaining bits are spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallYoung
open Model BitCircuit SmallValid Control Tableaux
variable {k t : ℕ} {i j : Fin k}

def rawFlip (i j : Fin k) (L : Label k) : Label k :=
  (⟨L.1.data ∘ Equiv.swap i j⟩,L.2)

def coord (i j : Fin k) (L : Label k) : Pair k := (L.1.data i,L.1.data j)

theorem coord_flip (L : Label k) : coord i j (rawFlip i j L) = (coord i j L).swap := by sorry

theorem flip_injective (i j : Fin k) : Function.Injective (rawFlip i j) := by sorry

theorem coord_ax (L : FourierLabel k) :
    ax (coord i j (label L)) = axial L.2.1 i j := by sorry

abbrev d (k : ℕ) := width (Coord k)
abbrev u (k : ℕ) := k * d k

def atCell (i : Fin k) (b : Fin (d k)) : Fin (u k + u k) :=
  Fin.castAdd (u k) (finProdFinEquiv (i,b))

def active (i j : Fin k) : Fin (d k + d k) → Fin (u k + u k) :=
  Fin.append (atCell i) (atCell j)

theorem atCell_eq {r r' : Fin k} {b b' : Fin (d k)}
    (e : atCell r b = atCell r' b') : r = r' ∧ b = b' := by sorry

theorem active_injective (h : i ≠ j) : Function.Injective (active i j) := by sorry

abbrev Place (k t : ℕ) := Layout (u k + u k) (d k + d k) t
def Targets (i j : Fin k) (e : Place k t) := ∀ b, e (.inl b) = active i j b

theorem layout (h : i ≠ j) : ∃ t, ∃ e : Place k t, Targets i j e := by sorry

theorem code_at (L : Label k) (r : Fin k) (b : Fin (d k)) :
    code L (atCell r b) = code (L.1.data r) b := by sorry

def rest (e : Place k t) (L : Label k) : Bits t := fun b => code L (e (.inr b))

variable {e : Place k t}

theorem pack_coord (he : Targets i j e) (L : Label k) :
    pack e (rest e L) (code (coord i j L)) = code L := by sorry

theorem rest_flip (he : Targets i j e) (L : Label k) :
    rest e (rawFlip i j L) = rest e L := by sorry

theorem pack_swapped (he : Targets i j e) (L : Label k) :
    pack e (rest e L) (code (coord i j L).swap) = code (rawFlip i j L) := by sorry

end FourierSchur.SmallYoung

end
end

-- Small Young Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. A single reflection on the two active records. Both output
orientations admit the same exact decoder, even when the swapped record
order does not itself describe a standard tableau. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung
open Model NandCompiler BitCircuit Control GridFlagAux ShuffleLift
variable {k R : ℕ}

abbrev Distinct (k : ℕ) := {q : Pair k // ax q ≠ 0}

def diag (c : BitVec (w k) → ℝ) (q : Pair k) : ℝ :=
  if side q then -c (mag q) else c (mag q)

def Reflection (c s : BitVec (w k) → ℝ) (R : ℕ) : Prop :=
  Reach (fun q : BitVec (w k) × Bool => ket (code q))
    (fun q => ((if q.2 then -c q.1 else c q.1 : ℝ) : ℂ) • ket (code q) +
      (s q.1 : ℂ) • ket (code (q.1,!q.2))) R

theorem decode (c s : BitVec (w k) → ℝ) :
    Reach (fun q : Distinct k => (diag c q.val : ℂ) • ket (code (frame q.val)) +
        (s (mag q.val) : ℂ) • ket (code (frame q.val.swap)))
      (fun q => (diag c q.val : ℂ) • ket (code q.val) +
        (s (mag q.val) : ℂ) • ket (code q.val.swap)) (preprocessing k) := by sorry

theorem encode_rotate {c s : BitVec (w k) → ℝ} (h : Reflection (k:=k) c s R) :
    Reach (fun q : Distinct k => ket (code (frame q.val)))
      (fun q => (diag c q.val : ℂ) • ket (code (frame q.val)) +
        (s (mag q.val) : ℂ) • ket (code (frame q.val.swap))) R := by sorry

theorem on_pair {c s : BitVec (w k) → ℝ} (h : Reflection (k:=k) c s R) :
    Reach (fun q : Distinct k => ket (code q.val))
      (fun q => (diag c q.val : ℂ) • ket (code q.val) +
        (s (mag q.val) : ℂ) • ket (code q.val.swap))
      (preprocessing k + R + preprocessing k) := by sorry

end FourierSchur.SmallYoung

end
end

-- Count Readout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Physical erasure of one retained occupation. The local
register contains the E.1 plane, a vacuum and temporary arithmetic
space. Every scratch register is included in the estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.CountReadout
open Model Control GridFlagAux OccupationSigned OccupationPreparation
open GaussianPreparation CountQuant
open ExactThree (ket zeroBits)
open CountGate (size perm)
open NandCompiler (quantum)

theorem cubic :
    ∃ C : ℕ, ∀ w : ℕ, 1 ≤ w → ∃ s : ℕ,
      BitCircuit.HasCost (ModularProduct.product (n:=1) (p:=w)) s ∧
      ShearGatesWords.unitCost 1 w s ≤ C*(w+1)^3 := by sorry

def nodes (q : ℕ) := 2 + 57 * (cubic.choose * (q+1+q+1)^3)
def spare (q : ℕ) := size q + 32*nodes q
abbrev width (κ : ℕ) := 2*κ+2*κ
abbrev scratch (κ : ℕ) := width κ + spare (2*κ)
def rotationCost (κ : ℕ) :=
  2*(occupationCost κ 0 + 2) + (384*nodes (2*κ) + 4*size (2*κ))
def cost (κ b : ℕ) := b*(22*rotationCost κ) + 2*(b^2+b)
def vacuumErr (κ : ℕ) := 2*step κ + 40*step κ^2
def phaseErr (κ l : ℕ) := vacuumErr κ + bound κ l + vacuumErr κ
def accuracy (κ b : ℕ) := (b:ℝ)*phaseErr κ (2^b)

theorem execute (q : ℕ) (hq : 1 ≤ q) (z : ℂ) :
    let U := quantum (perm (rounded q z) q)
    let e := CountLayout.append (q+q) (q+q) (spare q)
    ∃ c : Circuit (q+q+(q+q+spare q)), c.length ≤ 384*nodes q+4*size q ∧
      ∀ v, run c (CountLayout.embed e v) = CountLayout.embed e (U v) := by sorry

theorem vacuum (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ d : Circuit (width κ), d.length ≤ occupationCost κ 0 + 2 ∧
      ‖run d (ket (zeroBits (width κ))) - signedState (2*κ) 0‖ ≤ vacuumErr κ := by sorry

theorem rotation (κ l : ℕ) (hκ : 2 ≤ κ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : Circuit (width κ+scratch κ), c.length ≤ rotationCost κ ∧ ∀ u ≤ l,
      ‖run c (clean (width κ) (scratch κ) (signedState (2*κ) u)) -
        z^u • clean (width κ) (scratch κ) (signedState (2*κ) u)‖ ≤ phaseErr κ l := by sorry

theorem erase (κ b : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (width κ+scratch κ+b), c.length ≤ cost κ b ∧ ∀ i : Bits b,
      ‖run c (branch i (clean (width κ) (scratch κ) (signedFamily κ b i))) -
        branch (zeroBits b) (clean (width κ) (scratch κ) (signedFamily κ b i))‖ ≤
        accuracy κ b := by sorry

end FourierSchur.CountReadout

end
end

-- Shear Gates Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Final decoding in Lemma E.3

The physical circuit is run between an actual finite preparation and its
dagger. Approximation of that preparation is measured in the full ambient
space. The cell averages do not have to be normalized.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ShearGatesDecode

open scoped Matrix.Norms.L2Operator
open Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical ShearGatesReference
open ShearGatesFactors ShearGatesTensor ShearGatesDecay ShearGates

variable {R : Type} [Fintype R] {n p m a l κ : ℕ} {B A c L δ : ℝ}

def lift (P : Circuit m) : Joint R m ≃ₗᵢ[ℂ] Joint R m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : R => run P)

def sandwich (J S : Circuit m) := J ++ S ++ dagger J

theorem length (J S : Circuit m) :
    (sandwich J S).length = 2 * J.length + S.length := by sorry

theorem action (J S : Circuit m) (ψ : Joint R m) :
    lift (sandwich J S) ψ = (lift J).symm (lift S (lift J ψ)) := by sorry

theorem recover (J S : Circuit m) (ψ φ Y Y' : Joint R m)
    (hi : ‖lift J ψ - Y‖ ≤ 2*δ) (ho : ‖lift J φ - Y'‖ ≤ 2*δ)
    (hs : ‖lift S Y - Y'‖ ≤ δ) :
    ‖lift (sandwich J S) ψ - φ‖ ≤ 5*δ := by sorry

theorem factor_errors (J : Circuit (size n p (2*κ) + a))
    {ψ : Joint R (size n p (2*κ) + a)} {y z : Data R n p (2*κ)} {v : ArrayState n (2*κ)}
    (hi : lift J ψ = tensor a z v) (hz : ‖z‖ ≤ 1)
    (hy : ‖z - y‖ ≤ δ) (hv : ‖v - empty n (2*κ)‖ ≤ δ) :
    ‖lift J ψ - tensor a y (empty n (2*κ))‖ ≤ 2*δ := by sorry

theorem execute {F U : Block n p → Mat n} {S : Circuit (size n p (2*κ) + a)}
    (hS : Bennett.BothWays S (bitPerm F (2*κ)))
    (hn : 1 ≤ n) (hk : 2 ≤ κ) (hl : l ≤ n^2) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hb : slope A c * L ≤ (κ:ℝ))
    {s : Finset (Levels n)} (hs : EmptyAux s) (hd : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^(2*κ)) ^ 2)
    (J : Circuit (size n p (2*κ) + a)) (ψ φ : Joint R (size n p (2*κ) + a))
    (hi : ‖lift J ψ - tensor a (data (2*κ) s α x) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5))
    (ho : ‖lift J φ - tensor a (desired (2*κ) s α x U) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5)) :
    ‖lift (sandwich J S) ψ - φ‖ ≤ Real.exp (-A*L) := by sorry

open ShearGatesBudget ShearGatesAccuracy ShearGatesHorner

/-- The same shear list works for every promised control and all choices
of preparation meeting the local input and output approximation bounds. -/
theorem lemma_E_3 {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
    ∃ a : ℕ, (a:ℝ) ≤ budget K τ n p κ ∧
    ∃ S : Circuit (size n p (2*κ) + a), (S.length:ℝ) ≤ budget K τ n p κ ∧
    Bennett.BothWays S (bitPerm (control (n:=n) (p:=p) κ d (work p κ d)) (2*κ)) ∧
    ∀ (R : Type) [Fintype R] (A c L : ℝ) (l : ℕ), l ≤ n^2 → 1 ≤ L →
      (n:ℝ) ≤ Real.exp (c*L) → slope A c * L ≤ (κ:ℝ) →
    ∀ s : Finset (Levels n), EmptyAux s → (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ α : R → Block n p → ℂ, (∑ r, ∑ h, ‖α r h‖^2 = 1) →
    ∀ x : R → Block n p → Levels n → ℂ,
      (∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) →
      (∀ r h, α r h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1) →
    ∀ (J : Circuit (size n p (2*κ) + a)) (ψ φ : Joint R (size n p (2*κ) + a)),
      ‖lift J ψ - tensor a (data (2*κ) s α x) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5) →
      ‖lift J φ - tensor a (desired (2*κ) s α x (target d)) (empty n (2*κ))‖ ≤
        2*(Real.exp (-A*L)/5) →
      ((sandwich J S).length:ℝ) ≤ 2*J.length + budget K τ n p κ ∧
      ‖lift (sandwich J S) ψ - φ‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.ShearGatesDecode

end
end

-- C Two Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Precision and prefix dependence of Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoAccuracy
open CTwoBase CTwoOutput CTwoSystem CTwoStability
open CTwoRound (Kernel)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem loss (hl : 0 < L) :
    ((2:ℝ)^(12*L+1))⁻¹ + (2/((scale L)^2)^4 + 1/((2:ℝ)^L)^20)
      ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

theorem clip {x q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |min 1 (max 0 x) - q| ≤ |x-q| := by sorry

variable (K : Kernel ι (precision L)) (T : Data m ι (precision L))

theorem accuracy (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : |output (band T) p i a b - q| ≤ 1/((2:ℝ)^L)^20) :
    |COneFlow.val (guess K T p L a b i) - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

theorem causal (d : Bool) (p q : Fin m → Bool) (k : ℕ)
    (ha : ∀ j : Fin m, j.val < k → d = false → p j = q j) :
    run K T p d k = run K T q d k := by sorry

theorem guess_prefix (p q : Fin m → Bool) (i : Fin m) (a b : ι)
    (ha : ∀ j, j < i → p j = q j) :
    guess K T p L a b i = guess K T q L a b i := by sorry

end FourierSchur.CTwoAccuracy

end
end

-- C Build Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. The actual inverse entries return the required conditional probabilities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildOutput
open Interpolation CFourKernel CFourPrincipal CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
open CBuildBase CBuildModel CBuildBand
variable {m L : ℕ} (A : Sites m L) (f : Weights m L)

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

theorem inverse_block (J : Finset (Fin m)) (hf : Valid A f) (h : Interval J)
    (p : Bits m) (U : Finset (Fin m)) (i j : J) (b : Bool) :
    (matrix A f J p U)⁻¹ (.inr (.inl (i,b))) (.inl j) =
    (rowsOn J (output A f) * (restricted (selected p U (output A f)) J)⁻¹) (i,b) j := by sorry

def whole : (↑(univ : Finset (Fin m))) ≃ Fin m where
  toFun := (·.val)
  invFun i := ⟨i,mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem whole_mul (T : Output m) (M : Matrix (Fin m) (Fin m) ℝ)
    (h : IsUnit (restricted M univ).det) :
    rowsOn univ T * (restricted M univ)⁻¹ = rowsOn univ (T * M⁻¹) := by sorry

theorem pointwise {X Y : Type} [Fintype X] [Fintype Y] {B : ℝ} {M : Matrix X Y ℝ} (h : EuclideanLE M B) (i : X) (j : Y) :
    |M i j| ≤ B := by sorry

theorem accuracy (hf : Valid A f) (p : Bits m) (i : Fin m) :
    |CTwoSystem.output (band A f) p i (u false) v -
      estimate A.x (size L) p (Ioi i) i| ≤ 1/(size L)^20 := by sorry

end FourierSchur.CBuildOutput

end
end

-- C Build Power Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Exact powers and translated dyadic arguments -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildPower

open FourierSchur.Interpolation FourierSchur.CBuildBase FourierSchur.CBuildFixed
open FourierSchur.CFourKernel FourierSchur.CFourNumeric FourierSchur.CFourCoeff
open FourierSchur.CFourSlots
open FourierSchur.ElementaryFixed (val val_int ofNatWord)

variable {L : ℕ}

def site (L : ℕ) (t : Tick L) : SiteInfo L :=
  (t,fun a => BitVec.ofNat _ (t.toNat ^ a.val))

theorem site_eq (t : Tick L) (ht : t.toNat ≤ 2^L) (a : Deg L) :
    ((site L t).2 a).toNat = t.toNat ^ a.val := by sorry

def numerator (L : ℕ) : ℤ := (2^(L*12)-1)*2^(p L - (L*12+1))

def offset (L : ℕ) (c b : Bool) : Scalar L :=
  BitVec.ofInt _ (if c = b then numerator L else -numerator L)

theorem numerator_eq (h : 1 ≤ L) :
    (numerator L : ℝ)/2^(p L) = shiftScale (size L) := by sorry

theorem offset_eq (h : 1 ≤ L) (c b : Bool) :
    val (offset L c b) = scale L c * signed 1 b := by sorry

abbrev Input (L : ℕ) := SiteInfo L × SlotState L

def bottom (L : ℕ) (s : Code L) (x : Input L) : Scalar L :=
  ofNatWord (p L) (CBuildCell.base L (x.1.1,(x.2 s).2.1))

def units (L : ℕ) (s : Code L) (x : Input L) (a : Deg L) : Scalar L :=
  if s = none then 0 else if (x.2 s).1 then ofNatWord (p L) ((x.2 s).2.2 a) else 0

def args (L : ℕ) (δ : Scalar L) (s : Code L) (x : Input L) : evalInput L :=
  (bottom L s x,ofNatWord (p L) x.1.1 + δ - bottom L s x,units L s x)

def evalArgs (L : ℕ) (c b : Bool) (s : Code L) : Input L → evalInput L :=
  args L (offset L c b) s

def evalZero (L : ℕ) (_b : Bool) (s : Code L) : Input L → evalInput L :=
  args L 0 s

theorem tick_le (h : 1 ≤ L) : L+2 ≤ p L := by sorry

theorem power_le (h : 1 ≤ L) : 500*L^2+2 ≤ p L := by sorry

end FourierSchur.CBuildPower

end
end

-- C Build Scan Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Dynamic representatives compute the canonical transport routing -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem tile_eq {p z : Tick L} {u v : ℕ} (hp : p.toNat = u) (hz : z.toNat = v)
    (hj : v < u) (hi : u ≤ 2^L) (s : Code L) :
    tile L (p,z) s = decide (s = code L u v hj hi) := by sorry

theorem route_good (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (s t : Code L) :
    route L (q,z) s t = decide (t = send A b i j s) := by sorry

theorem hit_iff (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (s t : Code L) :
    hit L (q,z) t s = true ↔ ∃ k ∈ bucket A b j s, slot A b i k = t := by sorry

theorem hit_slot (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (t : Code L) (hk : k ∈ bucket A b j s) :
    hit L (q,z) t s = true ↔ slot A b i k = t := by sorry

theorem pick_spec (x : Input L) (t : Code L) (l : List (Code L)) :
    ((∀ s ∈ l, hit L x t s = false) ∧ pick L x t l = (false,x.2.1)) ∨
      ∃ s ∈ l, hit L x t s = true ∧ pick L x t l = (true,(x.1 s).2.1) := by sorry

end FourierSchur.CBuildScan

end
end

-- C Two Euclidean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Euclidean resolvent bounds for all perturbed intervals -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CTwoEuclidean
open CTwoSystem CTwoStability CTwoStorage CFourPrincipal Interpolation Matrix
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def error (L : ℕ) := scale L * (2 * ((2:ℝ)^precision L)⁻¹)

theorem small (hL : 0 < L) : scale L^2 * error L ≤ 1/2 := by sorry

theorem cost (hL : 0 < L) :
    scale L * (2 * (scale L ^ 2)^2 * error L) ≤ 4/(scale L ^ 2)^4 := by sorry

theorem bounds {A : Band m ι} (h : Stable A L) (hs : Size m ι L) (p : Fin m → Bool)
    (U J : Finset (Fin m)) (hJ : CFourRoute.Interval J) {E : Fin m → Block ι} (he : Small L E J) :
    let H := full A p U J
    let P := perturbed A p U J E
    let B := scale L ^ 2
    EuclideanLE H B ∧ EuclideanLE H⁻¹ B ∧ EuclideanLE (adjust J E) (2/B^6) ∧
      IsUnit P.det ∧ EuclideanLE P⁻¹ (2*B) ∧ EuclideanLE (P⁻¹ - H⁻¹) (4/B^4) := by sorry

end FourierSchur.CTwoEuclidean

end
end
