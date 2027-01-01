import Reference.Fourier.RestrictedTransform
import Reference.Fourier.CosetCircuits
import Reference.SchurTransform.TrimmingCircuit
import Reference.SchurTransform.TrimmingCost
import Reference.Arithmetic.ModularOperations
import Reference.ExteriorPowers.MomentEstimates
import Mathlib.Order.Interval.Finset.Fin
import Reference.CircuitPrimitives.DyadicFlag
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Discretization.GridGroverInput
import Reference.Arithmetic.FisherSampling
import Reference.CircuitPrimitives.ElementarySeries
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Interactions.CommutatorIdentity
import Reference.RepresentationTheory.ExteriorRepresentation

-- Capacity Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. The second address for each payload is computed from the
position and length, so no precomputed routes or additional address
fields are needed on input. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityRouting FourierSchur.RoutingRecord FourierSchur.PrefixCircuit
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.CapacityInput

variable {m b : ℕ}

abbrev Record (m b : ℕ) := Index m × Index m × Index m × Word b

def trim (r : Carrier m b) : Record m b := (r.1.1,r.1.2.1,r.1.2.2.1,r.2)

def input (x : Layout m b) (i : Fin m) := trim (packed x i)

def limit (m : ℕ) (s : BitVec (bits m)) : Index m :=
  if h : s.toNat ≤ 2*m then ⟨s.toNat,by omega⟩ else 0

theorem limit_cost (m : ℕ) : HasCost (limit m) (7*bits m+9) := by sorry

def auxiliary (n p : Index m) := limit m (toBits n + toBits p)

theorem auxiliary_cost (m : ℕ) :
    HasCost (fun z : Index m × Index m => auxiliary z.1 z.2) (13*bits m+11) := by sorry

theorem auxiliary_eq (n p : ℕ) (h : n+p ≤ 2*m) :
    auxiliary (idx m n) (idx m p) = idx m (n+p) := by sorry

def expand (z : Record m b) : Carrier m b :=
  ((z.1,z.2.1,z.2.2.1,auxiliary z.2.1 z.2.2.1),z.2.2.2)

theorem expand_cost (m b : ℕ) :
    HasCost (fun z : Record m b => expand z) (13*bits m+11) := by sorry

theorem expand_input (x : Layout m b) (i : Fin m) : expand (input x i) = packed x i := by sorry

theorem prepare (m b : ℕ) :
    From (input (m := m) (b := b)) packed (m*(13*bits m+11)) := by sorry

theorem unprepare (m b : ℕ) : From (packed (m := m) (b := b)) input 0 := by sorry

theorem overhead (m b : ℕ) (hm : 0 < m) :
    192*(m*(13*bits m+11)) ≤ 10000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3 := by sorry

/-- Complete forward and reverse circuits for packed arrays of records
(list name, length, position, payload). All list lengths and payloads may
be in coherent superposition, with a single layout-independent gate bound. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    Reversible (input (m := m) (b := b)) routing
      (1010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3) := by sorry

end FourierSchur.CapacityInput

end
end

-- Query Capacity Requests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Capacities of the individual calls to Proposition 7.1

The list enumerates a static rectangular bank of slots for each alphabet
size. Slots beyond the occupied prefix have no live letters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset
variable {M K j : ℕ} {sizes : Finset ℕ}

def requests (M : ℕ) (sizes : Finset ℕ) : List (ℕ × ℕ) :=
  sizes.toList.flatMap fun j =>
    (buckets M).toList.flatMap fun K => List.replicate (4*M/K) (K,j)

theorem requests_mem (h : (K,j) ∈ requests M sizes) : K ∈ buckets M ∧ j ∈ sizes := by sorry

theorem flat_sum {β γ : Type*} (xs : List β) (f : β → List γ) (g : γ → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun i => ((f i).map g).sum).sum := by sorry

theorem requests_sum (M : ℕ) (sizes : Finset ℕ) (f : ℕ × ℕ → ℕ) :
    ((requests M sizes).map f).sum =
      ∑ j ∈ sizes, ∑ K ∈ buckets M, 4*M/K*f (K,j) := by sorry

theorem requests_bill (M : ℕ) {sizes : Finset ℕ} (hs : sizes.card ≤ 2) :
    ((requests M sizes).map Prod.fst).sum ≤ 2*((Nat.clog 2 M+1)*(4*M)) := by sorry

theorem requests_count (hK : K ∈ buckets M) (hj : j ∈ sizes) :
    ((requests M sizes).map fun z => if z = (K,j) then 1 else 0).sum = 4*M/K := by sorry

theorem requests_positive (hM : 0 < M) (hs : ∀ j ∈ sizes, 0 < j) (h : (K,j) ∈ requests M sizes) :
    0 < K ∧ K ≤ M ∧ 0 < j := by sorry

end FourierSchur.QueryCapacity

end
end

-- Refine Sort Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, final strip sorting and its inverse

A key is always routed together with the address of its cell. Therefore
the cell addresses restore the source even when several keys coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open GateBounds (bits)
open RoutingRecord (asLex lex_compare)
variable {n d h : ℕ} {X : Type}

theorem inverse (l : X → Label n d) (q : X → Keys n h) :
    From (fun x => (data (l x),q x ∘ order (sites (l x)) (q x),
        Prod.fst ∘ data (l x) ∘ order (sites (l x)) (q x)))
      (fun x => (data (l x),q x)) (cost n d h (h+2*bits n)) := by sorry

end FourierSchur.RefineSort

end
end

-- Coset Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical encodings for the coset embedding and multiset shuffles. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetCode
open BitCircuit Coset NandCompiler Model

abbrev w (k : ℕ) := Nat.clog 2 k
abbrev n (k d : ℕ) := width (Word k (Fin d))
abbrev m (k : ℕ) := width (Fisher.Vec (w k))
abbrev Addr (k : ℕ) := Fin (2^w k)
abbrev Letters (k d : ℕ) := Word k (Fin d)

variable {k d : ℕ}

theorem cap (k : ℕ) : k ≤ 2^w k := by sorry

def address (i : Fin k) : Addr k := Fin.castLE (cap k) i

def images (g : Perm k) : Fisher.Vec (w k) := fun i =>
  if h : i.val < k then address (g ⟨i.val,h⟩) else i

theorem images_address (g : Perm k) (i : Fin k) :
    images g (address i) = address (g i) := by sorry

theorem images_mul (g h : Perm k) : images (g*h) = images g ∘ images h := by sorry

theorem images_one (k : ℕ) : images (1 : Perm k) = id := by sorry

def imagePerm (g : Perm k) : Equiv.Perm (Addr k) where
  toFun := images g
  invFun := images g⁻¹
  left_inv i := by
    change (images g⁻¹ ∘ images g) i = _
    rw [← images_mul,inv_mul_cancel,images_one]
    rfl
  right_inv i := by
    change (images g ∘ images g⁻¹) i = _
    rw [← images_mul,mul_inv_cancel,images_one]
    rfl

theorem images_injective (k : ℕ) : Function.Injective (images (k := k)) := by sorry

def inCode (u : ℕ) (x : Letters k d) :=
  join (join (code x) (zeros (m k))) (zeros u)

def outCode (u : ℕ) (μ : Sorted k (Fin d)) (g : Perm k) :=
  join (join (code μ.val) (code (images g))) (zeros u)

def sortCost (k d : ℕ) := 1000000*k*(w d+w k+1)*(w k+1)^2

end FourierSchur.CosetCode

end
end

-- Fisher States
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Boundary labels and normalized target states

The source needs only the list starts. Every other physical wire starts
at zero. The target has an absolute image at each address, the original
list starts and all-zero work registers.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.Model
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical ComplexConjugate

variable {w m n u : ℕ}

abbrev Labels (w : ℕ) := {s : Vec w // Boundaries s}
abbrev wires (w m u : ℕ) := width (Vec w × Vec w)+width (Bundle w m)+u

def xorSelected (z x : Bits n) (s : Finset (Fin n)) : Bits n :=
  fun i => if i ∈ s then x i ^^ z i else x i

theorem xor_partial (z : Bits n) (s : Finset (Fin n)) :
    ∃ c : Circuit n, c.length ≤ s.card ∧
      ∀ x, run c (ket x) = ket (xorSelected z x s) := by sorry

def basisBits (m u : ℕ) (s : Vec w) (v : Bits (width (Vec w))) : Bits (wires w m u) :=
  join (join (Fin.append (code s) v) (zeros (width (Bundle w m)))) (zeros u)

def source (m u : ℕ) (s : Labels w) : Space (wires w m u) :=
  ket (basisBits m u s.val (zeros _))

def dest (m u : ℕ) (s : Labels w) (p : Orders s.val) :=
  basisBits m u s.val (code (fun i => p.val i))

def target (m u : ℕ) (s : Labels w) : Space (wires w m u) :=
  ((Real.sqrt (Fintype.card (Orders s.val)) : ℂ))⁻¹ •
    ∑ p, ket (dest m u s p)

theorem join_eq {x x' : Bits n} {y y' : Bits m} :
    join x y = join x' y' ↔ x = x' ∧ y = y' := by sorry

theorem basis_eq (s t : Vec w) (x y : Bits (width (Vec w))) :
    basisBits m u s x = basisBits m u t y ↔ s = t ∧ x = y := by sorry

theorem dest_eq (s : Labels w) (p q : Orders s.val) :
    dest m u s p = dest m u s q ↔ p = q := by sorry

theorem dest_ne {s t : Labels w} (h : s ≠ t) (p : Orders s.val) (q : Orders t.val) :
    dest m u s p ≠ dest m u t q := by sorry

theorem source_inner (s t : Labels w) :
    ⟪source m u s,source m u t⟫_ℂ = if s = t then 1 else 0 := by sorry

theorem target_inner (s t : Labels w) :
    ⟪target m u s,target m u t⟫_ℂ = if s = t then 1 else 0 := by sorry

def seedMask (w m u : ℕ) : Bits (wires w m u) :=
  join (join (Fin.append (zeros (width (Vec w))) (code (id : Vec w)))
    (zeros (width (Bundle w m)))) (zeros u)

theorem xor_join (x z : Bits n) (y t : Bits m) :
    (fun i => join x y i ^^ join z t i) = join (fun i => x i ^^ z i) (fun i => y i ^^ t i) := by sorry

theorem xor_append (x z : Bits n) (y t : Bits m) :
    (fun i => Fin.append x y i ^^ Fin.append z t i) =
      Fin.append (fun i => x i ^^ z i) (fun i => y i ^^ t i) := by sorry

theorem prepare_id (w m u : ℕ) :
    ∃ c : Circuit (wires w m u), c.length ≤ wires w m u ∧
      ∀ s : Labels w, run c (source m u s) = ket (basisBits m u s.val (code (id : Vec w))) := by sorry

end FourierSchur.Fisher

end
end

-- Refine Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Wiring for appending and peeling one key bit

Within a word the new bit occupies the least significant wire.
The previous prefix is shifted by one wire position.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineShift
open RefineCode RefineKeys Model BitCircuit RoutingCircuit RoutingRecord
open FisherParallel (Raw)
open SortedJoin (code_word width_word pack key_pack update_pack key_cost)
variable {n d h : ℕ}

theorem pack_bit (x : Word h) (b : Bool) :
    (pack x b).val.testBit 0 = b := by sorry

theorem pack_cost (h : ℕ) :
    HasCost (fun x : Word h × Bool => pack x.1 x.2) 0 := by sorry

theorem unpack_cost (h : ℕ) :
    HasCost (fun x : Word (h+1) => x.val.testBit 0) 0 := by sorry

variable {X : Type}

theorem append_from (K : X → Keys n h) (z : X → Bits n) :
    From (fun x => (K x,z x)) (fun x => RefineKeys.append (K x) (z x)) 0 := by sorry

theorem recover_from (K : X → Keys n h) (z : X → Bits n) :
    From (fun x => RefineKeys.append (K x) (z x)) (fun x => (K x,z x)) 0 := by sorry

theorem wrap (z : X → Bits n) : From z (fun x => Raw.mk (z x)) 0 := by sorry

theorem unwrap (z : X → Bits n) : From (fun x => Raw.mk (z x)) z 0 := by sorry

theorem width_keys (n h : ℕ) : width (Keys n h) = n*h := by sorry

theorem width_records (n d : ℕ) :
    width (RefineCode.Data n d) = n*(Nat.clog 2 n + Nat.clog 2 n + Nat.clog 2 d) := by sorry

theorem width_tab (n : ℕ) : width (Tab n) = n*(Nat.clog 2 n + Nat.clog 2 n) := by sorry

theorem width_raw (n : ℕ) : width (Raw n) = n := by sorry

end FourierSchur.RefineShift

end
end

-- Label Conversion Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Address fields in the compact encoding

Coordinate fields in the original code fit [0,n). During conversion we
use one common width allowing the endpoint n. Cropping first checks the
range to specify a total circuit even on unused bit strings.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord

variable {n d : ℕ}

def expand (i : Fin n) : Index n := idx n i.val

def trim (hn : 0 < n) (i : Index n) : Fin n :=
  if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hn⟩

theorem trim_expand (hn : 0 < n) (i : Fin n) : trim hn (expand i) = i := by sorry

theorem expand_cost (n : ℕ) : HasCost (@expand n) (digits n*2) := by sorry

theorem trim_cost (hn : 0 < n) : HasCost (trim hn) (digits n * (4*digits n+8)) := by sorry

def coordinates (t : Tableau n d) : (Fin n → Index n) × (Fin n → Index n) :=
  (fun i => expand (raw t i).1.1, fun i => expand (raw t i).1.2)

def symbols (t : Tableau n d) : Fin n → Fin d := fun i => (raw t i).2

def splitInput (t : Tableau n d) := (coordinates t, symbols t)

def splitNodes (n : ℕ) := n*(digits n*2) + n*(digits n*2)
def fuseNodes (n : ℕ) := n*(digits n*(4*digits n+8) + digits n*(4*digits n+8))

theorem split_cost (n d : ℕ) :
    From (@cellInput n d) (@splitInput n d) (splitNodes n) := by sorry

theorem fuse_cost (n d : ℕ) (hn : 0 < n) :
    From (@splitInput n d) (@cellInput n d) (fuseNodes n) := by sorry

end FourierSchur.LabelConversion

end
end

-- Label Conversion Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Row and level offsets

Flattening an R by R array in row-major order makes the pair (row,rank)
a monotone key on the cells. Its lower and upper endpoints include
all earlier rows. These identities also cover empty rows and levels.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open Finset

variable {n R : ℕ}

/-- Flat address of row r and level k. -/
def slot (r k : Fin R) : Fin (R*R) := finProdFinEquiv (r,k)

def coord (j : Fin (R*R)) : Fin R × Fin R := finProdFinEquiv.symm j

@[simp]
theorem slot_coord (j : Fin (R*R)) : slot (coord j).1 (coord j).2 = j := by sorry

@[simp]
theorem coord_slot (r k : Fin R) : coord (slot r k) = (r,k) := by sorry

theorem slot_le {r s k l : Fin R} : slot r k ≤ slot s l ↔ r < s ∨ r = s ∧ k ≤ l := by sorry

theorem slot_lt {r s k l : Fin R} : slot r k < slot s l ↔ r < s ∨ r = s ∧ k < l := by sorry

/-- The only semantic constraints needed on a ranked cell list. -/
structure Layout (n R : ℕ) where
  row : Fin n → Fin R
  level : Fin n → Fin R
  sorted : Monotone (fun i => slot (row i) (level i))

namespace Layout

def address (t : Layout n R) (i : Fin n) := slot (t.row i) (t.level i)

theorem monotone (t : Layout n R) : Monotone t.address := by sorry

theorem row_mono (t : Layout n R) : Monotone t.row := by sorry

/-- The number of cells in all rows before r, including r=R. -/
def offset (t : Layout n R) (r : ℕ) : ℕ := #{i | (t.row i).val < r}

/-- Column at a zero-based index in the flat list. -/
def column (t : Layout n R) (i : Fin n) : ℕ := i.val - t.offset (t.row i).val

/-- Length at an occupied alphabet level, inclusive. -/
def length (t : Layout n R) (r k : Fin R) : ℕ :=
  #{i | t.row i = r ∧ t.level i ≤ k}

/-- Global position of the first cell with key at least j. -/
def start (t : Layout n R) (j : Fin (R*R)) : ℕ :=
  #{i | t.address i < j}

theorem offset_le (t : Layout n R) (r : ℕ) : t.offset r ≤ n := by sorry

theorem length_le (t : Layout n R) (r k : Fin R) : t.length r k ≤ n := by sorry

theorem start_le (t : Layout n R) (j : Fin (R*R)) : t.start j ≤ n := by sorry

theorem column_le (t : Layout n R) (i : Fin n) : t.column i ≤ i.val := by sorry

theorem offset_zero (t : Layout n R) : t.offset 0 = 0 := by sorry

theorem split (t : Layout n R) (r : Fin R) (p : Fin n → Prop) [DecidablePred p] :
    t.offset r.val + #{i | t.row i = r ∧ p i} =
      #{i | t.row i < r ∨ t.row i = r ∧ p i} := by sorry

theorem offset_succ (t : Layout n R) (r : Fin R) :
    t.offset (r.val+1) = t.offset r.val + t.length r ⟨R-1,by have := r.isLt; omega⟩ := by sorry

theorem offset_length (t : Layout n R) (r k : Fin R) :
    t.offset r.val + t.length r k = #{i | t.address i ≤ slot r k} := by sorry

theorem start_formula (t : Layout n R) (r k : Fin R) :
    t.start (slot r k) = t.offset r.val +
      if h : 0 < k.val then t.length r ⟨k.val-1,by omega⟩ else 0 := by sorry

theorem start_mono (t : Layout n R) : Monotone t.start := by sorry

theorem start_le_iff (t : Layout n R) (j : Fin (R*R)) (i : Fin n) :
    t.start j ≤ i.val ↔ j ≤ t.address i := by sorry

theorem offset_at (t : Layout n R) (i : Fin n) : t.offset (t.row i).val ≤ i.val := by sorry

theorem upper_last (t : Layout n R) (r k : Fin R) (i : Fin n)
    (hr : t.row i = r) (hi : t.address i ≤ slot r k)
    (hm : ∀ j, t.address j ≤ slot r k → j ≤ i) :
    t.length r k = t.column i + 1 := by sorry

end Layout
end FourierSchur.LabelConversion

end
end

-- Sign Post
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.4. A clean signed-transpose circuit on all Fourier output labels

The transpose acts first. The two subsequent row-reading phases are therefore
evaluated at the target label, as required in the coherent reduction.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPost
open scoped Classical
open Model GateBounds FourierCode NandCompiler Transpose
open SignPostSwap SignPostKeys

variable {n u : ℕ}

def oneCost (n : ℕ) := keyCost n + SignSort.cost n (keySize n)
def cost (n : ℕ) := 4*(code n).wires + 2*(384*oneCost n+3)

theorem cost_le (n : ℕ) :
    cost n ≤ 100000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3 := by sorry

theorem parity (b : Bool) (p : Pairs n) :
    (if SignSort.parity (keys b p) then (-1:ℂ) else 1) = (sigma (chosen p b) : ℂ) := by sorry

theorem phase (b : Bool) (hu : 16*oneCost n + 1 ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ 384*oneCost n+3 ∧ ∀ p,
      run c (clean _ u (ket ((code n).output p))) =
        (sigma (chosen p b) : ℂ) • clean _ u (ket ((code n).output p)) := by sorry

def coeff (p : Pairs n) : ℂ := ((sigma p.2.2.1 * sigma p.2.2.2 : ℝ) : ℂ)

theorem basis (n u : ℕ) (hu : cost n ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ p,
      run c (clean _ u (ket ((code n).output p))) =
        coeff (flip p) • clean _ u (ket ((code n).output (flip p))) := by sorry

theorem load_eq {I : Type} [Fintype I] {m : ℕ} (e : I ↪ Bits m) (x : I → ℂ) :
    load e x = ∑ i, x i • ket (e i) := by sorry

theorem post_at (y : Pairs n → ℂ) (p : Pairs n) :
    SignReduction.post y (flip p) = coeff (flip p) * y p := by sorry

theorem post_with_room (n u : ℕ) (hu : cost n ≤ u) :
    ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ y,
      run c (clean _ u (load (code n).output y)) =
        clean _ u (load (code n).output (SignReduction.post y)) := by sorry

theorem post (n : ℕ) :
    ∃ u : ℕ, u ≤ cost n ∧ ∃ c : Circuit ((code n).wires + u), c.length ≤ cost n ∧ ∀ y,
      run c (clean _ u (load (code n).output y)) =
        clean _ u (load (code n).output (SignReduction.post y)) := by sorry

/-- Row order and column order differ by a shape-dependent permutation.
Its two signs cancel, so the same product can be evaluated before the flip. -/
theorem coeff_flip (p : Pairs n) : coeff (flip p) = coeff p := by sorry

theorem post_twice (y : Pairs n → ℂ) : SignReduction.post (SignReduction.post y) = y := by sorry

end FourierSchur.SignPost

end
end

-- Sign Sort Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact input permutation sign for a Fourier register
Write the identity at every inactive record when forming the sorting keys.
Parity therefore agrees with the permutation at the live length, including
empty and singleton lengths. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignSort
open GateBounds Model Transpose RoutingCircuit
open NandCompiler (ket)
open BitCircuit (HasCost)
open scoped Classical
variable {n : ℕ}

def padded (x : Images n) := extend (Nat.lt_succ_iff.mp x.1.isLt) x.2

def slot (x : Images n) (i : Fin n) : BitVec (d (n+1)) :=
  toBits (padded x i).castSucc

theorem slot_val (x : Images n) (i : Fin n) : (slot x i).toNat = (padded x i).val := by sorry

theorem phase_value (x : Images n) :
    (if parity (slot x) then (-1 : ℂ) else 1) = (sign x.2 : ℂ) := by sorry

def chooseSlot (i : Fin n) (a : BitVec (d (n+1)) × BitVec (d (n+1))) :=
  if (toBits i.castSucc).ult a.1 then a.2 else toBits i.castSucc

theorem choose_cost (i : Fin n) :
    HasCost (chooseSlot i) (7*d (n+1)+9) := by sorry

def pos (i : Fin n) : Fin (n*4+1) := (finProdFinEquiv (i,(0:Fin 4))).succ

theorem choose_slot (i : Fin n) (x : Images n) :
    chooseSlot i (toBits (FourierCode.fields (FourierCode.images x) 0),
      toBits (FourierCode.fields (FourierCode.images x) (pos i))) = slot x i := by sorry

theorem slots (n : ℕ) :
    From (fun x : Images n => (FourierCode.code n).input x) slot (n*(7*d (n+1)+9)) := by sorry

def preCost (n : ℕ) := 100000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3

def fee (n : ℕ) := n*(7*d (n+1)+9) + cost n (d (n+1))

theorem fee_le (n : ℕ) :
    384*fee n+3 ≤ preCost n := by sorry

theorem pre_with_room (n u : ℕ) (hu : preCost n ≤ u) :
    ∃ c : Circuit ((FourierCode.code n).wires + u), c.length ≤ preCost n ∧
      ∀ x, run c (clean _ u (load (FourierCode.code n).input x)) =
        clean _ u (load (FourierCode.code n).input (SignReduction.pre x)) := by sorry

theorem pre (n : ℕ) :
    ∃ u : ℕ, u ≤ preCost n ∧ ∃ c : Circuit ((FourierCode.code n).wires + u),
      c.length ≤ preCost n ∧ ∀ x, run c (clean _ u (load (FourierCode.code n).input x)) =
        clean _ u (load (FourierCode.code n).input (SignReduction.pre x)) := by sorry

end FourierSchur.SignSort

end
end

-- Label Rank Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two uses of a sorted join in Lemma 4.5

Forward routing sends all equal ranks with their common payload into just
one dictionary slot. Reverse routing answers every cell's query from the
compact dictionary. Both directions sort only n + min(n,d) records. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits
open LabelRankJoin (Source)
open LabelRankCost (mass mass_ge budget_eq join_bound cast_bound)
variable {n d : ℕ}

def slot (j : Fin (min n d)) : Word (Nat.clog 2 (n+1)) :=
  ⟨j.val,(j.isLt.trans_le (min_le_left _ _)).trans_le
    ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

def gather (x : Fin n → Fin d) : Source (Nat.clog 2 (n+1)) (Nat.clog 2 d) n (min n d) :=
  (fun i => (rank x i,letter (x i)),slot)

def scatter (x : Fin n → Fin d) : Source (Nat.clog 2 (n+1)) (Nat.clog 2 d) (min n d) n :=
  (fun j => (slot j,(alphabet x j).2), rank x)

theorem alphabet_at (x : Fin n → Fin d) (i : Fin n) (j : Fin (min n d))
    (he : rank x i = slot j) : alphabet x j = (true,letter (x i)) := by sorry

theorem gather_eq (x : Fin n → Fin d) :
    LabelRankJoin.lookup (gather x) = alphabet x := by sorry

theorem scatter_eq (x : Fin n → Fin d) (i : Fin n) :
    (LabelRankJoin.lookup (scatter x) i).2 = letter (x i) := by sorry

abbrev initial (x : Fin n → Fin d) := (x,rank x)
abbrev compact (x : Fin n → Fin d) := (alphabet x,rank x)

theorem gather_cost (n d : ℕ) :
    From (initial (n:=n) (d:=d)) gather 2 := by sorry

theorem scatter_cost (n d : ℕ) :
    From (compact (n:=n) (d:=d)) scatter (min n d*2) := by sorry

theorem alphabet_cost (n d : ℕ) (hn : 2 ≤ n) :
    From (initial (n:=n) (d:=d)) compact (12000000 * mass n d) := by sorry

theorem scatter_output (n d : ℕ) (hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => LabelRankJoin.lookup (scatter x))
      (fun x => x) (n*(7*Nat.clog 2 d+9)) := by sorry

theorem backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => (alphabet x,rank x)) (fun x => x) (budget n d) := by sorry

end FourierSchur.LabelRank

end
end

-- Pulse Sparse Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix H.1. Inserting vacuum words and deleting them again

The first stable sort puts every stored label before the newly requested zeros
with the same address. An adjacent comparison retains just the first record
of each run. A second sort moves all holes to the end.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.PulseSparse

variable {p b m K : ℕ}

def sort (t : Table p b m) (i : Fin m) : Row p b :=
  let r := ofLex (unpack ((result t).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩))
  let c := ofLex r.2
  (c.1,(ofLex c.2).2)

theorem sort_spec (t : Table p b m) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, sort t i = t (σ i)) ∧
      Monotone (fun i => (sort t i).1) ∧
      (∀ i j, i ≤ j → (sort t i).1 = (sort t j).1 → σ i ≤ σ j) := by sorry

theorem finish (x : Modes p b) (S : Finset (Word p)) (t : Table p b m) (hs : S.card ≤ m)
    (sound : ∀ i, t i = blank p b ∨ ∃ a ∈ S, t i = (key a, x a))
    (hit : ∀ a ∈ S, ∃ i, t i = (key a, x a))
    (unique : ∀ i j a, (t i).1 = key a → (t j).1 = key a → i = j) :
    sort t = rows m x S := by sorry

def fresh (t : Table p b m) (i : Fin m) : Bool :=
  if h : i.val = 0 then true else decide ((t ⟨i.val-1,by omega⟩).1 < (t i).1)

theorem fresh_iff {t : Table p b m} (ho : Monotone (fun i => (t i).1)) (i : Fin m) :
    fresh t i = true ↔ ∀ j, j < i → (t j).1 < (t i).1 := by sorry

def clean (t : Table p b m) (i : Fin m) : Row p b :=
  if fresh t i then t i else blank p b

theorem clean_key (t : Table p b m) (i : Fin m) (a : Word p)
    (hi : (clean t i).1 = key a) : fresh t i = true ∧ (t i).1 = key a := by sorry

theorem clean_unique {t : Table p b m} (ho : Monotone (fun i => (t i).1))
    (i j : Fin m) (a : Word p) (hi : (clean t i).1 = key a) (hj : (clean t j).1 = key a) :
    i = j := by sorry

theorem first_exists {t : Table p b m} (ho : Monotone (fun i => (t i).1)) (a : Word p)
    (h : ∃ i, (t i).1 = key a) : ∃ i, fresh t i = true ∧ (t i).1 = key a := by sorry

def addr (a : Option (Word p)) : Word (p+1) := a.elim (stop p) key

def seeds (q : Requests p K) (b : ℕ) (j : Fin K) : Row p b := (addr (q j),0)

def join (t : Table p b m) (q : Requests p K) : Table p b (m+K) :=
  Fin.append t (seeds q b)

def expand (t : Table p b m) (q : Requests p K) : Table p b (m+K) :=
  sort (clean (sort (join t q)))

variable {x : Modes p b} {S : Finset (Word p)} {t : Table p b m}

theorem join_sound (ht : Rep x (support x) t) (q : Requests p K) (i : Fin (m+K)) :
    join t q i = blank p b ∨ ∃ a ∈ domain x q, (join t q i).1 = key a := by sorry

theorem join_hit (ht : Rep x (support x) t) (q : Requests p K) (a : Word p)
    (ha : a ∈ domain x q) : ∃ i, (join t q i).1 = key a := by sorry

theorem join_payload (ht : Rep x (support x) t) (q : Requests p K) (a : Word p)
    (i : Fin (m+K)) (hi : (join t q i).1 = key a)
    (hfirst : ∀ j, (join t q j).1 = key a → i ≤ j) : (join t q i).2 = x a := by sorry

theorem expand_exact (x : Modes p b) (q : Requests p K) (hm : (support x).card ≤ m) :
    expand (rows m x (support x)) q = rows (m+K) x (domain x q) := by sorry

def dropZero (t : Table p b m) (i : Fin m) : Row p b :=
  if decide (0 < (t i).2) then t i else blank p b

def compress (t : Table p b m) : Table p b m := sort (dropZero t)

theorem drop_key (i : Fin m) (a : Word p) (hi : (dropZero t i).1 = key a) :
    (t i).1 = key a := by sorry

theorem compress_exact (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m)
    (hx : support x ⊆ S) : compress (rows m x S) = rows m x (support x) := by sorry

def clip (t : Table p b (m+K)) (i : Fin m) : Row p b := t (Fin.castAdd K i)

theorem clip_rows (x : Modes p b) (S : Finset (Word p)) :
    clip (m := m) (K := K) (rows (m+K) x S) = rows m x S := by sorry

/-- The first row that would be discarded decides overflow. This comparison is
made on the union, so every possible change in selected labels preserves it. -/
def overflow (m K : ℕ) (t : Table p b (m+K)) : Bool :=
  if h : 0 < K then decide ((t ⟨m,by omega⟩).1 < stop p) else false

theorem overflow_rows (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m+K) :
    overflow m K (rows (m+K) x S) = decide (m < S.card) := by sorry

end FourierSchur.PulseSparse

end
end

-- Small Valid Tests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Local checks by pairs of small batches -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallValid
open SparseLookup RoutingRecord

abbrev Data (k : ℕ) := Array k (size k)
abbrev Chunks (k r m : ℕ) := Fin r → Fin m → Fin k
variable {k r m : ℕ} (c : Chunks k r m)

def Covers : Prop := ∀ i, ∃ a j, c a j = i

def stamp (i : Fin k) : Tag (bits k) :=
  ⟨i.val,by
    rw [depth_eq]
    exact i.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))⟩

theorem stamp_eq {i j : Fin k} : stamp i = stamp j ↔ i = j := by sorry

theorem stamp_lt {i j : Fin k} : stamp i < stamp j ↔ i < j := by sorry

def table (u : Rule) (y : Data k) (a : Fin r) : Table (depth (bits k)) m :=
  fun l => (updateKey u (y (c a l)),stamp (c a l))

def query (x : Data k) (b : Fin r) : Arr (depth (bits k)) m :=
  fun i => key (x (c b i))

def report (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) :=
  fetch (table c u y a) (query c x b) i

def result (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) : Bool :=
  accept u (stamp (c b i)) (x (c b i)) (report c u x y b a i)

def Comb (u : Rule) (f : Fin r → Bool) : Prop :=
  match u with
  | .unique => ∀ a, f a = true
  | _ => ∃ a, f a = true

def Pass (u : Rule) (x y : Data k) : Prop :=
  ∀ b i, Comb u (fun a => result c u x y b a i)

theorem report_hit (u : Rule) (x y : Data k) (b a : Fin r) (i : Fin m) :
    (report c u x y b a i).1 = true ↔
      ∃ l, updateKey u (y (c a l)) = key (x (c b i)) := by sorry

theorem payload {u : Rule} {x y : Data k} {b a : Fin r} {i : Fin m}
    (hh : (report c u x y b a i).1 = true) :
    ∃ l, updateKey u (y (c a l)) = key (x (c b i)) ∧
      (report c u x y b a i).2 = stamp (c a l) := by sorry

theorem pass_unique (hc : Covers c) (x : Data k) :
    Pass c .unique x x ↔ Function.Injective x := by sorry

theorem pass_cover (hc : Covers c) (x y : Data k) :
    Pass c .cover x y ↔ ∀ i, ∃ j, y j = x i := by sorry

theorem pass_prev (hc : Covers c) (x : Data k) (hx : Function.Injective x) (z : Bool) :
    Pass c (.prev z) x x ↔
    ∀ i, edge z (x i) = 0 ∨ ∃ j < i, Prev z (x j) (x i) := by sorry

end FourierSchur.SmallValid

end
end

-- Sparse Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.3. Recover swap destinations from image lists

On each right child, form the successor table and double its stride d
times. This recovers the left child's images by a final batched lookup.
Recursive subcalls use the two recovered lists once each.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.SparseLookup
namespace FourierSchur.SparseInverse

variable {X A : Type} [Encoding A] {u : X → A} {w d l : ℕ}

theorem pair_zero {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v s) (g : From u z 0) :
    From u (fun x => (v x,z x)) s := by sorry

theorem stride_le (d z : ℕ) : 2+d*z+z ≤ 2+(d+1)*z := by sorry

def jumps (t : Word w → Word w) (l d j : ℕ) (i : Fin (2^d)) : Word w × Word w :=
  let v := addr w (l+i.val)
  (v,(step t l d)^[2^j] v)

theorem batch (t : X → Word w → Word w) (l d j : ℕ) (q : X → Arr w (2^d))
    (hl : l+2^d ≤ 2^w) (hd : From u (fun x => jumps (t x) l d j) 0)
    (hq : From u q 0) :
    From u (fun x i => (step (t x) l d)^[2^j] (q x i)) ((2^d+2^d)*rate w) := by sorry

theorem jump_cost (t : X → Word w → Word w) (l d j : ℕ) (hl : l+2^d ≤ 2^w) :
    From (fun x => images (t x) l d) (fun x => jumps (t x) l d j)
      (2 + j*((2^d+2^d)*rate w)) := by sorry

def parentLeft (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) : Word w :=
  images t l (d+1) ⟨i.val,by rw [pow_succ,mul_two]; omega⟩

theorem children (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) (l d : ℕ)
    (hl : l+2^(d+1) ≤ 2^w) :
    From (fun x => images (t x) l (d+1))
      (fun x => (images (t x) l d,images (t x) (l+2^d) d))
      (2 + (d+1)*((2^d+2^d)*rate w)) := by sorry

theorem digits (t : X → Word w → Word w) (l d : ℕ) :
    From (fun x => (digit (t x) l d,digit (t x) (l+2^d) d))
      (fun x => digit (t x) l (d+1)) 0 := by sorry

def charge (w d : ℕ) := 2*2^d*(d+1)^2*rate w

theorem split_bound (w d : ℕ) :
    2+(d+1)*((2^d+2^d)*rate w) + (charge w d + charge w d) ≤ charge w (d+1) := by sorry

theorem decode (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) (l d : ℕ)
    (hl : l+2^d ≤ 2^w) :
    From (fun x => images (t x) l d) (fun x => digit (t x) l d) (charge w d) := by sorry

theorem inverse (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    From (fun x i => block (t x) 0 (2^w) i) t (charge w w) := by sorry

end FourierSchur.SparseInverse

end
end

-- Tensor Pair Wire Zip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Reversible conversion between paired and single symbols -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
variable {l a : ℕ}

def zip (p : Letters l a) (i : Fin l) := (p.1 i,p.2 i)
def joinSymbols (p : Letters l a) (i : Fin l) := finProdFinEquiv (p.1 i,p.2 i)

theorem zip_cost : From (fun p : Letters l a => p) zip 0 := by sorry

theorem unzip_cost : From (@zip l a) (fun p => p) 0 := by sorry

end FourierSchur.TensorPairWire

end
end

-- Refine Match Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Error for arbitrary coherent inputs and approximate key amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped InnerProductSpace Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d : ℕ}

theorem column_error (l : Label n d) (L : ℕ) (f g : Keys n (4*L) → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∑ K, ‖f K - (Real.sqrt (weight (sites l) K):ℂ)‖^2 ≤ δ^2)
    (hg : ∑ K, ‖g K - (Real.sqrt (weight (consecutive l) K):ℂ)‖^2 ≤ δ^2) :
    ‖byKeys l f - byRef l g‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 + 2*δ := by sorry

theorem coherent (L : ℕ) (f g : Label n d → Keys n (4*L) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (sites l) K):ℂ)‖^2 ≤ δ^2)
    (hg : ∀ l, ∑ K, ‖g l K - (Real.sqrt (weight (consecutive l) K):ℂ)‖^2 ≤ δ^2)
    (ψ : Label n d → ℂ) :
    ‖(∑ l, ψ l • ∑ K, f l K • ket (code (sorted l K))) -
      (∑ l, ψ l • ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
        ∑ K, g l K • ket (code (data l,K,tab T)))‖ ≤
      ((n:ℝ)/((2:ℝ)^L)^2 + 2*δ) * ‖WithLp.toLp 2 ψ‖ := by sorry

end FourierSchur.RefineMatch

end
end

-- Uniform Digit Isometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical isometric implementation and erasure of a uniform digit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitIsometry
open Model NandCompiler UniformDigitCore UniformDigitPhase UniformDigit UniformDigitClean
open UniformDigitCoin (join_eq)
open RoutingRecord (Word)
open scoped InnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {n w m : ℕ}

/-- Isometric extension of prescribed orthonormal columns. -/
def extendCols (A : I → Space n)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space n where
  toFun β := ∑ i, β i • A i
  map_add' := by
    intro x y
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' := by
    intro β
    have ho : ∀ i j, i ≠ j → ⟪β i • A i, β j • A j⟫_ℂ = 0 := by
      intro i j he
      rw [inner_smul_left,inner_smul_right,hA,if_neg he,mul_zero,mul_zero]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, β i • A i‖^2 = _
    rw [pythagoras _ ho,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [norm_smul,mul_pow,← inner_self_eq_norm_sq (𝕜 := ℂ) (A i),hA,if_pos rfl]
      simp

theorem init_inner (x y : Word w) :
    ⟪init x m, init y m⟫_ℂ = if x = y then 1 else 0 := by sorry

theorem target_inner (x y : Word w) :
    ⟪target x m, target y m⟫_ℂ = if x = y then 1 else 0 := by sorry

def before (w m : ℕ) : EuclideanSpace ℂ (Word w) →ₗᵢ[ℂ] Space (size w m) :=
  extendCols (fun x => init x m) init_inner

def after (w m : ℕ) : EuclideanSpace ℂ (Word w) →ₗᵢ[ℂ] Space (size w m) :=
  extendCols (fun x => target x m) target_inner

/-- A general interface for the same diagonal-overlap argument in the
physical gate model. -/
theorem implement (c : Circuit n) (A B : I → Space n) (ρ : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0)
    (hB : ∀ i j, ⟪B i,B j⟫_ℂ = if i=j then 1 else 0)
    (hAB : ∀ i j, ⟪B i,run c (A j)⟫_ℂ = if i=j then (ρ i : ℂ) else 0)
    (hρ : ∀ i, 1 - δ^2/2 ≤ ρ i) :
    Implements c (extendCols A hA) (extendCols B hB) δ := by sorry

theorem zero_width (m : ℕ) : before 0 m = after 0 m := by sorry

theorem prepare (w b : ℕ) :
    Within (before w (steps b)) (after w (steps b)) (↑(cost w b + 14*w)) (((2:ℝ)^b)⁻¹^8) := by sorry

theorem erase (w b : ℕ) :
    Within (after w (steps b)) (before w (steps b)) (↑(cost w b + 14*w)) (((2:ℝ)^b)⁻¹^8) := by sorry

def C : ℕ := 200000 * 18^6 * 32^8 + 14

theorem cost_le {w b : ℕ} (hw : w ≤ b) :
    cost w b + 14*w ≤ C * (b+1)^14 := by sorry

theorem bounded (n b : ℕ) (hn : n ≤ 2^b) :
    let w := Nat.clog 2 n
    size w (steps b) ≤ 19*b+1 ∧
      Within (before w (steps b)) (after w (steps b))
        ((C * (b+1)^14 : ℕ) : ℝ) (((2:ℝ)^b)⁻¹^8) := by sorry

end FourierSchur.UniformDigitIsometry

end
end

-- Design SK
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Polynomial-length even words for an ordered two-qubit gate -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignSK
open Model DesignLocal

theorem depth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ n : ℕ, scale n ^ 2 ≤ δ ∧ (13:ℝ)^n ≤ (δ⁻¹)^2 := by sorry

variable {I : Type*} (S : I → UnitaryOn 2)

theorem quadratic (hs : ∀ i, special (S i)) (hc : closed S) (hd : dense S) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ K : ℕ, (K:ℝ) ≤ C*(δ⁻¹)^2 ∧ EvenCover S K δ := by sorry

theorem cover (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℕ, (K:ℝ) ≤ C*(δ⁻¹)^6 ∧ EvenCover S K δ := by sorry

end FourierSchur.DesignSK

end
end

-- Effective Library Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Iteration with a polynomial bound on intermediate tape lengths
The counter is a separate unary prefix on the wrapper's input.
Each invocation runs its own complete finite stack machine.
-/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryLoop
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryJoin
open EffectiveLibraryTime
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

def unary (k : ℕ) : Tape := List.replicate k (.bit false)

theorem unary_length (k : ℕ) : (unary k).length = k := by sorry

theorem unary_succ (k : ℕ) : unary (k+1) = Γ'.bit false :: unary k := by sorry

theorem unary_add (m n : ℕ) : unary (m+n) = unary m ++ unary n := by sorry

variable (A B : Machine)

def countBank (r : ℕ) := ins B (unary r)

def call : Frame A.tm (alphabet A B) (Mode A B) (State A B) :=
  { left A B with label := fun l => match l with
    | some v => .inl v
    | none => .inr (.inr .first) }

def memory (r : ℕ) : Storage (call A B) :=
  let s := storeL A B (countBank B r)
  ⟨s.store,s.at_index,s.update⟩

def running : Mode A B → Cmd A B
  | .inl l => (call A B).translate (A.tm.m l)
  | .inr (.inl _) => .halt
  | .inr (.inr .start) => .pop (.inr (.inr false))
      (fun _ a => (A.tm.initialState,B.tm.initialState,a))
      (.branch (fun v => decide (v.2.2 = some (.bit false)))
        (.push (.inr (.inl B.tm.k₀)) (fun _ => B.inputAlphabet.symm (.bit false)) (loop A B .start))
        (loop A B .finish))
  | .inr (.inr .finish) => takeOne A B (.inr (.inl B.tm.k₀)) B.inputAlphabet (loop A B .copy)
      (.load (fun _ => idle A B) .halt)
  | .inr (.inr .copy) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .copy)) (loop A B .strip)
  | .inr (.inr .strip) => takeOne A B (.inr (.inr true)) id
      (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
        (loop A B .strip)) (jump A B (.inl A.tm.main))
  | .inr (.inr .first) => takeOne A B (.inl A.tm.k₁) A.outputAlphabet
      (.push (.inr (.inr true)) (current A B) (loop A B .first)) (loop A B .second)
  | .inr (.inr .second) => takeOne A B (.inr (.inr true)) id
      (.push (.inr (.inr false)) (current A B) (loop A B .second)) (loop A B .finish)

def main : FinTM2 :=
  { machine A B 0 0 [] with k₁ := .inr (.inr false), m := running A B }

def repeater : Machine where
  tm := main A B
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

theorem finite (hA : ∀ i, Finite (A.tm.Γ i)) (hB : ∀ i, Finite (B.tm.Γ i)) :
    ∀ k, Finite ((repeater A B).tm.Γ k) := by sorry

abbrev steps := Runs (TM2.step (running A B))

variable (r : ℕ)

def stage (o : Op) (x y : Tape) : Cfg A B := atOp A B o (blank _) (countBank B r) x y

def feed (x y : Tape) : Cfg A B := atOp A B .strip (ins A y) (countBank B r) [] x

def start (x : Tape) : Cfg A B :=
  ⟨some (.inl A.tm.main),idle A B,banks A B (ins A x) (countBank B r) [] []⟩

def collect (x y : Tape) : Cfg A B := atOp A B .first (outs A x) (countBank B r) [] y

def stop (x : Tape) : Cfg A B := ⟨none,idle A B,banks A B (blank _) (blank _) x []⟩

theorem load (k : ℕ) (x : Tape) :
    steps A B (k+1) (stage A B r .start (unary k ++ .comma :: x) [])
      (stage A B (k+r) .finish x []) := by sorry

theorem check (x : Tape) :
    steps A B 1 (stage A B (r+1) .finish x []) (stage A B r .copy x []) := by sorry

theorem exit (x : Tape) : steps A B 1 (stage A B 0 .finish x []) (stop A B x) := by sorry

theorem enter (x y : Tape) :
    steps A B (x.length+1) (stage A B r .copy x y) (feed A B r (x.reverse ++ y) []) := by sorry

theorem inputA (x y : Tape) :
    steps A B (x.length+1) (feed A B r x y) (start A B r (x.reverse ++ y)) := by sorry

theorem runA {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B p (start A B r x) (collect A B r y []) := by sorry

theorem outputA (u x : Tape) :
    steps A B (u.length+1) (collect A B r u x) (stage A B r .second [] (u.reverse ++ x)) := by sorry

theorem deliver_output (x y : Tape) :
    steps A B (y.length+1) (stage A B r .second x y) (stage A B r .finish (y.reverse ++ x) []) := by sorry

theorem cycle {x y : Tape} {p : ℕ} (ha : Prints A x y p) :
    steps A B (p+2*(x.length+y.length)+5)
      (stage A B (r+1) .finish x []) (stage A B r .finish y []) := by sorry

theorem repeat_steps (f : Tape → Tape) (x : Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f^[i] x) (f^[i+1] x) p)
    (hb : ∀ i ≤ r, (f^[i] x).length ≤ b) :
    steps A B (r * (p + 4*b + 5) + 1)
      (stage A B r .finish x []) (stop A B (f^[r] x)) := by sorry

theorem evaluate (f : Tape → Tape) (x : Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f^[i] x) (f^[i+1] x) p)
    (hb : ∀ i ≤ r, (f^[i] x).length ≤ b) :
    Prints (repeater A B) (unary r ++ .comma :: x) (f^[r] x)
      (r+1+(r * (p+4*b+5)+1)) := by sorry

variable {ι : Type} {w : ι → ℕ} {x y : ι → Tape} {k : ι → ℕ}

/-- The loop body is a single polynomial-time program, reused for every
iteration. Its intermediate outputs must have polynomial length. -/
theorem bounded_iterate (hk : Writes w x (fun i => unary (k i))) (hy : Writes w x y)
    {f : Tape → Tape} (hf : Poly f) (P : Polynomial ℕ)
    (hb : ∀ i j, j ≤ k i → (f^[j] (y i)).length ≤ P.eval (w i)) :
    Writes w x (fun i => f^[k i] (y i)) := by sorry

end FourierSchur.EffectiveLibraryLoop

end

/-! # Arithmetic for polynomially bounded counters

The runtime measure is explicit. Conversion to unary, addition, and
multiplication below are intended for loop bounds and precision registers
of polynomially bounded value. Encoding the input and output in binary
does not convert this into a bit-complexity bound for large values.
-/

set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace FourierSchur.EffectiveLibraryArithmetic
open Computability Model.Generation EffectiveLibraryFrame EffectiveLibraryTime
open EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryOutput (poly_mono extend_time)
open Polynomial

variable {ι : Type} {w : ι → ℕ} {x y : ι → Tape} {m n : ι → ℕ}

def cut (after : Bool) : Reader Bool where
  initial := false
  next b s := b || decide (s = Γ'.comma)
  emit b s := if b = after ∧ s ≠ Γ'.comma then [s] else []
  finish _ := []

theorem cut_data (after b : Bool) (n : ℕ) :
    scan (cut after) b (unary n) = if b = after then unary n else [] := by sorry

theorem cut_pair (after : Bool) (m n : ℕ) :
    read (cut after) (unary m ++ .comma :: unary n) =
      if after then unary n else unary m := by sorry

def accumulate (t : Tape) : Tape := t ++ read (cut false) t

theorem poly_accumulate : Poly accumulate := by sorry

theorem accumulation (m n : ℕ) :
    accumulate^[n] (unary m ++ [.comma]) = unary m ++ .comma :: unary (n*m) := by sorry

theorem add (hm : Writes w x (fun i => unary (m i)))
    (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i + n i)) := by sorry

theorem mul (hm : Writes w x (fun i => unary (m i)))
    (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i * n i)) := by sorry

/-- Ordinary binary increment with a one-bit carry. -/
def increment : Reader Bool where
  initial := true
  next c x := match x with
    | .bit b => c && b
    | _ => false
  emit c x := match x with
    | .bit b => [.bit (b ^^ c)]
    | _ => [x]
  finish b := if b then [.bit true] else []

theorem pass (s : List Bool) :
    scan increment false (s.map Γ'.bit) = s.map Γ'.bit := by sorry

theorem positive_increment (u : PosNum) :
    scan increment true ((encodePosNum u).map Γ'.bit) = (encodePosNum u.succ).map Γ'.bit := by sorry

def binary (n : ℕ) := (encodeNat n).map Γ'.bit

theorem binary_increment (n : ℕ) : read increment (binary n) = binary (n+1) := by sorry

theorem count_binary (n : ℕ) : (read increment)^[n] [] = binary n := by sorry

theorem encode (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unsigned (n i)) := by sorry

def peel : Reader Bool where
  initial := false
  next _ _ := true
  emit b a := if b then [a] else []
  finish _ := []

theorem peel_tail (x : Tape) : read peel x = x.tail := by sorry

theorem poly_drop (n : ℕ) : Poly (fun x => x.drop n) := by sorry

def leading : Reader Bool where
  initial := true
  next b x := b && decide (x = Γ'.bit false)
  emit b x := if b ∧ x = Γ'.bit false then [x] else []
  finish _ := []

theorem first_run (n : ℕ) (x : Tape) :
    read leading (unary n ++ Γ'.bit true :: x) = unary n := by sorry

theorem extract_count (n : ℕ) :
    read leading ((unsigned 1 ++ Flip.description n).drop FlipTM.pre.length) = unary n := by sorry

/-- Reuse the actual precision counter of the one-gate generator. -/
theorem decode (h : Writes w x (fun i => unsigned (n i))) (P : Polynomial ℕ)
    (hb : ∀ i, n i ≤ P.eval (w i)) : Writes w x (fun i => unary (n i)) := by sorry

theorem binary_add (hm : Writes w x (fun i => unsigned (m i)))
    (hn : Writes w x (fun i => unsigned (n i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, m i ≤ P.eval (w i)) (hq : ∀ i, n i ≤ Q.eval (w i)) :
    Writes w x (fun i => unsigned (m i + n i)) := by sorry

theorem binary_mul (hm : Writes w x (fun i => unsigned (m i)))
    (hn : Writes w x (fun i => unsigned (n i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, m i ≤ P.eval (w i)) (hq : ∀ i, n i ≤ Q.eval (w i)) :
    Writes w x (fun i => unsigned (m i * n i)) := by sorry

end FourierSchur.EffectiveLibraryArithmetic

end

/-! # Signed integer operations for counters of polynomial magnitude -/

noncomputable section
namespace FourierSchur.EffectiveLibrarySigned
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryArithmetic EffectiveLibraryLoop

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {m n : ι → ℕ} {u v : ι → ℤ}

theorem repeated_tail (m n : ℕ) :
    (read peel)^[n] (unary m) = unary (m-n) := by sorry

theorem sub (hm : Writes w x (fun i => unary (m i))) (hn : Writes w x (fun i => unary (n i))) :
    Writes w x (fun i => unary (m i - n i)) := by sorry

/-- Difference of two nonnegative counters. -/
def Rep (w : ι → ℕ) (x : ι → Tape) (f : ι → ℤ) : Prop :=
  ∃ a b : ι → ℕ, Writes w x (fun i => unary (a i)) ∧ Writes w x (fun i => unary (b i)) ∧
    ∀ i, f i = (a i : ℤ) - b i

theorem Rep.add (hu : Rep w x u) (hv : Rep w x v) : Rep w x (fun i => u i + v i) := by sorry

theorem Rep.neg (hu : Rep w x u) : Rep w x (fun i => -u i) := by sorry

theorem Rep.mul (hu : Rep w x u) (hv : Rep w x v) : Rep w x (fun i => u i * v i) := by sorry

def signReader (b : Bool) : Reader (Option Bool) where
  initial := none
  next s a := some (s.getD (decide (a = Γ'.bit b)))
  emit s a := match s with
    | none => []
    | some true => [a]
    | some false => if a = .comma then [.comma] else []
  finish _ := []

theorem sign_bits (b t : Bool) (xs : List Bool) :
    scan (signReader b) (some t) (xs.map Γ'.bit ++ [.comma]) =
      if t then xs.map Γ'.bit ++ [.comma] else [.comma] := by sorry

def part (b : Bool) (u : ℤ) : ℕ := if decide (u < 0) = b then u.natAbs else 0

theorem sign_read (b : Bool) (u : ℤ) :
    read (signReader b) (signed u) = unsigned (part b u) := by sorry

theorem bounded_rep (hu : Writes w x (fun i => signed (u i))) (P : Polynomial ℕ)
    (h : ∀ i, (u i).natAbs ≤ P.eval (w i)) : Rep w x u := by sorry

def nonemptyReader : Reader Bool where
  initial := false
  next _ _ := true
  emit _ _ := []
  finish b := [.bit b]

theorem sign_write (m : ℕ) : read nonemptyReader (unary m) = [.bit (decide (0 < m))] := by sorry

theorem Rep.signed_output (hu : Rep w x u) : Writes w x (fun i => signed (u i)) := by sorry

theorem signed_add (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, (u i).natAbs ≤ P.eval (w i)) (hq : ∀ i, (v i).natAbs ≤ Q.eval (w i)) :
    Writes w x (fun i => signed (u i + v i)) := by sorry

theorem signed_mul (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) (P Q : Polynomial ℕ)
    (hp : ∀ i, (u i).natAbs ≤ P.eval (w i)) (hq : ∀ i, (v i).natAbs ≤ Q.eval (w i)) :
    Writes w x (fun i => signed (u i * v i)) := by sorry

end FourierSchur.EffectiveLibrarySigned

end

/-! # Unconditional single-request synthesis over the effective library -/
noncomputable section
namespace FourierSchur.EffectiveLibrarySynthesis
open Model Library EffectiveLibrary EffectiveLibraryOutput

variable {G : Alphabet}

theorem per_request (hG : Good G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Witness G c 11 r C D ∧ Fixed D := by sorry

theorem arbitrary_error (hG : Good G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Circuit n) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ D : Circuit (n+1), Allowed G D ∧ Fixed D ∧ C.length ≤ D.length ∧
        (D.length:ℝ) ≤ K * C.length * Real.log ((C.length:ℝ) / ε)^11 ∧
        Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) ε := by sorry

end FourierSchur.EffectiveLibrarySynthesis

end

/-! # Generation of padded families with an unchanged gate list -/

noncomputable section
namespace FourierSchur.EffectiveLibraryWidth
open Model Model.Generation Control Computability Library EffectiveLibrary
open EffectiveLibraryScan EffectiveLibraryTime EffectiveLibraryArithmetic

def grow : Reader Bool :=
  { increment with
    emit := fun c x => match x with
      | .comma => (if c then [Γ'.bit true] else []) ++ [.comma]
      | _ => increment.emit c x
    finish := fun _ => [] }

theorem unchanged (t : Tape) : scan grow false t = t := by sorry

theorem scan_bits (xs : List Bool) (c : Bool) (t : Tape) :
    scan grow c (xs.map Γ'.bit ++ Γ'.comma :: t) =
      scan increment c (xs.map Γ'.bit) ++ Γ'.comma :: t := by sorry

theorem grow_header (n : ℕ) (t : Tape) :
    read grow (unsigned n ++ t) = unsigned (n+1) ++ t := by sorry

theorem preserves_description {n p : ℕ} {g : Gate n} {s : Tape} (h : Describes p g s) :
    Describes p (placeGate (flat n 1) g) s := by sorry

theorem preserves_list {n p : ℕ} {C : Circuit n} {ts : List Tape}
    (hs : List.Forall₂ (Describes p) C ts) :
    List.Forall₂ (Describes p) (place (flat n 1) C) ts := by sorry

theorem uniform_flag {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C) :
    Generation.Uniform params (fun i => width i + 1)
      (fun i => place (flat (width i) 1) (C i)) := by sorry

/-- For a target family already over the library, a single polynomial-time
machine handles all instances, accuracy requests, and matrix precisions.
It adds an idle flag, even if the width itself has a long encoding. -/
theorem uniform_allowed {G : Alphabet} {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C)
    (ha : ∀ i, Allowed G (C i)) :
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G 1 0 t.2 (C t.1) (D t) := by sorry

end FourierSchur.EffectiveLibraryWidth

end
end

-- SK Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Obtaining the library's integer input from the efficient gate hypothesis -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKAccess
open Model Generation EffectiveLibrary EffectiveLibraryOutput EffectiveLibraryFrame Library
variable {G : Alphabet}

def Printed {k : ℕ} (hk : k=1 ∨ k=2) (U : UnitaryOn k)
    (Y : ℕ → Numerators k) : Prop :=
  ∃ (M : Machine) (P : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ p, Prints M (request p) (unsigned k ++ record (canonical hk U) (Y p))
      (P.eval (1+p))

theorem one_gate (he : Efficient G) {k : ℕ} (hk : k=1 ∨ k=2) (U : UnitaryOn k)
    (hU : U ∈ G k) :
    ∃ Y : ℕ → Numerators k, (∀ p, Accurate U (Y p) p) ∧ Printed hk U Y := by sorry

theorem library (h : Good G) :
    ∃ Y : ∀ k, UnitaryOn k → ℕ → Numerators k, ∀ k, ∀ U ∈ G k,
      (∀ p, Accurate U (Y k U p) p) ∧ (∀ hk, Printed hk U (Y k U)) := by sorry

theorem fixed (h : Good G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Fixed D ∧ Witness G c 11 r C D := by sorry

end FourierSchur.SKAccess

end
end

-- Phase Log Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Forward and inverse phase correction with per-call errors

The reverse schedule uses the same retained parameters and toggles
inversion. Local estimates are only needed on the ideal forward input
of each call. The physical space can include arbitrary clean workspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogInverse
open PhaseLogCalls PhaseLogRetained PhaseLogResult PhaseLogHecke PhaseLogComplete
open HeckeEncoding Matrix Set

def flip (q : Query) : Query := ⟨q.parameter,q.conjugate,!q.inverse⟩

def backwards (l : List Query) : List Query := l.reverse.map flip

theorem reverse_length (l : List Query) : (backwards l).length = l.length := by sorry

theorem reverse_inside {h : ℝ} {l : List Query} (hl : Inside h l) :
    Inside h (backwards l) := by sorry

theorem reverse_retained (h : ℝ) (n p : ℕ) :
    backwards (program n p h) = (backwards (program n p (-1))).map (scale (-h)) := by sorry

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem gate_flip (S : ℝ → Matrix ι ι ℂ) (q : Query) :
    gate S (flip q) = (gate S q)ᴴ := by sorry

theorem run_reverse (S : ℝ → Matrix ι ι ℂ) (l : List Query) :
    run S (backwards l) = (run S l)ᴴ := by sorry

omit [DecidableEq κ] in
theorem norm_embed (J : Matrix κ ι ℂ) (hj : Jᴴ * J = 1) (X : Matrix ι α ℂ) :
    ‖J * X‖ = ‖X‖ := by sorry

theorem reverse_error (H : Matrix κ κ ℂ) (hu : Hᴴ * H = 1) (X Y : Matrix κ α ℂ) :
    ‖Hᴴ * Y - X‖ = ‖H * X - Y‖ := by sorry

theorem clm_reverse (H : Matrix κ κ ℂ) (hu : Hᴴ * H = 1) (X Y : Matrix κ α ℂ) :
    ‖(Matrix.toEuclideanLin (Hᴴ * Y - X)).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin (H * X - Y)).toContinuousLinearMap‖ := by sorry

theorem inverse {k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ} {n p : ℕ} {h ε : ℝ}
    (hε : 0 ≤ ε) (hu : (applied S n p h)ᴴ * applied S n p h = 1)
    (he : Accurate T (applied S n p h) h ε) :
    ‖(Matrix.toEuclideanLin (run (fun a : ℝ => S a) (backwards (program n p h)) *
      atParameter T h - atParameter T 0)).toContinuousLinearMap‖ ≤ ε := by sorry

def circuit (V : Query → Matrix κ κ ℂ) : List Query → Matrix κ κ ℂ
  | [] => 1
  | q::l => circuit V l * V q

/-- X is the current ideal trajectory on the allowed input space.
    J embeds it into the physical machine with clean workspace. -/
def Local (S : ℝ → Matrix ι ι ℂ) (J : Matrix κ ι ℂ) (V : Query → Matrix κ κ ℂ)
    (δ : ℝ) : List Query → Matrix ι α ℂ → Prop
  | [], _ => True
  | q::l, X => (V q)ᴴ * V q = 1 ∧ ‖V q * (J * X) - J * (gate S q * X)‖ ≤ δ ∧
      Local S J V δ l (gate S q * X)

variable {S : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ} {V : Query → Matrix κ κ ℂ}
  {δ ε : ℝ} {l : List Query} {X Y : Matrix ι α ℂ}

theorem telescope (hl : Local S J V δ l X) :
    (circuit V l)ᴴ * circuit V l = 1 ∧
    ‖circuit V l * (J * X) - J * (run S l * X)‖ ≤ l.length * δ := by sorry

theorem both_directions (hj : Jᴴ * J = 1) (hl : Local S J V δ l X)
    (he : ‖run S l * X - Y‖ ≤ ε) :
    ‖circuit V l * (J * X) - J * Y‖ ≤ l.length * δ + ε ∧
    ‖(circuit V l)ᴴ * (J * Y) - J * X‖ ≤ l.length * δ + ε := by sorry

end FourierSchur.PhaseLogInverse

end
end

-- Phase Log Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Prefix selection in the transported paired-word basis

The classical sectors are indexed just by their total content. The
preservation assumption concerns physical generators on the two words.
There is no assumption on individual basis vectors or on their phases.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogPrefix
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogJucys
open Matrix

variable {k d : ℕ} {T : Realization k d} {t : ℝ} {b : Bool} {n : ℕ}

theorem sandwich (ht : 0 < t) (T : Realization k d) (b : Bool) (i : Fin k)
    (R : Matrix (Register k d) (Register k d) ℂ) (hc : Commute R (J T b i t)) :
    Commute ((W T t (principal t d))ᴴ * R * W T t (principal t d))
      (diagonal (PhaseLogJucys.scalar (d:=d) t b i)) := by sorry

theorem entry_equal {B : Matrix (Labels k d) (Labels k d) ℂ} (ht : 0 < t)
    (hc : ∀ i : Fin k, i.val < n → Commute B (diagonal (PhaseLogJucys.scalar (d:=d) t b i)))
    {x y : Labels k d} (h : B x y ≠ 0) : statistic b n x = statistic b n y := by sorry

theorem commutes_projector (ht : 0 < t) (T : Realization k d)
    (R : Matrix (Register k d) (Register k d) ℂ)
    (hc : ∀ u : ℕ, u+1 < n → Commute R (side b (family t k d u))) (c : ℤ) :
    Commute (proj k d b n c) ((W T t (principal t d))ᴴ * R * W T t (principal t d)) := by sorry

def PreservesPrefix (T : Realization k d) (t : ℝ)
    (S : Matrix (Register k d) (Register k d) ℂ) : Prop :=
  ∀ b n c, ∀ u : ℕ, u+1 < n →
    Commute (atParameter T 0 * proj k d b n c * (atParameter T 0)ᴴ)
      (Sᴴ * side b (family t k d u) * S)

theorem pushforward {ι : Type*} [Fintype ι] [DecidableEq ι] {R S G : Matrix ι ι ℂ}
    (hu : Sᴴ * S = 1) (hc : Commute R (Sᴴ * G * S)) : Commute (S * R * Sᴴ) G := by sorry

theorem prefix_commutes (ht : 0 < t) {S : Matrix (Register k d) (Register k d) ℂ}
    (hu : Sᴴ * S = 1) (hp : PreservesPrefix T t S) (b : Bool) (n : ℕ) (c : ℤ) :
    let V := (W T t (principal t d))ᴴ * (S * atParameter T 0)
    Commute (proj k d b n c) (V * proj k d b n c * Vᴴ) := by sorry

end FourierSchur.PhaseLogPrefix

end
end

-- Init Halving
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (5.8) on the entire promised subspace

Labels of height at most r are common to the two alphabets j and c.
The row restriction keeps exactly the pairs of words on the first j
letters. Its adjoint implements zero extension back to the c letters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InitHalving
open Tableaux HeckeFactor Matrix AlphabetRestriction
open HeckeEncoding (Labels principal principal_pos)
open HeckePermutation (changeOfBasis forward)
open AlphabetMask (Pair)
variable {k r j c : ℕ} {t : ℝ}

def jump (h : r ≤ j) (p : Labels k r) : Labels k j :=
  ⟨⟨p.1.val,p.1.property.trans h⟩,p.2⟩

theorem jump_injective (k : ℕ) (h : r ≤ j) :
    Function.Injective (jump (k:=k) h) := by sorry

def pair (h : j ≤ c) (p : Pair k j) : Pair k c :=
  (includeWord (Fin.castLE h) p.1,includeWord (Fin.castLE h) p.2)

theorem pair_injective (k : ℕ) (h : j ≤ c) :
    Function.Injective (pair (k:=k) h) := by sorry

def keep (h : j ≤ c) : Matrix (Pair k j) (Pair k c) ℂ :=
  (1 : Matrix (Pair k c) (Pair k c) ℂ).submatrix (pair h) id

theorem keep_mul {I : Type} (h : j ≤ c) (M : Matrix (Pair k c) I ℂ) :
    keep h * M = M.submatrix (pair h) id := by sorry

theorem keep_iso (k : ℕ) (h : j ≤ c) :
    keep (k:=k) h * (keep (k:=k) h)ᴴ = 1 := by sorry

def block (hr : r ≤ j) (t : ℝ) : Matrix (Pair k j) (Labels k r) ℂ :=
  (encode k j t).submatrix id (jump hr)

theorem block_iso (k : ℕ) (hr : r ≤ j) (ht : 0 < t) :
    (block (k:=k) hr t)ᴴ * block (k:=k) hr t = 1 := by sorry

theorem forward_block (k : ℕ) (hr : r ≤ j) (t : ℝ) :
    changeOfBasis k j t * block hr 1 = block hr t := by sorry

def A (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) : Matrix (Pair k c) (Labels k r) ℂ :=
  changeOfBasis k c t * block (hr.trans hj) 1

def B (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) : Matrix (Pair k c) (Labels k r) ℂ :=
  (keep hj)ᴴ * (changeOfBasis k j t * block hr 1)

def scale (r : ℕ) (hj : j ≤ c) (t : ℝ) (p : Labels k r) : ℂ :=
  (coefficient p.1.val (principal t c) (Fin.castLE hj) : ℂ)

theorem A_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (A (k:=k) hr hj t)ᴴ * A (k:=k) hr hj t = 1 := by sorry

theorem B_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (B (k:=k) hr hj t)ᴴ * B (k:=k) hr hj t = 1 := by sorry

theorem restrict_A (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    keep (k:=k) hj * A (k:=k) hr hj t =
      changeOfBasis k j t * block hr 1 * diagonal (scale (k:=k) r hj t) := by sorry

theorem scale_real (k r : ℕ) (hj : j ≤ c) (t : ℝ) :
    (diagonal (scale (k:=k) r hj t))ᴴ = diagonal (scale (k:=k) r hj t) := by sorry

theorem overlap (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (A (k:=k) hr hj t)ᴴ * B (k:=k) hr hj t = diagonal (scale (k:=k) r hj t) := by sorry

end FourierSchur.InitHalving

end
end

-- Init Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 5.3. The regular action on an injective word

Fourier inversion in the actual Young orthogonal blocks gives the
matrix units. Evaluating those units on an injective word leaves just
one permutation, with the phase prescribed by (2.3).
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitSlots
open Tableaux HeckeTensor HeckeEncoding HeckeFactor HeckePermutation
open Matrix SlotBlocks Orthogonality

variable {k d : ℕ} {s : Shape k}

def groupElement (g : Perm k) : Blocks k :=
  fun a => complexify (YoungForm.young k).rho a g

def scale (s : Shape k) : ℂ :=
  weight (Fintype.card (SYT s)) (Fintype.card (Perm k))

theorem scale_ne (P : SYT s) : scale s ≠ 0 := by sorry

theorem real_F (l : FourierLabel k) (g : Perm k) :
    star (F k l g) = F k l g := by sorry

theorem delta (P Q : SYT s) (a : Shape k) (R S : SYT a) :
    unit P Q a R S = (1 : Matrix (FourierLabel k) (FourierLabel k) ℂ)
      ⟨a,R,S⟩ ⟨s,P,Q⟩ := by sorry

theorem fourier_unit (P Q : SYT s) :
    unit P Q = scale s • ∑ g : Perm k, (F k ⟨s,P,Q⟩ g) • groupElement g := by sorry

theorem group_action (T : Realization k d) (g : Perm k) (x : words k d) :
    T.L 1 (groupElement g) *ᵥ x = slots g x := by sorry

theorem group_entry (T : Realization k d) (g : Perm k) (x y : Word k d) :
    T.L 1 (groupElement g) x y = if x ∘ g = y then 1 else 0 := by sorry

def move (g : Perm k) (x : Word k d) : Word k d := x ∘ (g⁻¹ : Perm k)

theorem recover {x : Word k d} (hx : Function.Injective x) (g h : Perm k) :
    move g x ∘ h = x ↔ h = g := by sorry

theorem unit_entry (T : Realization k d) (P Q : SYT s) (g : Perm k)
    (x : Word k d) (hx : Function.Injective x) :
    T.L 1 (unit P Q) (move g x) x = scale s * F k ⟨s,P,Q⟩ g := by sorry

theorem encode_entry (p : Labels k d) (g : Perm k) (x : Word k d) (hx : Function.Injective x) :
    encode k d 1 (move g x,x) p =
      (Real.sqrt (Fintype.card (SSYT p.1.val d)) : ℂ)⁻¹ *
        (scale p.1.val * F k (includeLabel p) g) := by sorry

end FourierSchur.InitSlots

end
end
