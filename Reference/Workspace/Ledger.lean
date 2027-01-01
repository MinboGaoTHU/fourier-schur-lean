import Reference.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Reference.RepresentationTheory.SchurEncoding
import Reference.Uniformity.GeneratedCircuits
import Reference.SchurTransform.TrimmingCircuit
import Reference.Discretization.GridGroverInput
import Reference.CircuitPrimitives.WidthSubset
import Reference.AlphabetCircuits.DensePair
import Reference.RowOperations.RowRecursionPathRead
import Reference.SchurTransform.LabelConversion
import Reference.SchurTransform.MultisetShuffles
import Mathlib.Data.List.Dedup
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Recursion.RecursionNodeTreeCost
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Fourier.RestrictedTransform
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.AlphabetCircuits.GridSurround
import Mathlib.Algebra.Order.Floor.Semifield

-- Main Space Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous space and gate budgets for a reversible bilinear step -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.MainSpace

variable {v R k w T t n : ℕ}

/-- Capacity of one bank. -/
abbrev cells (v k : ℕ) := (v^k)^2

/-- Width of all live temporary registers in a call of height k. -/
def room (R w n : ℕ) := 512*(R+1)^2*(w+1)^2*n

/-- Preprocessing can occupy the part of the frame not dedicated to its output. -/
def prep (v R w n : ℕ) := room R w (v^2*n) - (R*(n*w)+R*(n*w))

theorem cells_succ (v k : ℕ) : cells v (k+1) = v^2*cells v k := by sorry

theorem room_up (h : 2 ≤ v) (R w n : ℕ) :
    4*room R w n ≤ room R w (v^2*n) := by sorry

theorem room_word (R w n : ℕ) :
    R*(n*w)+R*(n*w)+R*(n*w)+(n*w+n*w) ≤ room R w n := by sorry

theorem prep_room (hv : 2≤v) (R w n : ℕ) :
    R*(n*w)+R*(n*w)+prep v R w n = room R w (v^2*n) := by sorry

theorem prep_bound (hv : 2 ≤ v) (hc : v^2 ≤ R) (w n : ℕ) :
    2*((2+v^2*(2+52*(w+1)^2))*(R*n)) ≤ prep v R w n := by sorry

theorem post_bound (hc : v^2 ≤ R) (w n : ℕ) :
    (2+R*(2+52*(w+1)^2))*(v^2*n) ≤ room R w n := by sorry

theorem reusable (hv : 2 ≤ v) (ht : t ≤ room R w n) :
    R*(n*w)+R*(n*w) + max (prep v R w n)
      (R*(n*w) + max ((n*w+n*w) + max 0 (room R w n)) t) =
      room R w (v^2*n) := by sorry

theorem base_bound (R w : ℕ) : 26*(w+1)^2 ≤ room R w 1 := by sorry

/-- Length including both evaluation and erasure of each child. -/
def gate (v R w k : ℕ) :=
  (16384*(R+1)^2*(w+1)^2) * Rank.arithmetic v (2*R) (v^2+2) k

theorem gate_zero (v R w : ℕ) : 12*room R w 1+w ≤ gate v R w 0 := by sorry

theorem gate_step (ht : t ≤ room R w (cells v k)) :
    2*(12*prep v R w (cells v k)+(R*(cells v k*w)+R*(cells v k*w))) +
      (2*(R*(2*(12*0+(cells v k*w+cells v k*w)) + gate v R w k))+
      (12*t + cells v (k+1)*w)) ≤ gate v R w (k+1) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Space Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tensor powers absorb the cost of uncomputing recursive products. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainSpace
open Rank

variable {v w R S : ℕ}

def blockForm (f : Mat v →ₗ[ℚ] ℚ) : Mat (v*w) →ₗ[ℚ] Mat w where
  toFun X := combine f (X.submatrix finProdFinEquiv finProdFinEquiv)
  map_add' X Y := by
    ext i j
    change f _ = f _ + f _
    rw [← map_add]
    rfl
  map_smul' a X := by
    ext i j
    change f _ = a • f _
    rw [← map_smul]
    rfl

theorem tensor (A : HasAlgorithm v R) (B : HasAlgorithm w S) :
    HasAlgorithm (v*w) (R*S) := by sorry

theorem tensor_power (A : HasAlgorithm v R) (l : ℕ) :
    HasAlgorithm (v^l) (R^l) := by sorry

theorem blocked {τ : ℝ} (hτ : Rank.omega < τ) (d : ℕ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ ((d*R : ℕ) : ℝ) < (v : ℝ)^τ := by sorry

theorem padded {τ : ℝ} (hτ : Rank.omega < τ) (d : ℕ) (hd : 0 < d) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧
      ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
        (arithmetic v (d*R) c (Nat.clog v n) : ℝ) ≤ C * (n:ℝ)^τ := by sorry

end FourierSchur.MainSpace

end
end

-- Main Tensor Rank Three
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A strict cubic cap lets the physical implementation choose an exponent
at most three even when the requested exponent exceeds three. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainTensor
open Rank (Mat HasAlgorithm)

theorem rank_seven : HasAlgorithm 2 7 := by sorry

theorem cubic_cap : Rank.omega < 3 := by sorry

theorem dispatch_exponent {τ : ℝ} (hτ : Rank.omega < τ) : Rank.omega < min τ 3 := by sorry

end FourierSchur.MainTensor

end
end

-- Main Space Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padded product and final truncation costs -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainSpace

variable {v R M k w T t n p : ℕ}

theorem cells_cost (hc : v^2≤R) (k : ℕ) :
    cells v k ≤ Rank.arithmetic v (2*R) (v^2+2) k := by sorry

theorem total_room {R : ℕ} (hn : n^2≤M) (ht : t≤26*(w+1)^2) :
    M*w + M*w + max (4*M) (M*w + max (room R w M) ((2+t)*n*n)) ≤
      1024*(R+1)^2*(w+1)^2*M := by sorry

theorem total_cost (hc : v^2≤R) (hn : n^2 ≤ cells v k) (ht : t≤26*(w+1)^2) (hp : p≤w) :
    2*(12*(4*cells v k)+(cells v k*w+cells v k*w)) +
      (2*gate v R w k+(12*((2+t)*n*n)+n*(n*p))) ≤
      65536*(R+1)^2*(w+1)^2 * Rank.arithmetic v (2*R) (v^2+2) k := by sorry

theorem offset_exact (hv : 2≤v) (R w k : ℕ) :
    ∑ i ∈ Finset.range k, (R*(cells v i*w)+R*(cells v i*w)+R*(cells v i*w) +
        (cells v i*w+cells v i*w)) =
      (cells v k - 1) / (v^2 - 1) * ((3*R+2)*w) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Space Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closed forms for the depth, retained matrix banks and reversible
two-pass arithmetic count. The constants depend only on the fixed
bilinear scheme. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainSpace.Scale
variable {v n w R d p t : ℕ} {τ : ℝ}

def factor (R d : ℕ) := 65536*(R+1)^2*(d+1)^2

theorem precision (hv : 2 ≤ v) (n p d : ℕ) :
    p+d*Nat.clog v n + 1 ≤ (d+1)*(p+Nat.clog 2 n+1) := by sorry

theorem rate (hv : 2 ≤ v) (n p d R : ℕ) :
    65536*(R+1)^2*(p+d*Nat.clog v n+1)^2 ≤ factor R d * (p+Nat.clog 2 n+1)^6 := by sorry

theorem storage (hv : 2 ≤ v) (hn : 0<n) {t : ℕ}
    (ht : t ≤ 1024*(R+1)^2*(p+d*Nat.clog v n+1)^2*(v^Nat.clog v n)^2) :
    t ≤ (factor R d * v^2)*n^2*(p+Nat.clog 2 n+1)^6 := by sorry

theorem time (hv : 2 ≤ v) (hR : v^2 ≤ R) (d : ℕ) (hτ : Rank.omega < τ)
    (hr : ((2*R : ℕ):ℝ) < (v:ℝ)^τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n p t : ℕ}, 0<n →
      t ≤ 65536*(R+1)^2*(p+d*Nat.clog v n+1)^2 *
        Rank.arithmetic v (2*R) (v^2+2) (Nat.clog v n) →
      (t:ℝ) ≤ K*(n:ℝ)^τ*((p:ℝ)+↑(Nat.clog 2 n)+1)^6 := by sorry

end FourierSchur.MainSpace.Scale

end
end

-- Main Space Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Regrouping a packed matrix bank changes only the dependent wire type.
In both directions the physical gate reads the identical bit address. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainSpace
open Model SchurCode
variable {R m w : ℕ}

theorem flatten_bit (r : Fin R) (i : Fin m) (j : Fin w) :
    (finProdFinEquiv (finProdFinEquiv (r,i),j)).val =
      (finProdFinEquiv (r,finProdFinEquiv (i,j))).val := by sorry

theorem regroup (X : Fin (R*m) → Bits w) (i : Fin (R*(m*w))) :
    pack X ⟨i.val,by simpa only [Nat.mul_assoc] using i.isLt⟩ =
      pack (fun r => pack (fun j => X (finProdFinEquiv (r,j)))) i := by sorry

theorem unregroup (X : Fin R → Fin m → Bits w) (i : Fin (R*m*w)) :
    pack (fun r => pack (X r)) ⟨i.val,by simpa only [Nat.mul_assoc] using i.isLt⟩ =
      pack (fun j => X (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) i := by sorry

end FourierSchur.MainSpace

end
end

-- Main Tensor Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Capacity, precision and multiplicity of the actual tensor queries. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open RecursionNode (tensorCalls)
open LabelConversion (digits)
variable {a d s v R : ℕ}

def target (a s v : ℕ) := 12 * (a^2 / max 1 s + 2) * 2^v

theorem target_large (a s v : ℕ) : 10 ≤ target a s v := by sorry

def keys (a s v : ℕ) : List FourierSchur.Uniform.Instance :=
  (tensorCalls (max 1 s) a).map fun x => (x.1,x.2,3*target a s v)

theorem square_mem {x : ℕ × ℕ} (hx : x ∈ tensorCalls (max 1 s) a) : x.1 = x.2 := by sorry

theorem child_range (hi : (d,d) ∈ tensorCalls (max 1 s) a) :
    2 ≤ d ∧ d ≤ max 1 s ∧ d ≤ a^2 := by sorry

theorem target_digits (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    digits (target a s v) ≤ 3*R + 6 := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Sums
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! List identities and quantitative bounds for the physical recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open QueryPhysical Recursion
open RecursionNode (residueCost segmentList segment_cover tensorCalls invoice tensorRows node_bill rows_bill sum_list_get)
open MainTensor (keys)
variable {p J X : ℝ} {m w k : ℕ}
def pair (x : FourierSchur.Uniform.Instance) := (x.1,x.2.1)

theorem repeated {R : Type} [Semiring R] (f : ℕ → R) (bs : List ℕ) :
    ((bs.flatMap (fun b => List.replicate 30 b)).map f).sum = 30*(bs.map f).sum := by sorry

theorem key_pairs (b s d : ℕ) : (keys b s d).map pair = tensorCalls (max 1 s) b := by sorry

theorem residue_bound {b u R X t : ℕ} (hb : 2 ≤ b) (hp : 0 ≤ 2+p) (hu : u ≤ R)
    (ht : (t:ℝ) ≤ (((b^2/k:ℕ):ℝ)+2) * ((b:ℝ)^(2+p) * (X:ℝ))) :
    ((30 * (2*(u+1)+t):ℕ):ℝ) ≤ 30*residueCost p k b * ((2*(R+1+X):ℕ):ℝ) := by sorry

theorem build_node (calls ts : List ℕ)
    (hc : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (squares ts:ℝ) ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ ts, (b:ℝ) ≤ radius m w * J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = ts := by sorry

theorem combine {b g c : ℝ} {f : ℕ → ℕ → ℝ} {ts calls : List ℕ}
    (E : Node m w J) (hd : List.ofFn E.d = calls) (ht : List.ofFn E.a = ts)
    (hj : b ≤ J) (hg : g ≤ m*J)
    (hc : c ≤ g + ((tensorRows (segmentSize (radius m w) X) ts).map
      (RecursionNode.reserve b p f)).sum) :
    c + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Tensor Unique
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Distinct labels in the actual gate stream. Each last occurrence is
detected by a terminal scan, in time polynomial in the tape length. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model.Generation Computability EffectiveLibraryBits EffectiveLibraryBinary TMList
open A2TM

theorem rowsLength : Fast (fun r : Rows ℕ => r.vals.length) := by sorry

def keep (xs : List ℕ) (j : ℕ) : List ℕ :=
  let v := xs[j]?.getD 0
  if ((xs.drop (j+1)).filter (fun u => decide (v = u))).length = 0 then [v] else []

theorem keep_head (x : ℕ) (xs : List ℕ) :
    keep (x::xs) 0 = if x ∈ xs then [] else [x] := by sorry

theorem keep_tail (x : ℕ) (xs : List ℕ) (i : ℕ) :
    keep (x::xs) (i+1) = keep xs i := by sorry

theorem distinct (xs : List ℕ) :
    (List.range xs.length).flatMap (keep xs) = xs.dedup := by sorry

def step (x : Rows ℕ × List Bool) : Rows ℕ := ⟨keep x.1.vals x.2.length⟩

theorem step_fast : Fast step := by sorry

def unique (x : Rows ℕ) : Rows ℕ := ⟨x.vals.dedup⟩

theorem unique_fast : Fast unique := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Xor Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform row families with polynomially affordable enumeration -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.MainXor
open SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
open Polynomial (eval_add eval_mul eval_ofNat eval_one)

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_range_paid (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hk : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => unary (r q.1)))
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by sorry

theorem uniform_range_small (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Small r)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by sorry

theorem uniform_range_weak (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (t : ℕ) (hl : ∀ k, r k ≤ (1+(rows D r k).length)^t)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Stack Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Depth-first traversal with a fixed radix. One row per leaf prints the
opening actions of newly visited frames, the leaf itself and the closing
actions of the exhausted frames. This is a list equality, before running
any gates or imposing a promise on their inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.MainXor.Stack
variable {α : Type} {B k t x n : ℕ}

structure Words (α : Type) where
  before : ℕ → ℕ → ℕ → List α
  after : ℕ → ℕ → ℕ → List α
  leaf : ℕ → List α

namespace Words
variable (D : Words α)

def tree (B k x : ℕ) : List α :=
  Nat.rec (motive:=fun _ => ℕ → List α) D.leaf (fun h visit y =>
    (List.range B).flatMap fun r =>
      D.before h y r ++ visit (y*B+r) ++ D.after h y r) k x

theorem tree_zero (B x : ℕ) : D.tree B 0 x = D.leaf x := by sorry

theorem tree_succ (B k x : ℕ) :
    D.tree B (k+1) x = (List.range B).flatMap (fun r =>
      D.before k x r ++ D.tree B k (x*B+r) ++ D.after k x r) := by sorry

def enter (B t h : ℕ) : List α :=
  if t%B^h = 0 then D.before h (t/B^h/B) (t/B^h%B) else []

def leave (B t h : ℕ) : List α :=
  if t%B^h+1 = B^h then D.after h (t/B^h/B) (t/B^h%B) else []

def row (B k t : ℕ) :=
  (List.range k).reverse.flatMap (D.enter B t) ++ D.leaf t ++
    (List.range k).flatMap (D.leave B t)

theorem row_succ (B k t : ℕ) :
    D.row B (k+1) t = D.enter B t k ++ D.row B k t ++ D.leave B t k := by sorry

theorem grid (r n : ℕ) :
    List.range (r*n) = (List.range r).flatMap (fun i => (List.range n).map (i*n+·)) := by sorry

theorem frame (a b : List α) (g : ℕ → List α) (hn : 0<n) :
    (List.range n).flatMap (fun i => (if i=0 then a else []) ++ g i ++
      if i+1=n then b else []) = a ++ (List.range n).flatMap g ++ b := by sorry

theorem align (hB : 0<B) (k x r i : ℕ) (hr : r<B) (hi : i<B^k) :
    D.row B (k+1) (x*B^(k+1)+(r*B^k+i)) =
      (if i=0 then D.before k x r else []) ++ D.row B k ((x*B+r)*B^k+i) ++
      if i+1=B^k then D.after k x r else [] := by sorry

theorem flatten (hB : 0<B) (k x : ℕ) :
    D.tree B k x = (List.range (B^k)).flatMap (fun i => D.row B k (x*B^k+i)) := by sorry

theorem row_pos (hb : ∀ i, 0<(D.leaf i).length) (B k t : ℕ) : 0<(D.row B k t).length := by sorry

theorem room (hb : ∀ i, 0<(D.leaf i).length) (B k r : ℕ) :
    r ≤ ((List.range r).flatMap (D.row B k)).length := by sorry

end Words
end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Cost Math
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resource estimates for instantiated query lists, before attaching
the row and segment implementations. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.MainTensor
open RecursionNode (segmentList tensorCalls fourierList invoice)
open LabelConversion (digits)
variable {a s v R i : ℕ} {τ : ℝ}

namespace Segment

theorem child_mem (hi : 2 ≤ i) (h : i ∈ segmentList (max 1 s) (a^2)) :
    (i,i) ∈ tensorCalls (max 1 s) a := by sorry

end Segment
open Segment (child_mem)

theorem target_limit (a s v : ℕ) :
    (((a^2/max 1 s:ℕ):ℝ)+2) * (12/(target a s v:ℝ)) = ((2:ℝ)^v)⁻¹ := by sorry

theorem square_digits (hm : Nat.clog 2 a ≤ R) (hi : i ≤ a^2) :
    digits i ≤ 2*R+1 := by sorry

theorem child_log (hi : 2 ≤ i) (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) (ht : i ≤ a^2) :
    Real.log (2 * (i:ℝ) * ((3*target a s v:ℕ):ℝ)) ≤ ((5*R+9:ℕ):ℝ) := by sorry

theorem bounded_child_invoice (s a : ℕ) {f : ℕ → ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → f i i ≤ x) :
    invoice f (tensorCalls (max 1 s) a) ≤ 4 * ((((a^2/max 1 s:ℕ):ℝ)+1)*x) := by sorry

theorem cubic_majorant (ha : 2 ≤ a) (hτ : τ ≤ 3) (s b g : ℕ) :
    4*((((a^2/max 1 s:ℕ):ℝ)+1)*((a:ℝ)^3*(b:ℝ))) +
      (((a^2/max 1 s:ℕ):ℝ)+2)*((a:ℝ)^τ*(g:ℝ)) ≤
        (a:ℝ)^5 * (8*(b:ℝ)+2*(g:ℝ)) := by sorry

theorem sum_bound {f : ℕ → ℝ} {g : ℝ} (xs : List ℕ) (h : ∀ i ∈ xs, f i ≤ (i:ℝ)*g) :
    (xs.map f).sum ≤ (xs.sum:ℝ)*g := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to the exact tensor query stream. The machine takes
binary registers for the alphabet, segment length and site number. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.MainTensor
open SmallUniform A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_lt nat_le)
open RecursionNode (fourierList segmentList tensorCalls)
open FourierSchur.Uniform (Instance)
variable {H S E J : ℕ → ℕ}

theorem target_fast (ha : Fast H) (hs : Fast S) (hv : Small E) :
    Fast (fun z => target (H z) (S z) (E z)) := by sorry

def visits (i : ℕ) := if i ≤ 1 then 0 else 4
def heads (a s : ℕ) := a^2 / max 1 s * visits (max 1 s)
def count (a s : ℕ) := heads a s + visits (a^2 % max 1 s)
def keyFor (a s v i : ℕ) : Instance := (i,i,3*target a s v)
def address (a s v j : ℕ) : Instance :=
  if j < heads a s then keyFor a s v (max 1 s) else keyFor a s v (a^2 % max 1 s)
def lookup (a s v j : ℕ) : Instance :=
  if j < count a s then address a s v j else (0,0,0)

theorem visits_eq (i : ℕ) : fourierList i = List.replicate (visits i) (i,i) := by sorry

theorem repeated_keys (i n : ℕ) :
    (List.replicate n i).flatMap fourierList = List.replicate (n * visits i) (i,i) := by sorry

theorem query_list (a s v : ℕ) :
    keys a s v = List.replicate (heads a s) (keyFor a s v (max 1 s)) ++
      List.replicate (visits (a^2 % max 1 s)) (keyFor a s v (a^2 % max 1 s)) := by sorry

theorem query_count (a s v : ℕ) : (keys a s v).length = count a s := by sorry

theorem query_index (a s v j : ℕ) : (keys a s v)[j]? =
    if j < count a s then some (lookup a s v j) else none := by sorry

theorem visits_fast (h : Fast H) : Fast (fun x => visits (H x)) := by sorry

theorem heads_fast (ha : Fast H) (hs : Fast S) :
    Fast (fun x => heads (H x) (S x)) := by sorry

theorem count_fast (ha : Fast H) (hs : Fast S) :
    Fast (fun x => count (H x) (S x)) := by sorry

theorem query_fast (ha : Fast H) (hs : Fast S) (hv : Small E) (hj : Fast J) :
    Fast (fun x => lookup (H x) (S x) (E x) (J x)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Live Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Zero spectators for the subset of occupied addresses.
This is the special case of PulseSlot.Visit.trim_pad that only needs
an injection fixing the public prefix, independent of any pulse visit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Control NandCompiler ShuffleLift PulseCompact
variable {n m k a : ℕ} {e : Layout n (k+m) a} {h : k ≤ n}
def keeps (h : k ≤ n) (e : Layout n (k+m) a) :=
  ∀ i : Fin k, e (.inl (Fin.castAdd m i)) = Fin.castLE h i

theorem kept_idle (he : keeps h e) {z : Fin (k+m) ⊕ Fin a}
    (hz : ∀ i : Fin k, z ≠ .inl (Fin.castAdd m i)) : ¬(e z).val < k := by sorry

theorem trim_ket (he : keeps h e) (x : Bits k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) (ket x)) = ReachPad h (ket x) := by sorry

theorem trim_pad (he : keeps h e) (x : Space k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) x) = ReachPad h x := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual query keys forget to the contractive list of Proposition 3.2.
The floor of the squared radius can be computed entirely with binary naturals. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open RecursionNode (tensorCalls invoice)
open Recursion (Node segmentSize radius weight)
open RecursionNode (childList)

def binarySegment (m w X : ℕ) := max 1 (min (w^2) m / X)

theorem binary_segment_fast {M H X : ℕ → ℕ} (hm : Fast M) (hw : Fast H) (hx : Fast X) :
    Fast (fun i => binarySegment (M i) (H i) (X i)) := by sorry

theorem radius_sq (m w : ℕ) : (radius m w)^2 = ((min (w^2) m:ℕ):ℝ) := by sorry

theorem binary_segment_eq (m w X : ℕ) :
    binarySegment m w X = segmentSize (radius m w) (X:ℝ) := by sorry

def dimensions (z : FourierSchur.Uniform.Instance) := (z.1,z.2.1)

def dispatch (w s : ℕ) (calls tensors : List (ℕ × ℕ)) : List FourierSchur.Uniform.Instance :=
  calls.map (fun c => (c.1,min w c.1,c.2)) ++
    tensors.flatMap (fun z => keys z.1 s z.2)

theorem dispatch_shape (w s : ℕ) (hs : 0 < s) (calls tensors : List (ℕ × ℕ)) :
    (dispatch w s calls tensors).map dimensions =
      childList w s (calls.map Prod.fst) (tensors.map Prod.fst) := by sorry

theorem dispatch_budget {m w : ℕ} {X p b : ℝ} (D : Node m w b)
    (hp : 0 < p) (hx : 1 < X) (hd : 16 * b ≤ X ^ (p/2))
    {calls tensors : List (ℕ × ℕ)} (hc : List.ofFn D.d = calls.map Prod.fst)
    (ht : List.ofFn D.a = tensors.map Prod.fst) :
    ((dispatch w (segmentSize (radius m w) X) calls tensors).map
      (fun z => weight p z.1 z.2.1)).sum ≤ 3 * weight p m w / 4 := by sorry

theorem dispatch_strict {m w : ℕ} {X b : ℝ} (D : Node m w b)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X)
    {calls tensors : List (ℕ × ℕ)} (hc : List.ofFn D.d = calls.map Prod.fst)
    (ht : List.ofFn D.a = tensors.map Prod.fst)
    {z : FourierSchur.Uniform.Instance} (hz : z ∈ dispatch w (segmentSize (radius m w) X) calls tensors) :
    2 ≤ z.1 ∧ z.1 < m ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 := by sorry

end FourierSchur.MainTensor

end
end
