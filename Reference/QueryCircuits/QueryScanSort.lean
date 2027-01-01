import Reference.Arithmetic.ConditionalProbabilities
import Reference.Encodings.RectCorner
import Reference.Foundations.RegisterBlocks
import Reference.Discretization.GridGroverInput
import Reference.QueryCircuits.QueryCapacityPackBase
import Mathlib.Data.Nat.Choose.Multinomial
import Reference.SchurTransform.LabelConversion
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.DyadicFlag
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.SchurTransform.TrimmingCircuit
import Reference.Foundations.CircuitModel
import Reference.Arithmetic.FisherSampling
import Reference.Synthesis.SolovayKitaev
import Reference.Interactions.ApproximateDesigns
import Reference.Interactions.PhaseLogarithm
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Fourier.RestrictedTransform
import Reference.Interactions.CommutatorIdentity
import Reference.SchurTransform.TrimmingCost
import Reference.Uniformity.LetterEncoding
import Reference.RowOperations.LastRow
import Reference.Fourier.CosetCircuits

-- Query Scan Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Stable routing and return of the scan fields -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

def rate₀ (n w : ℕ) := 2000000*(w+bits n+1)^3
def budget (n w : ℕ) := n * rate₀ n w

theorem budget_ge (n w : ℕ) : n ≤ budget n w := by sorry

theorem bill (n w d : ℕ) (hd : CosetCode.w d ≤ w+bits n) : sortCost n d ≤ budget n w := by sorry

theorem perm_id (z : Input n w) (h : n ≤ 1 ∨ w = 0) : perm z = Equiv.refl _ := by sorry

def src (z : Input n w) := z
def σ (z : Input n w) := small (perm z)

theorem sorted_from (hn : 0 < n) (w : ℕ) :
    From (@src n w) (fun z => (here z,σ z)) (3*budget n w) := by sorry

def digit (b : Bool) : Fin 2 := if b then 1 else 0

theorem digit_bit (b : Bool) : code (digit b) ⟨0,by decide⟩ = b := by sorry

theorem digit_cost : HasCost digit 0 := by sorry

end FourierSchur.QueryScan

end
end

-- Tensor Call Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Disintegrating arbitrary amplitudes over matrix controls -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control
open Tableaux (Word)
open SchurFront (VariableInput VarWord variableSource variableWord)
open ShuffleLift (slot)
open GridFlagAux (turn)
open scoped Classical

abbrev Raw (l a : ℕ) := ∀ k : Fin (l+1), Word k.val a → ℂ

variable {I : Type} [Fintype I] {l a t : ℕ}

def packed (x : Raw l a) : EuclideanSpace ℂ (VarWord l a) :=
  WithLp.toLp 2 fun y => x y.1 y.2

def weight (x : Raw l a) : ℂ := ‖packed x‖

theorem weight_sq (x : Raw l a) : ‖weight x‖^2 = ∑ k, ∑ y, ‖x k y‖^2 := by sorry

theorem weight_zero (x : Raw l a) : weight x = 0 ↔ x = 0 := by sorry

def vacuum (l a : ℕ) : VariableInput l a :=
  ⟨single (a:=a) (0 : Fin (l+1)) (fun _ => 1),by
    rw [single_norm]
    change (∑ _ : Word 0 a, ‖(1:ℂ)‖^2) = 1
    simp [Tableaux.Word]⟩

def normalize (x : Raw l a) : VariableInput l a :=
  if h : weight x = 0 then vacuum l a else
  ⟨(weight x)⁻¹ • x, by
    simp only [Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum,← weight_sq]
    rw [norm_inv,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]⟩

theorem factor (x : Raw l a) : weight x • (normalize x).val = x := by sorry

def vector (ha : 2 ≤ a) (x : Raw l a) : Space (InputWidth l a) :=
  ∑ k, ∑ y, x k y • ket (variableWord ha k y)

theorem vector_smul (ha : 2 ≤ a) (c : ℂ) (x : Raw l a) :
    vector ha (c • x) = c • vector ha x := by sorry

def physical (ha : 2 ≤ a) (p : I → Bits t) (x : I → Raw l a) : Space (t + InputWidth l a) :=
  ∑ i, slot (turn (flat t (InputWidth l a))) (p i) (vector ha (x i))

theorem assemble (ha : 2 ≤ a) (p : I → Bits t) (x : I → Raw l a)
    (μ : I → ℂ) (z : I → VariableInput l a) (hz : ∀ i, μ i • (z i).val = x i) :
    controlled p (variableSource ha ∘ z) μ = physical ha p x := by sorry

def transform (U : I → Mat a) (x : I → Raw l a) (i : I) : Raw l a :=
  fun k => SlotBlocks.tensor k.val (U i) (x i k)

theorem transform_factor {P : I → Mat a → Prop} (w : Data l a I P) (i : I) :
    w.weight i • (w.dst i).val = transform w.U (fun j => w.weight j • (w.src j).val) i := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Call Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Exact targets on every promised input -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Matrix
open Tableaux (Word)
open SchurFront (VariableInput)
open HighestWeight (powerMatrix powerMatrix_adjoint powerMatrix_mul powerMatrix_one)
open scoped Classical

variable {I : Type} [Fintype I] {l a k : ℕ} {P : I → Mat a → Prop}

theorem tensor_ip {U : Mat a} (hU : U ∈ unitaryGroup (Fin a) ℂ) (x y : Word k a → ℂ) :
    Coset.ip (SlotBlocks.tensor k U x) (SlotBlocks.tensor k U y) = Coset.ip x y := by sorry

theorem tensor_mass {U : Mat a} (hU : U ∈ unitaryGroup (Fin a) ℂ) (x : Word k a → ℂ) :
    (∑ y, ‖SlotBlocks.tensor k U x y‖^2) = ∑ y, ‖x y‖^2 := by sorry

def output (U : Mat a) (hU : U ∈ unitaryGroup (Fin a) ℂ) (x : VariableInput l a) :
    VariableInput l a :=
  ⟨fun k => SlotBlocks.tensor k.val U (x.val k),by
    simp only [tensor_mass hU]
    exact x.property⟩

/-- Every normalized input and promised set of unitaries determines a
joint test. The matrix on an unoccupied control is unrestricted. -/
def Data.ofUnitary (U : I → Mat a) (μ : I → ℂ) (hμ : ∑ i, ‖μ i‖^2 = 1)
    (x : I → VariableInput l a) (hp : ∀ i, μ i ≠ 0 → P i (U i))
    (hu : ∀ i, μ i ≠ 0 → U i ∈ unitaryGroup (Fin a) ℂ) : Data l a I P where
  U := U
  weight := μ
  norm := hμ
  src := x
  dst i := if h : μ i ≠ 0 then output (U i) (hu i h) (x i) else x i
  promise := hp
  step i hi k := by rw [dif_pos hi]; rfl

theorem Data.dst_unique {w : Data l a I P} {i : I} (hi : w.weight i ≠ 0)
    (hu : w.U i ∈ unitaryGroup (Fin a) ℂ) :
    w.dst i = output (w.U i) hu (w.src i) := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. The occupation coefficients of the joint row shuffle

The product of local multinomials is obtained by dividing the orbit of
the paired word by that of the row word. Empty rows contribute exactly one.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorFactor
open Coset TensorFiber TensorBundle Finset
open scoped Classical

variable {l a b : ℕ}

def cnt (w : Tags l a) (y : Data l a) (r : Fin (a+1)) (j : Fin a) :=
  #{i : Fin l | w.val i = r ∧ y i = j}

def len (w : Tags l a) (r : Fin (a+1)) := #{i : Fin l | w.val i = r}

theorem total (w : Tags l a) (y : Data l a) (r : Fin (a+1)) :
    ∑ j, cnt w y r j = len w r := by sorry

theorem stab (m : Sorted l (Fin b)) :
    Fintype.card (Stabilizer m) = ∏ r, Nat.factorial #{i : Fin l | m.val i = r} := by sorry

theorem freq (x : Word l (Fin b)) (r : Fin b) :
    #{i : Fin l | (sort x).val i = r} = #{i : Fin l | x i = r} := by sorry

theorem freq_pair (w : Tags l a) (y : Data l a) (r : Fin (a+1)) (j : Fin a) :
    #{i : Fin l | (sort (put w.val y)).val i = finProdFinEquiv (r,j)} = cnt w y r j := by sorry

theorem pair_stab (w : Tags l a) (y : Data l a) :
    Fintype.card (Stabilizer (sort (put w.val y))) =
      ∏ r, ∏ j, Nat.factorial (cnt w y r j) := by sorry

theorem factor (w : Tags l a) (y : Data l a) :
    Fintype.card (Stabilizer w) =
    Fintype.card (Stabilizer (sort (put w.val y))) *
      ∏ r, Nat.multinomial univ (cnt w y r) := by sorry

theorem card (w : Tags l a) (y : Data l a) :
    Fintype.card (Orbit (sort (put w.val y))) = Fintype.card (Orbit w) *
      ∏ r, Nat.multinomial univ (cnt w y r) := by sorry

theorem ratio (w : Tags l a) (y : Data l a) :
    (Fintype.card (Orbit (sort (put w.val y))) : ℝ) / Fintype.card (Orbit w) =
      ∏ r, (Nat.factorial (len w r) : ℝ) / ∏ j, (Nat.factorial (cnt w y r j) : ℝ) := by sorry

theorem root (w : Tags l a) (y : Data l a) :
    (Real.sqrt (Fintype.card (Orbit (sort (put w.val y)))) : ℂ) =
      (Real.sqrt (Fintype.card (Orbit w)) : ℂ) *
      ∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ) := by sorry

theorem quotient (w : Tags l a) (y : Data l a) :
    amp (Orbit w) / amp (Orbit (sort (put w.val y))) =
      ∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ) := by sorry

theorem normalized {w : Tags l a} {f : Data l a → ℂ} (hf : Fixed w f) (y : Data l a) :
    compress row val w f (sort (put w.val y)) =
      (∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ)) * f y := by sorry

/-! # Section 8. Removing the zero padding row and reading physical occupancies -/
open TensorPad

theorem counted (ha : 2 ≤ a) (t : T l a) (y : Data l a) (r j : Fin a) :
    cnt (tag ha t) y r.castSucc j =
      TensorRows.count (t.val.1,TensorCall.rows ha t.val,y) j r := by sorry

variable [NeZero a]

theorem sentinel (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    Nat.multinomial univ (cnt (tag ha t) (pad t z) (Fin.last a)) = 1 := by sorry

theorem drop (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    (∏ r, (Real.sqrt (Nat.multinomial univ (cnt (tag ha t) (pad t z) r)) : ℂ)) =
      ∏ r : Fin a, (Real.sqrt
        (Nat.multinomial univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ) := by sorry

theorem padded (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    compress row val (tag ha t) (f x t) (sort (put (tag ha t).val (pad t z))) =
      (∏ r : Fin a, (Real.sqrt
        (Nat.multinomial univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ)) *
        TensorCall.block x t.val z := by sorry

end FourierSchur.TensorFactor

end
end

-- Tensor Pad Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Clean attachment of the row tags, including the unused suffix -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorPad
open Tableaux (Word)
open TensorCall (Header header rows)
open SchurFront (VariableInput)
open BitCircuit RoutingCircuit NandCompiler GateBounds
open scoped Classical

variable {l a : ℕ}

def tagCost (l a : ℕ) := l*(4*bits (l+1)+5*bits (a+1)+9)
def rowCost (l a : ℕ) := l*(9*bits (a+l)+9)

theorem from_tags (ha : 2 ≤ a) :
    From (fun t : T l a => (t.val.1,rows ha t.val))
      (fun t => (tag ha t).val) (tagCost l a) := by sorry

theorem tag_bound (ha : 2 ≤ a) (hl : l ≤ a^2) {m : ℕ} (hm : m ≤ a+l) :
    bits m ≤ 2*(bits a+1) := by sorry

theorem row_charge [NeZero l] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*(rowCost l a+tagCost l a)+
      3*(2*width (Header l)+width (Fin (l+1))+l*(bits a+bits a+bits (a+1))) ≤
        100000*l*(bits a+1) := by sorry

variable [NeZero l]

theorem from_header (ha : 2 ≤ a) :
    From (fun t : T l a => header t.val) (fun t => (tag ha t).val)
      (rowCost l a + tagCost l a) := by sorry

theorem begin_pair (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : T l a × Word l a => ket (code (header p.1.val,p.1.val.1,p.2)))
      (fun p => ket (code ((header p.1.val,p.2),(tag ha p.1).val)))
      (100000*l*(bits a+1)) := by sorry

theorem start [NeZero a] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorCall.encoded (l:=l) ha)
      (fun x => ∑ t : T l a, ∑ y, f x t y • ket (code ((header t.val,y),(tag ha t).val)))
      (100000*l*(bits a+1)) := by sorry

end FourierSchur.TensorPad

end
end

-- Tensor Pad Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. The paired multiset is supported on valid row-count inputs -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorPad
open TensorBundle (row val put)
open SchurFront (VariableInput)
open TensorCall (rows)
open TensorFiber (compress)
open scoped Classical

abbrev Pairs (l a : ℕ) := Coset.Sorted l (Fin ((a+1)*a))

variable {l a : ℕ}

theorem row_mono (a : ℕ) : Monotone (row (a:=a)) := by sorry

theorem sort_row (μ : Pairs l a) :
    (Coset.sort (row ∘ μ.val)).val = row ∘ μ.val := by sorry

theorem active_slot (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a)
    (hr : row ∘ μ.val = (tag ha t).val) (i : Fin l) (hi : i.val < t.val.1.val) :
    (LabelConversion.slot (rows ha t.val i) (val (μ.val i))).val = (μ.val i).val := by sorry

variable [NeZero a]

theorem support_row (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    row ∘ μ.val = (tag ha t).val := by sorry

theorem support_word (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    ∃ z, val ∘ μ.val = pad t z := by sorry

theorem support (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    row ∘ μ.val = (tag ha t).val ∧
    TensorRows.Valid (t.val.1,rows ha t.val,val ∘ μ.val) := by sorry

end FourierSchur.TensorPad

end
end

-- Small Probability Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Each extra multiplication adds at most two units of truncation
error. All partial products stay in the unsigned fixed-point interval. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallProbability
open scoped Classical
variable {p : ℕ} {a b : Word p} {x y e f : ℝ}

structure Lower (a : Word p) (x e : ℝ) : Prop where
  valid : 0 ≤ x ∧ x ≤ 1
  low : (a.toNat:ℝ) ≤ x*2^p
  high : x*2^p - a.toNat ≤ e

theorem Lower.bound (h : Lower a x e) : a.toNat ≤ 2^p := by sorry

theorem Lower.floor (hx : 0 ≤ x ∧ x ≤ 1) (ha : a.toNat = ⌊x*2^p⌋₊) :
    Lower a x 1 := by sorry

theorem Lower.one (p : ℕ) : Lower (unit p) 1 0 := by sorry

theorem Lower.multiply (ha : Lower a x e) (hb : Lower b y f) :
    Lower (mul p a b) (x*y) (e+f+1) := by sorry

end FourierSchur.SmallProbability

end
end

-- Tensor Rows Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Computing a retained sorted multiset in a Boolean circuit.
The unsorted state can stay in place for the inverse shuffle. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit RoutingRecord NandCompiler
open LinearOccupationSort (sortBill)

variable {X : Type} {l m a : ℕ}

def keys (y : Source l a) := entries (bits (a*a)) (address y)

theorem key_order (ha : 2 ≤ a) (y : Source l a) :
    Tuple.sort (keys y) = perm y := by sorry

def fee (l m a : ℕ) :=
  sortBill l (4*bits m+5) (4*width (Fin a)+5) (bits m) (width (Fin a))

theorem fee_le (h : 2 ≤ l) (hl : l ≤ m) (ha : a ≤ m) :
    fee l m a ≤ 3000000*m*D m^6 := by sorry

theorem sort_cost (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (fun y : Source l a => y) sort (budget a) := by sorry

theorem copy_sorted (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun y : Source l a => ket (code y))
      (fun y => ket (code (y,sort y))) (210*budget a) := by sorry

theorem count_unsorted (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Padded (y x)) :
    From y (fun x => ((y x).1,counts (y x))) (2*budget a) := by sorry

end FourierSchur.TensorRows

end
end

-- Small Rows Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. A path lists cells in tableau order. Within a row, the last
entry has column one less than the row length. Nonexistent rows have
length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset
open LabelConversion (idx digits idx_val idx_le expand Index)
open SmallValid (Path chunks blocks spanSize)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ} {s : Shape k}

def records (P : Path k) : Table (digits k) k := fun i =>
  (expand (P.data i).1,idx k ((P.data i).2.val+1))

def profile (s : Shape k) (i : Fin k) : Index k := idx k (lengths s i.val)

theorem expand_inj (k : ℕ) : Function.Injective (@expand k) := by sorry

theorem ordered_path (T : SYT s) : Ordered (records (SmallValid.path T)) := by sorry

theorem matched (T : SYT s) (i : Fin k) :
    Match (records (SmallValid.path T)) (expand i) (profile s i) := by sorry

def group (hk : 0 < k) (a : Fin (blocks k)) (j : Fin (spanSize k)) :=
  expand (chunks hk a j)

theorem chunk_profile (hk : 0 < k) (T : SYT s) (a : Fin (blocks k)) :
    query hk (group hk a) (records (SmallValid.path T)) = profile s ∘ chunks hk a := by sorry

end FourierSchur.SmallRows

end
end

-- Coset First
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 4.1. A physical coset preparation with a dimension-independent
error guarantee on all superpositions of words. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetFirst
open Model NandCompiler Control BitCircuit RoutingCircuit Coset CosetCode
open CosetPhysical CosetRoute CosetBoundary
open ShuffleLift (slot)
open scoped Classical

variable {k d b r v G : ℕ}

def polynomial (b : ℕ) := 200000000000*(b+1)^3 + 10*Fisher.polynomial b

theorem budget_bound (k d b : ℕ) (hd : 2 ≤ d) (hb : w k ≤ b) :
    budget k d b ≤ k*w d*polynomial b := by sorry

/-- The stated precision and gate count in Lemma 4.1. The output
permutation is the image list, padded by singleton fixed points. -/
theorem coset (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ b, b ≤ Nat.clog 2 ⌈((k : ℝ)+2)/δ⌉₊ + 5 ∧
    ∃ u, u ≤ k*w d*polynomial b ∧ ∃ c : Circuit (n k d + m k + u),
      c.length ≤ k*w d*polynomial b ∧ (dagger c).length ≤ k*w d*polynomial b ∧
      ∀ a : Letters k d → ℂ,
        let input := ∑ x, a x • ket (inCode u x)
        let output := ∑ μ : Sorted k (Fin d), ∑ g : Perm k,
          fullJ a μ g • ket (outCode u μ g)
        ‖run c input - output‖ ≤ δ * ‖input‖ ∧
        ‖run (dagger c) output - input‖ ≤ δ * ‖input‖ := by sorry

end FourierSchur.CosetFirst

end
end

-- Decode Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Reversible transfer to and from the preparation registers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.DecodeBridge
open Model BitCircuit Control NandCompiler RoutingCircuit
open Tableaux hiding width
open LabelConversion (Packed digits tableau fullInput pack_cost_zero unpack_cost_zero)
open DecodeWiring (frame Frame fee)
open RefineCode (Label Data Tab data tab)
open FisherParallel (Raw)
open CosetCode (sortCost)
variable {n d a : ℕ}

structure Point (n d : ℕ) where
  l : SchurLabel n d
  T : SYT l.1
  support : Refines l.2.1 T

def Point.live (x : Point n d) : DecodeRoute.Live n d := ⟨tableau x.l,x.T,x.support⟩
def Point.pair (x : Point n d) : FourierLabel n := ⟨x.l.1,x.T,x.l.2.2⟩

abbrev Input (n d : ℕ) := Word n d × Frame n
abbrev Stage (n d a : ℕ) := ((Data n d × Tab n) × Raw a) × Tab n
abbrev O (n d : ℕ) := Packed n (LabelConversion.Record n d) × Packed n (Fin n × Fin n)
abbrev gap (n d : ℕ) := width (Input n d) - SchurCode.wires n d
abbrev Output (n d : ℕ) := O n d × Raw (gap n d)

def input (x : Point n d) : Input n d := (letters x.l.2.1,frame x.pair)
def staged (a : ℕ) (x : Point n d) : Stage n d a :=
  (((data (tableau x.l),tab x.T),⟨zeros a⟩),tab x.l.2.2)

def emptyTab (n : ℕ) : Tab n := fun i =>
  (⟨0,Nat.zero_lt_of_lt i.isLt⟩,⟨0,Nat.zero_lt_of_lt i.isLt⟩)

def init (a : ℕ) (l : SchurLabel n d) : Stage n d a :=
  (((data (tableau l),emptyTab n),⟨zeros a⟩),tab l.2.2)

def output (l : SchurLabel n d) : Output n d := (fullInput l,⟨zeros _⟩)

theorem empty_code (n : ℕ) : code (emptyTab n) = zeros (width (Tab n)) := by sorry

theorem input_width (n d : ℕ) : width (Input n d) = n*Nat.clog 2 d+(n*4+1)*digits n := by sorry

theorem output_width (n d : ℕ) : width (Output n d) = width (Input n d) := by sorry

def firstFee (n d : ℕ) :=
  2*(4*n*fee n)+DecodeRoute.bill n d+2

def lastFee (n d : ℕ) :=
  2*(2+sortCost n d)+(n*4+1)*(digits n*2+2)

theorem forward (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    From (@input n d) (staged a) (firstFee n d) := by sorry

theorem backward (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    From (@staged n d a) input (lastFee n d) := by sorry

theorem reset (n d a : ℕ) :
    From (@output n d) (init a) 4 ∧ From (@init n d a) output 2 := by sorry

def cost (n d a : ℕ) := 192*(firstFee n d + lastFee n d + 6) +
  width (Input n d) + width (Stage n d a)

theorem first (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    PhysicalRouting.Reversible (@input n d) (staged a) (cost n d a) := by sorry

theorem last (n d a : ℕ) :
    PhysicalRouting.Reversible (@output n d) (init a) (cost n d a) := by sorry

def padded {m k : ℕ} (e : m+k = width (Input n d)) (x : Bits m) : Bits (width (Input n d)) :=
  join x (zeros k) ∘ Fin.cast e.symm

def endCode (l : SchurLabel n d) :=
  padded (n:=n) (d:=d) (m:=SchurCode.wires n d) (k:=gap n d)
    (output_width n d) (SchurCode.output l)

theorem endCode_eq (l : SchurLabel n d) :
    code (output l) ∘ Fin.cast (output_width n d).symm = endCode l := by sorry

theorem startCode_eq (x : Point n d) :
    code (input x) = join (code (letters x.l.2.1))
      ((FourierCode.code n).output ⟨Fin.last n,x.pair⟩) := by sorry

theorem change_width {X A B : Type} [Encoding A] [Encoding B] {G i : ℕ}
    {f : X → A} {g : X → B} (h : PhysicalRouting.Reversible f g G) (e : width A = i) :
    ∃ c : Circuit (i+(width B+G)), c.length ≤ G ∧
      ∀ x, run c (CosetPhysical.front (code (f x) ∘ Fin.cast e.symm) (width B) G) =
        CosetPhysical.back (code (g x)) i G := by sorry

end FourierSchur.DecodeBridge

end
end

-- Init Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Collision flag and reversible initialization

A sorted word has no collisions just when its block-start map is the
identity. In this case the two sorted orderings uniquely recover the
permutation. In the other case we retain its full image register. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitRoute
open Tableaux BitCircuit CosetCode RoutingCircuit
open CosetBoundary (starts)
open CosetRoute (V small)
variable {k d : ℕ}

def payload (g : Perm k) (x : Word k d) : Word k d × Word k d × Bool × V k :=
  (x ∘ (g⁻¹ : Perm k),x,decide (¬ Function.Injective x),
    if Function.Injective x then (fun _ => 0) else images g)

def budget (k d : ℕ) := 5*CosetRoute.fee k d + 15*m k + 30

theorem bounded (hk : 2 ≤ k) (_hd : 2 ≤ d) :
    budget k d ≤ 100*sortCost k d := by sorry

theorem injective_iff (x : Word k d) :
    Function.Injective x ↔ starts (Coset.sort x) = id := by sorry

theorem neq_cost (b : ℕ) (y : Fin (2^b)) :
    HasCost (fun x => decide (x ≠ y)) (8*b+15) := by sorry

theorem flag (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Word k d => x) (fun x => decide (¬ Function.Injective x))
      (2+sortCost k d+CosetBoundary.cost k d+(8*m k+15)) := by sorry

theorem recover (g : Perm k) (x : Word k d) (hx : Function.Injective x) :
    Tuple.sort (Coset.move g x) * (Tuple.sort x)⁻¹ = g := by sorry

theorem forward (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun z : Perm k × Word k d => (images z.1,z.2))
      (fun z => payload z.1 z.2) (budget k d) := by sorry

theorem backward (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun z : Perm k × Word k d => payload z.1 z.2)
      (fun z => (images z.1,z.2)) (budget k d) := by sorry

end FourierSchur.InitRoute

end
end

-- Original Alphabet Directions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The finite list of rational projectors spans all infinitesimal directions -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def axial (i : ι) : Ray ι := ray (Pi.single i 1) 1 (by simp [dotProduct_single])

def tone : Bool → ℂ
  | false => 1
  | true => Complex.I

theorem tone_unit (b : Bool) : star (tone b) * tone b = 1 := by sorry

theorem tone_unit' (b : Bool) : tone b * star (tone b) = 1 := by sorry

def between (i j : ι) (h : i ≠ j) (b : Bool) : Ray ι :=
  ray (Pi.single i 1 + Pi.single j (tone b)) (1/2) (by
    simp [dotProduct_add,dotProduct_single,h,h.symm]
    rw [show conj (tone b) * tone b = 1 from tone_unit b]
    norm_num)

abbrev Tag (ι : Type) := ι × ι × Bool

def axis (t : Tag ι) : Ray ι :=
  if h : t.1 = t.2.1 then axial t.1 else between t.1 t.2.1 h t.2.2

omit [Fintype ι] in
theorem outer_single (i j : ι) (z w : ℂ) :
    vecMulVec (Pi.single i z) (Pi.single j w) = single i j (z*w) := by sorry

theorem axial_eq (i : ι) : (axial i).P = single i i 1 := by sorry

theorem between_eq (i j : ι) (h : i ≠ j) (b : Bool) :
    (between i j h b).P = (1/2 : ℂ) •
      (single i i 1 + single i j (star (tone b)) + (single j i (tone b) + single j j 1)) := by sorry

def velocity (H : Subgroup (GroupU ι)) : Submodule ℝ (Mat ι) where
  carrier := {X | ∀ c : Mat ι →L[ℝ] ℝ, Attained H (c.smulRight X)}
  zero_mem' := by
    intro c
    simpa using attained_zero H
  add_mem' := by
    intro A B a b c
    have e : c.smulRight (A+B) = c.smulRight A + c.smulRight B := by
      apply ContinuousLinearMap.ext
      intro X
      simp [smul_add]
    rw [e]
    exact attained_add H (a c) (b c)
  smul_mem' := by
    intro r X a c
    have e : c.smulRight (r • X) = (r • c).smulRight X := by
      apply ContinuousLinearMap.ext
      intro Y
      simp [smul_smul,mul_comm]
    rw [e]
    exact a _

variable (V : Submodule ℝ (Mat ι))
  (hv : ∀ t : Tag ι, Complex.I • (axis t).P ∈ V)
include hv

theorem diagonal_velocity (i : ι) : single i i Complex.I ∈ V := by sorry

theorem between_velocity (i j : ι) (h : i ≠ j) (b : Bool) :
    single i j (Complex.I * star (tone b)) + single j i (Complex.I * tone b) ∈ V := by sorry

theorem real_velocity (i j : ι) :
    single i j (1 : ℂ) + single j i (-1 : ℂ) ∈ V := by sorry

theorem imag_velocity (i j : ι) :
    single i j Complex.I + single j i Complex.I ∈ V := by sorry

theorem single_velocity (i j : ι) (z : ℂ) : skewProj ι (single i j z) ∈ V := by sorry

theorem skew_velocity (A : Mat ι) : skewProj ι A ∈ V := by sorry

omit hv in
theorem all_directions (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (hs : ∀ t : Tag ι, rotate (axis t) (4*angle) ∈ H) : Attained H (skewProj ι) := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Compiler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Assembly of the integer search algorithm for A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKCompiler
open Model Generation Library SpecialLibrary SKScales SKDictionary SKSelect SKBuild SKProgram
open LibrarySynthesis FlagPhase Control EffectiveLibrary

variable {G : Alphabet} {n k : ℕ}

/-- Fixed finite data: two tables and a letter used for padding. -/
structure Data (G : Alphabet) where
  sets : ∀ k, k = 1 ∨ k = 2 → Table (k+1)
  b : ℕ
  seed : ∀ k h, Seed G (sets k h) b
  letter : Gate 1
  mem : letter.U ∈ G letter.active

theorem fixed_data (hu : Universal G) (hc : Closed G) : Nonempty (Data G) := by sorry

abbrev Feed (n : ℕ) := ∀ g : Gate n, ℕ → Numerators g.active
abbrev Access := ∀ k : ℕ, UnitaryOn k → ℕ → Numerators k
def Reliable (G : Alphabet) (Y : Access) :=
  ∀ k, ∀ U ∈ G k, ∀ p, Accurate U (Y k U p) p

def source (Y : Access) (n : ℕ) : Read n :=
  SKEvaluate.eval fun g => Y g.active g.U

def localWord (B : Data G) (Y : Access) (k : ℕ) (hk : k=1 ∨ k=2)
    (A : ℕ → Numerators k) (N : ℕ) : Circuit (k+1) :=
  program (source Y (k+1)) (B.sets k hk) (fun p => SKFlagged.table (A p)) (Nat.log 2 N)

def bound (B : Data G) (N : ℕ) := B.b * (1 + Nat.log 2 N)^26

theorem local_correct (hc : Closed G) (B : Data G) {Y : Access} (hy : Reliable G Y)
    (hk : k = 1 ∨ k = 2) {U : UnitaryOn k} (A : ℕ → Numerators k)
    (ha : ∀ p, Accurate U (A p) p) (N : ℕ) :
    let w := localWord B Y k hk A N
    Allowed G w ∧ w.length ≤ bound B N ∧ Near (run w) (flagged U) (1 / (N+1:ℝ)) := by sorry

def step (B : Data G) (Y : Access) (A : Feed n) (N : ℕ) (g : Gate n) : Circuit (n+1) :=
  place (withFlag g.wires) (localWord B Y g.active g.arity (A g) N)

theorem step_correct (hc : Closed G) (B : Data G) {Y : Access} (hy : Reliable G Y)
    (g : Gate n) (A : Feed n) (ha : ∀ p, Accurate g.U (A g p) p) (N : ℕ) :
    Allowed G (step B Y A N g) ∧ (step B Y A N g).length ≤ bound B N ∧
    Implements (step B Y A N g) (clean n 1) ((clean n 1).comp g.act.toLinearIsometry)
      (1 / (N+1:ℝ)) := by sorry

end FourierSchur.SKCompiler

end
end

-- TM Div
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact polynomial-time Euclidean division of binary integers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TMDiv
open Computability EffectiveLibraryBits EffectiveLibraryBinary TMRequest
open Polynomial
open FlipTM (value)

abbrev State := Digits × ℕ × ℕ × ℕ

def advance (d q r : ℕ) (b : Bool) : ℕ × ℕ :=
  let t := 2*r + b.toNat
  if d = 0 then (0,t)
  else if d ≤ t then (2*q+1,t-d) else (2*q,t)

theorem identity (x d : ℕ) (b : Bool) :
    advance d (x/d) (x%d) b = ((2*x+b.toNat)/d, (2*x+b.toNat)%d) := by sorry

def step (s : State) : State :=
  (s.1.tail,s.2.1,advance s.2.1 s.2.2.1 s.2.2.2 (head s.1))

theorem fast_step : Fast step := by sorry

theorem step_spec (d : ℕ) (xs ys : Digits) :
    step^[xs.length] (xs.reverse ++ ys,d,0,0) =
      (ys,d,value xs / d,value xs % d) := by sorry

theorem bit_size (d q r : ℕ) (b : Bool) :
    size (advance d q r b).1 ≤ size q + 1 ∧ size (advance d q r b).2 ≤ size r + 1 := by sorry

theorem step_size (s : State) (j : ℕ) : size (step^[j] s) ≤ size s + 3*j := by sorry

theorem nat_div_mod : Fast (fun z : ℕ × ℕ => (z.1 / z.2, z.1 % z.2)) := by sorry

theorem nat_div : Fast (fun z : ℕ × ℕ => z.1 / z.2) := by sorry

theorem nat_mod : Fast (fun z : ℕ × ℕ => z.1 % z.2) := by sorry

def signed (x : ℤ) (b : ℕ) : ℤ :=
  if b = 0 then 0 else if x < 0 then -((↑((x.natAbs-1)/b + 1)):ℤ)
  else (x.natAbs / b : ℕ)

theorem signed_eq (x : ℤ) (b : ℕ) : signed x b = x / (b:ℤ) := by sorry

theorem fast_signed : Fast (fun z : ℤ × ℕ => signed z.1 z.2) := by sorry

theorem unsigned (x y : ℤ) :
    (if y < 0 then -signed x y.natAbs else signed x y.natAbs) = x/y := by sorry

theorem int_div : Fast (fun x : ℤ × ℤ => x.1 / x.2) := by sorry

theorem int_mod : Fast (fun x : ℤ × ℤ => x.1 % x.2) := by sorry

end FourierSchur.TMDiv

end
end

-- TM List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# TM2 map and flatMap, with a shared auxiliary tape
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι α β γ : Type} {w : ι → ℕ} {x aux : ι → Tape}
  {xs : ι → List Tape} {f : ι → Tape → Tape}

theorem writes_flatMap (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (xs i).flatMap (f i)) := by sorry

theorem writes_map (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => seq ((xs i).map (f i))) := by sorry

theorem writes_poly_items (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => g (pack (aux t.val.1) t.val.2)) := by sorry

theorem writes_poly_flatMap (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes w x (fun i => (xs i).flatMap (fun a => g (pack (aux i) a))) := by sorry

theorem writes_poly_map (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes w x (fun i => seq ((xs i).map (fun a => g (pack (aux i) a)))) := by sorry

variable [Data α] [Data β] [Data γ]

theorem item_size {b : β} {z : α × Rows β} (hb : b ∈ z.2.vals) :
    size (z.1,b) ≤ size z := by sorry

theorem fast_emit {g : α × β → Tape} (hg : Fast g) :
    Fast (fun z : α × Rows β => z.2.vals.flatMap (fun b => g (z.1,b))) := by sorry

theorem fast_flatMap {f : α × β → Rows γ} (hf : Fast f) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.flatMap (fun y => (f (z.1,y)).vals))) := by sorry

theorem fast_singleton : Fast (fun b : β => Rows.mk [b]) := by sorry

theorem fast_map {f : α × β → γ} (hf : Fast f) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.map (fun y => f (z.1,y)))) := by sorry

theorem fast_concat : Fast (fun z : Rows Tape => z.vals.flatten) := by sorry

end FourierSchur.TMList

end
end

-- Query Capacity Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Fitting a pulse to the reversible capacity router

The index set of *all* alphabet rectangles may be large. Only occupied
rectangles appear in the packed input. The embedding below assigns their
names and addresses. The circuit accepts every valid assignment, and
its control superposition does not have to be fixed in advance.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates Capacity CapacityCircuit CapacityOrder RoutingRecord
open CapacityPayload CapacityInput
variable {ι α : Type*} [Fintype ι] {M k b : ℕ}

theorem pack (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M)
    (v : ι → ℕ → Word b) :
    ∃ (x : Layout (2*M) b) (f : {i // 0 < m i} ↪ Fin (2*M)),
      (∀ i, x.len i ≤ M) ∧ (∀ i, x.len (f i) = m i.val) ∧
      (∀ i, x.value (f i) = v i.val) ∧ (∀ j ∉ Set.range f, x.len j = 0) := by sorry

theorem Pulse.pack [DecidableEq α] {p : ι → Rect (Sites k) α} (hp : Pulse p)
    (word : Sites k → α) (a d : Bool) (hk : k ≤ M) (v : ι → ℕ → Word b) :
    let m := fun i => occupied word a d (p i)
    ∃ (x : Layout (2*M) b) (f : {i // 0 < m i} ↪ Fin (2*M)),
      (∀ i, x.len i ≤ M) ∧ (∀ j ∉ Set.range f, x.len j = 0) ∧
      ∀ i, x.len (f i) = m i.val ∧ x.value (f i) = v i.val ∧
        let K := cap M (m i.val)
        f i ∈ bucket M x.len K ∧ rank x (stride K) (f i) < 4*M/K := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Circuit for the simultaneous cut keys

Site masks are static. A dynamic letter selects its half-open alphabet cell.
Inactive positions receive distinct keys with a separate validity bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryKey
open Finset RoutingCircuit BitCircuit QueryCapacity
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

abbrev Item (S : Type) (d : ℕ) := Rect S (Fin d) × Finset (Fin d)
abbrev Layer (S : Type) (d : ℕ) := List (Item S d)

abbrev Raw (n d : ℕ) := (Bool × Fin (n+1)) × BitVec (bits d) × BitVec (bits d)

def keyBits (n d : ℕ) := 1 + Nat.clog 2 (n+1) + (bits d + bits d)

def index (e : Fin n ≃ S) (A : Finset S) : Fin (n+1) :=
  if h : A.Nonempty then ((A.image e.symm).min' (h.image _)).castSucc else Fin.last n

def arms (row : Layer S d) (s : S) : Finset S :=
  univ.filter (fun t => ∃ r ∈ row, s ∈ r.1.sites ∧ t ∈ r.1.sites)

def side (row : Layer S d) (s : S) : Bool :=
  decide (∃ r ∈ row, s ∈ r.1.B)

def live (row : Layer S d) (s : S) : Bool :=
  decide (∃ r ∈ row, s ∈ r.1.sites)

def selectKey (i : Fin n) (id : Fin (n+1)) (u : Bool) (b : Bool)
    (s : Reg (bits d)) : Raw n d × Bool :=
  (if u && (s.2.1+1).ult s.2.2 then ((true,id),s.2)
    else ((false,i.castSucc),0,0), b)

def codeKey (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (i : Fin n) (j : Fin d) :=
  selectKey (d:=d) i (index e (arms row (e i))) (live row (e i)) (side row (e i)) (registers k j)

def encode (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (x : Fin n → Fin d) :
    Fin n → RoutingRecord.Word (keyBits n d) × Bool := fun i =>
  (RectMark.addr (codeKey e row k i (x i)).1,(codeKey e row k i (x i)).2)

def choiceFee (n d : ℕ) :=
  8 * (bits d+1)^2 + 4*bits d + 3*keyBits n d + 24

def rate (n d k : ℕ) := tableFee d k + choiceFee n d

theorem selectKey_cost (i : Fin n) (id : Fin (n+1)) (u b : Bool) (d : ℕ) :
    HasCost (selectKey (d:=d) i id u b) (choiceFee n d) := by sorry

theorem entry_cost (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (i : Fin n) :
    HasCost (fun j : Fin d =>
      (RectMark.addr (codeKey e row k i j).1,(codeKey e row k i j).2)) (rate n d k) := by sorry

theorem encode_cost (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) :
    From (fun x : Fin n → Fin d => x) (encode e row k) (n*rate n d k) := by sorry

end FourierSchur.QueryKey

end
end

-- Seed Neutral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The inner interval of matching pairs has zero total action -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedNeutral
open PrefixCoordinates MixedConnection TwistTree TwoGroupsFrameSites SeedFrame
open Finset

variable {k d : ℕ} {l : List (Fin k)} {r : Fin k} {f : V k d}

def outer (l : List (Fin k)) (r : Fin k) (f : V k d) (i j : Fin d) : V k d :=
  state l 1 (SeedFrame.fix r f i j)

def M (r : Fin k) (l : List (Fin k)) := (wrap l).support ∪ {(true,r)}

theorem leaf (x : Sites k) : (Site.leaf x).support = {x} := by sorry

theorem supp_cons (l : List (Fin k)) (r : Fin k) :
    (wrap (r::l)).support = {(false,r)} ∪ M r l := by sorry

theorem disjoint (hr : r ∉ l) : Disjoint ({(false,r)} : Finset (Sites k)) (M r l) := by sorry

theorem disjoint' (hr : r ∉ l) : Disjoint (wrap l).support ({(true,r)} : Finset (Sites k)) := by sorry

theorem frame (hr : r ∉ l) (hf : Spectator f (r::l)) :
    Frame Prod.fst {(false,r)} {(true,r)} false true (outer l r f) := by sorry

theorem vacuum (hr : r ∉ l) (f : V k d) :
    state (r::l) 1 f = ∑ j, outer l r f j j := by sorry

def TrivialOn (S : Finset (Sites k)) (Y : V k d) : Prop :=
  ∀ u v : Fin d, block Prod.fst S u v Y = 0

def Inner (l : List (Fin k)) (r : Fin k) (f : V k d) : Prop :=
  ∀ i j, TrivialOn (wrap l).support (outer l r f i j)

theorem extend (hr : r ∉ l) (hf : Spectator f (r::l)) (hi : Inner l r f) :
    Frame Prod.fst {(false,r)} (M r l) false true (outer l r f) := by sorry

theorem neutral (hl : l.Nodup) (hf : Spectator f l) :
    TrivialOn (wrap l).support (state l 1 f) := by sorry

theorem inside (hr : r ∉ l) (hl : l.Nodup) (hf : Spectator f (r::l)) : Inner l r f := by sorry

open SiteConnection TwistSites

theorem fixed (hr : r ∉ l) (hl : l.Nodup) (hf : Spectator f (r::l))
    {I : Finset (Fin d)} {t : TwistTree.Tree I} {h : ℝ} {W : O k d}
    (hw : Product Prod.fst (wrap l).support {(true,r)} h t W) (i j : Fin d) :
    W (outer l r f i j) = outer l r f i j := by sorry

end FourierSchur.SeedNeutral

end
end

-- Two Groups Lines
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The transported symmetric projector on two actual adjacent registers

For each basis vector we record a nonzero scalar relating the two
unnormalized projector columns. This proves equality of their ranges.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsLines
open Finset PrefixCoordinates TwoGroupsProjector TwoGroupsKet TwoGroupsSibling
open TwoGroupsExchange TwoGroupsFrameSites TwistTree MixedConnection

variable {k d : ℕ} {i j : Fin k} {b : Bool} {h : ℝ} {W : O k d}
  {t : TwistTree.Tree (univ : Finset (Fin d))}

def first (b : Bool) (i j : Fin k) : Sites k := (b, if b then j else i)
def second (b : Bool) (i j : Fin k) : Sites k := (b, if b then i else j)

theorem neq (b : Bool) (hij : i.val+1 = j.val) : first b i j ≠ second b i j := by sorry

def kets (b : Bool) (i j : Fin k) (w : Sites k → Fin d) :=
  ket (first b i j) (second b i j) w

theorem kets_frame (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    Frame Prod.fst {first b i j} {second b i j} b b (kets b i j w) := by sorry

theorem kets_swap (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    kets b i j w (w (second b i j)) (w (first b i j)) =
      e (w ∘ Equiv.swap (b,i) (b,j)) := by sorry

theorem kets_self (b : Bool) (i j : Fin k) (w : Sites k → Fin d) :
    kets b i j w (w (first b i j)) (w (second b i j)) = e w := by sorry

theorem rising (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,i) < w (b,j)) :
    W (e w + e (w ∘ Equiv.swap (b,i) (b,j))) =
      factor h • (e w + (Real.exp (-Real.pi*h) : ℂ) • e (w ∘ Equiv.swap (b,i) (b,j))) := by sorry

theorem falling (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,j) < w (b,i)) :
    W (e (w ∘ Equiv.swap (b,i) (b,j)) + e w) =
      factor h • (e (w ∘ Equiv.swap (b,i) (b,j)) + (Real.exp (-Real.pi*h) : ℂ) • e w) := by sorry

theorem same (b : Bool) (hij : i.val+1 = j.val)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,i) = w (b,j)) : W (e w) = e w := by sorry

theorem traceValue_ne {t : ℝ} (ht : 0 < t) : traceValue t ≠ 0 := by sorry

theorem lines (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W) :
    Lines W b i.val (Real.exp (-Real.pi*h)) := by sorry

end FourierSchur.TwoGroupsLines

end
end

-- Prefix Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3. The classical prefix algebra determines the deformed sectors

The input is an identity of physical operators. Only the pullback of
each adjacent generator is required to lie in its classical prefix
algebra. The conclusion concerns individual paired tableau diagrams.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PrefixSector

open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogJucys PhaseLogSectors
open PrefixCoordinates PrefixProjection PrefixWords Matrix

variable {k d n u : ℕ} {b : Bool} (T : Realization k d)

theorem beyond (t : ℝ) (k d : ℕ) (b : Bool) {u : ℕ} (hu : ¬ u+1 < k) :
    side b (family t k d u) = 1 := by sorry

theorem adjacent_commutes (b : Bool) (x : Labels k d) (hu : u+1 < n) :
    Commute (side b (family 1 k d u)) (P T b n x) := by sorry

theorem restriction {M : Matrix (Register k d) (Register k d) ℂ}
    (hm : op k d M ∈ algebra b n) :
    ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
      M * atParameter T 0 = atParameter T 0 * C ∧
      ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0 := by sorry

theorem sectors (T : Realization k d) {t : ℝ} {S : O k d}
    (hS : S ∈ unitary (O k d))
    (hG : ∀ (b : Bool) (n u : ℕ), u+1 < n → u+1 < k →
      star S * G t k d b u * S ∈ algebra b n) :
    Sectors t ((op k d).symm S * atParameter T 0) := by sorry

end FourierSchur.PrefixSector

end
end

-- Hodge Complement Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix D.3. Parallel membership flags for all row and column pairs

A single sorted join handles both positive and negative answers. Records
are packed by wiring their codes into a single unsigned word. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HodgeComplement
open BitCircuit RoutingCircuit SparseLookup GridFlagAux
variable {N : ℕ} {B : Type} [Encoding B]

def binary (x : B) : RoutingRecord.Word (width B) := (bitvec _ (code x)).toFin

theorem binary_injective : Function.Injective (binary (B:=B)) := by sorry

theorem binary_cost (B : Type) [Encoding B] :
    HasCost (binary (B:=B)) 0 := by sorry

def stamp (x q : Fin N → B) (i : Fin N) : Bool :=
  (SortedJoin.answer (merged (fun j => (binary (x j),binary (x j)))
    (fun j => binary (q j))) (Fin.natAdd N i)).1

theorem stamp_spec (x q : Fin N → B) (i : Fin N) :
    stamp x q i = true ↔ ∃ j, x j = q i := by sorry

def lookupCost (N b : ℕ) :=
  (N+N)*((b+1)*2) + SortedJoin.nodes b b (N+N)

theorem lookup_cost {A X : Type} [Encoding A] {u : X → A} {x q : X → Fin N → B}
    (hx : From u x 0) (hq : From u q 0) :
    From u (fun z => stamp (x z) (q z)) (lookupCost N (width B)) := by sorry

end FourierSchur.HodgeComplement

/-! # Appendix D.3. Gate budget for complementing either ordered word -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace FourierSchur.HodgeComplement
open CosetCode

def cmp (a b : ℕ) := 2*1+(2*(4*a+5)+(4*b+5)+2)+2

def sortCost (N a b : ℕ) := HodgePermuteSort.charge N (cmp a b) (1+(a+b))

def cost (N d v : ℕ) :=
  let a := w (v+N)
  let b := w (d+N)
  2 + (lookupCost N (a+b)) + sortCost N a b + 2 + N*(b*3)

theorem width_bound {N a : ℕ} (ha : a ≤ N) :
    w (a+N) ≤ Nat.clog 2 (N+1)+1 := by sorry

theorem padded_budget {N a b c : ℕ}
    (ha : a ≤ c+1) (hb : b ≤ c+1) (hc : w N ≤ c+1) :
    2 + (N+N)*SparseLookup.rate (a+b) + sortCost N a b + 2 + N*(b*3) ≤
      10000000000*(N+1)*(c+1)^3 := by sorry

theorem cost_bound (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    cost N d v ≤ 10000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.HodgeComplement

end
end

-- Hodge Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Coherent families of alternating input states -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec Model BitCircuit NandCompiler
open HodgeCode (ordered reg control)
variable {N d v : ℕ}

structure Config (N d v : ℕ) where
  k : ℕ
  n : ℕ
  hk : k ≤ N
  hn : n ≤ N
  size : k+n = N
  m : Word k v
  u : Word n v
  a : Word k d
  b : Word n d
  hm : Monotone m
  hu : Monotone u
  ha : ordered m a
  hb : ordered u b
  hf : full (Fin.append m u) (Fin.append a b)

def Config.C (i : Config N d v) := control i.hk i.hn i.m i.u i.a i.b

theorem Config.injective : Function.Injective (Config.C (N:=N) (d:=d) (v:=v)) := by sorry

instance : Fintype (Config N d v) := Fintype.ofInjective Config.C Config.injective

abbrev Input (N d v : ℕ) := {f : ∀ i : Config N d v, Word i.n d → ℂ //
  (∀ i, alt i.u (f i)) ∧ ∑ i, ∑ z, ‖f i z‖^2 = 1}

def source (hd : 2 ≤ d) (f : Input N d v) :=
  ∑ i, ∑ z, f.val i z • ket (reg hd i.C i.hn z)

def target (hd : 2 ≤ d) (f : Input N d v) :=
  ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • ket (reg hd i.C i.hk y)

end FourierSchur.HodgeData

end
end

-- Hodge Phase Math
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Relative parity of the two full rectangular fillings

The second padded word is addressed from the opposite end of the register.
Consequently the two live prefixes cover all N sites with no overlap. Both
sorts use the same reindexing, which conjugates the relative permutation. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePhase
open Tableaux RectSpec HodgeCode
open BitCircuit (width code Encoding)
open RefineSort (payload packed)
variable {N d v k n w : ℕ}

def reindex (h : k+n = N) : Fin (k+n) ≃ Fin N :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) Fin.revPerm)).trans
    (finSumFinEquiv.trans (finCongr h))

def read {α : Type} (k : Fin (N+1)) (x z : Fin N → α) (i : Fin N) :=
  if decide (i.castSucc < k) then x i else z i.rev

theorem read_at (hk : k ≤ N) (hn : n ≤ N) (h : k+n = N)
    (x : Word k d) (z : Word n d) (i : Fin (k+n)) :
    read ⟨k,Nat.lt_succ_of_le hk⟩ (CosetPad.pad hk x) (CosetPad.pad hn z) (reindex h i) =
    Fin.castLE (Nat.le_add_right d N) (Fin.append x z i) := by sorry

abbrev CellCode (N d v : ℕ) := Fin (v+N) × Fin (d+N)
abbrev length (N d v : ℕ) := width (CellCode N d v)

def tag (N : ℕ) (c : Fin v × Fin d) : BitVec (length N d v) :=
  payload (Fin.castLE (Nat.le_add_right v N) c.1,Fin.castLE (Nat.le_add_right d N) c.2)

theorem tag_inj : Function.Injective (tag (v:=v) (d:=d) N) := by sorry

def keys (p : Pair N d v) (x : Word p.k d) (z : Word p.n d) (i : Fin N) :
    BitVec (length N d v) :=
  payload (read p.C.1 p.C.2.1 p.C.2.2.1 i,
    read p.C.1 (CosetPad.pad p.hk x) (CosetPad.pad p.hn z) i)

theorem keys_at (p : Pair N d v) (x : Word p.k d) (z : Word p.n d) (i : Fin (p.k+p.n)) :
    keys p x z (reindex p.size i) =
      tag N (Fin.append p.m p.u i,Fin.append x z i) := by sorry

def phase (x : Fin N → BitVec w) : ℂ :=
  if SignSort.parity x then -1 else 1

theorem phase_eq (x : Fin N → BitVec w) (g : Perm N)
    (h : StrictMono (fun i => (x (g i)).toNat)) : phase x = sign g := by sorry

theorem relative (x y : Fin N → BitVec w) (g : Perm N)
    (h : Function.Injective y) (he : ∀ i, y i = x (g i)) :
    phase x * phase y = sign g := by sorry

theorem kernel_eq (p : Pair N d v) :
    phase (keys p p.a p.b) * phase (keys p p.y p.z) =
      kernel p.m p.u p.a p.b p.y p.z := by sorry

end FourierSchur.HodgePhase

end
end

-- Rect Hodge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. The normalized complementary Hodge map is isometric

The two stabilizers enter differently. A suffix orbit gives the common
summand in a row. A prefix orbit counts the rows containing a given
nonzero suffix. This proof also covers empty blocks.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectHodge
open RectSpec Tableaux
variable {k n d v : ℕ}
  {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}
  {f : Word n d → ℂ}

theorem alternating (hf : fills m u a b) (_ha : alt u f) : alt m (hodge m u a b f) := by sorry

def raw (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (f : Word n d → ℂ) (y : Word k d) : ℂ := ∑ z, f z * kernel m u a b y z

theorem on_fiber (hf : fills m u a b) (ha : alt u f) (h : fills m u y z) :
    raw m u a b f y = f z * (Fintype.card (Stab u):ℂ) * kernel m u a b y z := by sorry

theorem base (hf : fills m u a b) (ha : alt u f) :
    hodge m u a b f a = f b * (Fintype.card (Stab u):ℂ) / (factor m u:ℂ) := by sorry

def contribution (m : Word k v) (u : Word n v) (f : Word n d → ℂ)
    (y : Word k d) (z : Word n d) : ℝ :=
  if fills m u y z then ‖f z‖^2 else 0

theorem row_weight (ha : alt u f) (h : fills m u y z) :
    ∑ w, contribution m u f y w = Fintype.card (Stab u) * ‖f z‖^2 := by sorry

theorem row_norm (hf : fills m u a b) (ha : alt u f) (x : Word k d) :
    ‖raw m u a b f x‖^2 =
      Fintype.card (Stab u) * ∑ w, contribution m u f x w := by sorry

theorem col_weight (hf : fills m u a b) (ha : alt u f) (w : Word n d) :
    ∑ x, contribution m u f x w = Fintype.card (Stab m) * ‖f w‖^2 := by sorry

theorem raw_norm (hf : fills m u a b) (ha : alt u f) :
    ∑ x, ‖raw m u a b f x‖^2 =
      ((Fintype.card (Stab m):ℝ) * Fintype.card (Stab u)) * ∑ w, ‖f w‖^2 := by sorry

theorem stab_pos (m : Word k v) : 0 < (Fintype.card (Stab m):ℝ) := by sorry

theorem factor_sq (m : Word k v) (u : Word n v) :
    ‖(factor m u:ℂ)‖^2 = (Fintype.card (Stab m):ℝ) * Fintype.card (Stab u) := by sorry

theorem norm_sq (hf : fills m u a b) (ha : alt u f) :
    ∑ x, ‖hodge m u a b f x‖^2 = ∑ w, ‖f w‖^2 := by sorry

end FourierSchur.RectHodge

end
end

-- Rect Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Rectangular completion and the coordinate permutation

Read the whole rectangle using T. Its S labels give the initial and
appended blocks. Relabel the initial block from P to column order C.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectLayout
open Tableaux RectSpec
open scoped Classical

variable {k n d v : ℕ} {r : Shape k} {R : Shape (k+n)}

def extend (p : Perm k) (n : ℕ) : Perm (k+n) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p (Equiv.refl (Fin n)))

theorem extend_append {α : Type} (x : Fin k → α) (w : Fin (k+n) → α) (p : Perm k)
    (h : ∀ i, x (p i) = w (Fin.castAdd n i)) :
    Fin.append x (suffix (k:=k) (n:=n) w) ∘ extend p n = w := by sorry

def route (P C : SYT r) (S T : SYT R) : Perm (k+n) :=
  (T.val.symm.trans S.val).trans (extend (P.val.symm.trans C.val) n)

theorem route_append {α : Type} (P C : SYT r) (S T : SYT R) (x : Cell r → α) (w : Cell R → α)
    (h : ∀ i, x (P.val.symm i) = w (S.val.symm (Fin.castAdd n i))) :
    Fin.append (x ∘ C.val.symm) (suffix (k:=k) (n:=n) (w ∘ S.val.symm)) ∘
      route P C S T = w ∘ T.val.symm := by sorry

theorem starts {P : SYT r} {S : SYT R} {hd : height r ≤ d} {hv : width r ≤ v}
    {hr : height R ≤ d} {wr : width R ≤ v}
    (h : ∀ i : Fin k, loc hr wr (S.val.symm (Fin.castAdd n i)) = loc hd hv (P.val.symm i)) :
    HeckeUniform.Starts S P := by sorry

theorem build (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (hd' : 1 ≤ d) (hv' : 1 ≤ v) :
    ∃ n, k+n = d*v ∧ Nonempty (Layout n P hd hv) := by sorry

end FourierSchur.RectLayout

end
end

-- Threshold Project
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport a residual prefix projector through the split isometry -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdProject
open HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix ThresholdBasis
open ResidualTrace (select)
open AlphabetMask (Pair Paired Tag Mask)
open Tableaux (Word)
open MaskPrefix (front size size_le size_bound project)
open HeckeSplit (Residual)

variable {k n r d c m : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

/-- The chosen word is the first argument, regardless of orientation. -/
def evaluate (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) : ℂ :=
  let f := (AlphabetMask.unpack C k).symm (front k n x)
  ∑ z : Word f.1.val d, lift f.1.val d t (select f.1.val a) f.2.2 z *
    encode (k+n) c t (orient b (BottomPrefix.insert x (Hecke.fill C.l C.r f.2.1.val z)) y) p

def filtered (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (w : Pair (k+n) c) (p : Labels (k+n) c) : ℂ :=
  evaluate C k n t b a (orient b w.1 w.2).1 (orient b w.1 w.2).2 p

theorem filtered_orient (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) :
    filtered C k n t b a (orient b x y) p = evaluate C k n t b a x y p := by sorry

theorem evaluate_mask (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) (f : Mask k r m) (z : Word m d)
    (hm : m ≤ k) (he : front k n x = Hecke.fill C.l C.r f.val z) :
    evaluate C k n t b a x y p =
    ∑ u : Word m d, lift m d t (select m a) z u *
      encode (k+n) c t (orient b (BottomPrefix.insert x (Hecke.fill C.l C.r f.val u)) y) p := by sorry

theorem evaluate_fill (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (f : Mask (k+n) r m) (x : Word m d) (y : Word (k+n) c) (p : Labels (k+n) c) :
    evaluate C k n t b a (Hecke.fill C.l C.r f.val x) y p =
    ∑ u : Word (size k n f) d,
      lift (size k n f) d t (select (size k n f) a) (project k n f x) u *
      encode (k+n) c t (orient b (Hecke.fill C.l C.r f.val (BottomPrefix.insert x u)) y) p := by sorry

def chosenMask (b : Bool) (z : Tag k r) : Mask k r z.1.val :=
  if b then z.2.2 else z.2.1

def weight (k n : ℕ) (b : Bool) (a : Fin d → ℕ) (z : Tag (k+n) r)
    (p : Labels z.1.val d) : ℂ :=
  if shape (size_le k n (chosenMask b z)) b p = a then 1 else 0

def projection (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Residual (k+n) r d) (Residual (k+n) r d) ℂ :=
  diagonal fun p => weight k n b a p.1 p.2

theorem oriented_pair (b : Bool) (z : Tag k r) (x y : Word z.1.val d) :
    AlphabetMask.mergePair C (k:=k) ⟨z,orient b x y⟩ =
      orient b (Hecke.fill C.l C.r (chosenMask b z).val x)
        (Hecke.fill C.l C.r (chosenMask (!b) z).val y) := by sorry

theorem filtered_oriented (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (z : Tag (k+n) r) (x y : Word z.1.val d) (j : Labels (k+n) c) :
    filtered C k n t b a (AlphabetMask.mergePair C ⟨z,orient b x y⟩) j =
      ∑ p, encode z.1.val d t (orient b x y) p *
        (weight k n b a z p * slice C z t p j) := by sorry

theorem filtered_merge (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (w : Paired (k+n) r d) (j : Labels (k+n) c) :
    filtered C k n t b a (AlphabetMask.mergePair C w) j =
      (residual (k+n) r d t * (projection k n r b a * U C (k+n) t)) w j := by sorry

theorem filtered_sum (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (i j : Labels (k+n) c) :
    (∑ w, star (encode (k+n) c t w i) * filtered C k n t b a w j) =
      ((U C (k+n) t)ᴴ * (projection k n r b a * U C (k+n) t)) i j := by sorry

end FourierSchur.ThresholdProject

end
end

-- Cut Ratio Small
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The diagonal factors left by the cancellations in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioSmall
open HeckeEncoding AlphabetRestriction Finset

variable {k m r a d Δ M : ℕ} {t : ℝ}

def term (t : ℝ) (d : ℕ) (p : Labels k (d+1)) (i : ℕ) : ℝ :=
  BottomProducts.pair (t⁻¹^2) d i p.2.1 p.2.2

def small (t : ℝ) (a d : ℕ) (p : Labels k (d+1)) : ℝ :=
  Real.sqrt (∏ i ∈ range a, term t d p i)

def gamma (t : ℝ) (d : ℕ) (p : Labels k (d+1)) := small t d d p

theorem term_pos (ht : 1 < t) (p : Labels k (d+1)) {i : ℕ} (hi : i < d) :
    0 < term t d p i := by sorry

theorem gamma_pos (ht : 1 < t) (p : Labels k (d+1)) : 0 < gamma t d p := by sorry

theorem gamma_sq (ht : 1 < t) (p : Labels k (d+1)) :
    gamma t d p ^ 2 = ∏ i ∈ range d, term t d p i := by sorry

theorem sum_le (s : Tableaux.Shape k) (a : ℕ) : ∑ i ∈ range a, lengths s i ≤ k := by sorry

theorem small_bound (ht : 1 < t) (hΔ : 0 < Δ) (ha : a + Δ ≤ d+1) (had : a ≤ d)
    (hd : d ≤ 2*M) (hk : k ≤ M) (p : Labels k (d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t a d p) := by sorry

theorem cancel (ht : 1 < t) (ha : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Labels m (d+1)) {U V : ℂ}
    (he : ∀ i, Δ ≤ i → i < d → term t (r+d) p (r+i) = term t d y i)
    (h : gamma t d y • U = gamma t (r+d) p • V) :
    small t Δ d y • U = small t (r+Δ) (r+d) p • V := by sorry

end FourierSchur.CutRatioSmall

end
end

-- Query Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. One batched pulse at the Proposition 7.1 interface
The hypotheses concern a one-slot library and the ideal words of the
routed computation.  The output includes a single circuit, its adjoint,
all work wires, two exact routings, and the total query charge. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model QueryCapacity
open NandCompiler (ket)

variable {p M m b t r D G R n : ℕ} {lib : Library} {δ : ℝ}
  {X I : Type} [Fintype I]

def packedState (v : X → I → RecordSet m b t) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (initial (v x i))

def sortedState (v : X → I → RecordSet m b t) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (sorted (v x i))

theorem routed_norm (hm : 0 < m) (v : X → I → RecordSet m b t) (β : X → I → ℂ)
    (x : X) : ‖sortedState v β x‖ = ‖packedState v β x‖ := by sorry

def TwoWay (x y : X → Space n) (B : ℕ) (ε : ℝ) : Prop :=
  ∃ a ≤ B, ∃ c : Circuit (n+a), c.length ≤ B ∧ (dagger c).length ≤ B ∧
    ∀ i, ‖run c (clean n a (x i)) - clean n a (y i)‖ ≤ ε ∧
      ‖run (dagger c) (clean n a (y i)) - clean n a (x i)‖ ≤ ε

theorem both {x y : X → Space n} (h : Close x y G δ) : TwoWay x y G δ := by sorry

def fee (M b G R : ℕ) := 2 * routeFee (2*M) b + capBill M * G * (1+R)
def accuracy (p M r D : ℕ) (δ : ℝ) := capBill M * (δ + roundoff p M r D)

theorem physical (h71 : Proposition71 lib p M r D G δ) (hp : Priced lib R)
    (hδ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hrD : r ≤ D)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    {v w : X → I → RecordSet (2*M) b t} {β γ : X → I → ℂ}
    (hs : Schedule p D (requests M sizes) (sortedState v β) (sortedState w γ))
    (hx : ∀ x, ‖packedState v β x‖ ≤ 1) :
    ∃ l : List ℕ, (requests M sizes).length ≤ work (requests M sizes) ∧
      work (requests M sizes) ≤ capBill M ∧ squares l ≤ work (requests M sizes) * G ∧
      (∀ i ∈ l, (i:ℝ) ≤ max 1 ((M:ℝ)/r)*G) ∧
      (∀ K j, (K,j) ∈ requests M sizes →
        0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ r ∧ (K:ℝ)/D ≤ (M:ℝ)/r) ∧
      TwoWay (packedState v β) (packedState w γ) (fee M b G R) (accuracy p M r D δ) := by sorry

theorem exp_bound {L : ℕ} (hL : 1 ≤ L) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.QueryPhysical

end
end

-- Row Recursion Price Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Slot accounting for Algorithm 5.2. A table is a chronological list of rows
of the alphabet bisection. The four tables may be different even when two
calls have the same dimensions. Individual rows use the static requests from
§6, not a set of distinct requests. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open QueryCapacity (requests requests_mem requests_bill requests_positive)
open QueryPhysical (Suitable work count_le)
variable {L M u s w H : ℕ}
abbrev Table := List (Finset ℕ)
abbrev Slots := List (ℕ × ℕ)

def RowOK (c : Change) (a : Finset ℕ) : Prop :=
  a.card ≤ 2 ∧ ∀ j ∈ a, 0 < j ∧ j ≤ c.alphabet

def TableOK (H : ℕ) (c : Change) (t : Table) : Prop :=
  t.length ≤ H ∧ ∀ a ∈ t, RowOK c a

def ledger : List Change → List Table → Slots
  | c::cs, t::ts => t.flatMap (requests c.cap) ++ ledger cs ts
  | _, _ => []

theorem combine {a b : Slots} (ha : Suitable M s a) (hb : Suitable M s b) :
    Suitable M s (a++b) := by sorry

theorem work_add (a b : Slots) : work (a ++ b) = work a + work b := by sorry

/-- This bound charges a separate request for every occurrence of a
given alphabet size and every one of its capacity buckets. -/
theorem table_bound {c : Change} (hp : 1 ≤ c.cap) (hm : c.cap ≤ M)
    (hs : c.alphabet ≤ s) (t : Table) (ht : ∀ a ∈ t, RowOK c a) :
    Suitable M s (t.flatMap (requests c.cap)) ∧
    work (t.flatMap (requests c.cap)) ≤ t.length * (2*((Nat.clog 2 M+1)*(4*c.cap))) := by sorry

theorem ledger_bound {cs : List Change} {ts : List Table}
    (hc : ∀ c ∈ cs, 1 ≤ c.cap ∧ c.cap ≤ M ∧ c.alphabet ≤ s)
    (ht : List.Forall₂ (TableOK H) cs ts) :
    Suitable M s (ledger cs ts) ∧
    work (ledger cs ts) ≤ (cs.map Change.cap).sum * (8*(Nat.clog 2 M+1)*H) := by sorry

def allowance (M H : ℕ) := 32 * M * (Nat.clog 2 M + 1) * H

theorem all_slots (h : Input L M u s w) {ts : List Table}
    (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts) :
    let q := ledger (changes L M u s w) ts
    q.length ≤ work q ∧ work q ≤ allowance M H ∧ Suitable M s q ∧
    ∀ K j, (K,j) ∈ q → j ≤ s+w ∧ (K:ℝ)/(s+w:ℕ) ≤ (M:ℝ)/(s+w:ℕ) := by sorry

end FourierSchur.RowRecursionPrice

end
end
