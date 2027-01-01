import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Uniformity.LetterEncoding
import Reference.SchurTransform.LabelConversion
import Reference.RowOperations.LastRow
import Reference.SchurTransform.MultisetShuffles
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Fourier.CosetCircuits
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.MainResults.TransformDefinitions
import Reference.AlphabetCircuits.DensePair
import Reference.Interactions.ApproximateDesigns
import Reference.QueryCircuits.QueryScanSort
import Mathlib.Analysis.Real.Sqrt
import Reference.QueryCircuits.QueryKeyBase
import Reference.Interactions.AlphabetTransport
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.CapacityInput
import Reference.Interactions.CommutatorIdentity
import Reference.SchurTransform.TrimmingCost
import Reference.ExteriorPowers.MomentEstimates
import Reference.Fourier.BinaryTransform

-- Small Prepare Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Coherent preparation of square roots of a distribution from a
dyadic table with coordinatewise truncation. A single physical circuit
handles all valid score tables and returns the history to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit COneFlow COneError COneCost
open scoped Classical
variable {N L : ℕ} {X : Type}

def onTable (x : X → Scores N L) :
    Plan x (m:=digits N) (L:=L) (fun j => reading (x j)) 2 (ratioPrice N L)
      (Scores N L) (Addr N) where
  base := x
  state _ := seen
  init := (plan N L).init.restrict (fun j : X × Addr N => (x j.1,j.2))
  current i := ((plan N L).current i).restrict (fun j : X × Addr N => (x j.1,j.2))
  next i := ((plan N L).next i).restrict (fun j : X × Addr N => (x j.1,j.2))

def capacity (N L : ℕ) :=
  2 + ratioPrice N L + width (Scores N L) + width (Addr N)

def price (N L : ℕ) := (digits N+1)*per (capacity N L) L

theorem circuit (hN : N ≤ 2^L) (x : X → Scores N L) (d : X → Fin N → ℝ)
    (hs : ∀ j, ∑ i, d j i = 1)
    (he : ∀ j, Estimate (x j) (d j)) :
    ∃ a, a ≤ price N L ∧ ∃ c : Circuit (width (Scores N L) + digits N + a),
      c.length ≤ price N L ∧ ∃ f : X → Addr N → ℂ, Column x f a c ∧
        ∀ j, ∑ z, ‖f j z - (Real.sqrt (spread (d j) z) : ℂ)‖^2 ≤
          (5*(N:ℝ)*scale L)^2 := by sorry

end FourierSchur.SmallPrepare

end
end

-- Query Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Mark every site by its paired-list and side-specific rank -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit
open CosetCode (address Addr)
variable {n w : ℕ}

def bundle (z : Input n w) := (side z,counters z)

theorem promote {X A : Type} [Encoding A] {f : X → A} (g : X → Fin n)
    (hg : From f (fun z => address (g z)) 0) :
    From f (fun z => idx n (g z).val) (9*bits n+9) := by sorry

theorem mark_cost (n w : ℕ) : From (@bundle n w) marks (n*(30*bits n+32)) := by sorry

theorem finish_size (hn : 0 < n) (w : ℕ) :
    0+(13*budget n w+(7*charge n w+5*budget n w))+n*(30*bits n+32) ≤ n*rate n w := by sorry

theorem compile (n w : ℕ) :
    From (fun z : Input n w => z) marks (n*rate n w) := by sorry

end FourierSchur.QueryScan

end
end

-- Small Rows Locate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Drop records have pairwise distinct zero-based indices.
Every other record has the reserved index k and zero payload. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner SmallCornersBits BitCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ} {s : Shape k}

def indexed (x y : Profile k) (j : Fin k) : Index k × Index k :=
  if dropAt x j.val then (ranks x j.val,y j) else (idx k k,0)

def keys (k : ℕ) (i : Fin (cap k)) : Index k := idx k i.val
def lookupValue (s : Shape k) (y : Profile k) (i : Fin (cap k)) : Index k :=
  if h : i.val < count s then y (ordered s ⟨i.val,h⟩).val else 0

theorem cap_k (k : ℕ) : cap k ≤ k+1 := by sorry

theorem keys_injective (k : ℕ) : Function.Injective (keys k) := by sorry

theorem count_bound (s : Shape k) : count s ≤ k := by sorry

theorem at_down (y : Profile k) (j : Down s) :
    indexed (profile s) y j.val = (keys k (down s j), y j.val) := by sorry

theorem selected (y : Profile k) (j : Down s) :
    lookupValue s y (down s j) = y j.val := by sorry

theorem no_hit (y : Profile k) (i : Fin (cap k)) (h : keys k i = idx k k) :
    lookupValue s y i = 0 := by sorry

theorem correct (s : Shape k) (y : Profile k) (j : Fin k) :
    let v := indexed (profile s) y j
    ∃ i : Index k, v.1 = i ∧ v.2 =
      (if h : i ∈ Set.range (keys k) then lookupValue s y h.choose else 0) := by sorry

theorem same_key (s : Shape k) (y : Profile k) (i j : Fin k)
    (e : (indexed (profile s) y i).1 = (indexed (profile s) y j).1) :
    (indexed (profile s) y i).2 = (indexed (profile s) y j).2 := by sorry

theorem hit (s : Shape k) (y : Profile k) (i : Fin (cap k)) :
    Match (indexed (profile s) y) (keys k i) (lookupValue s y i) := by sorry

end FourierSchur.SmallRows

end
end

-- Init Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Live digits range over words and inactive digits are zero -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open scoped Classical
namespace FourierSchur.InitUniform
open Tableaux
variable {M d : ℕ}

abbrev Choices (k : Fin (M+1)) (d : ℕ) :=
  ∀ i : Fin M, ↥(Finset.Iic (boundDigit d k i))

theorem bound_val (hd : 2 ≤ d) (k : Fin (M+1)) (i : Fin M) (hi : i.val < k.val) :
    (boundDigit d k i).val = d-1 := by sorry

theorem value_val (k : Fin (M+1)) (x : Word k.val d) (i : Fin M) (hi : i.val < k.val) :
    (value k x i).val = (x ⟨i.val,hi⟩).val := by sorry

theorem value_le (hd : 2 ≤ d) (k : Fin (M+1)) (x : Word k.val d) (i : Fin M) :
    value k x i ≤ boundDigit d k i := by sorry

def index (k : Fin (M+1)) (i : Fin k.val) : Fin M := ⟨i.val,by omega⟩

theorem choice_lt (hd : 2 ≤ d) (k : Fin (M+1)) (y : Choices k d) (i : Fin k.val) :
    (y (index k i)).val.val < d := by sorry

def words (hd : 2 ≤ d) (k : Fin (M+1)) : Word k.val d ≃ Choices k d where
  toFun x i := ⟨value k x i,Finset.mem_Iic.mpr (value_le hd k x i)⟩
  invFun y i := ⟨(y (index k i)).val.val, choice_lt hd k y i⟩
  left_inv x := by
    funext i
    exact Fin.ext (value_val k x (index k i) i.isLt)
  right_inv y := by
    funext i
    apply Subtype.ext
    apply Fin.ext
    by_cases hi : i.val < k.val
    · exact value_val k (fun j => ⟨(y (index k j)).val.val, choice_lt hd k y j⟩) i hi
    · have hy := Fin.le_def.mp (Finset.mem_Iic.mp (y i).property)
      simp [boundDigit,hi] at hy
      simp [value,hi,hy]

theorem count (hd : 2 ≤ d) (k : Fin (M+1)) :
    d^k.val = ∏ i, ((boundDigit d k i).val+1) := by sorry

theorem product (hd : 2 ≤ d) (k : Fin (M+1)) :
    (∏ i, (Real.sqrt (((boundDigit d k i).val:ℝ)+1):ℂ)⁻¹) = InitFlag.amplitude k.val d := by sorry

end FourierSchur.InitUniform
end

/-! # Algorithm 5.3. Tensor product identity on the encoded data array -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler FisherParallel GridTensorCore
open UniformDigitClean (init target)
variable {M d n : ℕ} {I : Type} [Fintype I]

def array (I : Type) [Fintype I] (n : ℕ) :
    GridTensorCore.Wires (fun _ : I => n) (width (I → Raw n)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc I n)

theorem read_array (x : I → Raw n) :
    read (array I n) (code x) = fun i => (x i).val := by sorry

theorem pure_array (x : I → Raw n) :
    state (array I n) (fun i => ket (x i).val) = ket (code x) := by sorry

theorem sum_eval (v : I → Space n) (x : Bits n) :
    (∑ i, v i) x = ∑ i, v i x := by sorry

theorem distribute [DecidableEq I] (J : I → Type) [∀ i, Fintype (J i)] (x : ∀ i, J i → Raw n)
    (a : I → ℂ) :
    state (array I n) (fun i => a i • ∑ j, ket (x i j).val) =
      ∑ y : (∀ i, J i), (∏ i, a i) • ket (code (fun i => x i (y i))) := by sorry

theorem initial (d b : ℕ) (k : Fin (M+1)) :
    state (array (Fin M) (w d + w d + w d + m b))
      (fun i => init (boundDigit d k i) (m b)) = ket (code (start d b k)) := by sorry

theorem final (hd : 2 ≤ d) (b : ℕ) (k : Fin (M+1)) :
    state (array (Fin M) (w d + w d + w d + m b))
      (fun i => target (boundDigit d k i) (m b)) =
    ∑ x : Tableaux.Word k.val d, InitFlag.amplitude k.val d • ket (code (dest b k x)) := by sorry

end FourierSchur.InitUniform
end

/-! # Algorithm 5.3. One uniform-word preparation for all lengths and permutations

The index register is passive. This keeps approximation errors for
different permutations or lengths in orthogonal subspaces.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler InitLayout
open UniformDigitClean (init target)
open UniformDigitIsometry (target_inner)
open UniformDigitCore (size)
open HodgeLift (mix passive)
variable {M d b : ℕ}

def budget (M d b : ℕ) := M * (UniformDigit.cost (w d) b + 14*w d)
def error (b : ℕ) := (2:ℝ)⁻¹ ^ (8*b)

theorem bound (M d b : ℕ) (_hm : 2 ≤ M) (_hd : 2 ≤ d) (hb : d ≤ 2^b) :
    budget M d b ≤ 10^50*M*(b+1)^20 := by sorry

theorem digit (l b : ℕ) (hl : 0 < l) :
    ∃ c : Circuit (size l (m b)), c.length ≤ UniformDigit.cost l b + 14*l ∧
      ∀ x : RoutingRecord.Word l, ‖run c (init x (m b)) - target x (m b)‖ ≤ error b := by sorry

theorem norm_target {l : ℕ} (x : RoutingRecord.Word l) (n : ℕ) :
    ‖target x n‖ ≤ 1 := by sorry

theorem parallel (M d b : ℕ) (hd : 2 ≤ d) :
    Close (fun k : Fin (M+1) => ket (code (start d b k)))
      (fun k => ∑ x : Tableaux.Word k.val d, InitFlag.amplitude k.val d • ket (code (dest b k x)))
      (budget M d b) (M * error b) := by sorry

theorem unit (a : Input M) : ∑ z, ‖a.val z‖^2 = 1 := by sorry

theorem uniform (M d b : ℕ) (_hm : 2 ≤ M) (hd : 2 ≤ d) (_hb : d ≤ 2^b) :
    Close (fun a : Input M => ∑ z, a.val z • ket (join (code (data z)) (code (start d b z.1))))
      (fun a => ∑ z, a.val z • ∑ x : Tableaux.Word z.1.val d,
        InitFlag.amplitude z.1.val d • ket (join (code (data z)) (code (dest b z.1 x))))
      (budget M d b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by sorry

end FourierSchur.InitUniform
end

end

-- Hodge Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Normalized alternating expansion on both sides of the complement -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec RectHodge
variable {N v d k n : ℕ} {m : Word k v} {u : Word n v}

def scale (m : Word k v) : ℂ := (Real.sqrt (Fintype.card (Stab m)):ℂ)

theorem scale_ne (m : Word k v) : scale m ≠ 0 := by sorry

theorem scale_sq (m : Word k v) : scale m * scale m = (Fintype.card (Stab m):ℂ) := by sorry

theorem scale_norm (m : Word k v) : ‖scale m‖^2 = (Fintype.card (Stab m):ℝ) := by sorry

theorem scale_factor (m : Word k v) (u : Word n v) :
    (factor m u:ℂ) = scale m * scale u := by sorry

theorem scaled_hodge {a : Word k d} {b : Word n d} {y : Word k d} {z : Word n d}
    {f : Word n d → ℂ} (hf : fills m u a b) (ha : alt u f) (hy : fills m u y z) :
    scale m * hodge m u a b f y = scale u * f z * kernel m u a b y z := by sorry

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

def wedge (m : Word k v) (x : Word k d) (G : Word k d → E) :=
  ∑ p : Stab m, Coset.amp (Stab m) • sign p.val • G (x ∘ p.val)

theorem expand_wedge (hm : Monotone m) {f : Word k d → ℂ} (ha : alt m f)
    (G : Word k d → E) :
    ∑ x, f x • G x =
      ∑ x : Ordered m d, (scale m * f x.val) • wedge m x.val G := by sorry

theorem scaled_norm (hm : Monotone m) {f : Word k d → ℂ} (ha : alt m f) :
    ∑ x : Ordered m d, ‖scale m * f x.val‖^2 = ∑ w, ‖f w‖^2 := by sorry

abbrev Index (N d v : ℕ) := Σ i : Config N d v, Ordered i.u d

def edge (r : Index N d v) := r.1.joined r.2

def leftCoeff (f : Input N d v) (r : Index N d v) : ℂ :=
  scale r.1.u * f.val r.1 r.2.val

def phase (r : Index N d v) : ℂ :=
  kernel r.1.m r.1.u r.1.a r.1.b (r.1.mate r.2).val r.2.val

def rightCoeff (f : Input N d v) (r : Index N d v) : ℂ := leftCoeff f r * phase r

theorem expanded_unit {I : Type} [Fintype I] (k : I → ℕ) (m : ∀ i, Word (k i) v)
    (hm : ∀ i, Monotone (m i)) (f : ∀ i, Word (k i) d → ℂ) (hf : ∀ i, alt (m i) (f i)) :
    ∑ r : Σ i, Ordered (m i) d, ‖scale (m r.1) * f r.1 r.2.val‖^2 =
      ∑ i, ∑ z, ‖f i z‖^2 := by sorry

theorem left_unit (f : Input N d v) : ∑ r, ‖leftCoeff f r‖^2 = 1 := by sorry

theorem right_unit (f : Input N d v) : ∑ r, ‖rightCoeff f r‖^2 = 1 := by sorry

theorem left_expansion (f : Input N d v) (G : ∀ i : Config N d v, Word i.n d → E) :
    ∑ i, ∑ z, f.val i z • G i z =
      ∑ r, leftCoeff f r • wedge r.1.u r.2.val (G r.1) := by sorry

theorem right_expansion (f : Input N d v) (G : ∀ i : Config N d v, Word i.k d → E) :
    ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • G i y =
      ∑ r, rightCoeff f r • wedge r.1.m (r.1.mate r.2).val (G r.1) := by sorry

theorem left_unique : Function.Injective
    (fun r : Index N d v => (r.1.C,CosetPad.pad r.1.hn r.2.val)) := by sorry

theorem right_unique : Function.Injective
    (fun r : Index N d v => (r.1.C,CosetPad.pad r.1.hk (r.1.mate r.2).val)) := by sorry

end FourierSchur.HodgeData
end

/-! # D.3. Coherent preparation of an arbitrary family of alternating orbit sums -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeSpread
open Model NandCompiler BitCircuit RectSpec RoutingCircuit HodgeRoute HodgeLift HodgeData
open Tableaux (Word)
open CosetPad (pad perm)
open CosetCode (images)
open ShuffleLift (slot_ket)
open GridFlagAux (code_pair pack_turn)
variable {I A T : Type} [Encoding T] {N d v : ℕ}

def price (N v : ℕ) (δ : ℝ) := CosetCode.m N + SchurFront.cosetBill N (v+N) δ +
  HodgeParity.cost N

def signed (k : I → ℕ) (hk : ∀ i, k i ≤ N) (m : ∀ i, Word (k i) v) (i : I) :=
  ∑ p : Stab (m i), Coset.amp (Stab (m i)) • sign p.val •
    ket (code (pad (hk i) (m i),images (perm (hk i) p.val)))

theorem prepare (hN : 2 ≤ N) (k : I → ℕ) (hk : ∀ i, k i ≤ N) (m : ∀ i, Word (k i) v)
    (hm : ∀ i, Monotone (m i)) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun i => ket (code (pad (hk i) (m i)))) (signed k hk m) (price N v δ) δ := by sorry

def payload (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N) (x : ∀ i, Word (k i) d) :=
  fun i => code (c i,pad (hk i) (x i))

def spread (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d) :=
  fun i => wedge (m i) (x i) (fun y => ket (code (c i,pad (hk i) y)))

theorem deliver (hN : 2 ≤ N) (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d)
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0) :
    Reach (passive (payload c k hk x) (signed k hk m))
      (spread c k hk m x) (lastFee T N d v) := by sorry

def cost (T : Type) [Encoding T] (N d v : ℕ) (δ : ℝ) :=
  firstFee T N d v + price N v δ + lastFee T N d v

theorem coherent_spread [Fintype I] (hN : 2 ≤ N)
    (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d)
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0)
    (hi : Function.Injective (fun i => (c i,pad (hk i) (x i))))
    (a : A → I → ℂ) (ha : ∀ b, ∑ i, ‖a b i‖^2 = 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (fun i => ket (payload c k hk x i)) a)
      (mix (spread c k hk m x) a) (cost T N d v δ) δ := by sorry

end FourierSchur.HodgeSpread
end

/-! # D.3. Coherent lifting to the two sides of the complement -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeCircuit
open Model BitCircuit NandCompiler RoutingCircuit RectSpec HodgeData
open HodgeCode (reg)
open HodgeLift (mix exact_mix)
open CosetPad (pad)
variable {N d v : ℕ} {δ : ℝ}

def leftSorted (r : Index N d v) := ket (code (r.1.C, pad r.1.hn r.2.val))
def rightSorted (r : Index N d v) := ket (code (r.1.C, pad r.1.hk (r.1.mate r.2).val))

def leftWord (p : Σ i : Config N d v, Tableaux.Word i.n d) :=
  ket (code (p.1.C,pad p.1.hn p.2))

def rightWord (p : Σ i : Config N d v, Tableaux.Word i.k d) :=
  ket (code (p.1.C,pad p.1.hk p.2))

def leftPacked (f : Input N d v) :=
  ∑ i : Config N d v, ∑ z, f.val i z • leftWord ⟨i,z⟩

def rightPacked (f : Input N d v) :=
  ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • rightWord ⟨i,y⟩

theorem pack_left (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (source (N:=N) (v:=v) hd) leftPacked (HodgePort.cost N d v) := by sorry

theorem pack_right (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (target (N:=N) (v:=v) hd) rightPacked (HodgePort.cost N d v) := by sorry

def spreadBill (N d v : ℕ) := HodgeSpread.cost (HodgeCode.Control N d v) N d v

theorem expand_left (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (leftSorted (N:=N) (d:=d) (v:=v)) leftCoeff) leftPacked (spreadBill N d v δ) δ := by sorry

theorem expand_right (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (mix (rightSorted (N:=N) (d:=d) (v:=v)) rightCoeff) rightPacked (spreadBill N d v δ) δ := by sorry

end FourierSchur.HodgeCircuit
end

end

-- Schur Variable Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Theorem 3.1. One logarithmic exponent for coherent lengths, including
the extension of the alphabet from d to d+n and all wiring costs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurVariableBudget
open SchurBudget (Controlled times plus argument power constant)

def extra (b : ℕ) := 200000*(b+1) + 50000000000*(b+1)^4

theorem control : Controlled extra := by sorry

theorem alphabet (n d : ℕ) (hd : 2 ≤ d) :
    Nat.clog 2 (d+n) ≤ Nat.clog 2 d * (Nat.clog 2 (n+1)+1) := by sorry

theorem overhead (n d : ℕ) (hd : 2 ≤ d) :
    100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)
      + 50000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^4 ≤
    n*Nat.clog 2 d*extra (Nat.clog 2 (n+1)) := by sorry

theorem absorb {R : ℝ} (hR : 2 ≤ R) (p q : ℕ) :
    R^p + R^q ≤ R^(max p q+1) := by sorry

theorem full (tariff : Polynomial ℕ) :
    ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ∃ L : ℕ, 32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 ∧
      ((SchurFront.budget n (d+n) (δ/3) + 100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)
        + (50000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^4
          + 4*(n*Nat.clog 2 (d+n)*tariff.eval L)) : ℕ):ℝ)
        ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by sorry

end FourierSchur.SchurVariableBudget

end
end

-- Schur Wiring Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Uniform error for superpositions over all word lengths -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler Control BitCircuit GateBounds
open Coset (fullJ Perm Sorted)
open Tableaux (Word)
open ShuffleLift (slot slot_run slot_block)
open GridFlagAux (turn)
open scoped Classical InnerProductSpace

variable {n d a t N : ℕ} {δ : ℝ}

def state (x : Word n d → ℂ) := load (SchurCode.code n d).input x

def lifted (x : Word n d → ℂ) :=
  ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ x μ g •
    ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

theorem state_smul (z : ℂ) (x : Word n d → ℂ) : state (z • x) = z • state x := by sorry

theorem lifted_smul (z : ℂ) (x : Word n d → ℂ) : lifted (z • x) = z • lifted x := by sorry

theorem relative (c : Circuit N) (hx : (SchurCode.code n d).wires ≤ N)
    (hy : CosetCode.n n d + (FourierCode.code n).wires ≤ N)
    (h : ∀ x : UnitInput n d, ‖run c (ReachPad hx (state x.val)) -
      ReachPad hy (lifted x.val)‖ ≤ δ) (x : Word n d → ℂ) :
    ‖run c (ReachPad hx (state x)) - ReachPad hy (lifted x)‖ ≤ δ*‖state x‖ := by sorry

def keep (k : Fin (n+1)) (v : Space a) :=
  slot (turn (flat (width (Fin (n+1))) a)) (code k) v

theorem series_norm (v : Fin (n+1) → Space a) :
    ‖∑ k, keep k (v k)‖^2 = ∑ k, ‖v k‖^2 := by sorry

def extendInput (x : VariableInput n d) (k : Fin (n+1)) :=
  CosetPad.input (Nat.le_of_lt_succ k.isLt) (x.val k)

def wireStart (x : VariableInput n d) := ∑ k, keep k (state (extendInput x k))
def wireEnd (x : VariableInput n d) := ∑ k, keep k (lifted (extendInput x k))

theorem extent_norm (x : VariableInput n d) :
    (∑ k, ‖state (extendInput x k)‖^2) = 1 := by sorry

theorem parallel (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (wireStart (n:=n) (d:=d)) wireEnd (budget n (d+n) δ) δ := by sorry

end FourierSchur.SchurFront

end
end

-- Krovi Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix J. The coherent spectator is the sorted multiset, while
the Fourier register always has the same length n. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Control GateBounds Tableaux SchurSlice SchurMiddle
open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux (turn pack_turn)
variable {n d a : ℕ} {δ : ℝ}

def frame (n d a : ℕ) : Layout (S n d + (W n+a)) (W n+a) (S n d) :=
  turn (flat (S n d) (W n+a))

theorem room (n d a : ℕ) : S n d + W n ≤ S n d + (W n+a) := by sorry

theorem on_slice {c : Circuit (W n+a)} (hc : Fourier n a c δ)
    (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖run c (clean _ a (src x μ)) - clean _ a (dst x μ)‖ ≤ δ * ‖src x μ‖ := by sorry

theorem spectra {c : Circuit (W n+a)} (hc : Fourier n a c δ) (hδ : 0 ≤ δ)
    (v : UnitInput n d) :
    ‖run (place (frame n d a) c) (ReachPad (room n d a) (held v.val src)) -
      ReachPad (room n d a) (held v.val dst)‖ ≤ δ := by sorry

theorem middle {c : Circuit (W n+a)} (hc : Fourier n a c δ) (hδ : 0 ≤ δ)
    (v : UnitInput n d) :
    ‖run (place (frame n d a) c) (ReachPad (room n d a) (input v)) -
      ReachPad (room n d a) (output v)‖ ≤ δ := by sorry

end FourierSchur.Krovi

end
end

-- Rect FJ Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Width support of each length and content block

All estimates are homogeneous. A zero block imposes no normalization
requirement on the Fourier call. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open scoped Classical
variable {n d v k a : ℕ} {δ : ℝ}

def synthesis (ψ : SchurLabel k d → ℂ) : Word k d → ℂ :=
  ∑ l, ψ l • Canonical.basis l

theorem transform_synthesis (ψ : SchurLabel k d → ℂ) :
    Canonical.transform (synthesis ψ) = ψ := by sorry

theorem synthesis_norm (ψ : SchurLabel k d → ℂ) :
    ∑ x, ‖synthesis ψ x‖^2 = ∑ l, ‖ψ l‖^2 := by sorry

theorem spectral_zero (ψ : SchurLabel k d → ℂ)
    (hs : ∀ l, ¬ width l.1 ≤ v → ψ l = 0)
    (μ : Coset.Sorted k (Fin d)) (L : FourierLabel k) (hL : ¬ width L.1 ≤ v) :
    CosetJoint.image (synthesis ψ) μ L.1 L.2.1 L.2.2 = 0 := by sorry

theorem valid (k : Fin (n+1)) (ψ : SchurLabel k.val d → ℂ)
    (hs : ∀ l, ¬ width l.1 ≤ v → ψ l = 0) (μ : Sorted k d) :
    (narrow Main.data n v).valid (src k (synthesis ψ) μ) (dst k (synthesis ψ) μ) := by sorry

theorem scale (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) (z : ℂ) :
    (narrow Main.data n v).valid (z • s) (z • t) := by sorry

theorem norm_eq (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) :
    ‖s‖ = ‖t‖ := by sorry

theorem scaled (c : Circuit (W n+a))
    (hc : ∀ s t : Space (W n), (narrow Main.data n v).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (s t : Space (W n)) (h : (narrow Main.data n v).valid s t) :
    ‖run c (clean _ a s) - clean _ a t‖ ≤ δ * ‖s‖ := by sorry

end FourierSchur.RectFJ

end
end

-- Discrete Gaussian Main Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A clean Fourier sandwich implementing the signed average of a threshold
predicate. The exponentially long sum denotes amplitudes, not a gate table. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model SmallReflection
open NandCompiler (ket zeros left right join)
open Control (pack flat split_pack)
open GridFlagAux (turn pack_turn)
open BinaryQFT (transform number run_at)
open FlagFourier (coeff coeff_sq transform_zero inverse_zero)
variable {n t : ℕ}

def draw (n t : ℕ) := SchurControl.carry n (transform t)

def mixer (f : Bits (n+t) → Bool) : UnitaryOn (n+t) :=
  (run (draw n t)).trans ((phase f false).trans (run (SchurControl.carry n (dagger (transform t)))))

def average (f : Bits (n+t) → Bool) (x : Bits n) : ℂ :=
  (∑ y : Bits t, weight (f (join x y)) false) / (2:ℂ)^t

theorem spread (v : Space n) (x : Bits n) (y : Bits t) :
    run (draw n t) (clean n t v) (join x y) = coeff t * v x := by sorry

theorem mean (v : Space n) (f : Bits (n+t) → Bool) (x : Bits n) :
    split (flat n t) (mixer f (clean n t v)) (zeros t) x = v x * average f x := by sorry

def below (k : Bits n → ℕ) (t : ℕ) (z : Bits (n+t)) :=
  decide (number (z ∘ right n t) < k (z ∘ left n t))

theorem below_join (k : Bits n → ℕ) (x : Bits n) (y : Bits t) :
    below k t (join x y) = decide (number y < k x) := by sorry

theorem sum_cut {a m : ℕ} (h : a ≤ m) :
    (∑ i : Fin m, if i.val < a then (1:ℂ) else -1) = 2*a-m := by sorry

theorem below_mean (k : Bits n → ℕ) (x : Bits n) (h : k x ≤ 2^t) :
    average (below k t) x = (2 * k x - (2:ℂ)^t) / (2:ℂ)^t := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- Schur Variable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The middle of Algorithm 4.1 with one call at coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.SchurVariable
open Model NandCompiler Tableaux GateBounds
open SchurControl SchurVariableSlice SchurFront
open scoped Classical
variable {n d : ℕ} {δ g : ℝ}

abbrev R (n d : ℕ) := ∀ k : Fin (n+1), Sorted k d → Word n (d+n)
abbrev u (n : ℕ) := BitCircuit.width (Fin (n+1))
abbrev t (n d : ℕ) := BitCircuit.width (Word n (d+n))

def keep (r : R n d) (a : VariableInput n d)
    (f : ∀ k : Fin (n+1), (Word k.val d → ℂ) → Sorted k d → Space (W n)) :=
  store (fun k : Fin (n+1) => BitCircuit.code k)
    (fun k => store (fun μ => BitCircuit.code (r k μ)) (f k (a.val k)))

theorem joint (r : R n d) (hr : ∀ k, Function.Injective (r k))
    (hf : (short Main.data n d).has g δ) (he : 0 ≤ δ) :
    Routed (fun a => keep r a src) (fun a => keep r a dst) g δ := by sorry

def onImages (r : R n d) (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ g : Perm k.val, Coset.fullJ (a.val k) μ g •
    ket (variableFrame k (r k μ) g)

def onLabels (r : R n d) (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
    CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket
      (join (BitCircuit.code k) (join (BitCircuit.code (r k μ)) ((FourierCode.code n).output ⟨k,L⟩)))

theorem execute (r : R n d) (hr : ∀ k, Function.Injective (r k))
    (hf : (short Main.data n d).has g δ) (he : 0 ≤ δ) :
    Routed (onImages r) (onLabels r) g δ := by sorry

end FourierSchur.SchurVariable

end
end

-- Small Cycle Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Control by a comparison of the retained digit. The flag is
uncomputed after each adjacent action, on all coherent branches. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Model Control BitCircuit NandCompiler GridFlagAux RoutingCircuit
open ShuffleLift (slot slot_ket slot_block)
variable {k n t B : ℕ} {X : Type}

def tagged (b : Bits t) (x : Space n) := slot (turn (flat t n)) b x

theorem change_tag {a b : X → Bits t}
    (h : Reach (fun i => ket (a i)) (fun i => ket (b i)) B) (x : X → Space n) :
    Reach (fun i => tagged (a i) (x i)) (fun i => tagged (b i) (x i)) B := by sorry

theorem on_flag {x y : X → Space n} (h : Reach x y B)
    (b : X → Bits (t+1)) (s : Layout (t+1) 1 t) :
    Reach (fun i => tagged (b i) (x i))
      (fun i => tagged (b i) (if b i (s (.inl 0)) then y i else x i)) (22*B) := by sorry

abbrev Digit (k : ℕ) := Fin (k+1)
abbrev bits (k : ℕ) := width (Digit k)
abbrev registers (k : ℕ) := bits k + 1

def off (d : Digit k) : Bits (registers k) := code (d,false)
def mark (i d : Digit k) : Bits (registers k) := code (d,decide (d < i))

theorem off_injective (k : ℕ) : Function.Injective (@off k) := by sorry

def price (k : ℕ) :=
  192 * ((0+(2+0+(4*bits k+5))) + (0+2)) + 3 * (registers k + registers k)

theorem compute (i : Digit k) :
    Reach (fun d => ket (off d)) (fun d => ket (mark i d)) (price k) := by sorry

def charge (k B : ℕ) := price k + 22*B + price k

theorem controlled {x y : X → Space n} (h : Reach x y B) (d : X → Digit k) (i : Digit k) :
    Reach (fun j => tagged (off (d j)) (x j))
      (fun j => tagged (off (d j)) (if d j < i then y j else x j)) (charge k B) := by sorry

end FourierSchur.SmallCycleControl

end
end

-- Tensor Shuffle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A shuffle with arbitrary retained data and physical word registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorShuffle
open Model Coset CosetCode BitCircuit NandCompiler SchurControl
open ShuffleRow ShuffleControl
open scoped Classical

variable {k d t u r : ℕ} {δ : ℝ}

def start (ψ : Row k d) : Space (n k d) := ∑ μ, ψ μ • ket (code μ.val)
def finish (ψ : Row k d) : Space (n k d) :=
  ∑ x, symmetric k (Fin d) ψ x • ket (code x)

theorem room (k d u r : ℕ) : n k d ≤ body k d u r := by sorry

theorem padded (x : Letters k d) :
    ReachPad (room k d u r) (ket (code x)) = ket (payload u r x) := by sorry

theorem prepare (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (he : 0 < δ) (he' : δ ≤ 1/10) :
    ∃ N, ∃ h : n k d ≤ N, ∃ c : Circuit N, c.length ≤ MultisetShuffle.budget k d δ ∧
      ∀ ψ : Row k d,
        ‖run c (ReachPad h (start ψ)) - ReachPad h (finish ψ)‖ ≤ δ * ‖ψ‖ := by sorry

variable {I X : Type} [Fintype I]

theorem joint (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (q : I → Bits t) (hq : Function.Injective q) (ψ : X → I → Row k d)
    (hn : ∀ x, ∑ i, ‖ψ x i‖^2 ≤ 1) :
    Routed (fun x => store q (fun i => start (ψ x i)))
      (fun x => store q (fun i => finish (ψ x i))) (MultisetShuffle.budget k d δ) δ := by sorry

end FourierSchur.TensorShuffle

end
end

-- Decode Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Error and size on arbitrary coherent Schur amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.DecodePhysical
open Model NandCompiler BitCircuit
open Tableaux hiding width
open DecodeBridge
open DecodeWiring (fee)
open CosetCode (w sortCost)
open LabelConversion (digits)
open RefineCode (Prepared)
variable {n d K a : ℕ} {δ : ℝ}

theorem stage_width (n d a : ℕ) :
    M n d a = n*(w n+w n+w d) + n*(w n+w n) + a + n*(w n+w n) := by sorry

theorem sort_units (hn : 2 ≤ n) (d : ℕ) :
    2*(4*n*fee n) + 2 + ((n*4+1)*(digits n*2+2)) + 4 + 6 +
      (n*w d+(n*4+1)*digits n) + (n*(w n+w n+w d)+n*(w n+w n)+n*(w n+w n)) ≤
      sortCost n d := by sorry

theorem bound (hn : 2 ≤ n) (ha : a ≤ K) (d : ℕ) :
    extra n d a ≤ 2000*sortCost n d+4*K ∧
    2*cost n d a + K ≤ 2000*sortCost n d+4*K := by sorry

def budget (n d K : ℕ) := 2000*sortCost n d+4*K

theorem budget_le (n : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 4000000000*n*w d*(w n+1)^3+4*K := by sorry

def Decoded (n d B : ℕ) (δ : ℝ) : Prop :=
  ∃ u, u ≤ B ∧ ∃ c : Circuit (W n d+u), c.length ≤ B ∧ (dagger c).length ≤ B ∧
    ∀ α : SchurLabel n d → ℂ,
      let x := clean _ u (∑ l, α l • src l)
      let y := clean _ u (∑ l, α l • dst l)
      ‖run c x-y‖ ≤ δ*‖WithLp.toLp 2 α‖ ∧
      ‖run (dagger c) y-x‖ ≤ δ*‖WithLp.toLp 2 α‖

theorem decode (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : Prepared n d K δ) :
    Decoded n d (budget n d K) δ := by sorry

end FourierSchur.DecodePhysical

end
end

-- Original Alphabet Gaussian
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact arithmetic of the two-qubit alphabet

Both real coordinates of every matrix entry are rational. This also
certifies algebraicity over the rationals of the complex entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix Model Model.Generation
open scoped Matrix.Norms.L2Operator

def Gaussian (z : ℂ) : Prop :=
  (∃ a : ℚ, z.re = (a : ℝ)) ∧ (∃ b : ℚ, z.im = (b : ℝ))

namespace Gaussian
variable {z w : ℂ}

theorem of_rat (a : ℚ) : Gaussian (a : ℂ) := by sorry

theorem zero : Gaussian 0 := by sorry

theorem one : Gaussian 1 := by sorry

theorem unitI : Gaussian Complex.I := by sorry

theorem add (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z+w) := by sorry

theorem sub (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z-w) := by sorry

theorem mul (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z*w) := by sorry

theorem conjugate (hz : Gaussian z) : Gaussian (star z) := by sorry

theorem pow (hz : Gaussian z) (n : ℕ) : Gaussian (z^n) := by sorry

theorem algebraic (hz : Gaussian z) : IsAlgebraic ℚ z := by sorry

theorem at_single {ι : Type} [DecidableEq ι] (i j k l : ι) (hz : Gaussian z) :
    Gaussian (single i j z k l) := by sorry

end Gaussian

theorem axis_gaussian {ι : Type} [Fintype ι] [DecidableEq ι] (t : Tag ι) (k l : ι) :
    Gaussian ((axis t).P k l) := by sorry

theorem signed_gaussian (b : Bool) : Gaussian (phase (signed b)) := by sorry

theorem matrix_gaussian (u : Label) (i j : Bits 2) :
    Gaussian ((corrected u).val i j) := by sorry

theorem gate_entry (u : Label) (i j : Bits 2) :
    entry 2 (gate u) i j = (corrected u).val i j := by sorry

theorem library_gaussian (v : Fin (library.count+1)) (i j : Bits 2) :
    Gaussian (entry 2 (library.gate v) i j) := by sorry

theorem library_algebraic (v : Fin (library.count+1)) (i j : Bits 2) :
    IsAlgebraic ℚ (entry 2 (library.gate v) i j) := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- TM Eval Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Polynomial-time evaluation by suffix iteration

The loop runs over the actual number of gates, with a quadratic bound
on the tape containing each intermediate Gaussian integer matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library SKCompiler TMLetter TMList SKEvaluateCore
open EffectiveLibraryBits Polynomial

variable {G : Alphabet} {n : ℕ}
variable [Data (Letter G n)] [Data (Numerators n)]

def sweepBudget : Polynomial ℕ :=
  4*X + 2 + 64*(2*((X+6)*(X+1)+2+2))

theorem snapshot_bound (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (hs : ∀ (A : Numerators n) (b : ℕ),
      (∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) →
      size A ≤ (2^n)^2 * (2*(b+2)))
    (t : Input G n) (j : ℕ) (hj : j ≤ t.2.vals.length) :
    size (snapshot Y t j) ≤ sweepBudget.eval (size t) := by sorry

theorem fast_begin (hi : Fast (fun q : List Bool => initial n q.length)) :
    Fast (beginState (G := G) (n := n)) := by sorry

theorem fast_advance (Y : Access) (d : Letter G n)
    (hp : Fast (fun z : Letter G n × List Bool =>
      place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)))
    (hm : Fast (fun z : Numerators n × Numerators n => multiply z.1 z.2)) :
    Fast (TMEval.advance Y d) := by sorry

theorem fast_raw (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (hi : Fast (fun q : List Bool => initial n q.length))
    (hp : Fast (fun z : Letter G n × List Bool =>
      place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)))
    (hm : Fast (fun z : Numerators n × Numerators n => multiply z.1 z.2))
    (hs : ∀ (A : Numerators n) (b : ℕ),
      (∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) →
      size A ≤ (2^n)^2 * (2*(b+2))) :
    Fast (fun t : Input G n => raw (feed Y n) t.1.length (t.2.vals.map Letter.g)) := by sorry

theorem finish (Y : Access)
    (hr : Fast (fun t : Input G n => raw (feed Y n) t.1.length (t.2.vals.map Letter.g)))
    (hf : Fast (fun z : List Bool × Numerators n =>
      fun i j => SKEvaluate.rounded (z.1.length+1) (z.2 i j))) :
    Fast (fun z : Input G n => source Y n (z.2.vals.map Letter.g) z.1.length) := by sorry

end FourierSchur.TMEval

end
end

-- TM Parse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The target parser returns the actual wire addresses in active-wire
order. The final component has exactly the format used by TMMatrix. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMParse
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput

variable {n : ℕ}

theorem extract_record (g : Gate n) (A : Numerators g.active) :
    extract (record g A) = (decide (g.active = 2),wire g 0,wire g 1,code A) := by sorry

theorem extract_slot (s : Slot n) (p : ℕ) :
    extract (s.tape p) = (decide (s.g.active = 2),wire s.g 0,wire s.g 1,code (s.read p)) := by sorry

theorem wire_valid (g : Gate n) (i : Fin g.active) :
    wire g i.val = (g.wires (.inl i)).val := by sorry

theorem wire_zero (g : Gate n) (h : g.active = 1) : wire g 1 = 0 := by sorry

theorem wire_distinct (g : Gate n) (h : g.active = 2) : wire g 0 ≠ wire g 1 := by sorry

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}

theorem split_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => code (N i,Rows.mk ((L i).map (fun s => s.tape (p i))))) := by sorry

theorem extract_writes (s : ∀ i, Slot (N i)) (p : ι → ℕ)
    (h : Writes w x (fun i => (s i).tape (p i))) :
    Writes w x (fun i => code (decide ((s i).g.active = 2),wire (s i).g 0,
        wire (s i).g 1,code ((s i).read (p i)))) := by sorry

end FourierSchur.TMParse

end
end

-- TM Transpose Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width and unary gate count from any target description -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput
open EffectiveLibraryLoop (unary)

variable {n : ℕ}

def gateCount (t : Tape) := List.replicate (TMParse.split t).2.vals.length false

theorem gateCount_fast : Fast gateCount := by sorry

theorem gateCount_description (L : List (Slot n)) (p : ℕ) :
    gateCount (description L p) = List.replicate L.length false := by sorry

def arity (t : Tape) := (TMParse.split t).1

theorem arity_fast : Fast arity := by sorry

theorem arity_description (L : List (Slot n)) (p : ℕ) :
    arity (description L p) = n := by sorry

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}

theorem count_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => unary (L i).length) := by sorry

theorem arity_writes (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => code (N i)) := by sorry

end FourierSchur.TMTranspose

end
end

-- TM Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. The output tapes for placed local words and the closing padding

The header names the two possible target wires and the new flag wire.
The precision is the length of a Boolean string. The word length is
represented by the actual list of library letters.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TMPlace
open Model Model.Generation Library EffectiveLibraryBits Control LibrarySynthesis
open TMLetter TMNet TMPlaceCore
open SKCompiler (Access)
variable {G : Alphabet} {n k a : ℕ}

def print (Y : Access) (p : ℕ) (g : Gate n) : Tape := record g (Y g.active g.U p)

def emit (Y : Access) (k : ℕ) (z : ℕ × ℕ × ℕ × List Bool × W G (k+1)) : Tape :=
  z.2.2.2.2.vals.flatMap (fun l => localGate Y k ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),l))

theorem fast_dispatch_list {A B C D E : Type} [Data A] [Data B] [Data C] [Data D] [Data E]
    {f : (A × B × C × D) × E → Tape} (hf : Fast f) :
    Fast (fun z : A × B × C × D × TMList.Rows E =>
      z.2.2.2.2.vals.flatMap (fun l => f ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),l))) := by sorry

theorem fast_emit (Y : Access) (h : SKInput.Supplied G Y) (k : ℕ) :
    Fast (emit (G:=G) Y k) := by sorry

theorem flag_left (e : Layout n k a) (i : Fin k) :
    withFlag e (.inl (flat k 1 (.inl i))) = flat n 1 (.inl (e (.inl i))) := by sorry

theorem flag_right (e : Layout n k a) (i : Fin 1) :
    withFlag e (.inl (flat k 1 (.inr i))) = flat n 1 (.inr i) := by sorry

theorem addresses (g : Gate n) (p : List Bool) :
    addr g.active (n,TMParse.wire g 0,TMParse.wire g 1,p) =
      (fun i => (withFlag g.wires (.inl i)).val) := by sorry

theorem emit_eq (Y : Access) (g : Gate n) (p : List Bool) (w : W G (g.active+1)) :
    emit Y g.active (n,TMParse.wire g 0,TMParse.wire g 1,p,w) =
      (place (withFlag g.wires) (out w)).flatMap (print Y p.length) := by sorry

def extra (B : SKCompiler.Data G) (Y : Access) (z : ℕ × List Bool × List Bool) : Tape :=
  let D := SKAlgorithm.extra B z.1 z.2.2.length
  (D ++ Model.dagger D).flatMap (print Y z.2.1.length)

theorem last_address (n : ℕ) :
    (fun _ : Fin 1 => n) = (fun i => (lastFlag n (.inl i)).val) := by sorry

theorem fast_last (Y : Access) (h : SKInput.Supplied G Y) (g : Gate 1) (hg : g.U ∈ G g.active) :
    Fast (fun z : ℕ × List Bool × List Bool =>
      print Y z.2.1.length (placeGate (lastFlag z.1) g)) := by sorry

theorem fast_extra (hG : Closed G) (B : SKCompiler.Data G) (Y : Access)
    (h : SKInput.Supplied G Y) : Fast (extra B Y) := by sorry

theorem records (C : Circuit n) {Y : Access} (hY : SKCompiler.Reliable G Y)
    (p : ℕ) (h : Allowed G C) :
    List.Forall₂ (Describes p) C (C.map (print Y p)) := by sorry

theorem describes {ι : Type} {width : ι → ℕ} (D : ∀ i, Circuit (width i)) {Y : Access}
    (hY : SKCompiler.Reliable G Y) (t : ι × ℕ) (h : Allowed G (D t.1)) :
    EffectiveLibraryTime.describes D t
      (unsigned (width t.1) ++ (D t.1).flatMap (print Y t.2)) := by sorry

end FourierSchur.TMPlace

end
end

-- TM Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Address calculation and access to fixed-size and growing tables -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMIndex
open Computability Model Generation Library EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryArithmetic
open TMList TMNet TMStage
variable {α β : Type} [Data α] [Data β] {G : Alphabet} {n : ℕ}

def u (i : ℕ) := List.replicate i false

theorem length (i : ℕ) : (u i).length = i := by sorry

theorem u_fast {f : α → ℕ} (hf : Writes (size : α → ℕ) code (fun a => unary (f a))) :
    Fast (fun a => u (f a)) := by sorry

theorem add_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => u (f a + c)) := by sorry

theorem sub_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => u (f a - c)) := by sorry

def divide : Reader Bool where
  initial := false
  next b _ := !b
  emit b _ := if b then [.bit false] else []
  finish _ := []

theorem half_scan (k : ℕ) : read divide (unary k) = unary (k / 2) := by sorry

theorem half {f : α → ℕ} (hf : Fast (fun a => u (f a))) :
    Fast (fun a => u (f a/2)) := by sorry

theorem lt_const {f : α → ℕ} (hf : Fast (fun a => u (f a))) (c : ℕ) :
    Fast (fun a => decide (f a < c)) := by sorry

theorem get (d : β) {f : α → Rows β} {j : α → ℕ} (hf : Fast f)
    (hj : Fast (fun a => u (j a))) :
    Fast (fun a => ((f a).vals[j a]?).getD d) := by sorry

theorem choose {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Fast (fun a => decide (p a))) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by sorry

end FourierSchur.TMIndex

end
end

-- TM Stage Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6. Space used by the bottom-up synthesis state. The bound holds for
every input tape, even if its entries do not approximate any target. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMStageSize
open Model Generation Library SpecialLibrary EffectiveLibraryBits
open TMList TMNet TMStage SKDictionary SKSelect SKSchedule SKReadout Polynomial
variable {G : Alphabet} {n b : ℕ}

theorem rows_bound {α : Type} [Data α] {B : ℕ} (xs : Rows α)
    (hx : ∀ x ∈ xs.vals, size x ≤ B) :
    size xs ≤ xs.vals.length * (2*B+1) := by sorry

def record (G : Alphabet) (n : ℕ) := 2 * Nat.card (TMLetter.Letter G n) + 1

theorem word_bound (w : W G n) : size w ≤ (out w).length * record G n := by sorry

theorem pick_length {D : Table n} {M : Read n} {k : ℕ}
    (z : ℕ → Numerators n) (hd : Valid G D b) :
    let c := SKProgram.lookup M z k D
    Allowed G c ∧ SU (run c) ∧ c.length ≤ b := by sorry

theorem program_length (h : Closed G) {M : Read n} {D : Table n}
    (hn : n ≤ 3) (hd : SKBuild.Seed G D b) (hm : Sound G M)
    (z : ℕ → Numerators n) (k : ℕ) :
    let c := SKProgram.program M D z k
    Allowed G c ∧ SU (run c) ∧ c.length ≤ (k+1)*limit b k := by sorry

def count (T : Book G n) := (view T).length + Fintype.card (SKSelect.Address n)

theorem table_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    (t : Book G n) {j k : ℕ} (hj : j ≤ k) (ht : view t = SKBuild.build M (view T) j j) :
    size t ≤ count T * (2 * (limit b k * record G n) + 1) := by sorry

theorem history_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    {L : History G n} {k : ℕ} (hl : Good M T k L) :
    size L ≤ k * (2*(count T * (2*(limit b k * record G n)+1))+1) := by sorry

theorem current_bound (h : Closed G) (M : Read n) (T : Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (view T) b) (hm : Sound G M)
    (A : Input n) (k : ℕ) :
    size (stage h M T A k).2 ≤ k*limit b k*record G n := by sorry

def poly (T : Book G n) (b : ℕ) : Polynomial ℕ :=
  let L := C b * (X+1)^25
  2*(X*(2*(C (count T) * (2*(L*C (record G n))+1))+1))+1 + X*L*C (record G n)

theorem bounded (h : Closed G) (M : SKSelect.Read n) (T : TMNet.Book G n)
    (hn : n ≤ 3) (hd : SKBuild.Seed G (TMNet.view T) b) (hm : SKSelect.Sound G M) :
    ∃ P : Polynomial ℕ, ∀ A : TMStage.Input n, ∀ k,
      EffectiveLibraryBits.size (TMStage.stage h M T A k) ≤ P.eval k := by sorry

end FourierSchur.TMStageSize

end
end

-- A2 TM Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. A bounded iteration rule for exact binary fractions

A single addition or multiplication increases the maximum component
length by at most the next operand length plus one.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMRequest (value_lt size_bound size_int)
open Polynomial

abbrev Pair := ℤ × ℤ

def height (r : Pair) := max (size r.1.natAbs) (size r.2.natAbs)

def plus (r s : Pair) : Pair := (r.1*s.2 + s.1*r.2,r.2*s.2)

def times (r s : Pair) : Pair := (r.1*s.1,r.2*s.2)

theorem size_height (r : Pair) : size r ≤ 3*height r+4 := by sorry

theorem height_size (r : Pair) : height r ≤ size r := by sorry

theorem magnitude_mul {r s : ℤ} {i j : ℕ}
    (hr : size r.natAbs ≤ i) (hs : size s.natAbs ≤ j) :
    (r*s).natAbs < 2^(i+j) := by sorry

theorem height_plus (r s : Pair) : height (plus r s) ≤ height r + height s + 1 := by sorry

theorem height_times (r s : Pair) : height (times r s) ≤ height r + height s + 1 := by sorry

theorem plus_fast : Fast (fun r : Pair × Pair => plus r.1 r.2) := by sorry

theorem times_fast : Fast (fun r : Pair × Pair => times r.1 r.2) := by sorry

def fold (op : Pair → Pair → Pair) (seed : Pair) (f : ℕ → Pair) : ℕ → Pair
  | 0 => seed
  | j+1 => op (fold op seed f j) (f j)

theorem fold_bound {op : Pair → Pair → Pair} (seed : Pair) (f : ℕ → Pair)
    (hh : ∀ r s, height (op r s) ≤ height r + height s + 1)
    {j K : ℕ} (hf : ∀ k < j, size (f k) ≤ K) :
    height (fold op seed f j) ≤ height seed + j * (K+1) := by sorry

variable {α : Type} [Data α] {n : α → ℕ}

def update (op : Pair → Pair → Pair) (f : α → ℕ → Pair)
    (v : α × Ix × Pair) : α × Ix × Pair :=
  (v.1,⟨v.2.1.val+1⟩,op v.2.2 (f v.1 v.2.1.val))

omit [Data α] in
theorem transition {op : Pair → Pair → Pair} (seed : Pair) {f : α → ℕ → Pair}
    (a : α) (j : ℕ) :
    (update op f)^[j] (a,⟨0⟩,seed) = (a,⟨j⟩,fold op seed (f a) j) := by sorry

theorem fold_fast (hn : Small n) (op : Pair → Pair → Pair) (seed : Pair)
    (ho : Fast (fun r : Pair × Pair => op r.1 r.2))
    (hh : ∀ r s, height (op r s) ≤ height r + height s + 1)
    (f : α → ℕ → Pair) (hf : Fast (fun s : α × Ix => f s.1 s.2.val)) :
    Fast (fun a => fold op seed (f a) (n a)) := by sorry

end FourierSchur.A2TM

end
end

-- A2 TM Sqrt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Binary fixed-point square roots on the finite-alphabet machine

The precision and input scale are unary. The signed input may be arbitrarily
long. A negative input is sent to zero, agreeing with `Real.sqrt`.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.A2TMSqrt
open EffectiveLibraryBits EffectiveLibraryBinary A2TM

/-- The denominator of the output is 2^(p+1). -/
def numerator (d p : ℕ) (x : ℤ) : ℤ :=
  Nat.sqrt (x.toNat * (2^(p+1))^2 / 2^d)

theorem power {α : Type} [Data α] {n : α → ℕ} (hn : Small n) :
    Fast (fun a => (2:ℕ)^n a) := by sorry

theorem fast {α : Type} [Data α] {d p : α → ℕ} {x : α → ℤ}
    (hd : Small d) (hp : Small p) (hx : Fast x) :
    Fast (fun a => numerator (d a) (p a) (x a)) := by sorry

theorem machine : Fast (fun a : (Ix × Ix) × ℤ => numerator a.1.1.val a.1.2.val a.2) := by sorry

theorem bounds (d p : ℕ) (x : ℤ) :
    (numerator d p x:ℝ) / 2^(p+1) ≤ Real.sqrt ((x:ℝ)/2^d) ∧
    Real.sqrt ((x:ℝ)/2^d) < ((numerator d p x:ℝ)+1) / 2^(p+1) := by sorry

theorem accuracy (d p : ℕ) (x : ℤ) :
    |(numerator d p x:ℝ) / 2^(p+1) - Real.sqrt ((x:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.A2TMSqrt

end
end

-- Twist Tree Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Site and alphabet levels on the mixed word space

This gives an operator factorization, first into commuting rotation
layers and then into commuting bisection layers. The level count is
separate from the cost of simulating a regularized matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites PrefixCoordinates
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S]
section
variable [LinearOrder α] {d : S → Bool} {h : ℝ} {I I' : Finset α}
  {A B E E' : Finset S} {X Y : Op (Space S α)}

def Slice (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (X : Op (Space S α)) : Prop :=
  ∃ (A B : Finset S) (K J : Finset α), Disjoint A B ∧ A ∪ B ⊆ E ∧ K ⊆ I ∧
    C d A B K J h X

theorem Slice.mono (hx : Slice d h E I X) (he : E ⊆ E') (hi : I ⊆ I') :
    Slice d h E' I' X := by sorry

theorem Slice.commutes (hx : Slice d h E I X) (hy : Slice d h E' I' Y)
    (hd : Disjoint I I' ∨ Disjoint E E') : Commute X Y := by sorry

theorem alphabet_rounds {t : Tree I} (hab : Disjoint A B) (hu : Product d A B h t X) :
    Rounds (Slice d h (A ∪ B) I) (depth t) X := by sorry

theorem site_rounds [Nonempty α] (d : S → Bool) (h : ℝ) (t : Tree I)
    {s : Site S} (hs : s.Valid) :
    Rounds (Slice d h s.support I) (height s * depth t) (eval d h t s) := by sorry

end

variable [LinearOrder α] [Nonempty α]

theorem comb_rounds (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : Tree I) (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      (∀ n, (widths t n).card ≤ 2) ∧ s.Valid ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2 * Nat.clog 2 k ∧
      (∀ l ∈ ls, Layer Prod.fst I h l) ∧
      Rounds (Slice Prod.fst h univ I) ((Nat.clog 2 k+2) * Nat.clog 2 I.card)
        (eval Prod.fst h t s) ∧
      eval Prod.fst h t s * ls.flatten.reverse.prod = eval Prod.fst h t (comb k) := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3. Prefix sectors for the actual comb transport

The only reassociation exposes a sibling pair at the end of its prefix.
All conjugations in the resulting formula are elements of the classical
prefix permutation algebra.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsSectors
open Finset PrefixCoordinates PrefixWords TwoGroupsProjector TwoGroupsTree
open TwistTree TwoGroupsLines TwoGroupsSibling

variable {k d n u : ℕ} {i j : Fin k} {b : Bool} {W : O k d} {q : ℝ}

theorem generator (hr : Relation q b u W) (hw : W ∈ unitary (O k d)) (hu : u+1 < n) :
    star W * G q k d b u * W ∈ algebra b n := by sorry

variable [Nonempty (Fin d)] {t : TwistTree.Tree (univ : Finset (Fin d))}

theorem prefix_generator (h : ℝ) (ht : Ordered t) (b : Bool)
    (hij : i.val+1 = j.val) (hn : j.val < n) :
    let S := eval Prod.fst h t (comb k)
    star S * G (Real.exp (-Real.pi*h)) k d b i.val * S ∈ algebra b n := by sorry

theorem sectors (T : HeckeTensor.Realization k d) (h : ℝ) (ht : Ordered t) :
    PhaseLogSectors.Sectors (Real.exp (-Real.pi*h))
      ((op k d).symm (eval Prod.fst h t (comb k)) * PhaseLogHecke.atParameter T 0) := by sorry

end FourierSchur.TwoGroupsSectors

end
end

-- Seed Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3. Reassociators preserve the classical image, including mixed blocks

The mixed contractions intertwine adjacent classical generators by moving
their defining site. Starting from the matching vector, each contraction
thus carries the entire generated subspace into the same subspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedImage

open PrefixCoordinates PrefixWords SeedFrame SeedClassical SeedCoupling MixedConnection
open HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogJucys
open SiteConnection Finset TwistSites Matrix

variable {k d : ℕ} {T : Realization k d} {v w : V k d}

structure Good (T : Realization k d) (v : V k d) : Prop where
  base : P T v = v
  mixed : ∀ i j : Fin k, P T (atom d (false,i) (true,j) v) = atom d (false,i) (true,j) v

theorem Good.plus (hv : Good T v) (hw : Good T w) : Good T (v+w) := by sorry

theorem Good.scale (hv : Good T v) (c : ℂ) : Good T (c • v) := by sorry

theorem Good.move (hv : Good T v) {p q : Fin k} (hpq : p.val+1 = q.val) :
    Good T (G 1 k d false p.val v) := by sorry

theorem Good.adjoin {X : Mat k d} (hv : Good T (vec X)) (B : HeckeForm.Blocks k) :
    Good T (vec (T.L 1 B * X)) := by sorry

theorem good (T : Realization k d) (x : Labels k d) :
    Good T (pack (PrefixTableau.col T x)) := by sorry

theorem atom_star {r s : Sites k} (hrs : r ≠ s) (d : ℕ) :
    star (atom d r s) = atom d r s := by sorry

theorem atom_invariant (T : Realization k d) {r s : Sites k} (hrs : r ≠ s) :
    Commute (atom d r s) (P T) := by sorry

variable {A B D : Finset (Sites k)} {h : ℝ} {W : O k d}

theorem pole_invariant (T : Realization k d) (hab : Disjoint A B) (h : ℝ) :
    Commute (pole Prod.fst A B univ h) (P T) := by sorry

theorem invariant (T : Realization k d) (hab : Disjoint A B) (hbd : Disjoint B D)
    (hw : reassociate Prod.fst A B D univ h W) : Commute W (P T) := by sorry

end FourierSchur.SeedImage

end
end

-- Half Route Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Coherent pair registers at an alphabet change -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HalfRoute
open Model NandCompiler BitCircuit SchurFront RectRegisters
open AlphabetMask (Pair)
variable {M j d : ℕ}

abbrev Ix (M d : ℕ) := Σ i : Fin (M+1), Pair i.val d
abbrev Side (M d : ℕ) := Fin (M+1) × Tableaux.Word M d
abbrev Layout (M d : ℕ) := Side M d × Side M d

def extend (h : j ≤ d) (x : Ix M j) : Ix M d := ⟨x.1,InitHalving.pair h x.2⟩

def data (hd : 2 ≤ d) (x : Ix M d) : Layout M d :=
  ((x.1,zeroWord hd x.1 x.2.1),(x.1,zeroWord hd x.1 x.2.2))

theorem data_injective (hd : 2 ≤ d) : Function.Injective (data (M:=M) hd) := by sorry

def enc (M d : ℕ) (hd : 2 ≤ d) : Ix M d ↪ Bits (A M d + A M d) :=
  ⟨fun x => code (data hd x), Encoding.inj.comp (data_injective hd)⟩

theorem enc_apply (hd : 2 ≤ d) (x : Ix M d) : enc M d hd x =
    join (variableWord hd x.1 x.2.1) (variableWord hd x.1 x.2.2) := by sorry

end FourierSchur.HalfRoute

end
end

-- Rect Slide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Moving a variable cut to the first position -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectSlide
open Tableaux (Word)
open BitCircuit RoutingCircuit
variable {N d : ℕ} {X A : Type} [Encoding A]
  {x : X → A} {l : X → Fin (N+1)} {w : X → Word N d}

def slide (z : Fin d) (b : Bool) (q : ℕ) (w : Word N d) (i : Fin N) : Fin d :=
  if b then (if h : i.val + q < N then w ⟨i.val+q,h⟩ else z)
  else (if h : q ≤ i.val then w ⟨i.val-q,by omega⟩ else z)

theorem slide_zero (z : Fin d) (b : Bool) (w : Word N d) : slide z b 0 w = w := by sorry

theorem slide_add (z : Fin d) (b : Bool) (p q : ℕ) (w : Word N d) :
    slide z b (p+q) w = slide z b q (slide z b p w) := by sorry

theorem slide_fixed (z : Fin d) (b : Bool) (q : ℕ)
    (hw : From x w 0) : From x (fun i => slide z b q (w i)) (N*2) := by sorry

def charge (N d : ℕ) := N*2 + width (Word N d)*3

theorem bit_step (z : Fin d) (b : Bool) (q : ℕ) (hq : q < Nat.clog 2 (N+1))
    (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => if (l i).val.testBit q then slide z b (2^q) (w i) else w i)
      (charge N d) := by sorry

theorem low_step (z : Fin d) (b : Bool) (q r : ℕ) (w : Word N d) :
    slide z b (r % 2^(q+1)) w =
      if r.testBit q then slide z b (2^q) (slide z b (r%2^q) w)
      else slide z b (r%2^q) w := by sorry

theorem dynamic (z : Fin d) (b : Bool)
    (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => slide z b (l i).val (w i)) (Nat.clog 2 (N+1)*charge N d) := by sorry

def compareBill (N : ℕ) := 2+(4*Nat.clog 2 (N+1)+5)

theorem lt_cost (hl : From x l 0) (j : Fin (N+1)) :
    From x (fun i => decide (j < l i)) (compareBill N) := by sorry

def revBill (N : ℕ) := 2+N*(compareBill N+2+Nat.clog 2 (N+1)*3)

theorem rev (hl : From x l 0) :
    From x (fun i => Fin.rev (l i)) (revBill N) := by sorry

def splice (q : Fin (N+1)) (a b : Word N d) : Word N d :=
  fun i => if i.val < q.val then a i else b i

def maskBill (N d : ℕ) := N*(compareBill N + Nat.clog 2 d*3)

theorem splice_cost {r : X → Word N d} (hl : From x l 0) (hw : From x w 0) (hr : From x r 0) :
    From x (fun i => splice (l i) (w i) (r i)) (maskBill N d) := by sorry

def splitBill (N d : ℕ) :=
  2+maskBill N d + revBill N + Nat.clog 2 (N+1)*charge N d

def parts (z : Fin d) (q : Fin (N+1)) (w : Word N d) :=
  (splice q w (fun _ => z), Fin.rev q, slide z true q.val w)

theorem parts_cost (z : Fin d) (hl : From x l 0) (hw : From x w 0) :
    From x (fun i => parts z (l i) (w i)) (splitBill N d) := by sorry

def fuse (z : Fin d) (q : Fin (N+1)) (w r : Word N d) :=
  splice q w (slide z false q.val r)

theorem fuse_cost (z : Fin d) {r : X → Word N d} (hl : From x l 0)
    (hw : From x w 0) (hr : From x r 0) :
    From x (fun i => fuse z (l i) (w i) (r i)) (splitBill N d) := by sorry

end FourierSchur.RectSlide

end
end

-- Rect Wire Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Physical records for the two tableaux and the completed list of cells -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectWire
open RectRegisters BitCircuit GateBounds

variable {N d v : ℕ}

abbrev Packet (N : ℕ) := LabelConversion.Packed (N*4+1) (Fin (N+1))

def pkt (p : GateBounds.Pairs N) : Packet N := ⟨FourierCode.fields (FourierCode.pairs p)⟩

theorem pkt_code (p : GateBounds.Pairs N) :
    code (pkt p) = (FourierCode.code N).output p := by sorry

def copy (i : Item N d v) : Packet N := pkt ⟨i.l,i.r,i.Q,i.Q⟩

theorem copy_code (i : Item N d v) : code (copy i) = i.copyQ := by sorry

def order (i : Item N d v) (j : Fin N) : Fin v × Fin d :=
  (Fin.append i.ms i.us (Fin.cast i.size.symm j),
    Fin.append i.a i.b (Fin.cast i.size.symm j))

theorem order_left (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    order i j = (i.ms ⟨j.val,hj⟩,i.a ⟨j.val,hj⟩) := by sorry

theorem order_right (i : Item N d v) (j : Fin N) (hj : i.l.val ≤ j.val) :
    order i j = (i.us ⟨j.val-i.l.val,by have := i.size; omega⟩,
      i.b ⟨j.val-i.l.val,by have := i.size; omega⟩) := by sorry

end FourierSchur.RectWire

end
end

-- Cut Law Times
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Prefix observations on the two sides of a threshold cut -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open AlphabetMask (Mask)
open AlphabetRestriction (lengths lengths_zero lengths_mono)
open PathMarginals (turn prefixPath)
open ThresholdProject (chosenMask)
open Tableaux (row height)
open Finset

variable {k d c m r : ℕ}

theorem input_count (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i = (univ.filter (fun a : Fin k => a.val < f ∧
      (row ((turn b p).2.1.val.symm a)).val = i)).card := by sorry

theorem input_le (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i ≤ k := by sorry

theorem output_le (f : ℕ) (b : Bool) (z : Residual k r d) (i : ℕ) :
    output f b z i ≤ k := by sorry

theorem input_zero (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) (hi : c ≤ i) :
    input f b p i = 0 := by sorry

theorem input_mono (f : ℕ) (b : Bool) (p : Labels k c) : Antitone (input f b p) := by sorry

theorem input_total (f : ℕ) (hf : k ≤ f) (b : Bool) (p : Labels k c) :
    input f b p = lengths p.1.val := by sorry

theorem time_total (f : ℕ) (hf : k ≤ f) (u : Mask k r m) : time f u = m := by sorry

theorem output_total (f : ℕ) (hf : k ≤ f) (b : Bool) (z : Residual k r d) :
    output f b z = lengths z.2.1.val := by sorry

theorem mask_time (k n : ℕ) (u : Mask (k+n) r m) :
    time k u = MaskPrefix.size k n u := by sorry

theorem input_shape {f : ℕ} (hf : f ≤ k) (b : Bool) (p : Labels k c) :
    input f b p = RowCut.pad (ThresholdBasis.shape hf b p) := by sorry

theorem output_shape (k n : ℕ) (b : Bool) (z : Residual (k+n) r d) :
    output k b z = RowCut.pad (ThresholdBasis.shape
      (MaskPrefix.size_le k n (chosenMask b z.1)) b z.2) := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Ratio Delete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The one-row insertion relation in Lemma 5.6. Slots are strictly
increasing maps so the kept cells and letters have the original order. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioDelete
open Tableaux HeckeEncoding HeckeSplit
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open BottomSort (rowAt)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

def row (p : Labels k c) (b : Bool) (i : Fin k) : ℕ :=
  rowAt (turn b p).2.1 i

structure Deletes (d : ℕ) (p : Labels k (d+1)) (a : Labels m d)
    (e : Bool → Fin m → Fin k) : Prop where
  mono : ∀ b, StrictMono (e b)
  kept : ∀ b i, i ∈ Set.range (e b) ↔ row p b i ≠ d
  rows : ∀ b i, row p b (e b i) = row a b i

def Aligned (p : Labels k (r+d+1)) (y : Residual k r (d+1)) : Prop :=
  ∀ b i, row p b i = r+d ↔
    ∃ j, (chosenMask b y.1).val i = Sum.inr j ∧ row y.2 b j = d

def Inserts (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∃ e f, Deletes (r+d) p a e ∧ Deletes d y.2 z.2 f ∧
    (∀ b i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) ((chosenMask b z.1).val i)) ∧
    Aligned p y

theorem row_lt (p : Labels k c) (b : Bool) (i : Fin k) : row p b i < c := by sorry

theorem row_count (p : Labels k c) (b : Bool) (i : ℕ) :
    lengths p.1.val i = (univ.filter fun x => row p b x = i).card := by sorry

theorem rowOf_deletes {s : Shape (m+n)} {u : Shape m} {P : SYT s} {A : SYT u}
    {σ : BottomRoute.Perm (m+n)} (h : LastRow.Deletes d P A σ) :
    (∀ i, i ∈ Set.range (BottomRoute.slots m n σ) ↔ rowAt P i ≠ d) ∧
    (∀ i, rowAt P (BottomRoute.slots m n σ i) = rowAt A i) := by sorry

def Extends (e : Fin m → Fin k) (x : Word m d) (X : Word k (d+1)) : Prop :=
  (∀ i, X (e i) = (x i).castSucc) ∧ ∀ i, i ∉ Set.range e → X i = Fin.last d

theorem extends_iff (σ : BottomRoute.Perm (m+n)) (x : Word m d) (X : Word (m+n) (d+1)) :
    Extends (BottomRoute.slots m n σ) x X ↔ X = BottomRoute.word n σ x := by sorry

open HeckeFactor (encode)
open CutRatioSmall (gamma gamma_sq gamma_pos)

def Formula (t : ℝ) (d : ℕ) (p : Labels k (d+1)) (a : Labels m d)
    (e : Bool → Fin m → Fin k) : Prop :=
  ∀ (x y : Word m d) (X Y : Word k (d+1)), Extends (e false) x X → Extends (e true) y Y →
    encode k (d+1) t (X,Y) p = (gamma t d p : ℂ) * encode m d t (x,y) a

theorem delete_eval_aux (ht : 1 < t) (p : Labels (m+n) (d+1)) (hn : lengths p.1.val d = n) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e ∧ Formula t d p a e := by sorry

theorem delete_eval (ht : 1 < t) (p : Labels k (d+1)) (hm : m + lengths p.1.val d = k) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e ∧ Formula t d p a e := by sorry

theorem deletes_exists (ht : 1 < t) (p : Labels k (d+1)) (hm : m + lengths p.1.val d = k) :
    ∃ a : Labels m d, ∃ e, Deletes d p a e := by sorry

end FourierSchur.CutRatioDelete

end
end

-- Cut Width Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Residual width under the iterated deletion law

The shifted comparison for each step bounds overwidth by survival of
the diagram to the right of the width cutoff. The probability that an
entire diagram disappears is a ratio of principal Schur specializations. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthLaw
open RowCut Finset CutWidthOrder
variable {q : ℝ} {d r v : ℕ} {a b : Shape}

def over (v : ℕ) (a : Shape) : ℝ := if v < a 0 then 1 else 0
def gone (a : Shape) : ℝ := if a 0 = 0 then 1 else 0

theorem expect_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) {f : Shape → ℝ} (hf : 0 ≤ f)
    (d r : ℕ) : 0 ≤ CutLaw.expect q d f r := by sorry

theorem over_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (v d r : ℕ) :
    0 ≤ CutLaw.expect q d (over v) r := by sorry

theorem compare (hq : 0 < q) (hq' : q < 1) (aa : Antitone a) (ab : Antitone b)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hb : ∀ i, d+r ≤ i → b i = 0)
    (hab : a ≤ shift v b) :
    CutLaw.expect q d (over v) r a ≤ CutLaw.expect q d (over 0) r b := by sorry

theorem exhaustive (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    (ha : ∀ i, d+r ≤ i → a i = 0) :
    CutLaw.expect q d (over 0) r a + CutLaw.expect q d gone r a = 1 := by sorry

theorem cannot_finish
    (ha : ∀ i, d+r ≤ i → a i = 0) (h : a r ≠ 0) :
    CutLaw.expect q d gone r a = 0 := by sorry

theorem disappear (hq : 0 < q) (hq' : q < 1) (d : ℕ) (aa : Antitone a)
    (ha : ∀ i, r ≤ i → a i = 0) :
    CutLaw.expect q d gone r a = Z r q a / Z (d+r) q a := by sorry

theorem hook_comparison (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hv : ∀ i, r ≤ i → a i ≤ v) :
    CutLaw.expect q d (over v) r a ≤ 1 - Z r q (drop v a) / Z (d+r) q (drop v a) := by sorry

/-- Under the area cutoff, the nonempty part of the excess diagram
has height strictly less than half the original alphabet. -/
theorem excess_height (aa : Antitone a) {u M : ℕ} (hu : 0 < u)
    (ha : ∀ i, u ≤ i → a i = 0) (hm : ∑ i ∈ range u, a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ u*v) :
    ∃ h : ℕ, 2*h < u ∧ (∀ i, h ≤ i → a i ≤ v) ∧ (∑ i ∈ range h, drop v a i) ≤ M := by sorry

/-- The concrete witnesses for the operator estimate. The exponent
is at least the ceiling of one quarter of the initial alphabet size. -/
theorem width_witness (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    {M : ℕ} (hu : 0 < d+r) (hd : 4*d ≤ d+r)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hm : ∑ i ∈ range (d+r), a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ (d+r)*v) :
    ∃ h : ℕ, h ≤ r ∧ (d+r+3)/4 ≤ r+1-h ∧
      (∀ i, h ≤ i → drop v a i = 0) ∧ (∑ i ∈ range h, drop v a i) ≤ M ∧
      CutLaw.expect q d (over v) r a ≤ 1 - Z r q (drop v a) / Z (d+r) q (drop v a) := by sorry

theorem width_probability (hq : 0 < q) (hq' : q < 1) (aa : Antitone a)
    {M : ℕ} (hu : 0 < d+r) (hd : 4*d ≤ d+r)
    (ha : ∀ i, d+r ≤ i → a i = 0) (hm : ∑ i ∈ range (d+r), a i ≤ M)
    (hv : a 0 ≤ v ∨ 2*M ≤ (d+r)*v) :
    CutLaw.expect q d (over v) r a ≤ (M:ℝ) * q^((d+r+3)/4) := by sorry

end FourierSchur.CutWidthLaw

end
end
