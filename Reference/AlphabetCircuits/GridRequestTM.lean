import Reference.AlphabetCircuits.GridSurround
import Reference.AlphabetCircuits.HotControl
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.TensorPowers.ControlledTransform
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.RowOperations.RowRecursionPathRead
import Reference.Interactions.PriceChecked
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.AlphabetCircuits.DensePair
import Reference.Interactions.LayoutReady
import Reference.Recursion.RecursionNodeTreeCost
import Reference.Interactions.LedgerChosen
import Reference.Encodings.RectCreateRoute
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Gaussian.Sign
import Reference.Interactions.LinkPlan
import Reference.Interactions.NextBandFinish
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.Recursion.RecursionNodeBatch
import Reference.SchurTransform.TrimmingCost
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Hecke.InitialState
set_option Elab.async true

-- Original Alphabet Grid Request TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The transform printer on the physical sizes, including the data registers

The five binary fields are k, l, g-1, r-1 and κ-1. The number of axes and
the idle data width are computed by the printer. Neither a gate list nor
a permutation of wire addresses is a request field. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter.Request
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open TMPlaceCore (cat fast_unsigned)
open Hot.Actual (pair_nat fast_clog)
open PulseGrid (pairBits pair_width)
open EffectiveLibraryBinary (nat_sub)
open Retained.Printer (binary request)

abbrev Input := ℕ × ℕ × ℕ × ℕ × ℕ

def key (x : Input) := Nat.pair (Nat.pair x.1 x.2.1)
  (Nat.pair (Nat.pair x.2.2.1 x.2.2.2.1) x.2.2.2.2)

def parse (t : ℕ) : Input :=
  (t.unpair.1.unpair.1,t.unpair.1.unpair.2,t.unpair.2.unpair.1.unpair.1,
    t.unpair.2.unpair.1.unpair.2,t.unpair.2.unpair.2)

theorem parse_key (x : Input) : parse (key x) = x := by sorry

def tag : Input ↪ ℕ := ⟨key,Function.LeftInverse.injective parse_key⟩
def parameters := binary tag

def groups (x : Input) := x.2.2.1+1
def rank (x : Input) := x.2.2.2.1+1
def precision (x : Input) := x.2.2.2.2+1
def axes (x : Input) := 4*groups x*rank x*rank x
def words (x : Input) := pairBits x.1 x.2.1 (groups x) (rank x)
def width (x : Input) := axes x * precision x + words x

def index (x : Input) := Nat.pair x.2.2.2.2 (Nat.pair (axes x-2) (words x))
def gates (x : Input) : Circuit (width x) := forward (axes x) (precision x) (words x)

theorem parse_fast : Fast parse := by sorry

theorem groups_fast : Fast groups := by sorry

theorem rank_fast : Fast rank := by sorry

theorem precision_fast : Fast precision := by sorry

theorem axes_fast : Fast axes := by sorry

theorem words_fast : Fast words := by sorry

theorem width_fast : Fast width := by sorry

theorem index_fast : Fast index := by sorry

theorem axes_large (x : Input) : 2 ≤ axes x := by sorry

theorem sizes (x : Input) :
    bits (index x) = precision x ∧ count (index x)+2 = axes x ∧ data (index x) = words x := by sorry

def subquery (s : Tape) :=
  unsigned (index (parse (TMParse.number s))) ++ TMParse.rest s

theorem subquery_poly : Poly subquery := by sorry

theorem change_width {ι : Type} {params : Encoding ι Bool} {N M : ι → ℕ}
    {C : ∀ i, Circuit (N i)} {D : ∀ i, Circuit (M i)}
    (h : Generation.Uniform params N C)
    (he : ∀ i, N i = M i) (hd : ∀ i, HEq (C i) (D i)) : Generation.Uniform params M D := by sorry

theorem uniform : Generation.Uniform parameters width gates := by sorry

theorem inverse_uniform : Generation.Uniform parameters width (fun x => dagger (gates x)) := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter.Request

end
end

-- Small Uniform Chronology Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An addressed sorting tape with exact network semantics and a linear times polylogarithmic cost -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
variable {w : ℕ} {a : DataBank} {x : ℕ → ℕ} {v : ℕ → Bool}

def sortSteps (m w : ℕ) := layerSize (StableRouting.count m) w * (bits m*bits m)
def sortRows (n m w : ℕ) (a : DataBank) :=
  stackRows n (StableRouting.count m) w a (gridIndex m)
def sortedBank (n m w : ℕ) (a : DataBank) :=
  stackResult n (StableRouting.count m) w a (bits m*bits m)

theorem sort_safe (ha : Available n (StableRouting.count m) w a) :
    Live n (sortSteps m w) (sortRows n m w a) := by sorry

theorem sort_before (ha : Available n (StableRouting.count m) w a) :
    Available (n+sortSteps m w) (StableRouting.count m) w (sortedBank n m w a) := by sorry

theorem sort_action (ha : Contains v (StableRouting.count m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v) :
    Contains v (StableRouting.count m) w (sortedBank n m w a) ((StableRouting.network m).run x) := by sorry

theorem sort_execute (ha : Available n (StableRouting.count m) w a)
    (hv : Contains v (StableRouting.count m) w a x) :
    ∃ y, (∀ i < n, y i = v i) ∧ Runs n (sortSteps m w) (sortRows n m w a) y ∧
      Contains y (StableRouting.count m) w (sortedBank n m w a) ((StableRouting.network m).run x) := by sorry

theorem sort_count (m w : ℕ) :
    sortSteps m w = (1+11*w)*StableRouting.count m*(bits m*bits m) := by sorry

theorem sort_limit (hm : 1 < m) (w : ℕ) :
    sortSteps m w ≤ m * (2*(1+11*w)*bits m^2) := by sorry

variable {α : Type} [Data α] {l z e : α → ℕ} {A : α → DataBank}
theorem packedCount_fast (hz : Fast z) : Fast (fun q => StableRouting.count (z q)) := by sorry

theorem sortSteps_fast (hz : Fast z) (he : Fast e) :
    Fast (fun q => sortSteps (z q) (e q)) := by sorry

theorem sortRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A) :
    TableRows (fun q => sortRows (l q) (z q) (e q) (A q)) := by sorry

theorem sortedBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A) :
    BinaryBank (fun q => sortedBank (l q) (z q) (e q) (A q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Spec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! 第三轮待证目标。这里仅定义命题并核对第二轮已存在的类型。 -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits
open QueryPhysical QueryPulseThreshold OriginalAlphabet
open NandCompiler (join ket)
open RowRecursionPrice (changes deformation delta)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

def Printed (U : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (U z).1) ∧
  Uniform SmallEraseTM.parameters _ (fun z => (U z).2) ∧
  Uniform SmallEraseTM.parameters _ (fun z => dagger (U z).2)

/-- 主机按时间、符号、左右掩码、左右词的顺序给出单槽。 -/
def Slot (v : Σ n, Circuit n) (lib : Library) (q K j D G : ℕ) (δ : ℝ) : Prop :=
  let n := (2*q+4+(1+(K+K)*1))+(K+K)*Nat.clog 2 j
  let state₀ : Sections q K j → Space n := fun x =>
    ∑ z : Controls q K × Tableaux.Word (K+K) j,
      let c := z.1
      let masks := (GridTensorCore.read (Hot.rows (K+K) 1)).symm
        (fun i => BitCircuit.code (join c.2.2.1 c.2.2.2 i))
      let letters := (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
        (fun i => BitCircuit.code (z.2 i))
      x c z.2 • ket (join (join (BitCircuit.code c.1) (join (BitCircuit.code c.2.1) masks)) letters)
  v.1 ≤ K*G ∧
  (∃ g ≤ K*G, ∃ l : List ℕ, Billed lib v.2 g l ∧ Billed lib (dagger v.2) g l ∧
    squares l ≤ K*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G) ∧
  ∃ h : n ≤ v.1, ∀ x : Sections q K j, Supported D x →
    let a := state₀ x
    let b := state₀ (pulse D digital x)
    ‖run v.2 (ReachPad h a) - ReachPad h b‖ ≤ δ*‖a‖ ∧
    ‖run (dagger v.2) (ReachPad h b) - ReachPad h a‖ ≤ δ*‖b‖

/-- 只固定相对精度指数 1 和时间幂 10。R 可随设备负载增大。 -/
def Installed (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G R : ℕ) (δ : ℝ) : Prop :=
  let q := callBits N ((1:ℝ)+4+6) 1 10
  QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N ∧
  δ ≤ Real.exp (-callExponent ((1:ℝ)+4+6) 1 10 * N) ∧
  (∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank lib q M d D G R δ) ∧
  ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (Nat.pair (GridPrinter.Request.key (0,0,K,D,N-1)) j)) lib q K j D G δ

/-- 同一门列先按原始单槽，再按物理矩阵调用计费。-/
def Trace (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D B : ℕ)
    (H : ℝ) (v : Σ n, Circuit n) (l : List ℕ) : Prop :=
  let slots : Library := fun n K c => ∃ j, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧
    (⟨n,c⟩ : Σ m, Circuit m) = V (Nat.pair (GridPrinter.Request.key (0,0,K,D,N-1)) j)
  v.1 ≤ B ∧
  (∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧ Billed (Extended slots) v.2 g ks) ∧
  (∃ g ≤ B, Billed (Extended lib) v.2 g l ∧ Billed (Extended lib) (dagger v.2) g l.reverse) ∧
  squares l ≤ B ∧ ∀ b ∈ l, (b:ℝ) ≤ H

/-- 单一线路作用在所有长度、所有许可标签的任意相干叠加上。 -/
def Acts (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (t ε : ℝ) : Prop :=
  let n := RectRegisters.A M d + RectRegisters.A M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • RectEncoder.output hd (AppendPort.label (f i))
    let y := ∑ i, a i • AppendPort.column hd t (f i)
    ‖x‖ = ‖y‖ ∧
    ‖run v.2 (ReachPad h x) - ReachPad h y‖ ≤ ε*‖x‖ ∧
    ‖run (dagger v.2) (ReachPad h y) - ReachPad h x‖ ≤ ε*‖y‖

/-- 引理 6.1。T 的键按 N、M、d、w、D、分子、分母的顺序编码。 -/
def Layer61 (V T : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ →
    let v := T (Nat.pair (Nat.pair N M)
      (Nat.pair (Nat.pair d w) (Nat.pair D (Nat.pair a b))))
    let B := M*N^e
    let ε := Real.exp (-(N:ℝ))
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) ε ∧
      AppendPort.Change M d w hd (Real.exp (-Real.pi*h)) (B*(1+R):ℕ) ε

/-- 算法 5.2。四次实际调用使用上面同一台 T。列表保留重复和执行次序。 -/
def Rows52 (V T : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ L M u s w : ℕ, ∀ A : ℝ, ∀ lib G R δ,
    RowRecursionPrice.Input L M u s w → 0 < A → (A+1)*L ≤ N →
    (M:ℝ) ≤ Real.exp N → ((s+w:ℕ):ℝ) ≤ Real.exp N → G ≤ N^t →
    Installed V lib N M (s+w) G R δ →
    let rows := changes L M u s w
    let get := fun c : RowRecursionPrice.Change =>
      T (Nat.pair (Nat.pair N M)
        (Nat.pair (Nat.pair c.alphabet c.limit) (Nat.pair (s+w) (Nat.pair (L^2) (delta L u)))))
    let B := M*N^e
    let ε := RowRecursionPrice.tolerance A L
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let gateCost := fun c : RowRecursionPrice.Change =>
      if c.inverse then (dagger (get c).2).length else (get c).2.length
    RowRecursionPrice.Supply L M u s w (fun c => (gateCost c:ℝ)) ε ∧
    ∃ bills : RowRecursionPrice.Change → List ℕ,
      (∀ c ∈ rows,
        Trace V lib N M c.alphabet (s+w) B H (get c) (bills c) ∧
        ∀ hd : 1 ≤ c.alphabet, Acts (get c) M c.alphabet c.limit hd
          (Real.exp (-Real.pi * deformation L u)) ε) ∧
      let ledger := rows.flatMap (fun c => if c.inverse then (bills c).reverse else bills c)
      squares ledger ≤ 4*B ∧ (∀ p ∈ ledger, (p:ℝ) ≤ H) ∧
      (rows.map gateCost).sum ≤ 4*B*(1+R)

/-- 一次选定生成器，再遍历全部二进制请求。 -/
def Goal : Prop :=
  ∀ (V : ℕ → Σ n, Circuit n), Printed V → ∀ t : ℕ, 2 ≤ t →
    ∃ (N₀ e : ℕ) (T : ℕ → Σ n, Circuit n), Printed T ∧
      Layer61 V T t N₀ e ∧ Rows52 V T t N₀ e

/-- A single occupied wire block already bounds both the physical
clock width and the alphabet width by the per-position budget. -/
theorem Installed.floor {V : ℕ → Σ n, Circuit n} {lib : Library} {N M D G R : ℕ} {δ : ℝ}
    (h : Installed V lib N M D G R δ) (hM : 0 < M) (hD : 0 < D) :
    2 * callBits N ((1:ℝ)+4+6) 1 10 + 7 + 2 * Nat.clog 2 D ≤ G := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable tagged records as ordered integers, with a top sentinel strictly above all genuine rows -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word Cell padded tag)
variable {a b c j d : ℕ}

def field (w x y : ℕ) := y + 2^w*x

theorem field_carry {x y : ℕ} (hy : y < 2^b) : field b x y < 2^b*(x+1) := by sorry

theorem field_lt {x y x' y' : ℕ} (hy : y < 2^b) (h : x < x' ∨ x = x' ∧ y < y') :
    field b x y < field b x' y' := by sorry

theorem field_bound {x y : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    field b x y < 2^(b+a) := by sorry

def ranked (x : Word a ×ₗ Fin (m+1)) :=
  field (bits (m+1)) (ofLex x).1.val (ofLex x).2.val

def packedCell (x : Cell a b m) :=
  field b (ranked (m:=m) (toLex ((ofLex x).1,(ofLex (ofLex x).2).1))) (ofLex (ofLex x).2).2.val

def packedSize (a b m : ℕ) := b + (bits (m+1)+a)

theorem packed_bounded (x : Cell a b m) : packedCell x < 2^packedSize a b m := by sorry

theorem packed_order : StrictMono (packedCell (a:=a) (b:=b) (m:=m)) := by sorry

def taggedNumber (x : WithTop (Cell a b m)) : ℕ :=
  x.recTopCoe (2^packedSize a b m) packedCell

theorem tagged_order : StrictMono (taggedNumber (a:=a) (b:=b) (m:=m)) := by sorry

theorem tagged_bounded (x : WithTop (Cell a b m)) : taggedNumber x < 2^(packedSize a b m+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete empty gate lists with the entire pair of length and word
registers.  Both accounting layers and both directions refer to this list. -/
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical RectRegisters
open scoped Classical

def idle (M d : ℕ) : Σ n, Circuit n := ⟨A M d + A M d, []⟩

variable {M d w B N : ℕ} {t ε H : ℝ}

theorem idle_width (M d : ℕ) :
    (idle M d).1 =
      (Nat.clog 2 (M+1) + M*Nat.clog 2 d) + (Nat.clog 2 (M+1) + M*Nat.clog 2 d) := by sorry

theorem idle_bound (M : ℕ) (hN : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) :
    (idle M d).1 ≤ M*N^3 := by sorry

theorem idle_trace {V : ℕ → Σ n, Circuit n} {lib : Library} {D : ℕ}
    (h : (idle M d).1 ≤ B) : Trace V lib N M d D B H (idle M d) [] := by sorry

theorem idle_acts (hd : 1 ≤ d) (he : 0 ≤ ε)
    (h : AppendPort.column (M:=M) (v:=w) hd t = AppendPort.column hd 1) :
    Acts (idle M d) M d w hd t ε := by sorry

theorem idle_unary (M w : ℕ) (ht : 0 < t) (he : 0 ≤ ε) (hd : 1 ≤ 1) :
    Acts (idle M 1) M 1 w hd t ε := by sorry

theorem idle_vacuum (w : ℕ) (hd : 1 ≤ d) (t : ℝ) (he : 0 ≤ ε) :
    Acts (idle 0 d) 0 d w hd t ε := by sorry

theorem idle_zero (M w : ℕ) (hd : 1 ≤ d) (he : 0 ≤ ε) :
    Acts (idle M d) M d w hd 1 ε := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Acts Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same physical circuit implements the deformation in both directions
on arbitrary coherent inputs.  The phase-script discrepancy is a zero-gate
estimate and is discharged without substituting a different gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model InteractionLayerLength SmallUniform
open RectRegisters (A)
open AppendPort (column)
open CutWidthProjection (Inputs)
open scoped Classical

variable {M d w N : ℕ} {hd : 1 ≤ d} {t ε δ : ℝ} {v : Σ n, Circuit n}

theorem port_iff :
    Acts v M d w hd t ε ↔
      PortAction v.2 (column (M:=M) (v:=w) hd 1) (column hd t) ε := by sorry

theorem Acts.pad (hv : Acts v M d w hd t ε) (h : v.1 ≤ N) :
    Acts ⟨N,widen h v.2⟩ M d w hd t ε := by sorry

theorem Acts.normalized (hd' : 2 ≤ d) (ht : 0 < t) (h : A M d + A M d ≤ v.1)
    (hv : ∀ x : UnitInput M d w,
      ‖run v.2 (ReachPad h (basis hd 1 x)) - ReachPad h (basis hd t x)‖ ≤ ε) :
    Acts v M d w hd t ε := by sorry

theorem phase_discrepancy {X : Type} {n : ℕ} {x y : X → Space n}
    (hc : Close x y 0 ε) (i : X) : ‖x i - y i‖ ≤ ε := by sorry

theorem Acts.phase [Nonempty (Fin d)] (hd' : 2 ≤ d) (ht : 0 < t)
    (h : A M d + A M d ≤ v.1) (l : List PhaseLogCalls.Query)
    (hv : ∀ x : UnitInput M d w,
      ‖run v.2 (ReachPad h (basis hd 1 x)) - ReachPad h (result hd l x)‖ ≤ δ)
    (hs : Close (result (M:=M) (w:=w) hd l) (basis hd t) 0 ε) :
    Acts v M d w hd t (δ+ε) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits
open QueryPhysical QueryPulseThreshold OriginalAlphabet
open NandCompiler (join ket)
open RowRecursionPrice (changes deformation delta)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

/-! Exact single-slot billing, with the same binary printer on every request. -/

def slotKey (N K D j : ℕ) : ℕ :=
  Nat.pair (GridPrinter.Request.key (0,0,K,D,N-1)) j

def singleSlots (V : ℕ → Σ n, Circuit n) (N M d D : ℕ) : Library :=
  fun n K c => ∃ j, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧
    (⟨n,c⟩ : Σ m, Circuit m) = V (slotKey N K D j)

variable {V : ℕ → Σ n, Circuit n} {lib : Library}
variable {N M d D G R K j : ℕ} {δ : ℝ}

theorem single_ratio (hk : K ≤ M) (hd : 0 < d) (hD : d ≤ D) :
    (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

theorem single_bill (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) :
    Billed (Extended (singleSlots V N M d D)) (V (slotKey N K D j)).2 0 [K] := by sorry

/-- An outer query costs one occurrence of capacity K. The inner list is
reversed for the adjoint. Both projections are for this very same circuit. -/
theorem Installed.single_trace (h : Installed V lib N M D G R δ)
    (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    let v := V (slotKey N K D j)
    (K:ℝ)/D ≤ (M:ℝ)/d ∧ K ≤ K*G ∧
    (∃ l, Trace V lib N M d D (K*G) (max 1 ((M:ℝ)/D)*G) v l) ∧
    v.2.length ≤ K*G*(1+R) ∧ (dagger v.2).length ≤ K*G*(1+R) := by sorry

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)

theorem slotKey_fast {X S Y J : ℕ → ℕ}
    (hx : Fast X) (hs : Fast S) (hy : Fast Y) (hj : Fast J) :
    Fast (fun z => slotKey (X z) (S z) (Y z) (J z)) := by sorry

open TMPlaceCore (cat fast_unsigned)
open A2TM EffectiveLibraryTime
open SmallEraseTM (parameters query_eq)

theorem slot_reindex {w : ℕ → ℕ} {C : ∀ k, Circuit (w k)} {f : ℕ → ℕ}
    (hC : Uniform parameters w C) (hf : Fast f) :
    Uniform parameters (fun k => w (f k)) (fun k => C (f k)) := by sorry

theorem Printed.single_print (hv : Printed V) {X S Y J : ℕ → ℕ}
    (hx : Fast X) (hs : Fast S) (hy : Fast Y) (hj : Fast J) :
    Printed (fun z => V (slotKey (X z) (S z) (Y z) (J z))) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Bands
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The schedule visits capacities in increasing dyadic order. Its last
entry is the actual capacity, even when the latter is not a power of two.
The random-access printer caps the bit shift before computing a power. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext
open QueryCapacity (scale buckets)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)

def bandCount (M : ℕ) := Nat.clog 2 M + 1
def bandK (M i : ℕ) := scale M (min i (Nat.clog 2 M))
def bands (M : ℕ) := (List.range (bandCount M)).map (bandK M)

variable {M K i j : ℕ}

theorem bandCount_pos (M : ℕ) : 0 < bandCount M := by sorry

theorem bandK_eq (M i : ℕ) : bandK M i = scale M i := by sorry

theorem bandK_last (M : ℕ) : bandK M (Nat.clog 2 M) = M := by sorry

theorem bandK_mem (M i : ℕ) : bandK M i ∈ buckets M := by sorry

theorem bandK_pos (hM : 0 < M) (i : ℕ) : 0 < bandK M i := by sorry

theorem bandK_le (M i : ℕ) : bandK M i ≤ M := by sorry

theorem bandK_log (hi : i < bandCount M) : Nat.clog 2 (bandK M i) = i := by sorry

theorem bandK_lt (hij : i < j) (hj : j < bandCount M) : bandK M i < bandK M j := by sorry

theorem bands_eq (M : ℕ) :
    bands M = (List.range (Nat.clog 2 M+1)).map (scale M) := by sorry

theorem bands_length (M : ℕ) : (bands M).length = bandCount M := by sorry

theorem bands_get (hi : i < (bands M).length) : (bands M)[i] = bandK M i := by sorry

theorem mem_bands : K ∈ bands M ↔ K ∈ buckets M := by sorry

theorem bands_nodup (M : ℕ) : (bands M).Nodup := by sorry

theorem bands_count (hk : K ∈ buckets M) : (bands M).count K = 1 := by sorry

theorem bands_perm (M : ℕ) : (bands M).Perm (buckets M).toList := by sorry

theorem bands_sum_map {A : Type} [AddCommMonoid A] (M : ℕ) (f : ℕ → A) :
    ((bands M).map f).sum = ∑ K ∈ buckets M, f K := by sorry

theorem bands_bill (M : ℕ) :
    ((bands M).map (fun K => 4*M/K*K)).sum ≤ bandCount M*(4*M) := by sorry

theorem bands_prefix_sum (hi : i ≤ Nat.clog 2 M) :
    ((List.range i).map (bandK M)).sum + 1 = 2^i := by sorry

theorem bands_sum (M : ℕ) : (bands M).sum = 2^Nat.clog 2 M - 1 + M := by sorry

theorem bands_sum_le (M : ℕ) : (bands M).sum ≤ 3*M := by sorry

section
variable {α : Type} [Data α] {M i : α → ℕ}

theorem bandLog_small (hM : Fast M) : Small (fun q => Nat.clog 2 (M q)) := by sorry

theorem bandCount_small (hM : Fast M) : Small (fun q => bandCount (M q)) := by sorry

theorem bandCount_fast (hM : Fast M) : Fast (fun q => bandCount (M q)) := by sorry

theorem bandMin_fast (hi : Fast i) (hM : Fast M) :
    Fast (fun q => min (i q) (M q)) := by sorry

theorem bandShift_small (hM : Fast M) (hi : Fast i) :
    Small (fun q => min (i q) (Nat.clog 2 (M q))) := by sorry

theorem bandK_fast (hM : Fast M) (hi : Fast i) :
    Fast (fun q => bandK (M q) (i q)) := by sorry

theorem bands_fast (hM : Fast M) :
    Fast (fun q => TMList.Rows.mk (bands (M q))) := by sorry

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Star
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A printer for the complex-conjugate branch of QueryPhysical.Extended.
Each gate keeps its addresses and its place in the list. Negating only
the imaginary numerators preserves the requested dyadic precision. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open QuerySegmentsConjugate
open scoped ComplexConjugate

namespace StarPrint
open TMList TMAdjointGate
open TMAdjoint (rows packet code_rows)
open TMPlaceCore (cat fast_unsigned)

variable {k n p : ℕ}

def numbers (A : Numerators k) : Numerators k :=
  fun i j => ((A i j).1, -(A i j).2)

theorem mirrored_entry (U : UnitaryOn k) (i j : Bits k) :
    entry k (mirrored U) i j = conj (entry k U i j) := by sorry

theorem accurate {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (mirrored U) (numbers A) p := by sorry

theorem fast_numbers (k : ℕ) : Fast (numbers (k:=k)) := by sorry

theorem fast_entries : Fast (fun e : Entry => code (numbers e.A)) := by sorry

def emit (e : Entry) := record (gate e.g) (numbers e.A)

theorem emit_eq (e : Entry) :
    emit e = EffectiveLibraryOutput.heading e.g ++ code (numbers e.A) ++ [Γ'.ket] := by sorry

theorem fast_emit : Fast emit := by sorry

def transform (z : ℕ × Rows Entry) := unsigned z.1 ++ (z.2.vals.map emit).flatten

theorem fast_transform : Fast transform := by sorry

theorem writes {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (SKInput.Slot (N i))) (d : ι → ℕ)
    (h : Writes w x (fun i => SKInput.description (L i) (d i))) :
    Writes w x (fun i => transform (rows (L i) (d i))) := by sorry

theorem records (L : List (SKInput.Slot n)) (d : ℕ) :
    List.Forall₂ (Describes d) ((L.map SKInput.Slot.g).map gate)
      ((rows L d).2.vals.map emit) := by sorry

end StarPrint

theorem star_uniform_general {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => (C i).map QuerySegmentsConjugate.gate) := by sorry

theorem star_uniform {width : ℕ → ℕ} {C : ∀ i, Circuit (width i)}
    (h : Generation.Uniform SmallEraseTM.parameters width C) :
    Generation.Uniform SmallEraseTM.parameters width
      (fun i => (C i).map QuerySegmentsConjugate.gate) := by sorry

theorem star_printed {U : ℕ → Σ n, Circuit n} (h : Printed U) :
    Printed (fun i => ⟨(U i).1, (U i).2.map QuerySegmentsConjugate.gate⟩) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary sums of variable-length schedules. The exact-fraction loop
starts at zero with denominator one. Its denominator stays one, so the
binary numerator alone is the required natural number at every prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open EffectiveLibraryBits EffectiveLibraryBinary A2TM TMList

theorem sum_fold (f : ℕ → ℕ) (n : ℕ) :
    fold plus (0,1) (fun i => ((f i:ℤ),1)) n =
      ((((List.range n).map f).sum:ℤ),1) := by sorry

theorem fast_sum {α : Type} [Data α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Small n) (hf : Fast (fun t : α × Ix => f t.1 t.2.val)) :
    Fast (fun q => ((List.range (n q)).map (f q)).sum) := by sorry

theorem sum_rows_range (x : List ℕ) :
    (List.range x.length).map (fun i => x[i]?.getD 0) = x := by sorry

theorem fast_rows_sum {α : Type} [Data α] {x : α → Rows ℕ} (hx : Fast x) :
    Fast (fun q => (x q).vals.sum) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2. The four calls use the same generator and the same
external denominator. The forward gate list at each key witnesses both
the isometry and its price. The adjoint reverses the inner ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical
open RowRecursionPrice (Change Input changes delta deformation tolerance)
variable {V T : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε ε' θ δ : ℝ} {l : List ℕ}

theorem Acts.mono (h : Acts v M d w hd θ ε) (he : ε ≤ ε') :
    Acts v M d w hd θ ε' := by sorry

theorem Acts.change (h : Acts v M d w hd θ ε) :
    AppendPort.Change M d w hd θ v.2.length ε := by sorry

theorem Trace.shift (h : Trace V lib N M d D B H v l) (a : Acts v M d w hd θ ε) :
    RowHalvingScale.Shift lib M d w hd θ B ε l := by sorry

theorem Trace.bounded (h : Trace V lib N M d D B H v l) :
    RowHalvingScale.Bounded B H l := by sorry

namespace Rows

def key (N L M u s w : ℕ) (c : Change) :=
  Nat.pair (Nat.pair N M)
    (Nat.pair (Nat.pair c.alphabet c.limit) (Nat.pair (s+w) (Nat.pair (L^2) (delta L u))))

def cost (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (c : Change) :=
  let v := T (key N L M u s w c)
  if c.inverse then (dagger v.2).length else v.2.length

theorem cost_eq (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (c : Change) :
    cost T N L M u s w c = (T (key N L M u s w c)).2.length := by sorry

theorem cap {c : Change} (hc : c ∈ changes L M u s w) : c.cap = M := by sorry

theorem valid (h : Input L M u s w) (hl : L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (c : Change) (hc : c ∈ changes L M u s w) :
    RowHalvingScale.Valid M 1 N
      ⟨⟨M,c.alphabet,c.limit,false⟩,s+w,-(((L^2:ℕ):ℝ)/delta L u)⟩ ∧
    0 < delta L u ∧ (delta L u:ℝ) ≤ 2*Real.exp N := by sorry

theorem occurrence (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, Trace V lib N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      cost T N L M u s w c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, Acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by sorry

theorem aggregate {bills : Change → List ℕ} {g : Change → ℕ} {q : ℕ}
    (cs : List Change) (h : ∀ c ∈ cs, RowHalvingScale.Bounded B H (bills c) ∧ g c ≤ q) :
    RowHalvingScale.Bounded (cs.length*B) H
      (cs.flatMap (fun c => if c.inverse then (bills c).reverse else bills c)) ∧
    (cs.map g).sum ≤ cs.length*q := by sorry

end Rows

theorem Layer61.rows52 (hT : Layer61 V T t N₀ e) : Rows52 V T t N₀ e := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical wiring for an installed slot. All fresh wires follow the incoming register.
    Spectator wires are left in their original positions. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

def width (p K j : ℕ) := (2*p+4+(1+(K+K)*1))+(K+K)*Nat.clog 2 j

def widen (e : Layout n b t) (h : b+a=m) : Layout (n+a) m t :=
  (Equiv.sumCongr (finCongr h.symm) (Equiv.refl _)).trans (QueryPhysical.wires e a)

def dock (e : Layout n b t) (h : b ≤ m) : Layout (n+(m-b)) m t :=
  widen e (Nat.add_sub_of_le h)

theorem widen_active (e : Layout n b t) (h : b+a=m) (i : Fin m) :
    (widen e h (.inl i)).val =
      if H : i.val < b then (e (.inl ⟨i.val,H⟩)).val else n+(i.val-b) := by sorry

theorem dock_active (e : Layout n b t) (h : b ≤ m) (i : Fin m) :
    (dock e h (.inl i)).val =
      if H : i.val < b then (e (.inl ⟨i.val,H⟩)).val else n+(i.val-b) := by sorry

theorem dock_idle (e : Layout n b t) (h : b ≤ m) (i : Fin t) :
    dock e h (.inr i) = Fin.castAdd (m-b) (e (.inr i)) := by sorry

theorem widen_bound (e : Layout n b t) (h : b+a=m) (x y : Space n) (c : Circuit m)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run c (ReachPad (show b ≤ m by omega) (split e x z)) -
      ReachPad (show b ≤ m by omega) (split e y z)‖ ≤ δ * ‖split e x z‖) :
    ‖run (place (widen e h) c) (clean n a x) - clean n a y‖ ≤ δ * ‖x‖ := by sorry

theorem dock_bound (e : Layout n b t) (h : b ≤ m) (x y : Space n) (c : Circuit m)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run c (ReachPad h (split e x z)) - ReachPad h (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (place (dock e h) c) (clean n (m-b) x) - clean n (m-b) y‖ ≤ δ * ‖x‖ := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the logical codes on the physical rows, including the degenerate
    one-letter alphabet, for which every letter has width zero. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open BitCircuit (code loc)

def stack (f : Fin n ≃ Fin m) (g : Fin a ≃ Fin b) : Fin (n+a) ≃ Fin (m+b) :=
  (flat n a).symm.trans ((Equiv.sumCongr f g).trans (flat m b))

theorem stack_pair {A B : Type} [BitCircuit.Encoding A] [BitCircuit.Encoding B]
    (f : Fin n ≃ Fin (BitCircuit.width A)) (g : Fin a ≃ Fin (BitCircuit.width B))
    (x : A) (y : B) :
    code (x,y) ∘ stack f g = join (code x ∘ f) (code y ∘ g) := by sorry

def rowOrder (A : Type) [BitCircuit.Encoding A] (n : ℕ) :
    Fin (n * BitCircuit.width A) ≃ Fin (BitCircuit.width (Fin n → A)) :=
  (Hot.rows n _).symm.trans ((Equiv.sigmaEquivProd _ _).trans (loc (Fin n) _))

theorem row_bits {A : Type} [BitCircuit.Encoding A] (x : Fin n → A) :
    code x ∘ rowOrder A n =
      (GridTensorCore.read (Hot.rows n (BitCircuit.width A))).symm (fun i => code (x i)) := by sorry

def oneOrder (K : ℕ) : Fin K ≃ Fin (BitCircuit.width (Bits K)) :=
  (Equiv.prodUnique (Fin K) (Fin 1)).symm.trans (loc (Fin K) 1)

theorem one_bits (x : Bits K) : code x ∘ oneOrder K = x := by sorry

def maskOrder (K : ℕ) : Fin ((K+K)*1) ≃ Fin (BitCircuit.width (Bits K × Bits K)) :=
  (Hot.rows (K+K) 1).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodUnique _ _).trans (stack (oneOrder K) (oneOrder K))))

theorem mask_bits (x y : Bits K) :
    code (x,y) ∘ maskOrder K =
    (GridTensorCore.read (Hot.rows (K+K) 1)).symm (fun i => code (join x y i)) := by sorry

def controlOrder (p K : ℕ) :
    Fin (2*p+4+(1+(K+K)*1)) ≃ Fin (BitCircuit.width (Controls p K)) :=
  stack (Equiv.refl _) (stack (Equiv.refl _) (maskOrder K))

theorem control_bits (c : Controls p K) :
    code c ∘ controlOrder p K =
    join (code c.1) (join (code c.2.1)
      ((GridTensorCore.read (Hot.rows (K+K) 1)).symm
        (fun i => code (join c.2.2.1 c.2.2.2 i)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Panel Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All capacities share one bank plan. No bound on device latency is
needed for the charged circuit or the sum of squared dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerLedger (priceBound)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (collect live weight initial finalAmp)
open QueryPulseThreshold (callBits)
open InteractionLayerPrice (Paid peak)
open PhaseLogRetained (scale)
open PhaseLogResult (program)

variable {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem common_installed {u : ℕ} {X : Type}
    (hV : Installed V lib N M D G R δ) (ht : 2 ≤ t) (hG : G ≤ N^t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : 1 ≤ d) (hs : d ≤ D)
    (hD : (D:ℝ) ≤ Real.exp N) (hw : w ≤ D) :
    InteractionLayerNext.BandTree.Bus (callBits N ((1:ℝ)+4+6) 1 10)
      D w u M d (M*N^(4*t+44)) X hd := by sorry

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Installed V lib N M D G R δ) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (peak M D G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Transform Reduction Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact gate count and the charged device come from the same
circuit acting on all coherent inputs. The inverse uses its dagger and
the reversed tensor invoice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open InteractionLayerNext (Trace Acts)
open InteractionLayerPrice (peak)
open RowHalvingScale (Call)
open RecursionNode (Devices Weighted)

abbrev Machine := ℕ → Σ n, Circuit n
abbrev Box := Σ n, Circuit n

variable {V : Machine} {lib : Library} {N P M d w : ℕ} {δ ε t : ℝ} {a : Call}
  {l : List ℕ} {u : Box}

def Entry (V : Machine) (lib : Library) (N P : ℕ) (a : Call)
    (δ : ℝ) (u : Box) (l : List ℕ) : Prop :=
  Trace V lib N a.change.cap a.change.alphabet a.D (a.change.cap*P)
    (peak a.change.cap a.D P) u l ∧
  ∀ hd : 1 ≤ a.change.alphabet, Acts u a.change.cap a.change.alphabet a.change.limit hd
    (Real.exp (-Real.pi*a.z)) δ

def directed (u : Box) (b : Bool) : Circuit u.1 := if b then dagger u.2 else u.2

def ordered (l : List ℕ) (b : Bool) := if b then l.reverse else l

theorem directed_cost (u : Box) (b : Bool) : (directed u b).length = u.2.length := by sorry

theorem acts_change {hd : 1 ≤ d} (h : Acts u M d w hd t δ) :
    AppendPort.Change M d w hd t u.2.length δ := by sorry

theorem acts_mono {hd : 1 ≤ d} (h : Acts u M d w hd t δ) (he : δ ≤ ε) :
    Acts u M d w hd t ε := by sorry

theorem Entry.bill (h : Entry V lib N P a δ u l) :
    ∃ g ≤ a.change.cap*P,
      Billed (Extended lib) (directed u a.change.inverse) g (ordered l a.change.inverse) ∧
      Billed (Extended lib) (dagger (directed u a.change.inverse)) g (ordered l a.change.inverse).reverse ∧
      RowHalvingScale.Bounded (a.change.cap*P) (peak a.change.cap a.D P) (ordered l a.change.inverse) := by sorry

theorem Entry.weighted {f : ℕ → ℝ} (h : Entry V lib N P a δ u l) (hp : Weighted lib f) :
    (u.2.length:ℝ) ≤ ((a.change.cap*P:ℕ):ℝ) + (l.map f).sum := by sorry

theorem Entry.device (hd : 2 ≤ a.change.alphabet)
    (h : Entry V lib N P a δ u l) : Devices lib P δ a := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Constant and concatenated bit addresses for packed fields, including projections after sorting -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {w d x y j : ℕ} {a b : ℕ → ℕ} {v : ℕ → Bool}
def joinAt (w : ℕ) (a b : ℕ → ℕ) (i : ℕ) := if i < w then a i else b (i-w)
def beyond (w : ℕ) (a : ℕ → ℕ) (i : ℕ) := a (w+i)

theorem field_bits (hy : y < 2^w) (x i : ℕ) :
    (field w x y).testBit i = if i < w then y.testBit i else x.testBit (i-w) := by sorry

theorem join_safe (ha : Accepts n w a) (hb : Accepts n d b) :
    Accepts n (w+d) (joinAt w a b) := by sorry

theorem join_value (hy : y < 2^w) (ha : Encodes v w a y) (hb : Encodes v d b x) :
    Encodes v (w+d) (joinAt w a b) (field w x y) := by sorry

theorem split_value (hy : y < 2^w) (h : Encodes v (w+d) a (field w x y)) :
    Encodes v w a y ∧ Encodes v d (beyond w a) x := by sorry

theorem split_safe (h : Accepts n (w+d) a) :
    Accepts n w a ∧ Accepts n d (beyond w a) := by sorry

def bitAddr (z : ℕ) (x : Bool) := if x then z+1 else z
def fixedWord (z x i : ℕ) := bitAddr z (x.testBit i)
def FixedPair (v : ℕ → Bool) (z : ℕ) := v z = false ∧ v (z+1) = true
def firstPair (i : ℕ) := fixedStep (decide (i = 1))

theorem firstPair_safe (n : ℕ) : Live n 2 firstPair := by sorry

theorem firstPair_run (h : Runs n 2 firstPair v) : FixedPair v n := by sorry

theorem bitAddr_run (h : FixedPair v n) (b : Bool) : v (bitAddr n b) = b := by sorry

theorem fixedWord_safe (n x w : ℕ) : Accepts (n+2) w (fixedWord n x) := by sorry

theorem fixedWord_run (h : FixedPair v n) (x w : ℕ) : Encodes v w (fixedWord n x) x := by sorry

variable {l z p i : ℕ → ℕ} {A B : ℕ → ℕ → ℕ}
theorem joinAt_fast (hl : Fast l) (ha : TableBits A) (hb : TableBits B) :
    TableBits (fun q => joinAt (l q) (A q) (B q)) := by sorry

theorem beyond_fast (hl : Fast l) (ha : TableBits A) :
    TableBits (fun q => beyond (l q) (A q)) := by sorry

theorem bitAddr_fast {g : ℕ → Bool} (hz : Fast z) (hg : Fast g) :
    Fast (fun q => bitAddr (z q) (g q)) := by sorry

theorem fixedWord_fast (hz : Fast z) (hp : Fast p) :
    TableBits (fun q => fixedWord (z q) (p q)) := by sorry

theorem firstPair_fast : TableRows (fun _ : ℕ => firstPair) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Orthogonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonal length sectors. The exact weight of every length is used,
including zero. Without an external copy of the length, no assumption on
the directions of the error vectors is needed. A retained copy gives the
stronger sum-of-squares estimate for the explicitly placed circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model (Circuit Space run)
open InteractionLayerLength
open RectRegisters (A)
open SmallCycleControl (off off_injective registers)
open SchurControl (store carry)
open scoped Classical
variable {M d N w : ℕ} {δ ε : ℝ} {v : Σ n, Circuit n}

theorem length_energy (hd : 2 ≤ d) (x : Amps M d) :
    ∑ k, ‖box (by omega) x k‖^2 = ‖load (by omega) x‖^2 := by sorry

theorem length_defect (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ∑ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖^2 ≤ (δ*‖load (by omega) x‖)^2 := by sorry

theorem retained_error (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ‖run (carry (registers M) c)
      (ReachPad (Nat.add_le_add_left h _) (store off (box (by omega) x))) -
      ReachPad (Nat.add_le_add_left h _) (store off (box (by omega) y))‖ ≤
      δ*‖load (by omega) x‖ := by sorry

theorem coherent_error (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ‖run c (ReachPad h (load (by omega) x)) - ReachPad h (load (by omega) y)‖ ≤
      Real.sqrt ((M:ℝ)+1)*(δ*‖load (by omega) x‖) := by sorry

theorem Acts.by_relative [Nonempty (Fin d)] (hd : 2 ≤ d) (he : 0 ≤ δ)
    (h : A M d + A M d ≤ v.1) {t : ℝ} (ht : 0 < t) (l : List PhaseLogCalls.Query)
    (hk : ∀ (x : UnitInput M d w) k,
      ‖run v.2 (ReachPad h (box (by omega) (encoded 1 (extend x.val)) k)) -
        ReachPad h (box (by omega) (applied l (extend x.val)) k)‖ ≤
        δ*‖box (by omega) (encoded 1 (extend x.val)) k‖)
    (hs : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) t) 0 ε) :
    Acts v M d w (by omega) t (Real.sqrt ((M:ℝ)+1)*δ+ε) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary layer and installed slot requests. The keys contain no
control data, angular tables, wire addresses or quantum input. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open OriginalAlphabet.Hot.Actual (pair_nat)

def request (N M d w D a b : ℕ) :=
  Nat.pair (Nat.pair N M) (Nat.pair (Nat.pair d w) (Nat.pair D (Nat.pair a b)))
def reqN (q : ℕ) := q.unpair.1.unpair.1
def reqM (q : ℕ) := q.unpair.1.unpair.2
def reqd (q : ℕ) := q.unpair.2.unpair.1.unpair.1
def reqw (q : ℕ) := q.unpair.2.unpair.1.unpair.2
def reqD (q : ℕ) := q.unpair.2.unpair.2.unpair.1
def reqa (q : ℕ) := q.unpair.2.unpair.2.unpair.2.unpair.1
def reqb (q : ℕ) := q.unpair.2.unpair.2.unpair.2.unpair.2

@[simp] theorem reqN_request (N M d w D a b : ℕ) :
    reqN (request N M d w D a b) = N := by sorry

@[simp] theorem reqM_request (N M d w D a b : ℕ) :
    reqM (request N M d w D a b) = M := by sorry

@[simp] theorem reqd_request (N M d w D a b : ℕ) :
    reqd (request N M d w D a b) = d := by sorry

@[simp] theorem reqw_request (N M d w D a b : ℕ) :
    reqw (request N M d w D a b) = w := by sorry

@[simp] theorem reqD_request (N M d w D a b : ℕ) :
    reqD (request N M d w D a b) = D := by sorry

@[simp] theorem reqa_request (N M d w D a b : ℕ) :
    reqa (request N M d w D a b) = a := by sorry

@[simp] theorem reqb_request (N M d w D a b : ℕ) :
    reqb (request N M d w D a b) = b := by sorry

theorem reqN_fast : Fast reqN := by sorry

theorem reqM_fast : Fast reqM := by sorry

theorem reqd_fast : Fast reqd := by sorry

theorem reqw_fast : Fast reqw := by sorry

theorem reqD_fast : Fast reqD := by sorry

theorem reqa_fast : Fast reqa := by sorry

theorem reqb_fast : Fast reqb := by sorry

def printSlotKey (N D K j : ℕ) := slotKey N K D j

section
variable {N M d w D a b K j : ℕ → ℕ}

theorem request_fast (hn : Fast N) (hm : Fast M) (hd : Fast d) (hw : Fast w)
    (hD : Fast D) (ha : Fast a) (hb : Fast b) :
    Fast (fun q => request (N q) (M q) (d q) (w q) (D q) (a q) (b q)) := by sorry

theorem printSlotKey_fast (hn : Fast N) (hD : Fast D) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => printSlotKey (N q) (D q) (K q) (j q)) := by sorry

theorem Printed.reindex {V : ℕ → Σ n, Circuit n} {f : ℕ → ℕ} (hv : Printed V)
    (hf : Fast f) : Printed (fun q => V (f q)) := by sorry

theorem Printed.slot {V : ℕ → Σ n, Circuit n} (hv : Printed V) (hn : Fast N)
    (hD : Fast D) (hk : Fast K) (hj : Fast j) :
    Printed (fun q => V (printSlotKey (N q) (D q) (K q) (j q))) := by sorry

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two nested bills for the same printed circuit. The outer list
contains slot capacities, and the inner list device sizes, in execution
order. A widened gate list uses the explicit printable front embedding. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

abbrev slotLibrary := singleSlots

structure Receipt (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D : ℕ)
    (H : ℝ) {n : ℕ} (c : Circuit n) (k g : ℕ) (ks l : List ℕ) : Prop where
  outer : Billed (Extended (slotLibrary V N M d D)) c k ks
  inner : Billed (Extended lib) c g l
  cap : ∀ b ∈ l, (b:ℝ) ≤ H

namespace Receipt

theorem gates (c : Circuit n) :
    Receipt V lib N M d D H c c.length c.length [] [] := by sorry

theorem mono (h : Receipt V lib N M d D H c k g ks l) (hH : H ≤ J) :
    Receipt V lib N M d D J c k g ks l := by sorry

theorem dagger (h : Receipt V lib N M d D H c k g ks l) :
    Receipt V lib N M d D H (Model.dagger c) k g ks.reverse l.reverse := by sorry

theorem conjugate (h : Receipt V lib N M d D H c k g ks l) :
    Receipt V lib N M d D H (c.map QuerySegmentsConjugate.gate) k g ks l := by sorry

theorem place (h : Receipt V lib N M d D H c k g ks l) (e : Layout m n a) :
    Receipt V lib N M d D H (Control.place e c) k g ks l := by sorry

theorem pad (h : Receipt V lib N M d D H c k g ks l) (hn : n ≤ m) :
    Receipt V lib N M d D H (SmallUniform.widen hn c) k g ks l := by sorry

theorem seq (h : Receipt V lib N M d D H c k g ks l)
    (h' : Receipt V lib N M d D H c' k' g' ks' l') :
    Receipt V lib N M d D H (c++c') (k+k') (g+g') (ks++ks') (l++l') := by sorry

theorem trace (h : Receipt V lib N M d D H c k g ks l)
    (hn : n ≤ B) (hk : k ≤ B) (hg : g ≤ B) (hs : ks.sum ≤ B) (hl : squares l ≤ B) :
    Trace V lib N M d D B H ⟨n,c⟩ l := by sorry

end Receipt

namespace Trace
variable {v : Σ n, Circuit n}

theorem receipt (h : Trace V lib N M d D B H v l) :
    ∃ k ≤ B, ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
      Receipt V lib N M d D H v.2 k g ks l := by sorry

theorem gates (c : Circuit n) (hn : n ≤ B) (hc : c.length ≤ B) :
    Trace V lib N M d D B H ⟨n,c⟩ [] := by sorry

theorem mono (h : Trace V lib N M d D B H v l) (hb : B ≤ F) (hj : H ≤ J) :
    Trace V lib N M d D F J v l := by sorry

theorem length (h : Trace V lib N M d D B H v l) (hr : Priced lib R) :
    v.2.length ≤ B*(1+R) := by sorry

theorem dagger (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,Model.dagger v.2⟩ l.reverse := by sorry

theorem conjugate (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩ l := by sorry

theorem place (h : Trace V lib N M d D B H v l) (e : Layout m v.1 a) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,Control.place e v.2⟩ l := by sorry

theorem pad (h : Trace V lib N M d D B H v l) (hn : v.1 ≤ m) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,SmallUniform.widen hn v.2⟩ l := by sorry

theorem seq (h : Trace V lib N M d D B H ⟨n,c⟩ l)
    (h' : Trace V lib N M d D F H ⟨n,c'⟩ l') :
    Trace V lib N M d D (B+F) H ⟨n,c++c'⟩ (l++l') := by sorry

end Trace

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered capacity blocks. A change in enumeration replaces the
noncomputable finset order while preserving every occurrence and its
position within its own bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
namespace Slot
open QueryCapacity (buckets)

def copies (M j K : ℕ) : List InteractionLayerRoute.Slot :=
  (List.range (4*M/K)).map fun i => ⟨K,j,i⟩

def perAlphabet (M j : ℕ) : List InteractionLayerRoute.Slot :=
  (bands M).flatMap (copies M j)

def orderedTable (M : ℕ) (js : List ℕ) : List InteractionLayerRoute.Slot :=
  js.flatMap (perAlphabet M)

theorem ordered_perm {js : List ℕ} {sizes : Finset ℕ} (M : ℕ) (h : js.Perm sizes.toList) :
    (orderedTable M js).Perm (InteractionLayerRoute.table M sizes) := by sorry

theorem orderedNodup (M : ℕ) {js : List ℕ} (h : js.Nodup) :
    (orderedTable M js).Nodup := by sorry

theorem ordered_mem {M : ℕ} {js : List ℕ} {g : InteractionLayerRoute.Slot} :
    g ∈ orderedTable M js ↔ g.K ∈ buckets M ∧ g.j ∈ js ∧ g.index < 4*M/g.K := by sorry

theorem copies_length (M j K : ℕ) : (copies M j K).length = 4*M/K := by sorry

theorem perAlphabet_eq (M j : ℕ) :
    perAlphabet M j = (List.range (bandCount M)).flatMap
      (fun i => copies M j (bandK M i)) := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Widths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a fixed bisection depth the smallest and largest alphabet cells
occur at the two ends. Their widths are given by two binary divisions.
The printer caps its shift at the height of the alphabet tree. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Finset QueryKey QueryCutLevel
open InteractionLayerShare (sizes size_gap)
open EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub nat_add)

def lowerSize (d e : ℕ) := max 1 (d / 2^(min e (Nat.clog 2 d)))
def upperSize (d e : ℕ) := (d-1) / 2^(min e (Nat.clog 2 d)) + 1

section
variable {d e : ℕ}

theorem first_window (hd : 0 < d) (e : ℕ) :
    window e (⟨0,hd⟩ : Fin d) = (0,max 1 (d/2^e)) := by sorry

theorem last_window (hd : 0 < d) (e : ℕ) :
    window e (⟨d-1,by omega⟩ : Fin d) = (d-((d-1)/2^e+1),d) := by sorry

theorem width_between (j : Fin d) (e : ℕ) :
    max 1 (d/2^e) ≤ (interval e j).card ∧ (interval e j).card ≤ (d-1)/2^e+1 := by sorry

theorem lowerSize_first (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (interval e (⟨0,hd⟩ : Fin d)).card = lowerSize d e := by sorry

theorem upperSize_last (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (interval e (⟨d-1,by omega⟩ : Fin d)).card = upperSize d e := by sorry

theorem sizes_exact (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    InteractionLayerShare.sizes d e = {lowerSize d e,upperSize d e} := by sorry

end

section
variable {α : Type} [Data α] {d e : α → ℕ}

theorem lowerSize_fast (hd : Fast d) (he : Fast e) :
    Fast (fun q => lowerSize (d q) (e q)) := by sorry

theorem upperSize_fast (hd : Fast d) (he : Fast e) :
    Fast (fun q => upperSize (d q) (e q)) := by sorry

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing for Algorithm 5.2. The packed request contains only
N,L,M,u,s,w. Every subprinter gets the original output precision and
one of the exact seven-field keys from Layer61. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext.Rows
open Model EffectiveLibraryBits
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallUniform (nplus nprod npow)
open RowHalvingPrint (delta_fast width_fast rows_fast)
open RowRecursionPrice (Change changes delta rows width)

def pack (N L M u s w : ℕ) :=
  Nat.pair (Nat.pair N L) (Nat.pair (Nat.pair M u) (Nat.pair s w))

def row (L M u s w : ℕ) : ℕ → Change
  | 0 => ⟨M,u,w,false⟩
  | 1 => ⟨M,2*delta L u,width M u w,true⟩
  | 2 => ⟨M,rows L u s,width M u w,false⟩
  | _ => ⟨M,s,w,true⟩

def inverse : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | _ => true

def index (i z : ℕ) :=
  let N := z.unpair.1.unpair.1
  let L := z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1.unpair.1
  let u := z.unpair.2.unpair.1.unpair.2
  let s := z.unpair.2.unpair.2.unpair.1
  let w := z.unpair.2.unpair.2.unpair.2
  key N L M u s w (row L M u s w i)

def four (z : ℕ) :=
  ((index 0 z,inverse 0),(index 1 z,inverse 1),(index 2 z,inverse 2),(index 3 z,inverse 3))

def unpack {α : Type} (q : α × α × α × α) := [q.1,q.2.1,q.2.2.1,q.2.2.2]

theorem pack_fast {α : Type} [Data α] {N L M u s w : α → ℕ}
    (hn : Fast N) (hl : Fast L) (hm : Fast M) (hu : Fast u) (hs : Fast s) (hw : Fast w) :
    Fast (fun z => pack (N z) (L z) (M z) (u z) (s z) (w z)) := by sorry

theorem index_eq (N L M u s w i : ℕ) :
    index i (pack N L M u s w) = key N L M u s w (row L M u s w i) := by sorry

theorem four_eq (N L M u s w : ℕ) :
    unpack (four (pack N L M u s w)) =
    (changes L M u s w).map (fun c => (key N L M u s w c,c.inverse)) := by sorry

theorem index_fast (i : ℕ) : Fast (index i) := by sorry

theorem four_fast : Fast four := by sorry

def directed (v : Σ n, Circuit n) (b : Bool) : Σ n, Circuit n :=
  ⟨v.1, if b then dagger v.2 else v.2⟩

def execute (T : ℕ → Σ n, Circuit n) (i z : ℕ) :=
  directed (T (index i z)) (inverse i)

theorem execute_printed {T : ℕ → Σ n, Circuit n} (h : Printed T) (i : ℕ) :
    Printed (execute T i) := by sorry

theorem execute_eq (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    [0,1,2,3].map (fun i => execute T i (pack N L M u s w)) =
      (changes L M u s w).map (fun c => directed (T (key N L M u s w c)) c.inverse) := by sorry

theorem execute_cost (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    ([0,1,2,3].map (fun i => (execute T i (pack N L M u s w)).2.length)).sum =
      ((changes L M u s w).map (cost T N L M u s w)).sum := by sorry

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common physical order for the two length-tagged words, independent
of the actual length, tableaux, deformation and amplitudes. The logical
equivalence uses the existing function encoding. It is kept separate
from the arithmetic specifying the contiguous physical addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model OriginalAlphabet PulseRoutePlace
open BitCircuit (code width)
open RectRegisters (A)
open NandCompiler (ket join left right join_left join_right)
open CutWidthProjection (Inputs)
open Tableaux (Word)
open scoped Classical

variable {M d w : ℕ}

def wordSize (M d : ℕ) := Nat.clog 2 (M+1) + M*Nat.clog 2 d
def pairSize (M d : ℕ) := wordSize M d + wordSize M d

def padded (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) : Word M d :=
  fun i => if h : i.val < k.val then x ⟨i,h⟩ else ⟨0,hd⟩

def payload (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) : Bits (M*Nat.clog 2 d) :=
  (GridTensorCore.read (Hot.rows M (Nat.clog 2 d))).symm (fun i => code (padded hd k x i))

def word (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) : Bits (wordSize M d) :=
  join (code k) (payload hd k x)

def pair (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) : Bits (pairSize M d) :=
  join (word hd k x) (word hd k y)

theorem word_length (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d)
    (j : Fin (Nat.clog 2 (M+1))) :
    word hd k x (left _ (M*Nat.clog 2 d) j) = k.val.testBit j.val := by sorry

theorem word_letter (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d)
    (i : Fin M) (j : Fin (Nat.clog 2 d)) :
    word hd k x (right (Nat.clog 2 (M+1)) _ (Hot.rows M (Nat.clog 2 d) ⟨i,j⟩)) =
      if h : i.val < k.val then (x ⟨i,h⟩).val.testBit j.val else false := by sorry

def wordOrder (M d : ℕ) : Fin (wordSize M d) ≃ Fin (A M d) :=
  Slot.stack (Equiv.refl _) (Slot.rowOrder (Fin d) M)

def order (M d : ℕ) : Fin (pairSize M d) ≃ Fin (A M d + A M d) :=
  Slot.stack (wordOrder M d) (wordOrder M d)

theorem wordSize_eq (M d : ℕ) : wordSize M d = A M d := by sorry

theorem pairSize_eq (M d : ℕ) : pairSize M d = A M d + A M d := by sorry

theorem variable_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    RectOne.variableWord hd k x = code (k,padded hd k x) := by sorry

theorem word_eq (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    RectOne.variableWord hd k x ∘ wordOrder M d = word hd k x := by sorry

theorem pair_eq (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) :
    join (RectOne.variableWord hd k x) (RectOne.variableWord hd k y) ∘ order M d =
      pair hd k x y := by sorry

def column (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) : Space (pairSize M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (pair hd q.1 x y)

theorem column_eq (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) :
    transport (order M d).symm (AppendPort.column hd t q) = column hd t q := by sorry

theorem input_eq (hd : 1 ≤ d) (q : Inputs M d w) :
    transport (order M d).symm (RectEncoder.output hd (AppendPort.label q)) = column hd 1 q := by sorry

theorem column_restore (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) :
    transport (order M d) (column hd t q) = AppendPort.column hd t q := by sorry

theorem superposition {I : Type} [Fintype I] (hd : 1 ≤ d) (t : ℝ)
    (f : I → Inputs M d w) (a : I → ℂ) :
    transport (order M d) (∑ i, a i • column hd t (f i)) =
      ∑ i, a i • AppendPort.column hd t (f i) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer Next Slot State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coordinate equivalence between the promised pulse and the actual contiguous payload.
    The equivalence changes the coordinates of the mathematical view only. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

def order (p K j : ℕ) : Fin (width p K j) ≃ Fin (wiresCount p K j) :=
  stack (controlOrder p K) (rowOrder (Fin j) (K+K))

theorem width_eq (p K j : ℕ) : width p K j = wiresCount p K j := by sorry

def code₀ (z : Controls p K × Tableaux.Word (K+K) j) : Bits (width p K j) :=
  let c := z.1
  let masks := (GridTensorCore.read (Hot.rows (K+K) 1)).symm
    (fun i => BitCircuit.code (join c.2.2.1 c.2.2.2 i))
  let letters := (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
    (fun i => BitCircuit.code (z.2 i))
  join (join (BitCircuit.code c.1) (join (BitCircuit.code c.2.1) masks)) letters

theorem order_code (z : Controls p K × Tableaux.Word (K+K) j) :
    BitCircuit.code z ∘ order p K j = code₀ z := by sorry

def state₀ (x : Sections p K j) : Space (width p K j) :=
  ∑ z : Controls p K × Tableaux.Word (K+K) j, x z.1 z.2 • ket (code₀ z)

def roll (f : Fin b ≃ Fin k) : Space k ≃ₗᵢ[ℂ] Space b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr f.symm (Equiv.refl Bool))

theorem roll_apply (f : Fin b ≃ Fin k) (x : Space k) (u : Bits b) :
    roll f x u = x (u ∘ f.symm) := by sorry

theorem roll_ket (f : Fin b ≃ Fin k) (x : Bits k) :
    roll f (ket x) = ket (x ∘ f) := by sorry

theorem state₀_eq (x : Sections p K j) :
    state₀ x = roll (order p K j) (state x) := by sorry

theorem state₀_norm (x : Sections p K j) : ‖state₀ x‖ = ‖state x‖ := by sorry

theorem state₀_rounding (hD : 0 < D) (τ : Controls p K → ℝ) (x : Sections p K j)
    (ht : ∀ c, x c ≠ 0 → |τ c| ≤ 1 ∧ ElementaryFixed.quant p (τ c) = c.1) :
    ‖state₀ (pulse D digital x) - state₀ (pulse D τ x)‖ ≤ roundoff p K j D * ‖state₀ x‖ := by sorry

def view (e : Layout n b t) (f : Fin b ≃ Fin k) : Layout n k t :=
  (Equiv.sumCongr f.symm (Equiv.refl _)).trans e

theorem split_view (e : Layout n b t) (f : Fin b ≃ Fin k) (x : Space n) (z : Bits t) :
    split e x z = roll f (split (view e f) x z) := by sorry

theorem view_recover (e : Layout n k t) (f : Fin b ≃ Fin k) :
    view (view e f.symm) f = e := by sorry

theorem split_state₀ (e : Layout n (width p K j) t) (x : Space n) (z : Bits t)
    (v : Sections p K j) :
    split e x z = state₀ v ↔ split (view e (order p K j)) x z = state v := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Panel Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The common circuit at the rectangular interface, including the
vacuum sector. Gate charges, squares and the peak use the same receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerPrice (peak)
open RowHalvingPaid (rank shared_finish)

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ N → ∀ hd : 2 ≤ d, RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ →
    2 ≤ t → G ≤ N^t → Installed V lib N M D G R δ →
    RowHalvingScale.Sector lib M d w (by omega) (Real.exp (-Real.pi*h))
      (M*N^rank 1 10 (4*t+51)) (M*N^rank 1 10 (4*t+51))
      (peak M D G) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Small Uniform Chronology Tagged
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Packing the exact record, original index and sentinel fields used in the stable lookup -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (padded tag Cell)
variable {a b : ℕ} {X Y : DataBank} {v : ℕ → Bool} {x : RoutingRecord.Data a b m}

def ReadyRows (n a b m : ℕ) (X Y : DataBank) := Available n m a X ∧ Available n m b Y
def RecordInputs (v : ℕ → Bool) (x : RoutingRecord.Data a b m) (X Y : DataBank) :=
  ∀ i : Fin m, Encodes v a (X i.val) (x i).1.val ∧ Encodes v b (Y i.val) (x i).2.val

def packedWires (z m b : ℕ) (X Y : DataBank) (i : ℕ) :=
  joinAt b (Y i) (joinAt (bits (m+1)) (fixedWord z i) (X i))

def tagWires (z m a b : ℕ) (X Y : DataBank) (i : ℕ) :=
  if i < m then joinAt (packedSize a b m) (packedWires z m b X Y i) (fixedWord z 0)
  else fun j => bitAddr z (decide (packedSize a b m = j))

theorem packedWires_safe (h : ReadyRows n a b m X Y) (i : Fin m) :
    Accepts (n+2) (packedSize a b m) (packedWires n m b X Y i.val) := by sorry

theorem tagWires_safe (h : ReadyRows n a b m X Y) : Available (n+2) (StableRouting.count m)
    (packedSize a b m+1) (tagWires n m a b X Y) := by sorry

theorem packedWires_read (h : RecordInputs v x X Y) (hz : FixedPair v n) (i : Fin m) :
    Encodes v (packedSize a b m) (packedWires n m b X Y i.val) (packedCell (tag x i.val)) := by sorry

theorem tagWires_read (h : RecordInputs v x X Y) (hz : FixedPair v n) :
    Contains v (StableRouting.count m) (packedSize a b m+1) (tagWires n m a b X Y)
      (fun i => taggedNumber (padded x i)) := by sorry

variable {z l u d : ℕ → ℕ} {A B : ℕ → DataBank}
theorem packedSize_fast (hu : Fast u) (hd : Fast d) (hl : Fast l) :
    Fast (fun q => packedSize (u q) (d q) (l q)) := by sorry

theorem packedWires_fast (hz : Fast z) (hl : Fast l) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => packedWires (z q) (l q) (d q) (A q) (B q)) := by sorry

theorem tagWires_fast (hz : Fast z) (hl : Fast l) (hu : Fast u) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => tagWires (z q) (l q) (u q) (d q) (A q) (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary machine for the length-zero, one-letter, and zero
deformation cases of Lemma 6.1, including header generation. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open QueryPhysical QueryPulseThreshold
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod)
open scoped Classical

def idlePrinter (q : ℕ) := idle (reqM q) (reqd q)

theorem idle_request (N M d w D a b : ℕ) :
    idlePrinter (request N M d w D a b) = idle M d := by sorry

theorem idle_fast : Fast (fun q => (idlePrinter q).1) := by sorry

theorem print_nil {n : ℕ → ℕ} (hn : Fast n) :
    Uniform parameters n (fun _ => []) := by sorry

theorem idle_printed : Printed idlePrinter := by sorry

theorem idle_layer (V : ℕ → Σ n, Circuit n) (lib : Library)
    (N M d w D a b R e : ℕ) (he : 3 ≤ e) (hn : 4 ≤ N)
    (hd : Nat.clog 2 d ≤ N^2) (h : M = 0 ∨ d = 1 ∨ a = 0) :
    let z := -((a:ℝ)/b)
    let v := idle M d
    let B := M*N^e
    let ε := Real.exp (-(N:ℝ))
    Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v [] ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hi : 1 ≤ d, Acts v M d w hi (Real.exp (-Real.pi*z)) ε ∧
      AppendPort.Change M d w hi (Real.exp (-Real.pi*z)) (B*(1+R):ℕ) ε := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Reserve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Total generation for arbitrary binary inputs. If a subroutine
exceeds its available physical interval, query a fixed dummy key and
emit the empty circuit. Installed calls never use this fallback. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
open Polynomial (X eval_X eval_C eval_add)
open TMPlaceCore (fast_unsigned)
open Computability

def keepSlot (b : Bool) (v : Σ n, Circuit n) : Σ n, Circuit n :=
  if b then v else ⟨0,[]⟩

section
variable {V : ℕ → Σ n, Circuit n} {f : ℕ → Bool}

theorem keepSlot_fast (hv : Fast (fun q => (V q).1)) (hf : Fast f) :
    Fast (fun q => (keepSlot (f q) (V q)).1) := by sorry

theorem keepSlot_uniform (hv : Printed V) (hf : Fast f) :
    Uniform parameters (fun q => (keepSlot (f q) (V q)).1)
      (fun q => (keepSlot (f q) (V q)).2) := by sorry

theorem Printed.keep (hv : Printed V) (hf : Fast f) :
    Printed (fun q => keepSlot (f q) (V q)) := by sorry

end

def reserve (v : Σ n, Circuit n) (w : ℕ) : Circuit w :=
  if h : v.1 ≤ w then widen h v.2 else []

theorem reserve_eq (v : Σ n, Circuit n) {w : ℕ} (h : v.1 ≤ w) :
    reserve v w = widen h v.2 := by sorry

def fitsSlot (v : Σ n, Circuit n) (w : ℕ) := !decide (w < v.1)

theorem kept_le (v : Σ n, Circuit n) (w : ℕ) : (keepSlot (fitsSlot v w) v).1 ≤ w := by sorry

theorem kept_reserve (v : Σ n, Circuit n) (w : ℕ) :
    widen (kept_le v w) (keepSlot (fitsSlot v w) v).2 = reserve v w := by sorry

theorem reserve_uniform {V : ℕ → Σ n, Circuit n} {W : ℕ → ℕ} (hv : Printed V) (hw : Fast W) :
    Uniform parameters W (fun q => reserve (V q) (W q)) := by sorry

def station (V : ℕ → Σ n, Circuit n) (N D G K j : ℕ) :=
  reserve (V (printSlotKey N D K j)) (K*G)

theorem station_uniform {V : ℕ → Σ n, Circuit n} {N D G K j : ℕ → ℕ}
    (hv : Printed V) (hn : Fast N) (hD : Fast D) (hg : Fast G) (hk : Fast K) (hj : Fast j) :
    Uniform parameters (fun q => K q*G q)
      (fun q => station V (N q) (D q) (G q) (K q) (j q)) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual gate lists. Every call uses the same scratch bank. Only the active
    addresses in the row order are needed to place the published circuit. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

variable {M A N : ℕ} {v : Σ n, Circuit n}

abbrev bits (N : ℕ) := QueryPulseThreshold.callBits N ((1:ℝ)+4+6) 1 10

theorem fits (h : Slot v lib p K j D G δ) (hk : K ≤ M) :
    width p K j ≤ v.1 ∧ v.1-width p K j ≤ M*G := by sorry

def single (e : Layout n b t) (A : ℕ) (v : Σ n, Circuit n) : Circuit (n+A) :=
  if h : b ≤ v.1 ∧ v.1-b ≤ A then
    SmallUniform.widen (Nat.add_le_add_left h.2 n) (place (dock e h.1) v.2)
  else []

theorem single_run (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) (x : Space n) :
    run (single e A v) (clean n A x) =
    ReachPad (Nat.add_le_add_left hb.2 n)
      (run (place (dock e hb.1) v.2) (clean n (v.1-b) x)) := by sorry

theorem single_length (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) :
    (single e A v).length = v.2.length := by sorry

theorem single_bound (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) (x y : Space n)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run v.2 (ReachPad hb.1 (split e x z)) - ReachPad hb.1 (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (single e A v) (clean n A x) - clean n A y‖ ≤ δ * ‖x‖ := by sorry

structure Job (n p : ℕ) where
  K : ℕ
  j : ℕ
  t : ℕ
  e : Layout n (width p K j) t

def Job.tag (u : Job n p) : ℕ × ℕ := (u.K,u.j)

def Job.code (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (u : Job n p) : Circuit (n+A) :=
  single u.e A (V (printSlotKey N D u.K u.j))

def program (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (l : List (Job n p)) : Circuit (n+A) :=
  l.flatMap (Job.code V N D A)

theorem program_cons (V : ℕ → Σ n, Circuit n) (N D A : ℕ)
    (u : Job n p) (l : List (Job n p)) :
    program V N D A (u::l) = u.code V N D A ++ program V N D A l := by sorry

theorem program_append (V : ℕ → Σ n, Circuit n) (N D A : ℕ)
    (l r : List (Job n p)) :
    program V N D A (l++r) = program V N D A l ++ program V N D A r := by sorry

open GridFlagAux (turn)

def Job.shift (t : ℕ) (u : Job n p) : Job (t+n) p :=
  ⟨u.K,u.j,u.t+t,nest (turn (flat t n)) u.e⟩

theorem Job.shift_val (t : ℕ) (u : Job n p) (i : Fin (width p u.K u.j)) :
    ((u.shift t).e (.inl i)).val = t+(u.e (.inl i)).val := by sorry

theorem shift_tags (t : ℕ) (l : List (Job n p)) :
    (l.map (Job.shift t)).map Job.tag = l.map Job.tag := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Acts Boxes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error accounting on a single shared circuit. The sum over sectors enters
only the error; there is one physical list, a single slot transcript, and
a single device transcript. The empty word is kept in the same amplitude sum. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model (Circuit Space run)
open InteractionLayerLength
open RectRegisters (A)
open QueryPhysical (Library)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open scoped Classical
variable {N M d w : ℕ} {hd : 1 ≤ d} {ε δ : ℝ} {v : Σ n, Circuit n}

theorem load_boxes (hd : 1 ≤ d) (x : Amps M d) :
    load hd x = ∑ k, box hd x k := by sorry

theorem boxes_error (c : Circuit N) (h : A M d + A M d ≤ N) (x y : Amps M d)
    (he : ∀ k, ‖run c (ReachPad h (box hd x k)) - ReachPad h (box hd y k)‖ ≤ δ) :
    ‖run c (ReachPad h (load hd x)) - ReachPad h (load hd y)‖ ≤ ((M:ℝ)+1)*δ := by sorry

def BoxError (v : Σ n, Circuit n) (M d w : ℕ) [Nonempty (Fin d)]
    (hd : 1 ≤ d) (l : List Query) (δ : ℝ) : Prop :=
  ∃ h : A M d + A M d ≤ v.1, ∀ (x : UnitInput M d w) (k : Fin (M+1)),
    ‖run v.2 (ReachPad h (box hd (encoded 1 (extend x.val)) k)) -
      ReachPad h (box hd (applied l (extend x.val)) k)‖ ≤ δ

theorem BoxError.acts [Nonempty (Fin d)] {l : List Query} {t : ℝ} (hd' : 2 ≤ d) (ht : 0 < t)
    (h : BoxError v M d w hd l δ)
    (he : Close (result (M:=M) (w:=w) hd l) (basis hd t) 0 ε) :
    Acts v M d w hd t (((M:ℝ)+1)*δ+ε) := by sorry

/-- One phase script at each precision, with all sector errors and the
analytic error paid out of the exponent-one budget. -/
theorem shared_accuracy :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 4 ≤ N → B ≤ N → ∃ n p : ℕ,
      Odd p ∧ (program n p (-1)).length ≤ N^3 ∧ Inside (-1) (program n p (-1)) ∧
      ∀ {M d w : ℕ} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
        (M:ℝ) ≤ Real.exp N → (d:ℝ) ≤ Real.exp N → ∀ z ∈ Set.Icc (-1:ℝ) 0,
        ∀ v : Σ k, Circuit k,
          BoxError v M d w (by omega) ((program n p (-1)).map (scale (-z)))
            ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) →
          Acts v M d w (by omega) (Real.exp (-Real.pi*z)) (Real.exp (-(N:ℝ))) := by sorry

theorem billed_change {V : ℕ → Σ n, Circuit n} {lib : Library} {B R G D : ℕ}
    {H t : ℝ} {l : List ℕ} (h : Trace V lib N M d D B H v l)
    (hi : Installed V lib N M D G R δ) (hD : d ≤ D) (ha : Acts v M d w hd t ε) :
    v.2.length ≤ B*(1+R) ∧
      AppendPort.Change M d w hd t (B*(1+R):ℕ) ε := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Acts Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate-list composition with one reusable register bank.  Both pricing
transcripts and the binary printer use the same explicit embeddings. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation SmallUniform QueryPhysical
open SmallEraseTM (parameters)
open scoped Classical
variable {c c' : Σ n, Circuit n} {U V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F w : ℕ} {hd : 1 ≤ d} {H ε δ t s : ℝ} {l l' : List ℕ}

def chain (c c' : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨max c.1 c'.1,widen (le_max_left _ _) c.2 ++ widen (le_max_right _ _) c'.2⟩

theorem chain_width (c c' : Σ n, Circuit n) : (chain c c').1 = max c.1 c'.1 := by sorry

theorem chain_length (c c' : Σ n, Circuit n) :
    (chain c c').2.length = c.2.length + c'.2.length := by sorry

theorem chain_printed (hU : Printed U) (hV : Printed V) :
    Printed (fun i => chain (U i) (V i)) := by sorry

theorem chain_trace (h : Trace V lib N M d D B H c l)
    (h' : Trace V lib N M d D F H c' l') :
    Trace V lib N M d D (B+F) H (chain c c') (l++l') := by sorry

theorem chain_action {X : Type} {n m k : ℕ}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}
    (h : PortAction c.2 x y ε) (h' : PortAction c'.2 y z δ) :
    PortAction (chain c c').2 x z (ε+δ) := by sorry

/-- The inverse deformation followed by a second deformation, preserving
both relative error bounds even on repeated, nonorthogonal summands. -/
theorem change_parameter (h : Acts c M d w hd s ε) (h' : Acts c' M d w hd t δ) :
    PortAction (chain ⟨c.1,dagger c.2⟩ c').2
      (AppendPort.column (M:=M) (v:=w) hd s) (AppendPort.column hd t) (ε+δ) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Installed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Refining the transcript of real installed slots to the device bill.
Each occurrence of a slot contributes its own inner bill, also under
layouts and inversions. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

namespace Installed

theorem charge_positive (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D) :
    0 < G := by sorry

theorem slot_receipt (h : Installed V lib N M D G R δ)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    let v := V (slotKey N K D j)
    v.1 ≤ K*G ∧ K ≤ K*G ∧ ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧
      Receipt V lib N M d D (max 1 ((K:ℝ)/D)*G) v.2 0 g [K] l := by sorry

theorem device_call (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed (Extended lib) c g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by sorry

/-- Compiling all occurrences in an arbitrary routed bill. No extra
ordinary gates are charged for reindexing a device or reversing its list. -/
theorem outer_receipt (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c k g ks l := by sorry

theorem outer_trace (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks)
    (hn : n ≤ B) (hg : k + ks.sum*G ≤ B) (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    (∃ l, Trace V lib N M d D B J ⟨n,c⟩ l) ∧ c.length ≤ B*(1+R) := by sorry

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A two-sided audit of the four printed circuits. Each occurrence
has its own input dimension. The two physical receipts and the action
bounds refer to the very same oriented list, including vacant tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Rows
open Model QueryPhysical
open RowRecursionPrice (Change Input changes deformation tolerance)
open RowHalvingScale (Bounded)
variable {V T : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε θ δ : ℝ} {l : List ℕ}

/-- The input and output vectors are swapped exactly when the circuit is. -/
def Flow (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (θ ε : ℝ) (b : Bool) : Prop :=
  let n := RectRegisters.A M d + RectRegisters.A M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • RectEncoder.output hd (AppendPort.label (f i))
    let y := ∑ i, a i • AppendPort.column hd θ (f i)
    let source := if b then y else x
    let target := if b then x else y
    ‖source‖ = ‖target‖ ∧
    ‖run v.2 (ReachPad h source) - ReachPad h target‖ ≤ ε*‖source‖ ∧
    ‖run (dagger v.2) (ReachPad h target) - ReachPad h source‖ ≤ ε*‖target‖

theorem directed_flow (h : Acts v M d w hd θ ε) (b : Bool) :
    Flow (directed v b) M d w hd θ ε b := by sorry

def orient (b : Bool) (l : List ℕ) := if b then l.reverse else l

theorem directed_trace (h : Trace V lib N M d D B H v l) (b : Bool) :
    Trace V lib N M d D B H (directed v b) (orient b l) := by sorry

theorem error_four (A : ℝ) (hl : 2 ≤ L) :
    4 * tolerance A L ≤ Real.exp (-A*L) := by sorry

def Entry (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D B : ℕ) (H θ ε : ℝ)
    (bills : Change → List ℕ) (c : Change) (v : Σ n, Circuit n) : Prop :=
  Trace V lib N M c.alphabet D B H v (orient c.inverse (bills c)) ∧
  ∀ hd : 1 ≤ c.alphabet, Flow v M c.alphabet c.limit hd θ ε c.inverse

theorem audit (ht : Printed T) (hT : Rows52 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ) :
    let B := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let z := pack N L M u s w
    let cs := changes L M u s w
    let wires := [0,1,2,3].map (fun i => execute T i z)
    (∀ i, Printed (execute T i)) ∧
    (wires.map (fun v => v.2.length)).sum ≤ 4*B*(1+R) ∧
    4 * tolerance A L ≤ Real.exp (-A*L) ∧
    ∃ bills : Change → List ℕ,
      let ledger := cs.flatMap (fun c => orient c.inverse (bills c))
      Bounded (4*B) H ledger ∧ Bounded (4*B) H ledger.reverse ∧
      List.Forall₂ (Entry V lib N M (s+w) B H (Real.exp (-Real.pi*deformation L u))
        (tolerance A L) bills) cs wires := by sorry

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Rows Dynamic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary printer also accepts the occurrence index as data. It
chooses a forward or adjoint description without expanding an upper
bound for the number of operations in a layer. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.InteractionLayerNext.Rows
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (uniform_reindex binary_k)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_eq)
variable {T : ℕ → Σ n, Circuit n} {f : ℕ → ℕ} {b : ℕ → Bool}

/-- Both complete descriptions fit the same output-sensitive time
parameter because taking the adjoint preserves the exact length. -/
theorem printed_signed (h : Printed T) (hf : Fast f) (hb : Fast b) :
    Printed (fun z => directed (T (f z)) (b z)) := by sorry

def choose (z : ℕ) : ℕ × Bool :=
  let q := four z.unpair.1
  if z.unpair.2 = 0 then q.1
  else if z.unpair.2 = 1 then q.2.1
  else if z.unpair.2 = 2 then q.2.2.1 else q.2.2.2

theorem choose_aux {α : Type} [Data α] {q : ℕ → α × α × α × α} {i : ℕ → ℕ}
    (h : Fast q) (hi : Fast i) :
    Fast (fun z => if i z = 0 then (q z).1 else if i z = 1 then (q z).2.1
      else if i z = 2 then (q z).2.2.1 else (q z).2.2.2) := by sorry

theorem choose_fast : Fast choose := by sorry

def dynamic (T : ℕ → Σ n, Circuit n) (z : ℕ) :=
  directed (T (choose z).1) (choose z).2

theorem dynamic_printed (h : Printed T) : Printed (dynamic T) := by sorry

theorem dynamic_eq (T : ℕ → Σ n, Circuit n) (z i : ℕ) :
    dynamic T (Nat.pair z i) = execute T i z := by sorry

theorem dynamic_list (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    [0,1,2,3].map (fun i => dynamic T (Nat.pair (pack N L M u s w) i)) =
    (RowRecursionPrice.changes L M u s w).map
      (fun c => directed (T (key N L M u s w c)) c.inverse) := by sorry

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Order Acts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same wire permutation is used for both endpoints and every
length in a coherent input. It leaves the clean tail untouched. The
relabelled circuit has identical gate count and identical transcripts. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Control PulseRoutePlace QueryPhysical
open RectRegisters (A)
open CutWidthProjection (Inputs)
open scoped Classical
variable {M d w P : ℕ} {hd : 1 ≤ d} {t ε : ℝ}

def address (h : pairSize M d ≤ P) : Equiv.Perm (Fin P) :=
  padWires (order M d) (P-pairSize M d) (Nat.add_sub_of_le h)
    (by rw [← pairSize_eq M d,Nat.add_sub_of_le h])

def circuit (h : pairSize M d ≤ P) (c : Circuit P) : Circuit P :=
  relabel (address h) c

theorem length (h : pairSize M d ≤ P) (c : Circuit P) : (circuit h c).length = c.length := by sorry

theorem error_eq (h : pairSize M d ≤ P) (hy : A M d + A M d ≤ P) (c : Circuit P)
    (x y : Space (pairSize M d)) :
    ‖run (circuit h c) (ReachPad hy (transport (order M d) x)) -
      ReachPad hy (transport (order M d) y)‖ = ‖run c (ReachPad h x) - ReachPad h y‖ := by sorry

theorem acts_iff (h : pairSize M d ≤ P) (c : Circuit P) :
    Acts ⟨P,circuit h c⟩ M d w hd t ε ↔
      PortAction c (column (M:=M) (w:=w) hd 1) (column hd t) ε := by sorry

def layout (σ : Equiv.Perm (Fin P)) : Layout P P 0 := (Equiv.sumEmpty _ _).trans σ

theorem placed (σ : Equiv.Perm (Fin P)) (c : Circuit P) :
    place (layout σ) c = relabel σ c := by sorry

theorem bill {lib : Library} {g : ℕ} {l : List ℕ} {c : Circuit P}
    (h : pairSize M d ≤ P) (hc : Billed (Extended lib) c g l) :
    Billed (Extended lib) (circuit h c) g l := by sorry

theorem trace {V : ℕ → Σ n, Circuit n} {lib : Library} {N D B : ℕ} {H : ℝ}
    {c : Circuit P} {l : List ℕ} (h : pairSize M d ≤ P)
    (hc : Trace V lib N M d D B H ⟨P,c⟩ l) :
    Trace V lib N M d D B H ⟨P,circuit h c⟩ l := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The addressed stable sort has precisely the original input permutation on genuine records -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (padded)
open StableRouting (result network)
variable {a b : ℕ} {X Y : DataBank} {v : ℕ → Bool} {x : RoutingRecord.Data a b m}

def stableCost (m a b : ℕ) := 2 + sortSteps m (packedSize a b m+1)
def stableRows (n m a b : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (sortRows (n+2) m (packedSize a b m+1) (tagWires n m a b X Y))
def stableBank (n m a b : ℕ) (X Y : DataBank) :=
  sortedBank (n+2) m (packedSize a b m+1) (tagWires n m a b X Y)

def placeBank (b : ℕ) (A : DataBank) : DataBank := fun i => beyond b (A i)
def keyBank (b m : ℕ) (A : DataBank) : DataBank := placeBank (bits (m+1)) (placeBank b A)

def SortedBy (x : RoutingRecord.Data a b m) (σ : Equiv.Perm (Fin m)) :=
  ∀ i : Fin m, (result x).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩ =
    ↑(RoutingRecord.tag x (σ i).val)
def StableValues (v : ℕ → Bool) (x : RoutingRecord.Data a b m) (σ : Equiv.Perm (Fin m))
    (A : DataBank) :=
  ∀ i : Fin m, Encodes v b (A i.val) (x (σ i)).2.val ∧
    Encodes v (bits (m+1)) (placeBank b A i.val) (σ i).val ∧
    Encodes v a (keyBank b m A i.val) (x (σ i)).1.val

theorem stable_safe (h : ReadyRows n a b m X Y) :
    Live n (stableCost m a b) (stableRows n m a b X Y) := by sorry

theorem stable_before (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m (packedSize a b m+1) (stableBank n m a b X Y) := by sorry

theorem unpack_genuine {A : ℕ → ℕ} (i : Fin m)
    (h : Encodes v (packedSize a b m+1) A (taggedNumber (a:=a) (b:=b) (m:=m) ↑(RoutingRecord.tag x i.val))) :
    Encodes v b A (x i).2.val ∧ Encodes v (bits (m+1)) (beyond b A) i.val ∧
      Encodes v a (beyond (bits (m+1)) (beyond b A)) (x i).1.val := by sorry

theorem stable_action (hx : RecordInputs v x X Y) (h : Runs n (stableCost m a b)
    (stableRows n m a b X Y) v) (σ : Equiv.Perm (Fin m)) (hs : SortedBy x σ) :
    StableValues v x σ (stableBank n m a b X Y) := by sorry

theorem stable_output (hx : RecordInputs v x X Y) (h : Runs n (stableCost m a b)
    (stableRows n m a b X Y) v) :
    ∃ σ, SortedBy x σ ∧ StableValues v x σ (stableBank n m a b X Y) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Voucher Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay for the port registers and both bills with one linear bound. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open RowHalvingPaid (rank)
open RectRegisters (A)
open InteractionLayerNext (idle_bound)
variable {M d N t : ℕ}

def degree (t : ℕ) := rank 1 10 (4*t+51) + 2

theorem degree_ge (t : ℕ) : 3 ≤ degree t ∧ t ≤ degree t := by sorry

theorem price (hN : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (M t : ℕ) :
    A M d + A M d + M*N^rank 1 10 (4*t+51) + 4*(M*N^rank 1 10 (4*t+51)) ≤
      M*N^degree t := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Acts Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary selection of two width-dependent printers. Only the selected
subroutine contributes to the running time on an accepted request. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform Computability
open Polynomial (X eval_X)
variable {U V : ℕ → Σ n, Circuit n} {f : ℕ → Bool}

def pick (f : ℕ → Bool) (U V : ℕ → Σ n, Circuit n) (q : ℕ) := if f q then U q else V q

theorem pick_uniform (hf : Fast f) (hu : Printed U) (hv : Printed V) :
    Uniform parameters (fun q => (pick f U V q).1) (fun q => (pick f U V q).2) := by sorry

theorem pick_printed (hf : Fast f) (hu : Printed U) (hv : Printed V) :
    Printed (pick f U V) := by sorry

end FourierSchur.InteractionLayerNext

end
end
