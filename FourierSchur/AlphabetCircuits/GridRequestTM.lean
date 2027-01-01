import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Interactions.PriceChecked
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Interactions.LayoutReady
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Gaussian.Sign
import FourierSchur.Interactions.LinkPlan
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Hecke.InitialState
set_option Elab.async true

-- Original Alphabet Grid Request TM
section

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

theorem parse_key (x : Input) : parse (key x) = x := by simp [parse,key]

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

theorem parse_fast : Fast parse := by
  have hu := TMPair.unpair
  have h₁ := hu.comp hu.fst
  have h₂ := hu.comp hu.snd
  have h₃ := hu.comp h₂.fst
  exact h₁.fst.pair (h₁.snd.pair (h₃.fst.pair (h₃.snd.pair h₂.snd)))

theorem groups_fast : Fast groups :=
  fadd (fast_id (α:=Input)).snd.snd.fst (fast_const 1)

theorem rank_fast : Fast rank :=
  fadd (fast_id (α:=Input)).snd.snd.snd.fst (fast_const 1)

theorem precision_fast : Fast precision :=
  fadd (fast_id (α:=Input)).snd.snd.snd.snd (fast_const 1)

theorem axes_fast : Fast axes :=
  fmul (fmul (fmul (fast_const 4) groups_fast) rank_fast) rank_fast

theorem words_fast : Fast words := by
  have hi := fast_id (α:=Input)
  unfold words
  simp only [pair_width]
  exact fmul (fadd hi.fst hi.snd.fst)
    (fast_clog.comp (fmul (fast_const 2) (fmul groups_fast rank_fast)))

theorem width_fast : Fast width := fadd (fmul axes_fast precision_fast) words_fast

theorem index_fast : Fast index :=
  pair_nat (fast_id (α:=Input)).snd.snd.snd.snd
    (pair_nat (nat_sub.comp (axes_fast.pair (fast_const 2))) words_fast)

theorem axes_large (x : Input) : 2 ≤ axes x := by
  have h : 0 < groups x*rank x*rank x := by unfold groups rank; positivity
  rw [axes,mul_assoc,mul_assoc,← mul_assoc (groups x)]
  omega

theorem sizes (x : Input) :
    bits (index x) = precision x ∧ count (index x)+2 = axes x ∧ data (index x) = words x := by
  simp only [bits,index,Nat.unpair_pair,precision,count,data,Nat.sub_add_cancel (axes_large x),and_self]

def subquery (s : Tape) :=
  unsigned (index (parse (TMParse.number s))) ++ TMParse.rest s

theorem subquery_poly : Poly subquery :=
  cat (fast_unsigned.comp (index_fast.comp (parse_fast.comp TMParse.number_fast))) TMParse.rest_fast

theorem change_width {ι : Type} {params : Encoding ι Bool} {N M : ι → ℕ}
    {C : ∀ i, Circuit (N i)} {D : ∀ i, Circuit (M i)}
    (h : Generation.Uniform params N C)
    (he : ∀ i, N i = M i) (hd : ∀ i, HEq (C i) (D i)) : Generation.Uniform params M D := by
  obtain rfl := funext he
  have : C = D := funext fun i => eq_of_heq (hd i)
  exact this ▸ h

theorem uniform : Generation.Uniform parameters width gates := by
  have hu := uniform_pullback GridPrinter.uniform index parameters subquery subquery_poly
    (by intro x q
        rw [subquery,parameters,request,TMParse.number_unsigned,TMParse.rest_unsigned,
          SmallEraseTM.query_eq]
        change unsigned (index (parse (key x))) ++ _ = unsigned (index x) ++ _
        rw [parse_key])
  refine change_width hu ?_ ?_
  · intro x
    obtain ⟨h₁,h₂,h₃⟩ := sizes x
    unfold GridPrinter.width grid width
    rw [h₁,h₂,h₃]
  · intro x
    obtain ⟨h₁,h₂,h₃⟩ := sizes x
    change HEq (forward (count (index x)+2) (bits (index x)) (data (index x)))
      (forward (axes x) (precision x) (words x))
    rw [h₁,h₂,h₃]

theorem inverse_uniform : Generation.Uniform parameters width (fun x => dagger (gates x)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.GridPrinter.Request

end
end

-- Small Uniform Chronology Sort
section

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
    Live n (sortSteps m w) (sortRows n m w a) :=
  stack_safe ha (grid_aligned m)

theorem sort_before (ha : Available n (StableRouting.count m) w a) :
    Available (n+sortSteps m w) (StableRouting.count m) w (sortedBank n m w a) :=
  stack_before ha _

theorem sort_action (ha : Contains v (StableRouting.count m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v) :
    Contains v (StableRouting.count m) w (sortedBank n m w a) ((StableRouting.network m).run x) := by
  have he := stack_prefix ha (grid_aligned m) h (le_refl _)
  rw [grid_evaluation] at he
  intro i hi
  rw [← lookup_sort m x i hi]
  exact he i hi

theorem sort_execute (ha : Available n (StableRouting.count m) w a)
    (hv : Contains v (StableRouting.count m) w a x) :
    ∃ y, (∀ i < n, y i = v i) ∧ Runs n (sortSteps m w) (sortRows n m w a) y ∧
      Contains y (StableRouting.count m) w (sortedBank n m w a) ((StableRouting.network m).run x) := by
  obtain ⟨y,hy,he⟩ := execute (sort_safe ha) v
  refine ⟨y,hy,he,sort_action ?_ he⟩
  intro i hi
  refine ⟨(hv i hi).1,fun j hj => ?_⟩
  rw [hy _ (ha i hi j hj)]
  exact (hv i hi).2 j hj

theorem sort_count (m w : ℕ) :
    sortSteps m w = (1+11*w)*StableRouting.count m*(bits m*bits m) := by
  unfold sortSteps layerSize
  rw [show countPair w = 1+11*w by unfold countPair; omega]

theorem sort_limit (hm : 1 < m) (w : ℕ) :
    sortSteps m w ≤ m * (2*(1+11*w)*bits m^2) := by
  rw [sort_count]
  have h := Nat.mul_le_mul_left (1+11*w) (Primitives.width_clog_lt m hm).le
  refine (Nat.mul_le_mul_right (bits m*bits m) h).trans_eq ?_
  ring

variable {α : Type} [Data α] {l z e : α → ℕ} {A : α → DataBank}
theorem packedCount_fast (hz : Fast z) : Fast (fun q => StableRouting.count (z q)) := by
  have h := stage_fast hz (small_index.binary.comp hz)
  simpa only [boundedStage,min_self,StableRouting.count,bits] using h

theorem sortSteps_fast (hz : Fast z) (he : Fast e) :
    Fast (fun q => sortSteps (z q) (e q)) := by
  have hh := small_index.binary.comp hz
  exact nprod (layerSize_fast (packedCount_fast hz) he) (nprod hh hh)

theorem sortRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A) :
    TableRows (fun q => sortRows (l q) (z q) (e q) (A q)) :=
  stackRows_fast hl (packedCount_fast hz) he hA (gridIndex_fast hz)

theorem sortedBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A) :
    BinaryBank (fun q => sortedBank (l q) (z q) (e q) (A q)) := by
  have hh := small_index.binary.comp hz
  intro i hi
  exact stackResult_fast hl (packedCount_fast hz) he hA (nprod hh hh) hi

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Spec
section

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
    2 * callBits N ((1:ℝ)+4+6) 1 10 + 7 + 2 * Nat.clog 2 D ≤ G := by
  have hs := h.2.2.2 1 D Nat.one_pos hM hD le_rfl
  obtain ⟨hw,_,hi,_⟩ := hs
  have ht := hi.trans hw
  omega

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Order
section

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

theorem field_carry {x y : ℕ} (hy : y < 2^b) : field b x y < 2^b*(x+1) := by
  rw [field,Nat.mul_succ]
  omega

theorem field_lt {x y x' y' : ℕ} (hy : y < 2^b) (h : x < x' ∨ x = x' ∧ y < y') :
    field b x y < field b x' y' := by
  rcases h with h|⟨rfl,h⟩
  · exact (field_carry hy).trans_le ((Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _))
  · exact Nat.add_lt_add_right h _

theorem field_bound {x y : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    field b x y < 2^(b+a) := by
  rw [pow_add]
  exact (field_carry hy).trans_le (Nat.mul_le_mul_left _ hx)

def ranked (x : Word a ×ₗ Fin (m+1)) :=
  field (bits (m+1)) (ofLex x).1.val (ofLex x).2.val

def packedCell (x : Cell a b m) :=
  field b (ranked (m:=m) (toLex ((ofLex x).1,(ofLex (ofLex x).2).1))) (ofLex (ofLex x).2).2.val

def packedSize (a b m : ℕ) := b + (bits (m+1)+a)

theorem packed_bounded (x : Cell a b m) : packedCell x < 2^packedSize a b m := by
  unfold packedSize packedCell ranked
  apply field_bound
  · apply field_bound
    · exact (ofLex x).1.isLt
    · exact (ofLex (ofLex x).2).1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  · exact (ofLex (ofLex x).2).2.isLt

theorem packed_order : StrictMono (packedCell (a:=a) (b:=b) (m:=m)) := by
  intro x y h
  apply field_lt (ofLex (ofLex x).2).2.isLt
  have htag : (ofLex (ofLex x).2).1.val < 2^bits (m+1) :=
    (ofLex (ofLex x).2).1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  rcases Prod.Lex.lt_iff.mp h with h₁|⟨h₁,h₂⟩
  · exact Or.inl (field_lt htag (Or.inl h₁))
  rcases Prod.Lex.lt_iff.mp h₂ with h₂|⟨h₂,h₃⟩
  · exact Or.inl (field_lt htag (Or.inr ⟨congrArg Fin.val h₁,h₂⟩))
  exact Or.inr ⟨by simp only [ranked,h₁,h₂],h₃⟩

def taggedNumber (x : WithTop (Cell a b m)) : ℕ :=
  x.recTopCoe (2^packedSize a b m) packedCell

theorem tagged_order : StrictMono (taggedNumber (a:=a) (b:=b) (m:=m)) := by
  intro x y h
  induction x using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top h).elim
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => exact packed_bounded x
    | coe y => exact packed_order (WithTop.coe_lt_coe.mp h)

theorem tagged_bounded (x : WithTop (Cell a b m)) : taggedNumber x < 2^(packedSize a b m+1) := by
  have h : 2^packedSize a b m < (2:ℕ)^(packedSize a b m+1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  induction x using WithTop.recTopCoe with
  | top => exact h
  | coe x => exact (packed_bounded x).trans h

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Blank
section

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
      (Nat.clog 2 (M+1) + M*Nat.clog 2 d) + (Nat.clog 2 (M+1) + M*Nat.clog 2 d) := by
  change (Nat.clog 2 (M+1) + Fintype.card (Fin M)*Nat.clog 2 d) +
    (Nat.clog 2 (M+1) + Fintype.card (Fin M)*Nat.clog 2 d) = _
  rw [Fintype.card_fin]

theorem idle_bound (M : ℕ) (hN : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) :
    (idle M d).1 ≤ M*N^3 := by
  have hm : Nat.clog 2 (M+1) ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)
  rw [idle_width]
  calc
    _ ≤ (M + M*N^2) + (M + M*N^2) := by gcongr
    _ = M*(2*(1+N^2)) := by ring
    _ ≤ M*N^3 := Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (N^2) hN])

theorem idle_trace {V : ℕ → Σ n, Circuit n} {lib : Library} {D : ℕ}
    (h : (idle M d).1 ≤ B) : Trace V lib N M d D B H (idle M d) [] := by
  refine ⟨h,⟨0,Nat.zero_le _,[],Nat.zero_le _,.gates []⟩,
    ⟨0,Nat.zero_le _,.gates [],.gates []⟩,Nat.zero_le _,?_⟩
  simp

theorem idle_acts (hd : 1 ≤ d) (he : 0 ≤ ε)
    (h : AppendPort.column (M:=M) (v:=w) hd t = AppendPort.column hd 1) :
    Acts (idle M d) M d w hd t ε := by
  refine ⟨le_rfl,?_⟩
  intro I inst f a
  rw [h,AppendPort.column_one]
  let x := ∑ i, a i • RectEncoder.output hd (AppendPort.label (f i))
  have hx : ‖ReachPad (le_refl _) x - ReachPad (le_refl _) x‖ ≤ ε*‖x‖ := by
    rw [sub_self,norm_zero]
    exact mul_nonneg he (norm_nonneg _)
  exact ⟨rfl,hx,hx⟩

theorem idle_unary (M w : ℕ) (ht : 0 < t) (he : 0 ≤ ε) (hd : 1 ≤ 1) :
    Acts (idle M 1) M 1 w hd t ε :=
  idle_acts hd he (unary_column hd ht)

theorem idle_vacuum (w : ℕ) (hd : 1 ≤ d) (t : ℝ) (he : 0 ≤ ε) :
    Acts (idle 0 d) 0 d w hd t ε :=
  idle_acts hd he (vacuum_column hd t)

theorem idle_zero (M w : ℕ) (hd : 1 ≤ d) (he : 0 ≤ ε) :
    Acts (idle M d) M d w hd 1 ε := idle_acts hd he rfl

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Acts Phase
section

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
      PortAction v.2 (column (M:=M) (v:=w) hd 1) (column hd t) ε := by
  rw [AppendPort.column_one]
  constructor
  · rintro ⟨h,hv⟩
    refine ⟨h,h,?_⟩
    intro I inst f a
    exact ⟨(hv I f a).1,(hv I f a).2.1⟩
  · rintro ⟨h,h',hv⟩
    refine ⟨h,?_⟩
    intro I inst f a
    obtain ⟨hi,he⟩ := hv I f a
    refine ⟨hi,he,?_⟩
    rw [run_dagger,← (run v.2).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev,← hi]
    exact he

theorem Acts.pad (hv : Acts v M d w hd t ε) (h : v.1 ≤ N) :
    Acts ⟨N,widen h v.2⟩ M d w hd t ε :=
  port_iff.mpr ((port_iff.mp hv).pad h)

theorem Acts.normalized (hd' : 2 ≤ d) (ht : 0 < t) (h : A M d + A M d ≤ v.1)
    (hv : ∀ x : UnitInput M d w,
      ‖run v.2 (ReachPad h (basis hd 1 x)) - ReachPad h (basis hd t x)‖ ≤ ε) :
    Acts v M d w hd t ε :=
  port_iff.mpr (PortAction.normalized h h (column_norm hd' zero_lt_one) (column_norm hd' ht) hv)

theorem phase_discrepancy {X : Type} {n : ℕ} {x y : X → Space n}
    (hc : Close x y 0 ε) (i : X) : ‖x i - y i‖ ≤ ε := by
  obtain ⟨P,hn,hm,_,_,c,hc,he⟩ := hc
  have e : c = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hc)
  subst c
  have hi : ‖ReachPad hn (x i) - ReachPad hn (y i)‖ ≤ ε := he i
  rwa [← map_sub,LinearIsometry.norm_map] at hi

theorem Acts.phase [Nonempty (Fin d)] (hd' : 2 ≤ d) (ht : 0 < t)
    (h : A M d + A M d ≤ v.1) (l : List PhaseLogCalls.Query)
    (hv : ∀ x : UnitInput M d w,
      ‖run v.2 (ReachPad h (basis hd 1 x)) - ReachPad h (result hd l x)‖ ≤ δ)
    (hs : Close (result (M:=M) (w:=w) hd l) (basis hd t) 0 ε) :
    Acts v M d w hd t (δ+ε) := by
  apply Acts.normalized hd' ht h
  intro x
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad h (result hd l x)) _).trans
    (add_le_add (hv x) ?_)
  rw [← map_sub,LinearIsometry.norm_map]
  exact phase_discrepancy hs x

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Bridge
section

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
    (K:ℝ)/D ≤ (M:ℝ)/d := by
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg D)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by exact_mod_cast hd) (Nat.cast_le.mpr hD))

theorem single_bill (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) :
    Billed (Extended (singleSlots V N M d D)) (V (slotKey N K D j)).2 0 [K] :=
  .call (.seed ⟨j,hk,hm,hj,hd,rfl⟩)

/-- An outer query costs one occurrence of capacity K. The inner list is
reversed for the adjoint. Both projections are for this very same circuit. -/
theorem Installed.single_trace (h : Installed V lib N M D G R δ)
    (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    let v := V (slotKey N K D j)
    (K:ℝ)/D ≤ (M:ℝ)/d ∧ K ≤ K*G ∧
    (∃ l, Trace V lib N M d D (K*G) (max 1 ((M:ℝ)/D)*G) v l) ∧
    v.2.length ≤ K*G*(1+R) ∧ (dagger v.2).length ≤ K*G*(1+R) := by
  intro v
  obtain ⟨hw,⟨g,hg,l,hb,_,hs,hpeak⟩,w,_⟩ := h.2.2.2 K j hk hm hj (hd.trans hD)
  have hpos : 0 < G := by
    by_contra! h0
    have hz : G = 0 := by omega
    rw [hz,Nat.mul_zero] at hw
    omega
  have hsize : K ≤ K*G := Nat.le_mul_of_pos_right K hpos
  have cost : v.2.length ≤ K*G*(1+R) := by
    have price := (h.2.2.1 d (hj.trans_le hd) hD).prices
    rw [Nat.mul_add,Nat.mul_one]
    exact (priced price hb).trans (Nat.add_le_add hg (Nat.mul_le_mul_right R hs))
  refine ⟨single_ratio hm (hj.trans_le hd) hD,hsize,?_,cost,by rwa [dagger_cost]⟩
  refine ⟨l,hw,⟨0,Nat.zero_le _,[K],by simpa only [List.sum_singleton] using hsize,
    single_bill hk hm hj hd⟩,⟨g,hg,hb.extend,hb.extend.dagger⟩,hs,?_⟩
  intro b hb'
  exact (hpeak b hb').trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg D)))
    (Nat.cast_nonneg G))

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)

theorem slotKey_fast {X S Y J : ℕ → ℕ}
    (hx : Fast X) (hs : Fast S) (hy : Fast Y) (hj : Fast J) :
    Fast (fun z => slotKey (X z) (S z) (Y z) (J z)) :=
  pair_nat (pair_nat (pair_nat (fast_const 0) (fast_const 0))
    (pair_nat (pair_nat hs hy) (nat_sub.comp (hx.pair (fast_const 1))))) hj

open TMPlaceCore (cat fast_unsigned)
open A2TM EffectiveLibraryTime
open SmallEraseTM (parameters query_eq)

theorem slot_reindex {w : ℕ → ℕ} {C : ∀ k, Circuit (w k)} {f : ℕ → ℕ}
    (hC : Uniform parameters w C) (hf : Fast f) :
    Uniform parameters (fun k => w (f k)) (fun k => C (f k)) := by
  refine uniform_pullback hC f parameters
    (fun s => unsigned (f (TMParse.number s)) ++ TMParse.rest s)
    (cat (fast_unsigned.comp (hf.comp TMParse.number_fast)) TMParse.rest_fast) ?_
  intro i p
  rw [query_eq,query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

theorem Printed.single_print (hv : Printed V) {X S Y J : ℕ → ℕ}
    (hx : Fast X) (hs : Fast S) (hy : Fast Y) (hj : Fast J) :
    Printed (fun z => V (slotKey (X z) (S z) (Y z) (J z))) := by
  have hp := slotKey_fast hx hs hy hj
  exact ⟨hv.1.comp hp,slot_reindex hv.2.1 hp,
    slot_reindex hv.2.2 hp⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Bands
section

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

theorem bandCount_pos (M : ℕ) : 0 < bandCount M := Nat.succ_pos _

theorem bandK_eq (M i : ℕ) : bandK M i = scale M i := by
  unfold bandK
  rcases le_total i (Nat.clog 2 M) with h|h
  · rw [min_eq_left h]
  · have hm := Nat.le_pow_clog (by decide : 1 < 2) M
    have hi := hm.trans (Nat.pow_le_pow_right (by decide) h)
    rw [min_eq_right h,scale,scale,min_eq_left hm,min_eq_left hi]

theorem bandK_last (M : ℕ) : bandK M (Nat.clog 2 M) = M := by
  rw [bandK_eq,scale,min_eq_left (Nat.le_pow_clog (by decide : 1 < 2) M)]

theorem bandK_mem (M i : ℕ) : bandK M i ∈ buckets M :=
  Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right i _)),rfl⟩

theorem bandK_pos (hM : 0 < M) (i : ℕ) : 0 < bandK M i :=
  QueryCapacity.bucket_pos hM (bandK_mem M i)

theorem bandK_le (M i : ℕ) : bandK M i ≤ M := min_le_left _ _

theorem bandK_log (hi : i < bandCount M) : Nat.clog 2 (bandK M i) = i := by
  rw [bandK_eq]
  exact QueryCapacity.scale_log (Nat.le_of_lt_succ hi)

theorem bandK_lt (hij : i < j) (hj : j < bandCount M) : bandK M i < bandK M j := by
  by_contra! h
  have ht := Nat.clog_mono_right 2 h
  rw [bandK_log hj,bandK_log (hij.trans hj)] at ht
  exact hij.not_ge ht

theorem bands_eq (M : ℕ) :
    bands M = (List.range (Nat.clog 2 M+1)).map (scale M) := by
  rw [bands,bandCount,funext (bandK_eq M)]

theorem bands_length (M : ℕ) : (bands M).length = bandCount M := by
  rw [bands,List.length_map,List.length_range]

theorem bands_get (hi : i < (bands M).length) : (bands M)[i] = bandK M i := by
  simp only [bands,List.getElem_map,List.getElem_range]

theorem mem_bands : K ∈ bands M ↔ K ∈ buckets M := by
  rw [bands_eq,buckets,List.mem_map,Finset.mem_image]
  simp only [List.mem_range,Finset.mem_range]

theorem bands_nodup (M : ℕ) : (bands M).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj he
  rw [← bandK_log (List.mem_range.mp hi),← bandK_log (List.mem_range.mp hj),he]

theorem bands_count (hk : K ∈ buckets M) : (bands M).count K = 1 :=
  List.count_eq_one_of_mem (bands_nodup M) (mem_bands.mpr hk)

theorem bands_perm (M : ℕ) : (bands M).Perm (buckets M).toList := by
  apply (List.perm_ext_iff_of_nodup (bands_nodup M) (Finset.nodup_toList _)).mpr
  intro K
  rw [Finset.mem_toList,mem_bands]

theorem bands_sum_map {A : Type} [AddCommMonoid A] (M : ℕ) (f : ℕ → A) :
    ((bands M).map f).sum = ∑ K ∈ buckets M, f K := by
  have he : (bands M).toFinset = buckets M := by
    ext K
    rw [List.mem_toFinset,mem_bands]
  rw [← List.sum_toFinset f (bands_nodup M),he]

theorem bands_bill (M : ℕ) :
    ((bands M).map (fun K => 4*M/K*K)).sum ≤ bandCount M*(4*M) := by
  rw [bands_sum_map]
  exact QueryCapacity.bill M

theorem bands_prefix_sum (hi : i ≤ Nat.clog 2 M) :
    ((List.range i).map (bandK M)).sum + 1 = 2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl : 2^i < M := by
      by_contra! he
      exact (Nat.not_le_of_lt hi) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr he)
    have h : bandK M i = 2^i := by rw [bandK_eq,scale,min_eq_right hl.le]
    specialize ih (Nat.le_of_succ_le hi)
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,h,pow_succ]
    omega

theorem bands_sum (M : ℕ) : (bands M).sum = 2^Nat.clog 2 M - 1 + M := by
  have h := bands_prefix_sum (le_refl (Nat.clog 2 M))
  rw [bands,bandCount,List.range_succ,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton,bandK_last]
  omega

theorem bands_sum_le (M : ℕ) : (bands M).sum ≤ 3*M := by
  rw [bands_sum]
  by_cases hm : 0 < M
  · have h := (Primitives.assigned_bin M M hm le_rfl).1
    simp only [Primitives.inBin,decide_eq_true_eq] at h
    omega
  · rw [Nat.eq_zero_of_not_pos hm]
    simp

section
variable {α : Type} [Data α] {M i : α → ℕ}

theorem bandLog_small (hM : Fast M) : Small (fun q => Nat.clog 2 (M q)) := by
  have h := SmallEraseTM.bits_small.comp (nat_sub.comp (hM.pair (fast_const 1)))
  have he : (fun q => SmallCycleControl.bits (M q - 1)) = (fun q => Nat.clog 2 (M q)) := by
    funext q
    change Nat.clog 2 (M q - 1 + 1) = _
    cases M q <;> simp
  rwa [← he]

theorem bandCount_small (hM : Fast M) : Small (fun q => bandCount (M q)) :=
  (bandLog_small hM).add (Small.const 1)

theorem bandCount_fast (hM : Fast M) : Fast (fun q => bandCount (M q)) :=
  (bandCount_small hM).binary

theorem bandMin_fast (hi : Fast i) (hM : Fast M) :
    Fast (fun q => min (i q) (M q)) := by
  have he : (fun q => min (i q) (M q)) = (fun q => i q - (i q - M q)) := by
    funext q
    omega
  rw [he]
  exact nat_sub.comp (hi.pair (nat_sub.comp (hi.pair hM)))

theorem bandShift_small (hM : Fast M) (hi : Fast i) :
    Small (fun q => min (i q) (Nat.clog 2 (M q))) := by
  have hs := bandLog_small hM
  obtain ⟨P,hP⟩ := hs.bound
  exact EffectiveLibraryArithmetic.decode
    (n:=fun q => min (i q) (Nat.clog 2 (M q)))
    (EffectiveLibraryInteger.unsigned_iff.mpr (bandMin_fast hi hs.binary))
    P (fun q => (min_le_right _ _).trans (hP q))

theorem bandK_fast (hM : Fast M) (hi : Fast i) :
    Fast (fun q => bandK (M q) (i q)) :=
  bandMin_fast hM (A2TMSqrt.power (bandShift_small hM hi))

theorem bands_fast (hM : Fast M) :
    Fast (fun q => TMList.Rows.mk (bands (M q))) := by
  exact (bandCount_small hM).tabulate (f:=fun q => bandK (M q))
    (bandK_fast (hM.comp fast_id.fst) (Small.of_fast fast_id.snd).binary)

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Star
section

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
    entry k (mirrored U) i j = conj (entry k U i j) := by
  have hb : bar (EuclideanSpace.single j 1 : Space k) = EuclideanSpace.single j 1 := by
    apply PiLp.ext
    intro x
    simp [bar_apply,EuclideanSpace.single,PiLp.single_apply]
  change conj (U (bar (EuclideanSpace.single j 1)) i) = conj (U (EuclideanSpace.single j 1) i)
  rw [hb]

theorem accurate {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (mirrored U) (numbers A) p := by
  intro i j
  rw [mirrored_entry, Complex.conj_re, Complex.conj_im]
  refine ⟨(h i j).1, ?_⟩
  change |-(entry k U i j).im * 2 ^ p - ((-(A i j).2 : ℤ) : ℝ)| ≤ 1
  rw [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
  exact (h i j).2

theorem fast_numbers (k : ℕ) : Fast (numbers (k:=k)) := by
  apply TMMatrix.assemble
  intro i j
  have h := TMMatrix.coordinate (id : Numerators k → _) fast_id i j
  exact h.fst.pair (EffectiveLibraryBinary.int_neg.comp h.snd)

theorem fast_entries : Fast (fun e : Entry => code (numbers e.A)) := by
  have ht : Fast (fun e => code (numbers (two e))) := (fast_numbers 2).comp fast_two
  have ho : Fast (fun e => code (numbers (one e))) := (fast_numbers 1).comp fast_one
  have he : (fun e : Entry => code (numbers e.A)) = (fun e =>
      if large e then code (numbers (two e)) else code (numbers (one e))) := by
    funext e
    rcases e with ⟨m,⟨l,hl,a,w,U⟩,A⟩
    rcases hl with rfl|rfl <;> rfl
  rw [he]
  exact fast_raw.fst.branch ht ho

def emit (e : Entry) := record (gate e.g) (numbers e.A)

theorem emit_eq (e : Entry) :
    emit e = EffectiveLibraryOutput.heading e.g ++ code (numbers e.A) ++ [Γ'.ket] :=
  TMMatrix.record_eq (gate e.g) (numbers e.A)

theorem fast_emit : Fast emit := by
  rw [show emit = _ from funext emit_eq]
  exact cat (cat fast_header fast_entries) (fast_const _)

def transform (z : ℕ × Rows Entry) := unsigned z.1 ++ (z.2.vals.map emit).flatten

theorem fast_transform : Fast transform := by
  have h := fast_id (α:=ℕ × Rows Entry)
  have hb := TMList.fast_concat.comp ((TMWord.fast_map_each fast_emit).comp h.snd)
  exact cat (fast_unsigned.comp h.fst) hb

theorem writes {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (SKInput.Slot (N i))) (d : ι → ℕ)
    (h : Writes w x (fun i => SKInput.description (L i) (d i))) :
    Writes w x (fun i => transform (rows (L i) (d i))) := by
  have hi := TMParse.split_writes L d h
  have ht : Writes w x (fun i => code (rows (L i) (d i))) :=
    writes_congr hi (fun i => code_rows _ _)
  exact fast_transform.apply (u:=fun i => rows (L i) (d i)) ht

theorem records (L : List (SKInput.Slot n)) (d : ℕ) :
    List.Forall₂ (Describes d) ((L.map SKInput.Slot.g).map gate)
      ((rows L d).2.vals.map emit) := by
  induction L with
  | nil => exact .nil
  | cons s l ih => exact .cons ⟨numbers (s.read d),accurate (s.acc d),rfl⟩ ih

end StarPrint

theorem star_uniform_general {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {C : ∀ i, Circuit (width i)} (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => (C i).map QuerySegmentsConjugate.gate) := by
  obtain ⟨L,hL,hw⟩ := SKInput.input C h
  apply (uniform_iff _ _).mpr
  have he : charge params (fun i => (C i).map gate) = charge params C := by
    funext t
    rw [charge,charge,List.length_map]
  refine ⟨fun t => StarPrint.transform (TMAdjoint.rows (L t.1) t.2),?_,?_⟩
  · rw [he]
    exact StarPrint.writes (N:=fun t : ι × ℕ => width t.1) (fun t => L t.1) Prod.snd hw
  · intro t
    refine ⟨(TMAdjoint.rows (L t.1) t.2).2.vals.map StarPrint.emit,?_,rfl⟩
    simpa only [hL] using StarPrint.records (L t.1) t.2

theorem star_uniform {width : ℕ → ℕ} {C : ∀ i, Circuit (width i)}
    (h : Generation.Uniform SmallEraseTM.parameters width C) :
    Generation.Uniform SmallEraseTM.parameters width
      (fun i => (C i).map QuerySegmentsConjugate.gate) :=
  star_uniform_general h

theorem star_printed {U : ℕ → Σ n, Circuit n} (h : Printed U) :
    Printed (fun i => ⟨(U i).1, (U i).2.map QuerySegmentsConjugate.gate⟩) :=
  ⟨h.1,star_uniform h.2.1,TMAdjoint.uniform_dagger (star_uniform h.2.1)⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Sum
section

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
      ((((List.range n).map f).sum:ℤ),1) := by
  induction n with
  | zero => simp [fold]
  | succ i ih =>
    rw [fold,ih,List.range_succ,List.map_append,List.sum_append]
    simp [plus]

theorem fast_sum {α : Type} [Data α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Small n) (hf : Fast (fun t : α × Ix => f t.1 t.2.val)) :
    Fast (fun q => ((List.range (n q)).map (f q)).sum) := by
  have h := fold_fast hn plus (0,1) plus_fast height_plus (fun q i => ((f q i:ℤ),1))
    ((nat_cast.comp hf).pair (fast_const (1:ℤ)))
  have hg := magnitude.comp h.fst
  simpa only [sum_fold, Int.natAbs_natCast] using hg

theorem sum_rows_range (x : List ℕ) :
    (List.range x.length).map (fun i => x[i]?.getD 0) = x := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hj]
  rfl

theorem fast_rows_sum {α : Type} [Data α] {x : α → Rows ℕ} (hx : Fast x) :
    Fast (fun q => (x q).vals.sum) := by
  have hn : Small (fun q => (x q).vals.length) :=
    writes_length (e:=code) (xs:=fun q => (x q).vals) hx
  have hi := fast_id (α:=α × Ix)
  have h := fast_sum (f:=fun q i => (x q).vals[i]?.getD 0) hn
    (TMIndex.get 0 (hx.comp hi.fst) (Small.of_fast hi.snd).digits)
  simpa only [sum_rows_range] using h

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows
section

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
    Acts v M d w hd θ ε' := by
  obtain ⟨hp,h⟩ := h
  refine ⟨hp,?_⟩
  intro I inst f a
  obtain ⟨hi,hf,hr⟩ := h I f a
  exact ⟨hi,hf.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Acts.change (h : Acts v M d w hd θ ε) :
    AppendPort.Change M d w hd θ v.2.length ε := by
  obtain ⟨hp,h⟩ := h
  refine ⟨?_,v.1,hp,hp,v.2,le_rfl,?_⟩
  · intro I inst f a
    exact (h I f a).1
  · intro I inst f a
    exact (h I f a).2.1

theorem Trace.shift (h : Trace V lib N M d D B H v l) (a : Acts v M d w hd θ ε) :
    RowHalvingScale.Shift lib M d w hd θ B ε l := by
  obtain ⟨hp,ha⟩ := a
  obtain ⟨g,hg,hb,_⟩ := h.2.2.1
  refine ⟨?_,v.1,hp,hp,v.2,g,Nat.cast_le.mpr hg,hb,?_⟩
  · intro I inst f b
    exact (ha I f b).1
  · intro I inst f b
    exact (ha I f b).2.1

theorem Trace.bounded (h : Trace V lib N M d D B H v l) :
    RowHalvingScale.Bounded B H l := h.2.2.2

namespace Rows

def key (N L M u s w : ℕ) (c : Change) :=
  Nat.pair (Nat.pair N M)
    (Nat.pair (Nat.pair c.alphabet c.limit) (Nat.pair (s+w) (Nat.pair (L^2) (delta L u))))

def cost (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (c : Change) :=
  let v := T (key N L M u s w c)
  if c.inverse then (dagger v.2).length else v.2.length

theorem cost_eq (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (c : Change) :
    cost T N L M u s w c = (T (key N L M u s w c)).2.length := by
  simp [cost,dagger_cost]

theorem cap {c : Change} (hc : c ∈ changes L M u s w) : c.cap = M := by
  simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> rfl

theorem valid (h : Input L M u s w) (hl : L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (c : Change) (hc : c ∈ changes L M u s w) :
    RowHalvingScale.Valid M 1 N
      ⟨⟨M,c.alphabet,c.limit,false⟩,s+w,-(((L^2:ℕ):ℝ)/delta L u)⟩ ∧
    0 < delta L u ∧ (delta L u:ℝ) ≤ 2*Real.exp N := by
  obtain ⟨_,_,hd,hd',hw,hw'⟩ := (RowRecursionPrice.changes_budget h).2.2 c hc
  obtain ⟨hz,hz',ht⟩ := RowRecursionPrice.time_ok h
  obtain ⟨_,hp,hu,_⟩ := RowRecursionPrice.cut_ok h
  have hM := (RowRecursionPrice.scale h).2.2.2
  have hsize := (Encoding.extension_parameters (L:=L) h.upper h.narrow
    (by decide : 0 < 1) h.area).1
  have hb := h.site
  have hs' : 1 ≤ s+w := by omega
  have hD₁ : c.limit ≤ s+w := by omega
  have hD₂ : c.alphabet ≤ s+w := by omega
  rw [Nat.cast_pow]
  refine ⟨⟨rfl,hM,hm,hs',hsize,hw,hD₁,hd,hD₂,hs,hz,hz',
    ht.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hl) _)⟩,hp,?_⟩
  exact (Nat.cast_le.mpr (by omega : delta L u ≤ M)).trans
    (hm.trans (by linarith [Real.exp_pos (N:ℝ)]))

theorem occurrence (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, Trace V lib N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      cost T N L M u s w c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, Acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by
  have hl' : (L:ℝ) ≤ N := by
    linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) L)]
  have hl : L ≤ N := by exact_mod_cast hl'
  obtain ⟨hv,hb,hb'⟩ := valid h hl hm hs c hc
  obtain ⟨⟨l,ht⟩,hg',hact⟩ :=
    hT N hn M c.alphabet c.limit (s+w) (L^2) (delta L u) lib G R δ hv hb hb' hg hi
  refine ⟨l,ht,by rw [cost_eq]; exact hg',fun hd => ?_⟩
  have hx := (hact hd).1
  rw [Nat.cast_pow] at hx
  exact hx.mono (Real.exp_le_exp.mpr (neg_le_neg hA))

theorem aggregate {bills : Change → List ℕ} {g : Change → ℕ} {q : ℕ}
    (cs : List Change) (h : ∀ c ∈ cs, RowHalvingScale.Bounded B H (bills c) ∧ g c ≤ q) :
    RowHalvingScale.Bounded (cs.length*B) H
      (cs.flatMap (fun c => if c.inverse then (bills c).reverse else bills c)) ∧
    (cs.map g).sum ≤ cs.length*q := by
  induction cs with
  | nil => simp [RowHalvingScale.Bounded,squares]
  | cons c cs ih =>
    obtain ⟨ha,hg⟩ := h c List.mem_cons_self
    obtain ⟨hb,hq⟩ := ih (fun y hy => h y (List.mem_cons_of_mem c hy))
    have hd : RowHalvingScale.Bounded B H
        (if c.inverse then (bills c).reverse else bills c) := by
      split
      · exact ha.flip
      · exact ha
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (_*B),
      Nat.add_comm (_*q),List.flatMap_cons,List.map_cons,List.sum_cons]
    exact ⟨hd.join hb,Nat.add_le_add hg hq⟩

end Rows

theorem Layer61.rows52 (hT : Layer61 V T t N₀ e) : Rows52 V T t N₀ e := by
  intro N hn L M u s w A lib G R δ h ha hA hm hs hg hi
  choose! bills hb using Rows.occurrence hT hn h ha hA hm hs hg hi
  obtain ⟨hb',hq⟩ := Rows.aggregate (bills:=bills) (g:=Rows.cost T N L M u s w)
    (changes L M u s w) (fun c hc => ⟨(hb c hc).1.bounded,(hb c hc).2.1⟩)
  rw [(RowRecursionPrice.changes_budget h).1] at hb' hq
  rw [← Nat.mul_assoc] at hq
  refine ⟨?_,bills,fun c hc => ⟨(hb c hc).1,(hb c hc).2.2⟩,hb'.1,hb'.2,hq⟩
  intro c hc hd
  change AppendPort.Change c.cap c.alphabet c.limit hd _
    (Rows.cost T N L M u s w c) _
  rw [Rows.cap hc,Rows.cost_eq]
  exact ((hb c hc).2.2 hd).change

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Dock
section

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
      if H : i.val < b then (e (.inl ⟨i.val,H⟩)).val else n+(i.val-b) := by
  subst m
  cases i using Fin.addCases with
  | left i =>
    have he : widen e (a:=a) rfl (.inl (flat b a (.inl i))) =
        flat n a (.inl (e (.inl i))) := by
      simp [widen,QueryPhysical.wires,promote,nest,flat,GridFlagAux.turn]
    change (widen e (a:=a) rfl (.inl (flat b a (.inl i)))).val = _
    rw [he,dif_pos (show (Fin.castAdd a i).val < b from i.isLt)]
    rfl
  | right i =>
    have he : widen e (a:=a) rfl (.inl (flat b a (.inr i))) =
        flat n a (.inr i) := by
      simp [widen,QueryPhysical.wires,promote,nest,flat,GridFlagAux.turn]
    change (widen e (a:=a) rfl (.inl (flat b a (.inr i)))).val = _
    rw [he,dif_neg (show ¬ (Fin.natAdd b i).val < b by change ¬ b+i.val < b; omega)]
    change n+i.val = n+(b+i.val-b)
    omega

theorem dock_active (e : Layout n b t) (h : b ≤ m) (i : Fin m) :
    (dock e h (.inl i)).val =
      if H : i.val < b then (e (.inl ⟨i.val,H⟩)).val else n+(i.val-b) :=
  widen_active e (Nat.add_sub_of_le h) i

theorem dock_idle (e : Layout n b t) (h : b ≤ m) (i : Fin t) :
    dock e h (.inr i) = Fin.castAdd (m-b) (e (.inr i)) := by
  simp [dock,widen,QueryPhysical.wires,promote,nest,flat,GridFlagAux.turn]

theorem widen_bound (e : Layout n b t) (h : b+a=m) (x y : Space n) (c : Circuit m)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run c (ReachPad (show b ≤ m by omega) (split e x z)) -
      ReachPad (show b ≤ m by omega) (split e y z)‖ ≤ δ * ‖split e x z‖) :
    ‖run (place (widen e h) c) (clean n a x) - clean n a y‖ ≤ δ * ‖x‖ := by
  subst m
  have he : widen e (a:=a) rfl = QueryPhysical.wires e a := by
    ext i
    cases i <;> rfl
  rw [he]
  apply lift_bound e x y c hδ
  intro z
  simpa only [ReachPad_add] using hl z

theorem dock_bound (e : Layout n b t) (h : b ≤ m) (x y : Space n) (c : Circuit m)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run c (ReachPad h (split e x z)) - ReachPad h (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (place (dock e h) c) (clean n (m-b) x) - clean n (m-b) y‖ ≤ δ * ‖x‖ :=
  widen_bound e (Nat.add_sub_of_le h) x y c hδ hl

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Order
section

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
    code (x,y) ∘ stack f g = join (code x ∘ f) (code y ∘ g) := by
  rw [GridFlagAux.code_pair]
  funext i
  obtain ⟨i,rfl⟩ := (flat n a).surjective i
  cases i with
  | inl i =>
    simp only [Function.comp_apply,stack,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inl,pack_left]
    exact (NandCompiler.join_left (code x ∘ f) (code y ∘ g) i).symm
  | inr i =>
    simp only [Function.comp_apply,stack,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inr,pack_right]
    exact (NandCompiler.join_right (code x ∘ f) (code y ∘ g) i).symm

def rowOrder (A : Type) [BitCircuit.Encoding A] (n : ℕ) :
    Fin (n * BitCircuit.width A) ≃ Fin (BitCircuit.width (Fin n → A)) :=
  (Hot.rows n _).symm.trans ((Equiv.sigmaEquivProd _ _).trans (loc (Fin n) _))

theorem row_bits {A : Type} [BitCircuit.Encoding A] (x : Fin n → A) :
    code x ∘ rowOrder A n =
      (GridTensorCore.read (Hot.rows n (BitCircuit.width A))).symm (fun i => code (x i)) := by
  apply (GridTensorCore.read (Hot.rows n (BitCircuit.width A))).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  rw [GridTensorCore.read_at,Function.comp_apply,rowOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact BitCircuit.code_loc x i j

def oneOrder (K : ℕ) : Fin K ≃ Fin (BitCircuit.width (Bits K)) :=
  (Equiv.prodUnique (Fin K) (Fin 1)).symm.trans (loc (Fin K) 1)

theorem one_bits (x : Bits K) : code x ∘ oneOrder K = x := by
  funext i
  exact BitCircuit.code_loc x i 0

def maskOrder (K : ℕ) : Fin ((K+K)*1) ≃ Fin (BitCircuit.width (Bits K × Bits K)) :=
  (Hot.rows (K+K) 1).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodUnique _ _).trans (stack (oneOrder K) (oneOrder K))))

theorem mask_bits (x y : Bits K) :
    code (x,y) ∘ maskOrder K =
    (GridTensorCore.read (Hot.rows (K+K) 1)).symm (fun i => code (join x y i)) := by
  apply (GridTensorCore.read (Hot.rows (K+K) 1)).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  rw [GridTensorCore.read_at,Function.comp_apply,maskOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (code (x,y) ∘ stack (oneOrder K) (oneOrder K)) i = join x y i
  rw [stack_pair,one_bits,one_bits]

def controlOrder (p K : ℕ) :
    Fin (2*p+4+(1+(K+K)*1)) ≃ Fin (BitCircuit.width (Controls p K)) :=
  stack (Equiv.refl _) (stack (Equiv.refl _) (maskOrder K))

theorem control_bits (c : Controls p K) :
    code c ∘ controlOrder p K =
    join (code c.1) (join (code c.2.1)
      ((GridTensorCore.read (Hot.rows (K+K) 1)).symm
        (fun i => code (join c.2.2.1 c.2.2.2 i)))) := by
  obtain ⟨x,y,l,r⟩ := c
  rw [controlOrder,stack_pair,stack_pair,mask_bits]
  rfl

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Panel Paid
section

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
      D w u M d (M*N^(4*t+44)) X hd := by
  have h₀ := hV.floor hM (hd.trans hs)
  have hp : callBits N ((1:ℝ)+4+6) 1 10 ≤ N^t := by omega
  exact common hV.1 ht hM hm ((Nat.cast_le.mpr hs).trans hD) hp hd (hd.trans hs) hw

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Installed V lib N M D G R δ) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (peak M D G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by
  rcases hc with ⟨_,hM,hm,_,hMD,_,hw,hd₀,hs,hD,hh⟩
  have hb := hV.2.2.1 d hd₀ hs
  have hl := (QueryPulseThreshold.base hV.1).1
  have hg := hG.trans (Nat.pow_le_pow_right (by omega : 0 < N) (by omega : t ≤ 4*t+51))
  exact InteractionLayerNext.BandTree.shared (A:=1) hd (by norm_num) hV.1 hm hMD hw hD hb
    hV.2.1 (by omega) hg (control_price hV.1 hM hm t)
    (common_installed hV ht hG hM hm (by omega) hs hD hw) hh
    (PhaseLogResult.parameters (by norm_num) n p)

end FourierSchur.InteractionLayerPanel

end
end

-- Transform Reduction Core
section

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

theorem directed_cost (u : Box) (b : Bool) : (directed u b).length = u.2.length := by
  cases b <;> simp [directed,dagger_cost]

theorem acts_change {hd : 1 ≤ d} (h : Acts u M d w hd t δ) :
    AppendPort.Change M d w hd t u.2.length δ := by
  obtain ⟨hn,h⟩ := h
  refine ⟨?_,u.1,hn,hn,u.2,le_rfl,?_⟩
  · intro I _ f x
    exact (h I f x).1
  intro I _ f x
  exact (h I f x).2.1

theorem acts_mono {hd : 1 ≤ d} (h : Acts u M d w hd t δ) (he : δ ≤ ε) :
    Acts u M d w hd t ε := by
  obtain ⟨hn,h⟩ := h
  refine ⟨hn,?_⟩
  intro I _ f x
  exact ⟨(h I f x).1, (h I f x).2.1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    (h I f x).2.2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Entry.bill (h : Entry V lib N P a δ u l) :
    ∃ g ≤ a.change.cap*P,
      Billed (Extended lib) (directed u a.change.inverse) g (ordered l a.change.inverse) ∧
      Billed (Extended lib) (dagger (directed u a.change.inverse)) g (ordered l a.change.inverse).reverse ∧
      RowHalvingScale.Bounded (a.change.cap*P) (peak a.change.cap a.D P) (ordered l a.change.inverse) := by
  obtain ⟨⟨_,_,⟨g,hg,hb,hi⟩,hs,hm⟩,_⟩ := h
  have hx : RowHalvingScale.Bounded (a.change.cap*P) (peak a.change.cap a.D P) l := ⟨hs,hm⟩
  refine ⟨g,hg,?_⟩
  cases a.change.inverse
  · exact ⟨hb,hi,hx⟩
  · exact ⟨hi,hi.dagger,hx.flip⟩

theorem Entry.weighted {f : ℕ → ℝ} (h : Entry V lib N P a δ u l) (hp : Weighted lib f) :
    (u.2.length:ℝ) ≤ ((a.change.cap*P:ℕ):ℝ) + (l.map f).sum := by
  obtain ⟨g,hg,hb,_⟩ := h.1.2.2.1
  exact (hp.extend.billed hb).trans (add_le_add (Nat.cast_le.mpr hg) le_rfl)

theorem Entry.device (hd : 2 ≤ a.change.alphabet)
    (h : Entry V lib N P a δ u l) : Devices lib P δ a := by
  intro hj
  obtain ⟨⟨hw,_,⟨g,hg,hb,_⟩,hf,hp⟩,ha⟩ := h
  obtain ⟨hn,hm⟩ := ha hj
  refine ⟨u.1,hn,hn,hw.trans (Nat.le_add_left ..),hw.trans (Nat.le_add_left ..),
    u.2,g,hg,l,hf,hp,hb,?_⟩
  intro x
  have hh := InteractionLayerLength.column_norm hd zero_lt_one x.val
  have hu : ‖RowHalvingScale.vec (AppendPort.column hj 1) x.val‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    exact hh.trans x.property
  have ht := (hm _ id x.val).2.1
  exact ht.trans_eq ((congrArg (δ * ·) hu).trans (mul_one _))

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Fields
section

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
    (field w x y).testBit i = if i < w then y.testBit i else x.testBit (i-w) := by
  rw [field,Nat.add_comm,Nat.testBit_two_pow_mul_add x hy]

theorem join_safe (ha : Accepts n w a) (hb : Accepts n d b) :
    Accepts n (w+d) (joinAt w a b) := by
  intro i hi
  unfold joinAt
  split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

theorem join_value (hy : y < 2^w) (ha : Encodes v w a y) (hb : Encodes v d b x) :
    Encodes v (w+d) (joinAt w a b) (field w x y) := by
  intro i hi
  rw [field_bits hy,joinAt]
  split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

theorem split_value (hy : y < 2^w) (h : Encodes v (w+d) a (field w x y)) :
    Encodes v w a y ∧ Encodes v d (beyond w a) x := by
  constructor
  · intro i hi
    rw [h _ (by omega),field_bits hy,if_pos hi]
  · intro i hi
    rw [beyond,h _ (by omega),field_bits hy,if_neg (by omega),Nat.add_sub_cancel_left]

theorem split_safe (h : Accepts n (w+d) a) :
    Accepts n w a ∧ Accepts n d (beyond w a) :=
  ⟨fun i hi => h i (by omega),fun i hi => h (w+i) (by omega)⟩

def bitAddr (z : ℕ) (x : Bool) := if x then z+1 else z
def fixedWord (z x i : ℕ) := bitAddr z (x.testBit i)
def FixedPair (v : ℕ → Bool) (z : ℕ) := v z = false ∧ v (z+1) = true
def firstPair (i : ℕ) := fixedStep (decide (i = 1))

theorem firstPair_safe (n : ℕ) : Live n 2 firstPair := by
  intro i hi
  simp [firstPair,permitted,fixedStep]

theorem firstPair_run (h : Runs n 2 firstPair v) : FixedPair v n :=
  ⟨h 0 (by decide),h 1 (by decide)⟩

theorem bitAddr_run (h : FixedPair v n) (b : Bool) : v (bitAddr n b) = b := by
  cases b
  · exact h.1
  · exact h.2

theorem fixedWord_safe (n x w : ℕ) : Accepts (n+2) w (fixedWord n x) := by
  intro i hi
  unfold fixedWord bitAddr
  split <;> omega

theorem fixedWord_run (h : FixedPair v n) (x w : ℕ) : Encodes v w (fixedWord n x) x :=
  fun _ _ => bitAddr_run h _

variable {l z p i : ℕ → ℕ} {A B : ℕ → ℕ → ℕ}
theorem joinAt_fast (hl : Fast l) (ha : TableBits A) (hb : TableBits B) :
    TableBits (fun q => joinAt (l q) (A q) (B q)) := by
  intro i hi
  exact A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (ha hi) (hb (nat_sub.comp (hi.pair hl)))

theorem beyond_fast (hl : Fast l) (ha : TableBits A) :
    TableBits (fun q => beyond (l q) (A q)) :=
  fun {_} hi => ha (nplus hl hi)

theorem bitAddr_fast {g : ℕ → Bool} (hz : Fast z) (hg : Fast g) :
    Fast (fun q => bitAddr (z q) (g q)) := hg.branch (nplus hz (fast_const 1)) hz

theorem fixedWord_fast (hz : Fast z) (hp : Fast p) :
    TableBits (fun q => fixedWord (z q) (p q)) :=
  fun {_} hi => bitAddr_fast hz (testbit_two hp hi)

theorem firstPair_fast : TableRows (fun _ : ℕ => firstPair) :=
  fun {_} hi => fast_fixed (nat_eq.comp (hi.pair (fast_const 1)))

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Orthogonal
section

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
    ∑ k, ‖box (by omega) x k‖^2 = ‖load (by omega) x‖^2 := by
  rw [load_sq hd]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi : Function.Injective (fun i => BitCircuit.code (port (by omega : 1 ≤ d) k i)) := by
    intro i j hij
    dsimp only at hij
    rw [port_code,port_code] at hij
    exact eq_of_heq (Sigma.mk.inj (address_injective hd hij)).2
  rw [box,ShuffleLift.norm_basis _ hi,EuclideanSpace.norm_sq_eq]

theorem length_defect (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ∑ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖^2 ≤ (δ*‖load (by omega) x‖)^2 := by
  rw [mul_pow,← length_energy hd,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mpr (hk k)

theorem retained_error (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ‖run (carry (registers M) c)
      (ReachPad (Nat.add_le_add_left h _) (store off (box (by omega) x))) -
      ReachPad (Nat.add_le_add_left h _) (store off (box (by omega) y))‖ ≤
      δ*‖load (by omega) x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  rw [SchurControl.difference h off (off_injective M)]
  exact length_defect hd he c h x y hk

theorem coherent_error (hd : 2 ≤ d) (he : 0 ≤ δ) (c : Circuit N)
    (h : A M d + A M d ≤ N) (x y : Amps M d)
    (hk : ∀ k, ‖run c (ReachPad h (box (by omega) x k)) -
      ReachPad h (box (by omega) y k)‖ ≤ δ * ‖box (by omega) x k‖) :
    ‖run c (ReachPad h (load (by omega) x)) - ReachPad h (load (by omega) y)‖ ≤
      Real.sqrt ((M:ℝ)+1)*(δ*‖load (by omega) x‖) := by
  let defect := fun k => run c (ReachPad h (box (by omega) x k)) - ReachPad h (box (by omega) y k)
  have e (z : Amps M d) : load (by omega) z = ∑ k, box (by omega) z k := by
    simp only [load,Fintype.sum_sigma,box,port_code]
  have eq : run c (ReachPad h (load (by omega) x)) - ReachPad h (load (by omega) y) =
      ∑ k, defect k := by
    rw [e x,e y,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun k => ‖defect k‖)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (length_defect hd he c h x y hk) (by positivity))

theorem Acts.by_relative [Nonempty (Fin d)] (hd : 2 ≤ d) (he : 0 ≤ δ)
    (h : A M d + A M d ≤ v.1) {t : ℝ} (ht : 0 < t) (l : List PhaseLogCalls.Query)
    (hk : ∀ (x : UnitInput M d w) k,
      ‖run v.2 (ReachPad h (box (by omega) (encoded 1 (extend x.val)) k)) -
        ReachPad h (box (by omega) (applied l (extend x.val)) k)‖ ≤
        δ*‖box (by omega) (encoded 1 (extend x.val)) k‖)
    (hs : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) t) 0 ε) :
    Acts v M d w (by omega) t (Real.sqrt ((M:ℝ)+1)*δ+ε) := by
  refine Acts.phase hd ht h l ?_ hs
  intro x
  have hb := basis_norm hd zero_lt_one x
  rw [basis,column_sum] at hb
  rw [basis,column_sum,result]
  simpa only [hb,mul_one] using coherent_error hd he v.2 h _ _ (hk x)

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Key
section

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
    reqN (request N M d w D a b) = N := by simp [reqN,request]
@[simp] theorem reqM_request (N M d w D a b : ℕ) :
    reqM (request N M d w D a b) = M := by simp [reqM,request]
@[simp] theorem reqd_request (N M d w D a b : ℕ) :
    reqd (request N M d w D a b) = d := by simp [reqd,request]
@[simp] theorem reqw_request (N M d w D a b : ℕ) :
    reqw (request N M d w D a b) = w := by simp [reqw,request]
@[simp] theorem reqD_request (N M d w D a b : ℕ) :
    reqD (request N M d w D a b) = D := by simp [reqD,request]
@[simp] theorem reqa_request (N M d w D a b : ℕ) :
    reqa (request N M d w D a b) = a := by simp [reqa,request]
@[simp] theorem reqb_request (N M d w D a b : ℕ) :
    reqb (request N M d w D a b) = b := by simp [reqb,request]

theorem reqN_fast : Fast reqN :=
  TMPair.unpair.fst.comp (TMPair.unpair.fst)
theorem reqM_fast : Fast reqM :=
  TMPair.unpair.snd.comp (TMPair.unpair.fst)
theorem reqd_fast : Fast reqd :=
  TMPair.unpair.fst.comp (TMPair.unpair.fst.comp (TMPair.unpair.snd))
theorem reqw_fast : Fast reqw :=
  TMPair.unpair.snd.comp (TMPair.unpair.fst.comp (TMPair.unpair.snd))
theorem reqD_fast : Fast reqD :=
  TMPair.unpair.fst.comp (TMPair.unpair.snd.comp (TMPair.unpair.snd))
theorem reqa_fast : Fast reqa :=
  TMPair.unpair.fst.comp (TMPair.unpair.snd.comp (TMPair.unpair.snd.comp (TMPair.unpair.snd)))
theorem reqb_fast : Fast reqb :=
  TMPair.unpair.snd.comp (TMPair.unpair.snd.comp (TMPair.unpair.snd.comp (TMPair.unpair.snd)))

def printSlotKey (N D K j : ℕ) := slotKey N K D j

section
variable {N M d w D a b K j : ℕ → ℕ}

theorem request_fast (hn : Fast N) (hm : Fast M) (hd : Fast d) (hw : Fast w)
    (hD : Fast D) (ha : Fast a) (hb : Fast b) :
    Fast (fun q => request (N q) (M q) (d q) (w q) (D q) (a q) (b q)) := by
  unfold request
  exact pair_nat (pair_nat hn hm) (pair_nat (pair_nat hd hw) (pair_nat hD (pair_nat ha hb)))

theorem printSlotKey_fast (hn : Fast N) (hD : Fast D) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => printSlotKey (N q) (D q) (K q) (j q)) :=
  slotKey_fast hn hk hD hj

theorem Printed.reindex {V : ℕ → Σ n, Circuit n} {f : ℕ → ℕ} (hv : Printed V)
    (hf : Fast f) : Printed (fun q => V (f q)) :=
  ⟨hv.1.comp hf, uniform_reindex hv.2.1 hf, uniform_reindex hv.2.2 hf⟩

theorem Printed.slot {V : ℕ → Σ n, Circuit n} (hv : Printed V) (hn : Fast N)
    (hD : Fast D) (hk : Fast K) (hj : Fast j) :
    Printed (fun q => V (printSlotKey (N q) (D q) (K q) (j q))) :=
  hv.single_print hn hk hD hj

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace
section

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
    Receipt V lib N M d D H c c.length c.length [] [] :=
  ⟨.gates c,.gates c,by simp⟩

theorem mono (h : Receipt V lib N M d D H c k g ks l) (hH : H ≤ J) :
    Receipt V lib N M d D J c k g ks l :=
  ⟨h.outer,h.inner,fun b hb => (h.cap b hb).trans hH⟩

theorem dagger (h : Receipt V lib N M d D H c k g ks l) :
    Receipt V lib N M d D H (Model.dagger c) k g ks.reverse l.reverse :=
  ⟨h.outer.dagger,h.inner.dagger,fun b hb => h.cap b (List.mem_reverse.mp hb)⟩

theorem conjugate (h : Receipt V lib N M d D H c k g ks l) :
    Receipt V lib N M d D H (c.map QuerySegmentsConjugate.gate) k g ks l :=
  ⟨h.outer.conjugate,h.inner.conjugate,h.cap⟩

theorem place (h : Receipt V lib N M d D H c k g ks l) (e : Layout m n a) :
    Receipt V lib N M d D H (Control.place e c) k g ks l :=
  ⟨h.outer.place e,h.inner.place e,h.cap⟩

theorem pad (h : Receipt V lib N M d D H c k g ks l) (hn : n ≤ m) :
    Receipt V lib N M d D H (SmallUniform.widen hn c) k g ks l :=
  h.place (SmallUniform.widenLayout hn)

theorem seq (h : Receipt V lib N M d D H c k g ks l)
    (h' : Receipt V lib N M d D H c' k' g' ks' l') :
    Receipt V lib N M d D H (c++c') (k+k') (g+g') (ks++ks') (l++l') :=
  ⟨h.outer.seq h'.outer,h.inner.seq h'.inner,
    fun b hb => (List.mem_append.mp hb).elim (h.cap b) (h'.cap b)⟩

theorem trace (h : Receipt V lib N M d D H c k g ks l)
    (hn : n ≤ B) (hk : k ≤ B) (hg : g ≤ B) (hs : ks.sum ≤ B) (hl : squares l ≤ B) :
    Trace V lib N M d D B H ⟨n,c⟩ l :=
  ⟨hn,⟨k,hk,ks,hs,h.outer⟩,⟨g,hg,h.inner,h.inner.dagger⟩,hl,h.cap⟩

end Receipt

namespace Trace
variable {v : Σ n, Circuit n}

theorem receipt (h : Trace V lib N M d D B H v l) :
    ∃ k ≤ B, ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
      Receipt V lib N M d D H v.2 k g ks l := by
  obtain ⟨_,⟨k,hk,ks,hs,ho⟩,⟨g,hg,hi,_⟩,_,hm⟩ := h
  exact ⟨k,hk,g,hg,ks,hs,ho,hi,hm⟩

theorem gates (c : Circuit n) (hn : n ≤ B) (hc : c.length ≤ B) :
    Trace V lib N M d D B H ⟨n,c⟩ [] :=
  (Receipt.gates c).trace hn hc hc (Nat.zero_le _) (Nat.zero_le _)

theorem mono (h : Trace V lib N M d D B H v l) (hb : B ≤ F) (hj : H ≤ J) :
    Trace V lib N M d D F J v l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact (hc.mono hj).trace (h.1.trans hb) (hk.trans hb) (hg.trans hb)
    (hs.trans hb) (h.2.2.2.1.trans hb)

theorem length (h : Trace V lib N M d D B H v l) (hr : Priced lib R) :
    v.2.length ≤ B*(1+R) := by
  obtain ⟨g,hg,hb,_⟩ := h.2.2.1
  rw [mul_add,mul_one]
  exact (priced (extended_priced hr) hb).trans
    (Nat.add_le_add hg (Nat.mul_le_mul_right R h.2.2.2.1))

theorem dagger (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,Model.dagger v.2⟩ l.reverse := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact hc.dagger.trace h.1 hk hg (by simpa only [List.sum_reverse] using hs)
    (by simpa [squares] using h.2.2.2.1)

theorem conjugate (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact hc.conjugate.trace h.1 hk hg hs h.2.2.2.1

theorem place (h : Trace V lib N M d D B H v l) (e : Layout m v.1 a) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,Control.place e v.2⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact (hc.place e).trace hm hk hg hs h.2.2.2.1

theorem pad (h : Trace V lib N M d D B H v l) (hn : v.1 ≤ m) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,SmallUniform.widen hn v.2⟩ l :=
  h.place (SmallUniform.widenLayout hn) hm

theorem seq (h : Trace V lib N M d D B H ⟨n,c⟩ l)
    (h' : Trace V lib N M d D F H ⟨n,c'⟩ l') :
    Trace V lib N M d D (B+F) H ⟨n,c++c'⟩ (l++l') := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  obtain ⟨k',hk',g',hg',ks',hs',hc'⟩ := h'.receipt
  refine (hc.seq hc').trace (h.1.trans (Nat.le_add_right _ _)) (Nat.add_le_add hk hk')
    (Nat.add_le_add hg hg') ?_ ?_
  · rw [List.sum_append]; exact Nat.add_le_add hs hs'
  · rw [squares_append]; exact Nat.add_le_add h.2.2.2.1 h'.2.2.2.1

end Trace

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print List
section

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
    (orderedTable M js).Perm (InteractionLayerRoute.table M sizes) := by
  apply List.Perm.flatMap h
  intro j _
  exact (bands_perm M).flatMap_right (copies M j)

theorem orderedNodup (M : ℕ) {js : List ℕ} (h : js.Nodup) :
    (orderedTable M js).Nodup := by
  have he : js.Perm js.toFinset.toList := (List.toFinset_toList h).symm
  exact (ordered_perm M he).symm.nodup (InteractionLayerRoute.table_nodup M _)

theorem ordered_mem {M : ℕ} {js : List ℕ} {g : InteractionLayerRoute.Slot} :
    g ∈ orderedTable M js ↔ g.K ∈ buckets M ∧ g.j ∈ js ∧ g.index < 4*M/g.K := by
  rcases g with ⟨K,j,i⟩
  simp [orderedTable,perAlphabet,copies,mem_bands]
  tauto

theorem copies_length (M j K : ℕ) : (copies M j K).length = 4*M/K := by
  simp [copies]

theorem perAlphabet_eq (M j : ℕ) :
    perAlphabet M j = (List.range (bandCount M)).flatMap
      (fun i => copies M j (bandK M i)) := by
  simp only [perAlphabet,bands,List.flatMap_map]

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Widths
section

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
    window e (⟨0,hd⟩ : Fin d) = (0,max 1 (d/2^e)) := by
  induction e with
  | zero =>
    change (0,d) = (0,max 1 (d/2^0))
    rw [pow_zero,Nat.div_one,max_eq_right hd]
  | succ e ih =>
    rw [window_step,ih,QueryCutLevel.step,pow_succ,← Nat.div_div_eq_div_mul]
    dsimp only
    generalize d / 2^e = z
    by_cases hz : 2 ≤ z
    · have h₁ : 1 ≤ z := by omega
      have h₂ : 1 ≤ z / 2 := by omega
      have hp : 0 < z / 2 := h₂
      simp only [max_eq_right h₁,max_eq_right h₂,Nat.zero_add,if_pos hp]
    · have hz' : z = 0 ∨ z = 1 := by omega
      rcases hz' with rfl|rfl <;> rfl

theorem last_window (hd : 0 < d) (e : ℕ) :
    window e (⟨d-1,by omega⟩ : Fin d) = (d-((d-1)/2^e+1),d) := by
  induction e with
  | zero =>
    change (0,d) = (d-((d-1)/2^0+1),d)
    rw [pow_zero,Nat.div_one,Nat.sub_add_cancel hd,Nat.sub_self]
  | succ e ih =>
    have hle := Nat.div_le_self (d-1) (2^e)
    rw [window_step,ih,QueryCutLevel.step,pow_succ,← Nat.div_div_eq_div_mul]
    dsimp only
    generalize (d-1) / 2^e = z at hle ⊢
    have hmid : (d - (z+1) + d) / 2 = d - (z/2 + 1) := by omega
    have hright : ¬d-1 < (d - (z+1) + d) / 2 := by omega
    rw [if_neg hright,hmid]

theorem width_between (j : Fin d) (e : ℕ) :
    max 1 (d/2^e) ≤ (interval e j).card ∧ (interval e j).card ≤ (d-1)/2^e+1 := by
  rw [interval_card]
  induction e with
  | zero =>
    have hd := j.isLt
    change max 1 (d/2^0) ≤ d-0 ∧ d-0 ≤ (d-1)/2^0+1
    simp only [pow_zero,Nat.div_one]
    omega
  | succ e ih =>
    have hw := window_bound e j
    rw [window_step,QueryCutLevel.step,pow_succ,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    split <;> dsimp only <;> omega

theorem lowerSize_first (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (interval e (⟨0,hd⟩ : Fin d)).card = lowerSize d e := by
  simp only [interval_card,first_window hd,lowerSize,min_eq_left he,Nat.sub_zero]

theorem upperSize_last (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (interval e (⟨d-1,by omega⟩ : Fin d)).card = upperSize d e := by
  have hle : (d-1)/2^e+1 ≤ d := (Nat.add_le_add_right (Nat.div_le_self (d-1) (2^e)) 1).trans_eq (Nat.sub_add_cancel hd)
  rw [interval_card,last_window hd,upperSize,min_eq_left he]
  exact Nat.sub_sub_self hle

theorem sizes_exact (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    InteractionLayerShare.sizes d e = {lowerSize d e,upperSize d e} := by
  have hg := size_gap e (⟨d-1,by omega⟩ : Fin d) ⟨0,hd⟩
  rw [upperSize_last hd he,lowerSize_first hd he] at hg
  ext t
  rw [sizes,mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,_,rfl⟩
    have hb := width_between j e
    simp only [lowerSize,upperSize,min_eq_left he] at hg ⊢
    omega
  · rintro (rfl|rfl)
    · exact ⟨_,mem_univ _,lowerSize_first hd he⟩
    · exact ⟨_,mem_univ _,upperSize_last hd he⟩

end

section
variable {α : Type} [Data α] {d e : α → ℕ}

theorem lowerSize_fast (hd : Fast d) (he : Fast e) :
    Fast (fun q => lowerSize (d q) (e q)) := by
  have hf := TMDiv.nat_div.comp (hd.pair (A2TMSqrt.power (bandShift_small hd he)))
  have hx (a : ℕ) : max 1 a = a + (1-a) := by omega
  simp only [lowerSize,hx]
  exact nat_add.comp (hf.pair (nat_sub.comp ((fast_const 1).pair hf)))

theorem upperSize_fast (hd : Fast d) (he : Fast e) :
    Fast (fun q => upperSize (d q) (e q)) :=
  nat_add.comp ((TMDiv.nat_div.comp ((nat_sub.comp (hd.pair (fast_const 1))).pair
    (A2TMSqrt.power (bandShift_small hd he)))).pair (fast_const 1))

end
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows Print
section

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
    Fast (fun z => pack (N z) (L z) (M z) (u z) (s z) (w z)) :=
  pair_nat (pair_nat hn hl) (pair_nat (pair_nat hm hu) (pair_nat hs hw))

theorem index_eq (N L M u s w i : ℕ) :
    index i (pack N L M u s w) = key N L M u s w (row L M u s w i) := by
  simp only [index,pack,Nat.unpair_pair]

theorem four_eq (N L M u s w : ℕ) :
    unpack (four (pack N L M u s w)) =
    (changes L M u s w).map (fun c => (key N L M u s w c,c.inverse)) := by
  simp only [four,index_eq]
  rfl

theorem index_fast (i : ℕ) : Fast (index i) := by
  have h₁ := TMPair.unpair.comp TMPair.unpair.fst
  have h₂ := TMPair.unpair.comp TMPair.unpair.snd
  have h₃ := TMPair.unpair.comp h₂.fst
  have h₄ := TMPair.unpair.comp h₂.snd
  have a := pair_nat h₁.fst h₃.fst
  have hd := delta_fast h₁.snd h₃.snd
  have b := pair_nat (nplus h₄.fst h₄.snd) (pair_nat (npow h₁.snd 2) hd)
  have hw := width_fast h₃.fst h₃.snd h₄.snd
  match i with
  | 0 => exact pair_nat a (pair_nat (pair_nat h₃.snd h₄.snd) b)
  | 1 => exact pair_nat a (pair_nat (pair_nat (nprod (fast_const 2) hd) hw) b)
  | 2 => exact pair_nat a (pair_nat (pair_nat (rows_fast h₁.snd h₃.snd h₄.fst) hw) b)
  | Nat.succ (Nat.succ (Nat.succ _)) => exact pair_nat a (pair_nat (pair_nat h₄.fst h₄.snd) b)

theorem four_fast : Fast four :=
  ((index_fast 0).pair (fast_const (inverse 0))).pair
    (((index_fast 1).pair (fast_const (inverse 1))).pair
      (((index_fast 2).pair (fast_const (inverse 2))).pair
        ((index_fast 3).pair (fast_const (inverse 3)))))

def directed (v : Σ n, Circuit n) (b : Bool) : Σ n, Circuit n :=
  ⟨v.1, if b then dagger v.2 else v.2⟩

def execute (T : ℕ → Σ n, Circuit n) (i z : ℕ) :=
  directed (T (index i z)) (inverse i)

theorem execute_printed {T : ℕ → Σ n, Circuit n} (h : Printed T) (i : ℕ) :
    Printed (execute T i) := by
  have hw := h.1.comp (index_fast i)
  have hu := SmallUniform.uniform_reindex h.2.1 (index_fast i)
  have hd := SmallUniform.uniform_reindex h.2.2 (index_fast i)
  unfold execute
  cases inverse i
  · exact ⟨hw,hu,hd⟩
  · exact ⟨hw,hd,TMAdjoint.uniform_dagger hd⟩

theorem execute_eq (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    [0,1,2,3].map (fun i => execute T i (pack N L M u s w)) =
      (changes L M u s w).map (fun c => directed (T (key N L M u s w c)) c.inverse) := by
  simp only [List.map_cons,List.map_nil,execute,index_eq]
  rfl

theorem execute_cost (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    ([0,1,2,3].map (fun i => (execute T i (pack N L M u s w)).2.length)).sum =
      ((changes L M u s w).map (cost T N L M u s w)).sum := by
  have h := congrArg (List.map (fun v : Σ n, Circuit n => v.2.length))
    (execute_eq T N L M u s w)
  rw [List.map_map,List.map_map] at h
  apply congrArg List.sum
  refine h.trans (List.map_congr_left ?_)
  intro c _
  change (directed (T (key N L M u s w c)) c.inverse).2.length = cost T N L M u s w c
  simp only [directed,cost]
  split <;> rfl

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Order
section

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
    word hd k x (left _ (M*Nat.clog 2 d) j) = k.val.testBit j.val :=
  (join_left (code k) (payload hd k x) j).trans (LabelRankBits.code_fin k j)

theorem word_letter (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d)
    (i : Fin M) (j : Fin (Nat.clog 2 d)) :
    word hd k x (right (Nat.clog 2 (M+1)) _ (Hot.rows M (Nat.clog 2 d) ⟨i,j⟩)) =
      if h : i.val < k.val then (x ⟨i,h⟩).val.testBit j.val else false := by
  have he : GridTensorCore.read (Hot.rows M (Nat.clog 2 d)) (payload hd k x) =
      fun i => code (padded hd k x i) := Equiv.apply_symm_apply _ _
  refine (join_right (code k) (payload hd k x) _).trans ?_
  refine (congrFun (congrFun he i) j).trans ?_
  refine (LabelRankBits.code_fin (padded hd k x i) j).trans ?_
  unfold padded
  split <;> simp

def wordOrder (M d : ℕ) : Fin (wordSize M d) ≃ Fin (A M d) :=
  Slot.stack (Equiv.refl _) (Slot.rowOrder (Fin d) M)

def order (M d : ℕ) : Fin (pairSize M d) ≃ Fin (A M d + A M d) :=
  Slot.stack (wordOrder M d) (wordOrder M d)

theorem wordSize_eq (M d : ℕ) : wordSize M d = A M d := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (wordOrder M d)

theorem pairSize_eq (M d : ℕ) : pairSize M d = A M d + A M d := by
  rw [pairSize,wordSize_eq]

theorem variable_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    RectOne.variableWord hd k x = code (k,padded hd k x) := by
  rw [RectOne.variableWord,RectOne.pair_code]
  split
  · rfl
  · have h : d = 1 := by omega
    subst d
    have hw : CosetCode.n M 1 = 0 := by
      change width (Fin M → Fin 1) = 0
      rw [BitCircuit.width_function,show width (Fin 1) = 0 by rfl,Nat.mul_zero]
    apply congrArg (join (code k))
    funext i
    have hi : i.val < CosetCode.n M 1 := i.isLt
    omega

theorem word_eq (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    RectOne.variableWord hd k x ∘ wordOrder M d = word hd k x := by
  rw [variable_code]
  have h := Slot.stack_pair (Equiv.refl _) (Slot.rowOrder (Fin d) M) k (padded hd k x)
  exact h.trans (congrArg (join (code k)) (Slot.row_bits (padded hd k x)))

theorem pair_eq (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) :
    join (RectOne.variableWord hd k x) (RectOne.variableWord hd k y) ∘ order M d =
      pair hd k x y := by
  have hx := word_eq hd k x
  have hy := word_eq hd k y
  rw [variable_code] at hx hy
  rw [variable_code,variable_code,← RectOne.pair_code]
  have h := Slot.stack_pair (wordOrder M d) (wordOrder M d) (k,padded hd k x) (k,padded hd k y)
  exact h.trans (congrArg₂ join hx hy)

def column (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) : Space (pairSize M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (pair hd q.1 x y)

theorem column_eq (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) :
    transport (order M d).symm (AppendPort.column hd t q) = column hd t q := by
  simp only [AppendPort.column,column,map_sum,map_smul,transport_ket,Equiv.symm_symm,pair_eq]

theorem input_eq (hd : 1 ≤ d) (q : Inputs M d w) :
    transport (order M d).symm (RectEncoder.output hd (AppendPort.label q)) = column hd 1 q :=
  column_eq hd 1 q

theorem column_restore (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) :
    transport (order M d) (column hd t q) = AppendPort.column hd t q := by
  rw [← column_eq]
  apply PiLp.ext
  intro b
  have he : (b ∘ order M d) ∘ (order M d).symm = b := by funext i; simp
  rw [transport_apply,transport_apply,he]

theorem superposition {I : Type} [Fintype I] (hd : 1 ≤ d) (t : ℝ)
    (f : I → Inputs M d w) (a : I → ℂ) :
    transport (order M d) (∑ i, a i • column hd t (f i)) =
      ∑ i, a i • AppendPort.column hd t (f i) := by
  simp only [map_sum,map_smul,column_restore]

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer Next Slot State
section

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

theorem width_eq (p K j : ℕ) : width p K j = wiresCount p K j := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (order p K j)

def code₀ (z : Controls p K × Tableaux.Word (K+K) j) : Bits (width p K j) :=
  let c := z.1
  let masks := (GridTensorCore.read (Hot.rows (K+K) 1)).symm
    (fun i => BitCircuit.code (join c.2.2.1 c.2.2.2 i))
  let letters := (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
    (fun i => BitCircuit.code (z.2 i))
  join (join (BitCircuit.code c.1) (join (BitCircuit.code c.2.1) masks)) letters

theorem order_code (z : Controls p K × Tableaux.Word (K+K) j) :
    BitCircuit.code z ∘ order p K j = code₀ z := by
  obtain ⟨c,w⟩ := z
  refine (stack_pair (controlOrder p K) (rowOrder (Fin j) (K+K)) c w).trans ?_
  exact congrArg₂ join (control_bits c) (row_bits w)

def state₀ (x : Sections p K j) : Space (width p K j) :=
  ∑ z : Controls p K × Tableaux.Word (K+K) j, x z.1 z.2 • ket (code₀ z)

def roll (f : Fin b ≃ Fin k) : Space k ≃ₗᵢ[ℂ] Space b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr f.symm (Equiv.refl Bool))

theorem roll_apply (f : Fin b ≃ Fin k) (x : Space k) (u : Bits b) :
    roll f x u = x (u ∘ f.symm) := rfl

theorem roll_ket (f : Fin b ≃ Fin k) (x : Bits k) :
    roll f (ket x) = ket (x ∘ f) :=
  EuclideanSpace.piLpCongrLeft_single (Equiv.arrowCongr f.symm (Equiv.refl Bool)) x 1

theorem state₀_eq (x : Sections p K j) :
    state₀ x = roll (order p K j) (state x) := by
  simp only [state₀,state,map_sum,map_smul,roll_ket,order_code]

theorem state₀_norm (x : Sections p K j) : ‖state₀ x‖ = ‖state x‖ := by
  rw [state₀_eq,LinearIsometryEquiv.norm_map]

theorem state₀_rounding (hD : 0 < D) (τ : Controls p K → ℝ) (x : Sections p K j)
    (ht : ∀ c, x c ≠ 0 → |τ c| ≤ 1 ∧ ElementaryFixed.quant p (τ c) = c.1) :
    ‖state₀ (pulse D digital x) - state₀ (pulse D τ x)‖ ≤ roundoff p K j D * ‖state₀ x‖ := by
  rw [state₀_norm,state₀_eq,state₀_eq,← map_sub,LinearIsometryEquiv.norm_map]
  exact rounding hD τ x ht

def view (e : Layout n b t) (f : Fin b ≃ Fin k) : Layout n k t :=
  (Equiv.sumCongr f.symm (Equiv.refl _)).trans e

theorem split_view (e : Layout n b t) (f : Fin b ≃ Fin k) (x : Space n) (z : Bits t) :
    split e x z = roll f (split (view e f) x z) := by
  apply PiLp.ext
  intro u
  rw [split_pack,roll_apply,split_pack]
  apply congrArg (fun v => x v)
  funext i
  obtain ⟨i,rfl⟩ := (view e f).surjective i
  cases i with
  | inl i =>
    rw [pack_left (view e f)]
    exact pack_left e z u (f.symm i)
  | inr i =>
    rw [pack_right (view e f)]
    exact pack_right e z u i

theorem view_recover (e : Layout n k t) (f : Fin b ≃ Fin k) :
    view (view e f.symm) f = e := by
  ext i
  cases i <;> simp [view]

theorem split_state₀ (e : Layout n (width p K j) t) (x : Space n) (z : Bits t)
    (v : Sections p K j) :
    split e x z = state₀ v ↔ split (view e (order p K j)) x z = state v := by
  rw [state₀_eq,split_view e (order p K j)]
  exact (roll (order p K j)).injective.eq_iff

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Panel Sector
section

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
      (peak M D G) (Real.exp (-(N:ℝ))) := by
  obtain ⟨B,hB,hf⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro M d D w N G R t h δ lib V hN hd hc ht hG hV
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨n,p,_,_,_,hs⟩ := hf N 10 hV.1 hN
  have hrun := shared n p hd hc ht hG hV
  obtain ⟨_,hM,hm,_,_,_,_,_,hj,hD,h₁,h₂,_⟩ := hc
  have hdone := hs hd hM hm ((Nat.cast_le.mpr hj).trans hD) h ⟨h₁,h₂⟩ hrun
  simpa only [neg_mul,one_mul] using hdone

end FourierSchur.InteractionLayerPanel

end
end

-- Small Uniform Chronology Tagged
section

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
    Accepts (n+2) (packedSize a b m) (packedWires n m b X Y i.val) :=
  join_safe ((h.2 i.val i.isLt).weaken (Nat.le_add_right _ _))
    (join_safe (fixedWord_safe n _ _) ((h.1 i.val i.isLt).weaken (Nat.le_add_right _ _)))

theorem tagWires_safe (h : ReadyRows n a b m X Y) : Available (n+2) (StableRouting.count m)
    (packedSize a b m+1) (tagWires n m a b X Y) := by
  intro i _
  rw [tagWires]
  split
  · rename_i hi
    exact join_safe (packedWires_safe h ⟨i,hi⟩) (fixedWord_safe n 0 1)
  · intro j hj
    dsimp only [bitAddr]
    split <;> omega

theorem packedWires_read (h : RecordInputs v x X Y) (hz : FixedPair v n) (i : Fin m) :
    Encodes v (packedSize a b m) (packedWires n m b X Y i.val) (packedCell (tag x i.val)) := by
  have hi : i.val < 2^bits (m+1) :=
    (i.isLt.trans (Nat.lt_succ_self _)).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [RoutingRecord.tag,dif_pos i.isLt]
  exact join_value (x i).2.isLt (h i).2
    (join_value hi (fixedWord_run hz i.val (bits (m+1))) (h i).1)

theorem tagWires_read (h : RecordInputs v x X Y) (hz : FixedPair v n) :
    Contains v (StableRouting.count m) (packedSize a b m+1) (tagWires n m a b X Y)
      (fun i => taggedNumber (padded x i)) := by
  intro i hi
  refine ⟨tagged_bounded _,?_⟩
  simp only [tagWires,padded,Primitives.pad]
  split
  · rename_i ht
    have he := join_value (packed_bounded (tag x i)) (packedWires_read h hz ⟨i,ht⟩)
      (fixedWord_run hz 0 1)
    rw [field,Nat.mul_zero,Nat.add_zero] at he
    exact he
  · intro j hj
    exact (bitAddr_run hz _).trans Nat.testBit_two_pow.symm

variable {z l u d : ℕ → ℕ} {A B : ℕ → DataBank}
theorem packedSize_fast (hu : Fast u) (hd : Fast d) (hl : Fast l) :
    Fast (fun q => packedSize (u q) (d q) (l q)) :=
  nplus hd (nplus (index_fast.comp (succ_fast.comp hl)) hu)

theorem packedWires_fast (hz : Fast z) (hl : Fast l) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => packedWires (z q) (l q) (d q) (A q) (B q)) :=
  fun {_} hi => joinAt_fast hd (hb hi)
    (joinAt_fast (index_fast.comp (succ_fast.comp hl)) (fixedWord_fast hz hi) (ha hi))

theorem tagWires_fast (hz : Fast z) (hl : Fast l) (hu : Fast u) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => tagWires (z q) (l q) (u q) (d q) (A q) (B q)) := by
  intro i hi j hj
  simp only [tagWires,ite_apply]
  have hs := packedSize_fast hu hd hl
  exact A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (joinAt_fast hs (packedWires_fast hz hl hd ha hb hi) (fixedWord_fast hz (fast_const 0)) hj)
    (bitAddr_fast hz (nat_eq.comp (hs.pair hj)))

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Print
section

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
    idlePrinter (request N M d w D a b) = idle M d := by
  simp only [idlePrinter,reqM_request,reqd_request]

theorem idle_fast : Fast (fun q => (idlePrinter q).1) := by
  have ha : Fast (fun q => Nat.clog 2 (reqM q + 1)) :=
    RowHalvingPrint.small_clog.binary.comp (nplus reqM_fast (fast_const 1))
  have hb : Fast (fun q => reqM q * Nat.clog 2 (reqd q)) :=
    nprod reqM_fast (RowHalvingPrint.small_clog.binary.comp reqd_fast)
  rw [show (fun q => (idlePrinter q).1) = _ from funext fun q => idle_width (reqM q) (reqd q)]
  exact nplus (nplus ha hb) (nplus ha hb)

theorem print_nil {n : ℕ → ℕ} (hn : Fast n) :
    Uniform parameters n (fun _ => []) := by
  have hk := SmallUniform.binary_k (w:=n) (fun _ => [])
  have he := (TMPlaceCore.fast_unsigned.comp hn).apply (u:=Prod.fst) hk
  apply (uniform_iff parameters _).mpr
  refine ⟨_,he,?_⟩
  intro t
  exact ⟨[],.nil,by rw [List.flatten_nil,List.append_nil]; rfl⟩

theorem idle_printed : Printed idlePrinter :=
  ⟨idle_fast,print_nil idle_fast,print_nil idle_fast⟩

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
      AppendPort.Change M d w hi (Real.exp (-Real.pi*z)) (B*(1+R):ℕ) ε := by
  have hb : (idle M d).1 ≤ M*N^e :=
    (idle_bound M hn hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he))
  refine ⟨idle_trace hb,Nat.zero_le _,?_⟩
  intro hi
  have ha : Acts (idle M d) M d w hi (Real.exp (-Real.pi * -((a:ℝ)/b))) (Real.exp (-(N:ℝ))) := by
    rcases h with rfl|rfl|rfl
    · exact idle_vacuum w hi _ (Real.exp_pos _).le
    · exact idle_unary M w (Real.exp_pos _) (Real.exp_pos _).le hi
    · rw [Nat.cast_zero,zero_div,neg_zero,mul_zero,Real.exp_zero]
      exact idle_zero M w hi (Real.exp_pos _).le
  exact ⟨ha,RectEncoder.weaken ha.change (Nat.cast_le.mpr (Nat.zero_le _)) le_rfl⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Reserve
section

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
    Fast (fun q => (keepSlot (f q) (V q)).1) := by
  have he : (fun q => (keepSlot (f q) (V q)).1) =
      (fun q => if f q then (V q).1 else 0) := by
    funext q
    cases f q <;> rfl
  rw [he]
  exact hf.branch hv (fast_const 0)

theorem keepSlot_uniform (hv : Printed V) (hf : Fast f) :
    Uniform parameters (fun q => (keepSlot (f q) (V q)).1)
      (fun q => (keepSlot (f q) (V q)).2) := by
  let k := fun q => if f q then q else 0
  have hk : Fast k := hf.branch fast_id (fast_const 0)
  let T := fun q => (V (k q)).2
  let E := fun q => (keepSlot (f q) (V q)).2
  obtain ⟨y,hy,hdesc⟩ := (uniform_iff parameters T).mp (uniform_reindex hv.2.1 hk)
  have hY : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id (X+Polynomial.C (V 0).2.length) ?_
    intro t
    rw [eval_add,eval_X,eval_C]
    simp only [charge,T,E,k,id,keepSlot]
    cases f t.1 <;> simp
    omega
  let z : ℕ × ℕ → Tape := fun _ => unsigned 0
  have hZ : Writes (charge parameters E) (query parameters) z :=
    (fast_unsigned.comp (fast_const 0)).apply (u:=Prod.fst) (binary_k E)
  have hu := EffectiveLibraryInteger.tuple (f:=y) (g:=z) hY hZ
  have ha := hf.apply (u:=Prod.fst) (binary_k E)
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => f t.1)
    (g:=fun t => (y t,z t)) ha hu
  have hg := fast_id (α:=Bool × Tape × Tape)
  have ho := (hg.fst.branch hg.snd.fst hg.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (f t.1,y t,z t)) hs
  apply (uniform_iff parameters E).mpr
  refine ⟨fun t => if f t.1 then y t else z t,ho,?_⟩
  intro t
  let ok := fun (v : Σ n, Circuit n) (s : Tape) =>
    ∃ ts, List.Forall₂ (Describes t.2) v.2 ts ∧ s = unsigned v.1 ++ ts.flatten
  change ok (keepSlot (f t.1) (V t.1)) (if f t.1 then y t else z t)
  by_cases h : f t.1 = true
  · have hv' : ok (V (k t.1)) (y t) := hdesc t
    rw [show k t.1 = t.1 from if_pos h] at hv'
    rw [keepSlot,if_pos h,if_pos h]
    exact hv'
  · rw [keepSlot,if_neg h,if_neg h]
    exact ⟨[],.nil,by simp [z]⟩

theorem Printed.keep (hv : Printed V) (hf : Fast f) :
    Printed (fun q => keepSlot (f q) (V q)) := by
  have hu := keepSlot_uniform hv hf
  exact ⟨keepSlot_fast hv.1 hf,hu,TMAdjoint.uniform_dagger hu⟩

end

def reserve (v : Σ n, Circuit n) (w : ℕ) : Circuit w :=
  if h : v.1 ≤ w then widen h v.2 else []

theorem reserve_eq (v : Σ n, Circuit n) {w : ℕ} (h : v.1 ≤ w) :
    reserve v w = widen h v.2 := dif_pos h

def fitsSlot (v : Σ n, Circuit n) (w : ℕ) := !decide (w < v.1)

theorem kept_le (v : Σ n, Circuit n) (w : ℕ) : (keepSlot (fitsSlot v w) v).1 ≤ w := by
  by_cases h : w < v.1
  · simp [keepSlot,fitsSlot,h]
  · simpa [keepSlot,fitsSlot,h] using le_of_not_gt h

theorem kept_reserve (v : Σ n, Circuit n) (w : ℕ) :
    widen (kept_le v w) (keepSlot (fitsSlot v w) v).2 = reserve v w := by
  suffices H : ∀ e : (keepSlot (fitsSlot v w) v).1 ≤ w,
      widen e (keepSlot (fitsSlot v w) v).2 = reserve v w from H (kept_le v w)
  by_cases h : w < v.1
  · have he : keepSlot (fitsSlot v w) v = ⟨0,[]⟩ := by simp [keepSlot,fitsSlot,h]
    rw [he,reserve,dif_neg (not_le_of_gt h)]
    intro e
    rfl
  · have he : keepSlot (fitsSlot v w) v = v := by simp [keepSlot,fitsSlot,h]
    rw [he,reserve,dif_pos (le_of_not_gt h)]
    intro e
    rfl

theorem reserve_uniform {V : ℕ → Σ n, Circuit n} {W : ℕ → ℕ} (hv : Printed V) (hw : Fast W) :
    Uniform parameters W (fun q => reserve (V q) (W q)) := by
  have hf : Fast (fun q => fitsSlot (V q) (W q)) :=
    (EffectiveLibraryBinary.nat_lt.comp (hw.pair hv.1)).not
  have hu := widen_uniform (keepSlot_uniform hv hf) hw (fun q => kept_le (V q) (W q))
  simpa only [kept_reserve] using hu

def station (V : ℕ → Σ n, Circuit n) (N D G K j : ℕ) :=
  reserve (V (printSlotKey N D K j)) (K*G)

theorem station_uniform {V : ℕ → Σ n, Circuit n} {N D G K j : ℕ → ℕ}
    (hv : Printed V) (hn : Fast N) (hD : Fast D) (hg : Fast G) (hk : Fast K) (hj : Fast j) :
    Uniform parameters (fun q => K q*G q)
      (fun q => station V (N q) (D q) (G q) (K q) (j q)) :=
  reserve_uniform (hv.slot hn hD hk hj) (nprod hk hg)

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Program
section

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
    width p K j ≤ v.1 ∧ v.1-width p K j ≤ M*G :=
  ⟨h.2.2.choose, (Nat.sub_le _ _).trans (h.1.trans (Nat.mul_le_mul_right G hk))⟩

def single (e : Layout n b t) (A : ℕ) (v : Σ n, Circuit n) : Circuit (n+A) :=
  if h : b ≤ v.1 ∧ v.1-b ≤ A then
    SmallUniform.widen (Nat.add_le_add_left h.2 n) (place (dock e h.1) v.2)
  else []

theorem single_run (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) (x : Space n) :
    run (single e A v) (clean n A x) =
    ReachPad (Nat.add_le_add_left hb.2 n)
      (run (place (dock e hb.1) v.2) (clean n (v.1-b) x)) := by
  rw [single,dif_pos hb,← ReachPad_add,← ReachPad_add,
    ← ReachPad_comp (Nat.le_add_right n (v.1-b)) (Nat.add_le_add_left hb.2 n),
    SmallUniform.widen_run]

theorem single_length (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) :
    (single e A v).length = v.2.length := by
  rw [single,dif_pos hb,SmallUniform.widen_length,place_length]

theorem single_bound (e : Layout n b t) (hb : b ≤ v.1 ∧ v.1-b ≤ A) (x y : Space n)
    (hδ : 0 ≤ δ)
    (hl : ∀ z, ‖run v.2 (ReachPad hb.1 (split e x z)) - ReachPad hb.1 (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (single e A v) (clean n A x) - clean n A y‖ ≤ δ * ‖x‖ := by
  have hp : clean n A y = ReachPad (Nat.add_le_add_left hb.2 n) (clean n (v.1-b) y) := by
    rw [← ReachPad_add,← ReachPad_add,ReachPad_comp]
  rw [single_run e hb,hp,← map_sub,LinearIsometry.norm_map]
  exact dock_bound e hb.1 x y v.2 hδ hl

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
    program V N D A (u::l) = u.code V N D A ++ program V N D A l := by
  rw [program,program,List.flatMap_cons]

theorem program_append (V : ℕ → Σ n, Circuit n) (N D A : ℕ)
    (l r : List (Job n p)) :
    program V N D A (l++r) = program V N D A l ++ program V N D A r :=
  List.flatMap_append

open GridFlagAux (turn)

def Job.shift (t : ℕ) (u : Job n p) : Job (t+n) p :=
  ⟨u.K,u.j,u.t+t,nest (turn (flat t n)) u.e⟩

theorem Job.shift_val (t : ℕ) (u : Job n p) (i : Fin (width p u.K u.j)) :
    ((u.shift t).e (.inl i)).val = t+(u.e (.inl i)).val := rfl

theorem shift_tags (t : ℕ) (l : List (Job n p)) :
    (l.map (Job.shift t)).map Job.tag = l.map Job.tag := by
  rw [List.map_map]
  rfl

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Acts Boxes
section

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
    load hd x = ∑ k, box hd x k := by
  simp only [load,Fintype.sum_sigma,box,port_code]

theorem boxes_error (c : Circuit N) (h : A M d + A M d ≤ N) (x y : Amps M d)
    (he : ∀ k, ‖run c (ReachPad h (box hd x k)) - ReachPad h (box hd y k)‖ ≤ δ) :
    ‖run c (ReachPad h (load hd x)) - ReachPad h (load hd y)‖ ≤ ((M:ℝ)+1)*δ := by
  rw [load_boxes,load_boxes,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  simp

def BoxError (v : Σ n, Circuit n) (M d w : ℕ) [Nonempty (Fin d)]
    (hd : 1 ≤ d) (l : List Query) (δ : ℝ) : Prop :=
  ∃ h : A M d + A M d ≤ v.1, ∀ (x : UnitInput M d w) (k : Fin (M+1)),
    ‖run v.2 (ReachPad h (box hd (encoded 1 (extend x.val)) k)) -
      ReachPad h (box hd (applied l (extend x.val)) k)‖ ≤ δ

theorem BoxError.acts [Nonempty (Fin d)] {l : List Query} {t : ℝ} (hd' : 2 ≤ d) (ht : 0 < t)
    (h : BoxError v M d w hd l δ)
    (he : Close (result (M:=M) (w:=w) hd l) (basis hd t) 0 ε) :
    Acts v M d w hd t (((M:ℝ)+1)*δ+ε) := by
  obtain ⟨hw,hv⟩ := h
  refine Acts.phase hd' ht hw l ?_ he
  intro x
  rw [basis,column_sum,result]
  exact boxes_error v.2 hw _ _ (hv x)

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
          Acts v M d w (by omega) (Real.exp (-Real.pi*z)) (Real.exp (-(N:ℝ))) := by
  obtain ⟨B,hB,hs⟩ := common_script (A:=(1:ℝ)+1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro N hn hb
  obtain ⟨n,p,hp,hl,hi,he⟩ := hs N (by omega) hb
  refine ⟨n,p,hp,hl,hi,?_⟩
  intro M d w _ hd hm hd' z hz v hv
  have ha := hv.acts hd (Real.exp_pos _) (he (w:=w) hd hm hd' z hz)
  apply ha.mono
  simpa only [neg_mul,one_mul] using aggregate_error hn hm hl 1

theorem billed_change {V : ℕ → Σ n, Circuit n} {lib : Library} {B R G D : ℕ}
    {H t : ℝ} {l : List ℕ} (h : Trace V lib N M d D B H v l)
    (hi : Installed V lib N M D G R δ) (hD : d ≤ D) (ha : Acts v M d w hd t ε) :
    v.2.length ≤ B*(1+R) ∧
      AppendPort.Change M d w hd t (B*(1+R):ℕ) ε := by
  have hlen := h.length (hi.2.2.1 d hd hD).prices
  exact ⟨hlen,RectEncoder.weaken ha.change (Nat.cast_le.mpr hlen) le_rfl⟩

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Acts Chain
section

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

theorem chain_width (c c' : Σ n, Circuit n) : (chain c c').1 = max c.1 c'.1 := rfl

theorem chain_length (c c' : Σ n, Circuit n) :
    (chain c c').2.length = c.2.length + c'.2.length := by
  simp only [chain,List.length_append,widen_length]

theorem chain_printed (hU : Printed U) (hV : Printed V) :
    Printed (fun i => chain (U i) (V i)) := by
  have hw := max_fast hU.1 hV.1
  have hu := widen_uniform hU.2.1 hw (fun _ => le_max_left _ _)
  have hv := widen_uniform hV.2.1 hw (fun _ => le_max_right _ _)
  have h := TMAdjoint.uniform_append hu hv
  exact ⟨hw,h,TMAdjoint.uniform_dagger h⟩

theorem chain_trace (h : Trace V lib N M d D B H c l)
    (h' : Trace V lib N M d D F H c' l') :
    Trace V lib N M d D (B+F) H (chain c c') (l++l') := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  obtain ⟨k',hk',g',hg',ks',hs',hc'⟩ := h'.receipt
  have hp := (hc.pad (le_max_left c.1 c'.1)).seq (hc'.pad (le_max_right c.1 c'.1))
  refine hp.trace (max_le (h.1.trans (Nat.le_add_right _ _))
    (h'.1.trans (Nat.le_add_left _ _))) (Nat.add_le_add hk hk') (Nat.add_le_add hg hg') ?_ ?_
  · rw [List.sum_append]
    exact Nat.add_le_add hs hs'
  · rw [squares_append]
    exact Nat.add_le_add h.2.2.2.1 h'.2.2.2.1

theorem chain_action {X : Type} {n m k : ℕ}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}
    (h : PortAction c.2 x y ε) (h' : PortAction c'.2 y z δ) :
    PortAction (chain c c').2 x z (ε+δ) :=
  (h.pad (le_max_left c.1 c'.1)).seq (h'.pad (le_max_right c.1 c'.1))

/-- The inverse deformation followed by a second deformation, preserving
both relative error bounds even on repeated, nonorthogonal summands. -/
theorem change_parameter (h : Acts c M d w hd s ε) (h' : Acts c' M d w hd t δ) :
    PortAction (chain ⟨c.1,dagger c.2⟩ c').2
      (AppendPort.column (M:=M) (v:=w) hd s) (AppendPort.column hd t) (ε+δ) :=
  chain_action (c:=⟨c.1,dagger c.2⟩) (c':=c') (port_iff.mp h).symm (port_iff.mp h')

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Installed
section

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
    0 < G := by
  have hm := (h.2.2.1 d hd hD).sites
  change 1 ≤ G
  simpa only [one_mul] using (h.single_trace Nat.one_pos hm hd le_rfl hD).2.1

theorem slot_receipt (h : Installed V lib N M D G R δ)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    let v := V (slotKey N K D j)
    v.1 ≤ K*G ∧ K ≤ K*G ∧ ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧
      Receipt V lib N M d D (max 1 ((K:ℝ)/D)*G) v.2 0 g [K] l := by
  have hs := h.2.2.2 K j hk hM hj (hd.trans hD)
  have hp := (h.single_trace hk hM hj hd hD).2.1
  obtain ⟨hv,⟨g,hg,l,hb,_,hl,hm⟩,_⟩ := hs
  refine ⟨hv,hp,g,hg,l,hl,?_,hb.extend,hm⟩
  exact single_bill (V:=V) (N:=N) (D:=D) hk hM hj hd

theorem device_call (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed (Extended lib) c g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by
  induction hc with
  | seed hs =>
    obtain ⟨j,hk,hM,hj,hd,he⟩ := hs
    have hreal := h.slot_receipt hk hM hj hd hD
    rw [← he] at hreal
    obtain ⟨_,_,g,hg,l,hl,hb⟩ := hreal
    refine ⟨g,hg,l,hl,hb.inner,fun b hm => (hb.cap b hm).trans ?_⟩
    gcongr
  | inverse _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l.reverse,by simpa [squares] using hl,hb.dagger,
      fun b ho => hm b (List.mem_reverse.mp ho)⟩
  | conjugate _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l,hl,hb.conjugate,hm⟩
  | layout e _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l,hl,hb.place e,hm⟩

/-- Compiling all occurrences in an arbitrary routed bill. No extra
ordinary gates are charged for reindexing a device or reversing its list. -/
theorem outer_receipt (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c k g ks l := by
  induction hc with
  | gates u =>
    exact ⟨u.length,Nat.le_add_right _ _,[],Nat.zero_le _,Receipt.gates u⟩
  | call hu =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := h.device_call hD hu
    exact ⟨g,by simpa using hg,l,by simpa using hl,.call hu,hb,hm⟩
  | seq _ _ ih ih' =>
    obtain ⟨g,hg,l,hl,hb⟩ := ih
    obtain ⟨g',hg',l',hl',hb'⟩ := ih'
    refine ⟨g+g',?_,l++l',?_,hb.seq hb'⟩
    · rw [List.sum_append,add_mul]; omega
    · rw [squares_append,List.sum_append,add_mul]
      exact Nat.add_le_add hl hl'

theorem outer_trace (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks)
    (hn : n ≤ B) (hg : k + ks.sum*G ≤ B) (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    (∃ l, Trace V lib N M d D B J ⟨n,c⟩ l) ∧ c.length ≤ B*(1+R) := by
  have bk := h.2.2.1 d hd hD
  have hp := h.charge_positive hd hD
  obtain ⟨g,hg',l,hl,hb⟩ := h.outer_receipt hD hc
  have hu := Nat.le_mul_of_pos_right ks.sum hp
  have ht := (hb.mono hj).trace hn (by omega) (by omega) (by omega) (by omega)
  exact ⟨⟨l,ht⟩,ht.length bk.prices⟩

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Rows Audit
section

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
    Flow (directed v b) M d w hd θ ε b := by
  cases b with
  | false => exact h
  | true =>
    obtain ⟨hp,ha⟩ := h
    refine ⟨hp,?_⟩
    intro I inst f a
    obtain ⟨he,hf,hr⟩ := ha I f a
    simp only [directed,if_true,TMAdjoint.involutive]
    exact ⟨he.symm,hr,hf⟩

def orient (b : Bool) (l : List ℕ) := if b then l.reverse else l

theorem directed_trace (h : Trace V lib N M d D B H v l) (b : Bool) :
    Trace V lib N M d D B H (directed v b) (orient b l) := by
  cases b
  · exact h
  · exact h.dagger

theorem error_four (A : ℝ) (hl : 2 ≤ L) :
    4 * tolerance A L ≤ Real.exp (-A*L) := by
  have h : 4 ≤ Real.exp L := by
    have hl' : (2:ℝ) ≤ L := by exact_mod_cast hl
    calc
      (4:ℝ) = 2*2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 :=
        mul_self_le_mul_self (by norm_num) Real.exp_one_gt_two.le
      _ ≤ Real.exp L := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  unfold tolerance
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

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
        (tolerance A L) bills) cs wires := by
  intro B H z cs wires
  obtain ⟨_,bills,hb,hq,hp,hl⟩ := hT N hn L M u s w A lib G R δ h ha hA hm hs hg hi
  have he : Bounded (4*B) H (cs.flatMap (fun c => orient c.inverse (bills c))) :=
    ⟨hq,hp⟩
  refine ⟨execute_printed ht,?_,error_four A h.scale,bills,he,he.flip,?_⟩
  · unfold wires
    rw [List.map_map]
    exact (execute_cost T N L M u s w).trans_le hl
  · let get := fun c : Change => directed (T (key N L M u s w c)) c.inverse
    have aux (xs : List Change) (hx : ∀ c ∈ xs, c ∈ cs) :
        List.Forall₂ (Entry V lib N M (s+w) B H (Real.exp (-Real.pi*deformation L u))
          (tolerance A L) bills) xs (xs.map get) := by
      induction xs with
      | nil => exact .nil
      | cons c xs ih =>
        obtain ⟨ht',ha'⟩ := hb c (hx c List.mem_cons_self)
        exact .cons ⟨directed_trace ht' c.inverse,fun hd => directed_flow (ha' hd) c.inverse⟩
          (ih (fun x hy => hx x (List.mem_cons_of_mem c hy)))
    unfold wires z
    rw [execute_eq]
    exact aux cs (fun _ hc => hc)

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Rows Dynamic
section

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
    Printed (fun z => directed (T (f z)) (b z)) := by
  let W := fun i => (T (f i)).1
  let C := fun i => (T (f i)).2
  let D := fun i => dagger (C i)
  let E := fun i => if b i then D i else C i
  have hx : charge parameters E = charge parameters C := by
    funext t
    unfold charge E
    split
    · rw [show D t.1 = dagger (C t.1) from rfl,dagger_cost]
    · rfl
  have hy : charge parameters E = charge parameters D := by
    rw [hx]
    funext t
    rw [charge,charge,show D t.1 = dagger (C t.1) from rfl,dagger_cost]
  obtain ⟨x,hx',h₁⟩ := (uniform_iff parameters C).mp (uniform_reindex h.2.1 hf)
  obtain ⟨y,hy',h₂⟩ := (uniform_iff parameters D).mp (uniform_reindex h.2.2 hf)
  rw [← hx] at hx'
  rw [← hy] at hy'
  have hu := EffectiveLibraryInteger.tuple (f:=y) (g:=x) hy' hx'
  have ha := hb.apply (u:=Prod.fst) (binary_k E)
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => b t.1)
    (g:=fun t => (y t,x t)) ha hu
  have hr := fast_id (α:=Bool × Tape × Tape)
  have ho := (hr.fst.branch hr.snd.fst hr.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (b t.1,y t,x t)) hs
  have he : Uniform parameters W E := by
    apply (uniform_iff parameters E).mpr
    refine ⟨fun t => if b t.1 then y t else x t,ho,?_⟩
    intro t
    unfold describes E
    dsimp only
    split
    · exact h₂ t
    · exact h₁ t
  exact ⟨h.1.comp hf,he,TMAdjoint.uniform_dagger he⟩

def choose (z : ℕ) : ℕ × Bool :=
  let q := four z.unpair.1
  if z.unpair.2 = 0 then q.1
  else if z.unpair.2 = 1 then q.2.1
  else if z.unpair.2 = 2 then q.2.2.1 else q.2.2.2

theorem choose_aux {α : Type} [Data α] {q : ℕ → α × α × α × α} {i : ℕ → ℕ}
    (h : Fast q) (hi : Fast i) :
    Fast (fun z => if i z = 0 then (q z).1 else if i z = 1 then (q z).2.1
      else if i z = 2 then (q z).2.2.1 else (q z).2.2.2) := by
  have a := A2TM.choose (p:=fun z => i z = 2) (nat_eq.comp (hi.pair (fast_const 2)))
    h.snd.snd.fst h.snd.snd.snd
  have b := A2TM.choose (p:=fun z => i z = 1) (nat_eq.comp (hi.pair (fast_const 1)))
    h.snd.fst a
  exact A2TM.choose (p:=fun z => i z = 0) (nat_eq.comp (hi.pair (fast_const 0))) h.fst b

theorem choose_fast : Fast choose :=
  choose_aux (α:=ℕ × Bool) (q:=fun z => four z.unpair.1) (i:=fun z => z.unpair.2)
    (four_fast.comp TMPair.unpair.fst) TMPair.unpair.snd

def dynamic (T : ℕ → Σ n, Circuit n) (z : ℕ) :=
  directed (T (choose z).1) (choose z).2

theorem dynamic_printed (h : Printed T) : Printed (dynamic T) :=
  printed_signed h choose_fast.fst choose_fast.snd

theorem dynamic_eq (T : ℕ → Σ n, Circuit n) (z i : ℕ) :
    dynamic T (Nat.pair z i) = execute T i z := by
  match i with
  | 0 => simp only [dynamic,choose,Nat.unpair_pair]; rfl
  | 1 => simp only [dynamic,choose,Nat.unpair_pair]; rfl
  | 2 => simp only [dynamic,choose,Nat.unpair_pair]; rfl
  | Nat.succ (Nat.succ (Nat.succ j)) =>
    simp only [dynamic,choose,Nat.unpair_pair,if_neg (by omega : j+3 ≠ 0),
      if_neg (by omega : j+3 ≠ 1),if_neg (by omega : j+3 ≠ 2)]
    rfl

theorem dynamic_list (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :
    [0,1,2,3].map (fun i => dynamic T (Nat.pair (pack N L M u s w) i)) =
    (RowRecursionPrice.changes L M u s w).map
      (fun c => directed (T (key N L M u s w c)) c.inverse) := by
  simp only [dynamic_eq]
  exact execute_eq T N L M u s w

end FourierSchur.InteractionLayerNext.Rows

end
end

-- Interaction Layer Next Order Acts
section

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

theorem length (h : pairSize M d ≤ P) (c : Circuit P) : (circuit h c).length = c.length :=
  relabel_length _ _

theorem error_eq (h : pairSize M d ≤ P) (hy : A M d + A M d ≤ P) (c : Circuit P)
    (x y : Space (pairSize M d)) :
    ‖run (circuit h c) (ReachPad hy (transport (order M d) x)) -
      ReachPad hy (transport (order M d) y)‖ = ‖run c (ReachPad h x) - ReachPad h y‖ :=
  defect_norm (order M d) (P-pairSize M d) (Nat.add_sub_of_le h)
    (by rw [← pairSize_eq M d,Nat.add_sub_of_le h]) h hy c x y

theorem acts_iff (h : pairSize M d ≤ P) (c : Circuit P) :
    Acts ⟨P,circuit h c⟩ M d w hd t ε ↔
      PortAction c (column (M:=M) (w:=w) hd 1) (column hd t) ε := by
  rw [port_iff]
  have hy : A M d + A M d ≤ P := (pairSize_eq M d).symm.trans_le h
  have eq {I : Type} [Fintype I] (f : I → Inputs M d w) (a : I → ℂ) :
      let X := fun s => ∑ i, a i • AppendPort.column hd s (f i)
      let Y := fun s => ∑ i, a i • column hd s (f i)
      (‖X 1‖ = ‖X t‖ ∧
        ‖run (circuit h c) (ReachPad hy (X 1)) - ReachPad hy (X t)‖ ≤ ε*‖X 1‖) ↔
      (‖Y 1‖ = ‖Y t‖ ∧ ‖run c (ReachPad h (Y 1)) - ReachPad h (Y t)‖ ≤ ε*‖Y 1‖) := by
    dsimp only
    rw [← superposition hd 1 f a,← superposition hd t f a,error_eq h hy,
      LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨_,_,hc⟩
    exact ⟨h,h,fun I inst f a => (eq f a).mp (hc I f a)⟩
  · rintro ⟨_,_,hc⟩
    exact ⟨hy,hy,fun I inst f a => (eq f a).mpr (hc I f a)⟩

def layout (σ : Equiv.Perm (Fin P)) : Layout P P 0 := (Equiv.sumEmpty _ _).trans σ

theorem placed (σ : Equiv.Perm (Fin P)) (c : Circuit P) :
    place (layout σ) c = relabel σ c := by
  unfold place relabel
  refine List.map_congr_left ?_
  intro g _
  have e : nest (layout σ) g.wires = g.wires.trans σ := by
    apply Equiv.ext
    intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change nest (layout σ) g.wires (.inr (Fin.castAdd 0 i)) = _
      have hi : finSumFinEquiv.symm (Fin.castAdd 0 i) = (.inl i : Fin g.inactive ⊕ Fin 0) :=
        finSumFinEquiv.symm_apply_apply (.inl i)
      simp only [nest,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,hi]
      rfl
  unfold placeGate onGate
  rw [e]
  rfl

theorem bill {lib : Library} {g : ℕ} {l : List ℕ} {c : Circuit P}
    (h : pairSize M d ≤ P) (hc : Billed (Extended lib) c g l) :
    Billed (Extended lib) (circuit h c) g l := by
  rw [circuit,← placed]
  exact hc.place _

theorem trace {V : ℕ → Σ n, Circuit n} {lib : Library} {N D B : ℕ} {H : ℝ}
    {c : Circuit P} {l : List ℕ} (h : pairSize M d ≤ P)
    (hc : Trace V lib N M d D B H ⟨P,c⟩ l) :
    Trace V lib N M d D B H ⟨P,circuit h c⟩ l := by
  obtain ⟨hw,⟨k,hk,ks,hs,ho⟩,⟨g,hg,hi,_⟩,hb,hl⟩ := hc
  exact ⟨hw,⟨k,hk,ks,hs,bill h ho⟩,⟨g,hg,bill h hi,(bill h hi).dagger⟩,hb,hl⟩

end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Stable
section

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
    Live n (stableCost m a b) (stableRows n m a b X Y) :=
  concat_safe (firstPair_safe _) (sort_safe (tagWires_safe h))

theorem stable_before (h : ReadyRows n a b m X Y) :
    Available (n+stableCost m a b) m (packedSize a b m+1) (stableBank n m a b X Y) := by
  rw [stableCost,← Nat.add_assoc]
  intro i hi
  exact sort_before (tagWires_safe h) _ (hi.trans_le (Primitives.width_clog m))

theorem unpack_genuine {A : ℕ → ℕ} (i : Fin m)
    (h : Encodes v (packedSize a b m+1) A (taggedNumber (a:=a) (b:=b) (m:=m) ↑(RoutingRecord.tag x i.val))) :
    Encodes v b A (x i).2.val ∧ Encodes v (bits (m+1)) (beyond b A) i.val ∧
      Encodes v a (beyond (bits (m+1)) (beyond b A)) (x i).1.val := by
  have hh : Encodes v (packedSize a b m) A (packedCell (RoutingRecord.tag x i.val)) :=
    fun j hj => h j (Nat.lt_succ_of_lt hj)
  rw [RoutingRecord.tag,dif_pos i.isLt] at hh
  have hr : Encodes v (b+(bits (m+1)+a)) A
      (field b (field (bits (m+1)) (x i).1.val i.val) (x i).2.val) := hh
  obtain ⟨hv,ht⟩ := split_value (x i).2.isLt hr
  have hi : i.val < 2^bits (m+1) :=
    (i.isLt.trans (Nat.lt_succ_self _)).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact ⟨hv,split_value hi ht⟩

theorem stable_action (hx : RecordInputs v x X Y) (h : Runs n (stableCost m a b)
    (stableRows n m a b X Y) v) (σ : Equiv.Perm (Fin m)) (hs : SortedBy x σ) :
    StableValues v x σ (stableBank n m a b X Y) := by
  obtain ⟨hz,he⟩ := concat_run h
  have hr := sort_action (tagWires_read hx (firstPair_run hz)) he
  rw [CapacityPayload.map_run _ _ tagged_order] at hr
  intro i
  have hl := (hr i.val (i.isLt.trans_le (Primitives.width_clog m))).2
  have ht : (network m).run (padded x) i.val = ↑(RoutingRecord.tag x (σ i).val) := hs i
  dsimp only at hl
  rw [ht] at hl
  exact unpack_genuine (σ i) hl

theorem stable_output (hx : RecordInputs v x X Y) (h : Runs n (stableCost m a b)
    (stableRows n m a b X Y) v) :
    ∃ σ, SortedBy x σ ∧ StableValues v x σ (stableBank n m a b X Y) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by
  obtain ⟨σ,hs,ho,hf⟩ := SortedJoin.stable_all x
  exact ⟨σ,hs,stable_action hx h σ hs,ho,hf⟩

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Voucher Price
section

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

theorem degree_ge (t : ℕ) : 3 ≤ degree t ∧ t ≤ degree t := by
  unfold degree rank
  omega

theorem price (hN : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (M t : ℕ) :
    A M d + A M d + M*N^rank 1 10 (4*t+51) + 4*(M*N^rank 1 10 (4*t+51)) ≤
      M*N^degree t := by
  let r := rank 1 10 (4*t+51)
  have hv : A M d + A M d ≤ M*N^3 := idle_bound M hN hd
  have hr : 3 ≤ r := by unfold r rank; omega
  have ha : A M d + A M d ≤ M*N^r :=
    hv.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hr))
  have hh : 6 ≤ N^2 := (by decide : 6 ≤ 4^2).trans (Nat.pow_le_pow_left hN _)
  rw [degree,pow_add N (rank 1 10 (4*t+51)) 2,← mul_assoc M (N^rank 1 10 (4*t+51))]
  unfold r at ha
  exact le_trans (by omega) (Nat.mul_le_mul_left (M*N^rank 1 10 (4*t+51)) hh)

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Acts Switch
section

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
    Uniform parameters (fun q => (pick f U V q).1) (fun q => (pick f U V q).2) := by
  let E := fun q => (pick f U V q).2
  let C := fun q => (keepSlot (f q) (U q)).2
  let D := fun q => (keepSlot (!(f q)) (V q)).2
  obtain ⟨y,hy,ey⟩ := (uniform_iff parameters C).mp (keepSlot_uniform hu hf)
  obtain ⟨z,hz,ez⟩ := (uniform_iff parameters D).mp (keepSlot_uniform hv hf.not)
  have hy' : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id X ?_
    intro t
    simp only [eval_X,charge,E,C,id,pick,keepSlot]
    cases f t.1 <;> simp
  have hz' : Writes (charge parameters E) (query parameters) z := by
    refine hz.reindex id X ?_
    intro t
    simp only [eval_X,charge,E,D,id,pick,keepSlot]
    cases f t.1 <;> simp
  have ht := EffectiveLibraryInteger.tuple (f:=y) (g:=z) hy' hz'
  have ha := hf.apply (u:=Prod.fst) (binary_k E)
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => f t.1)
    (g:=fun t => (y t,z t)) ha ht
  have hg := fast_id (α:=Bool × Tape × Tape)
  have ho := (hg.fst.branch hg.snd.fst hg.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (f t.1,y t,z t)) hs
  apply (uniform_iff parameters E).mpr
  refine ⟨fun t => if f t.1 then y t else z t,ho,?_⟩
  intro t
  let ok := fun (v : Σ n, Circuit n) (s : Tape) =>
    ∃ ts, List.Forall₂ (Describes t.2) v.2 ts ∧ s = unsigned v.1 ++ ts.flatten
  change ok (pick f U V t.1) (if f t.1 then y t else z t)
  by_cases e : f t.1 = true
  · have h : ok (keepSlot (f t.1) (U t.1)) (y t) := ey t
    rw [keepSlot,if_pos e] at h
    rw [pick,if_pos e,if_pos e]
    exact h
  · have h : ok (keepSlot (!(f t.1)) (V t.1)) (z t) := ez t
    rw [keepSlot,if_pos (by simp [e])] at h
    rw [pick,if_neg e,if_neg e]
    exact h

theorem pick_printed (hf : Fast f) (hu : Printed U) (hv : Printed V) :
    Printed (pick f U V) := by
  have h := pick_uniform hf hu hv
  refine ⟨?_,h,TMAdjoint.uniform_dagger h⟩
  have e : (fun q => (pick f U V q).1) = (fun q => if f q then (U q).1 else (V q).1) := by
    funext q
    unfold pick
    cases f q <;> rfl
  rw [e]
  exact hf.branch hu.1 hv.1

end FourierSchur.InteractionLayerNext

end
end
