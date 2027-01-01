import Reference.AlphabetCircuits.GridRequestTM
import Reference.Recursion.RecursionNodeBatch
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.CollectiveSwaps.RatioLarge
import Reference.Interactions.NextPrintGrid
import Reference.RowOperations.RowRecursionPathRead
import Reference.Interactions.NextTracePlan
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.AlphabetCircuits.ScheduleTM
import Reference.Interactions.LedgerChosen
import Reference.AlphabetCircuits.BankOuter
import Reference.PulseGeneration.Trace
import Reference.PulseGeneration.EdgePhysical

-- Main Swap Wide Ceiling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A monotone binary upper bound for all slot widths up to an address.
A maximum over an exponentially large table is never evaluated by the
printer. An ordinary polynomial bounds the number of output bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
open scoped Classical
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM Polynomial
open InteractionLayerNext (printSlotKey printSlotKey_fast reqN reqD reqM
  reqN_fast reqD_fast reqM_fast)

theorem poly_small {m : ℕ → ℕ} (h : Small m) (p : Polynomial ℕ) :
    Small (fun i => p.eval (m i)) := by sorry

theorem poly_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by sorry

theorem width_ceiling {f : ℕ → ℕ} (h : Fast f) :
    ∃ W : ℕ → ℕ, Fast W ∧ ∀ i j, i ≤ j → f i ≤ W j := by sorry

theorem pair_mono {i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    Nat.pair i j ≤ Nat.pair k l := by sorry

def extra (V : ℕ → Σ n, Circuit n) (N M D : ℕ) :=
  if h : Fast (fun i => (V i).1) then
    (width_ceiling h).choose (printSlotKey N D M D)
  else
    (Finset.range (M+1)).sup fun u =>
      (Finset.range (D+1)).sup fun j => (V (printSlotKey N D u j)).1

theorem extra_ge {K j M D : ℕ} (V : ℕ → Σ n, Circuit n) (N : ℕ)
    (hK : K ≤ M) (hj : j ≤ D) :
    (V (printSlotKey N D K j)).1 ≤ extra V N M D := by sorry

theorem extra_fast {V : ℕ → Σ n, Circuit n} (h : Fast (fun i => (V i).1)) :
    Fast (fun i => extra V (reqN i) (reqM i) (reqD i)) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Rack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each job uses the installed gate list with its own workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job)
open InteractionLayerPrice (peak)
open InteractionLayerVoucher (cap book)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {n N M d D G P : ℕ} {δ : ℝ} {X : Type} {x y : X → Space n}

/-- Acts and wiring use a separate workspace multiplier, but price
and square sums always use the smaller logical budget. -/
structure Rack (V : ℕ → Σ n, Circuit n) (lib : Library) (P N M D G : ℕ) (δ : ℝ) : Prop where
  threshold : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N
  positive : 0 < G
  bits : slotBits N ≤ G
  nonneg : 0 ≤ δ
  tolerance : δ ≤ Real.exp (-QueryPulseThreshold.callExponent ((1:ℝ)+4+6) 1 10 * N)
  slots : ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (printSlotKey N D K j)) lib (slotBits N) K j D (G*(P+1)) δ
  price : ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    let v := V (printSlotKey N D K j)
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed lib v.2 g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G

theorem job (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d)
    (hs : u.acts D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) x y (u.K*G) (u.K*G) (InteractionLayerVoucher.cap M G)
      (δ + roundoff (slotBits N) M d D) := by sorry

theorem schedule (h : Rack V lib P N M D G δ)
    (hD : d ≤ D) {q : List (ℕ × ℕ)} (hq : Suitable M d q)
    (hs : Schedule (slotBits N) D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) x y (work q*G) (work q*G) (InteractionLayerVoucher.cap M G)
      (q.length * (δ + roundoff (slotBits N) M d D)) := by sorry

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical QueryCapacity InteractionLayerShare
open InteractionLayerNext (Installed slotBits)
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (peak)
open InteractionLayerVoucher (book cap)
open QuerySegmentsBank (Bank reach_norm)
variable {V : ℕ → Σ n, Circuit n} {n m N D M d G P g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem path (h : Path (slotBits N) D M d X u v g W ε) (hV : Rack V lib P N M D G δ)
    (_hd : 0 < d) (hD : d ≤ D)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) (collect a u) (collect a v) (g + W*G) (W*G) (InteractionLayerVoucher.cap M G)
      (ε + W*(δ + roundoff (slotBits N) M d D)) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Shared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared bus price uses the logical-bit budget, separately
from the swap workspace. The same holds after all phase queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainSwap.Wide
open InteractionLayerVoucher (cap book)
open Model (Circuit)
open InteractionLayerLedger (digits cycles err evolveAll priceBound wide_price wide_precision)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

open InteractionLayerNext (Installed)
open InteractionLayerNext.BandTree (BandRoute align table_depth)
variable {M d D N G P t g w : ℕ} {h δ : ℝ} {lib : Library} {X : Type}
    {V : ℕ → Σ n, Circuit n} [Nonempty (Fin d)]

theorem forward (hd : 2 ≤ d)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hV : Rack V lib P N M D G δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : BandRoute M d w D N 10 g (1+4) (by omega) X) :
    Forward P (InteractionLayerVoucher.book V N M d D G) M d w N 10 D (priceBound M N 10 t (1+4))
      (priceBound M N 10 t (1+4)) (cap M G) (Real.exp (-(1+4)*N)) (by omega) X := by sorry

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open RowHalvingPaid (rank tag_price)
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open InteractionLayerShare (collect live initial finalAmp weight backward)
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open InteractionLayerLedger (priceBound)
open QueryPulseThreshold (threshold pulseDegree)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open SmallCycleControl (bits registers)
open RectRegisters (A)
variable {M d w L r t D G : ℕ} {a h : ℝ} {lib : Library}

open RowHalvingScale (vec)
open CutWidthProjection (Inputs)
open AppendPort (column)
def Sector (P : ℕ) (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (Q F : ℕ) (H δ : ℝ) : Prop :=
  Paid P lib (fun a : RectShift.UnitVec (Inputs M d v) => vec (column hd 1) a.val)
    (fun a => vec (column hd t) a.val) Q F H δ

theorem shared_finish (ha : 0 ≤ a) : ∃ B : ℝ, 0 < B ∧
    ∀ L r : ℕ, threshold (a+4+6) 1 r ≤ L → B ≤ L →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
    ∀ {M d w D G t P : ℕ} {lib : Library} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
      1 ≤ M → (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L → ∀ h ∈ Set.Icc (-1:ℝ) 0,
      Paid P lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega : 1 ≤ d) initial))
        (collect weight (live (by omega : 1 ≤ d) (finalAmp ((program n p (-1)).map (scale (-h))))))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        (peak M D G) ((program n p (-1)).length * Real.exp (-(a+4)*L)) →
      Sector P lib M d w (by omega) (Real.exp (-Real.pi*h))
        (M*L^RowHalvingPaid.rank a r t) (M*L^RowHalvingPaid.rank a r t) (peak M D G) (Real.exp (-a*L)) := by sorry

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerVoucher (cap book)
open InteractionLayerPanel (common_installed control_price)
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerLedger (priceBound)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (collect live weight initial finalAmp)
open QueryPulseThreshold (callBits)
open InteractionLayerPrice (peak)
open PhaseLogRetained (scale)
open PhaseLogResult (program)

variable {M d D w N G P t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Rack V lib P N M D G δ) :
    Paid P (InteractionLayerVoucher.book V N M d D G) (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (cap M G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by sorry

open RowHalvingPaid (rank)

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w N G P t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ N → ∀ hd : 2 ≤ d, RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ →
    2 ≤ t → G ≤ N^t → Rack V lib P N M D G δ →
    Sector P (InteractionLayerVoucher.book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*N^RowHalvingPaid.rank 1 10 (4*t+51)) (M*N^RowHalvingPaid.rank 1 10 (4*t+51))
      (peak M M (M*G)) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The device width is bounded before the substitution. Only real
ordinary gates, the sum of squared dimensions and the largest label
enter the two prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical Control OriginalAlphabet InteractionLayerNext
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j P G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

def Trace (V : ℕ → Σ n, Circuit n) (lib : Library) (P N M d D B : ℕ) (H : ℝ)
    (v : Σ n, Circuit n) (l : List ℕ) :=
  v.1 ≤ B*(P+1) ∧
  (∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧ Billed (Extended (slotLibrary V N M d D)) v.2 g ks) ∧
  (∃ g ≤ B, Billed (Extended lib) v.2 g l ∧ Billed (Extended lib) (dagger v.2) g l.reverse) ∧
  squares l ≤ B ∧ ∀ b ∈ l, (b:ℝ) ≤ H

theorem Trace.narrow {v : Σ n, Circuit n} (P : ℕ)
    (h : InteractionLayerNext.Trace V lib N M d D B H v l) : Trace V lib P N M d D B H v l := by sorry

theorem Trace.mono {v : Σ n, Circuit n} (h : Trace V lib P N M d D B H v l)
    (hf : B ≤ F) (hj : H ≤ J) : Trace V lib P N M d D F J v l := by sorry

namespace Rack
theorem device_call (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed (Extended lib) c g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by sorry

/-- Compiling all occurrences in an arbitrary routed bill. No extra
ordinary gates are charged for reindexing a device or reversing its list. -/
theorem outer_receipt (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c k g ks l := by sorry

theorem trace (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks)
    (hn : n ≤ B*(P+1)) (hg : k + ks.sum*G ≤ B) (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    ∃ l, Trace V lib P N M d D B J ⟨n,c⟩ l := by sorry

end Rack

open RectRegisters (A)
open InteractionLayerVoucher (book pay)

theorem close {w : ℕ} {h ε : ℝ} (hV : Rack V lib P N M D G δ) (hd : 2 ≤ d)
    (hj : d ≤ D) (ht : 0 < h)
    (hs : Sector P (InteractionLayerVoucher.book V N M d D G) M d w (by omega) h B F H ε) :
    ∃ v : Σ n, Circuit n, ∃ l,
      Trace V lib P N M d D (A M d+A M d+B+4*F) (max 1 ((M:ℝ)/D)*G) v l ∧
      Acts v M d w (by omega) h ε := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary generator for the literal sequence of timer calls.
Each selected row may be reused for every subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model Model.Generation Control EffectiveLibraryBits
open SmallEraseTM (parameters uniform_flat)
open SmallUniform (uniform_range indexed)
open SmallAmplifyTM (copies copies_succ uniform_copies)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PaddedPhysical (countPower smallPower)
variable {b m h τ p L : ℕ}

def wires (n τ p b m : ℕ) := n*(τ+2)+(2*p+4)+b+m

def cycle {n : ℕ} (τ p b m h : ℕ) (j : ℕ → Fin n) (U : ℕ → Circuit (2*p+4+b+m)) :=
  instanceList (flat (wires n τ p b m) h) (fun i => Timer.row τ (j i)) U

def circuit {n : ℕ} (A a : ℝ) (L τ p b m h : ℕ) (j : ℕ → Fin n)
    (U : ℕ → Circuit (2*p+4+b+m)) :=
  segment A a L (flat (wires n τ p b m) h) (fun i => Timer.row τ (j i)) U

theorem cycle_lower {n : ℕ} (τ p b m h : ℕ) (j : ℕ → Fin n)
    (U : ℕ → Circuit (2*p+4+b+m)) (i : ℕ) :
    i ≤ (gates (cycle τ p b m h j U) i).length := by sorry

theorem batch_copies {w : ℕ} (V : ℕ → Circuit w) (t r : ℕ) :
    batch V t r = copies (gates V t) r := by sorry

theorem period_fast (A a : ℝ) : Fast (period A a) := by sorry

theorem period_lower (A a : ℝ) (hL : 0 < L) : 1 ≤ period A a L := by sorry

variable {X T P B F H N : ℕ → ℕ}

theorem circuit_print (A a : ℝ) (hX : Fast X) (hx : ∀ z, 0 < X z)
    (ht : Fast T) (hp : Fast P) (hb : Fast B) (hf : Fast F) (hh : Fast H)
    (hn : Fast N) (J : ∀ z, ℕ → Fin (N z))
    (hJ : Fast (fun z : ℕ => (J z.unpair.1 z.unpair.2).val))
    {U : ∀ z, ℕ → Circuit (2*P z+4+B z+F z)}
    (hu : Uniform parameters _ (indexed U)) :
    let W := fun z => wires (N z) (T z) (P z) (B z) (F z) + H z
    let S := fun z => circuit A a (X z) (T z) (P z) (B z) (F z) (H z) (J z) (U z)
    Fast W ∧ Uniform parameters W S ∧ Uniform parameters W (fun z => dagger (S z)) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common layer over the seven request fields, using actual slot
widths. The gate and square-sum exponent does not include this width. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (base digits)
open InteractionLayerVoucher (degree degree_ge price reprice)
open scoped Classical

abbrev Pool (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G : ℕ) (δ : ℝ) :=
  Rack V lib (extra V N M D) N M D G δ

def ExistsAt (V : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    ∃ v : Σ n, Circuit n, ∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l ∧
      ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

def Portable (V : ℕ → Σ n, Circuit n) (e N M d w D a b : ℕ)
    (v : Σ n, Circuit n) : Prop :=
  v.1 ≤ M*N^e * (extra V N M D + 1) ∧
  (∃ k ≤ M*N^e, ∃ ks : List ℕ, ks.sum ≤ M*N^e ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ)))

def select (V : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  if h : ∃ v, Portable V e (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q) v
  then Classical.choose h else ⟨0,[]⟩

variable {V : ℕ → Σ n, Circuit n} {N₀ N M d w D a b e t k G : ℕ}

theorem select_spec (h : ∃ v, Portable V e N M d w D a b v) :
    Portable V e N M d w D a b (select V e (request N M d w D a b)) := by sorry

def Layer (V T : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    let v := T (request N M d w D a b)
    (∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem select_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    Layer V (select V e) t N₀ (e+t+1) := by sorry

theorem points (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ExistsAt V t N₀ (degree t) := by sorry

theorem layer (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀ e : ℕ, ∃ T, Layer V T t N₀ e := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each printed address identifies its exact Lie label and unrounded
time. The index sequence is independent of the input word, retained
clock string, and target sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open HaarTail (firstChoice)
open PulseGrid (traceLabels traceTimes)

def prefixState (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) (i : ℕ) :=
  Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg dual)
    ((PaddedPhysical.schedule L dual y).take i) u x

theorem prefix_zero (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) :
    prefixState hg dual L y u x 0 = x := by sorry

theorem prefix_full (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) :
    prefixState hg dual L y u x (OriginalAlphabet.PulseAddress.total L) =
      Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg dual)
        (PaddedPhysical.schedule L dual y) u x := by sorry

theorem prefix_next (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) (i : ℕ) (hi : i < OriginalAlphabet.PulseAddress.total L) :
    prefixState hg dual L y u x (i+1) =
      (grid k l r n hg dual).P (OriginalAlphabet.PulseAddress.choice L i) (traceTimes L dual y u i)
        (prefixState hg dual L y u x i) := by sorry

theorem half_time (L : ℕ) (dual : Bool) (y s : ℝ) (i : ℕ) :
    traceTimes L dual y (s/2) i = traceTimes L dual y s i / 2 := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the binary ceiling, with exactly the same slot occurrences
in the widened circuit. This step introduces no ordinary gates. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open InteractionLayerNext SmallUniform
open InteractionLayerVoucher (fit fit_exact)

variable {V T : ℕ → Σ n, Circuit n}

theorem Trace.pad {lib : Library} {P N M d D B : ℕ} {H : ℝ}
    {v : Σ n, Circuit n} {l : List ℕ} (h : Trace V lib P N M d D B H v l)
    {F : ℕ} (hf : v.1 ≤ F) (hw : F ≤ B*(P+1)) :
    Trace V lib P N M d D B H ⟨F,widen hf v.2⟩ l := by sorry

def room (V : ℕ → Σ n, Circuit n) (e q : ℕ) :=
  reqM q * reqN q ^ e * (extra V (reqN q) (reqM q) (reqD q)+1)

def fixed (V T : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  ⟨room V e q,fit (T q) (room V e q)⟩

theorem room_fast (hv : Fast (fun i => (V i).1)) (e : ℕ) : Fast (room V e) := by sorry

theorem fixed_exact (V T : ℕ → Σ n, Circuit n) {e N M d w D a b : ℕ}
    (h : (T (request N M d w D a b)).1 ≤ M*N^e*(extra V N M D+1)) :
    let q := request N M d w D a b
    fixed V T e q = ⟨M*N^e*(extra V N M D+1),widen h (T q).2⟩ ∧ (fixed V T e q).2.length = (T q).2.length := by sorry

theorem fixed_layer {t N₀ e : ℕ} (ht : Layer V T t N₀ e) :
    Layer V (fixed V T e) t N₀ e := by sorry

theorem binary_width (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
      (Fast (fun q => (V q).1) → Fast (fun q => (T q).1)) ∧ (∀ q, (T q).1 = room V e q) ∧ Layer V T t N₀ e := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the physically prepared signed-digit bank.  The address consists
of digit, contraction index, and pulse index, in that order. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model EffectiveLibraryBits EffectiveLibraryBinary
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.PulseAddress (total fast_total accuracy clock_eq)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open PulseGrid (quality clockDepth traceTimes)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def select (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : ℕ) :
    Fin (cells A C R a dual x) :=
  ⟨min (h.val * stride R a dual x + (u.val * total (L x) + i))
    (cells A C R a dual x - 1),by have := cells_pos A C R a dual x; omega⟩

theorem select_active (h : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (i : ℕ) (hi : i < total (L x)) : select h u i = address h u ⟨i,hi⟩ := by sorry

theorem select_fast {X : ℕ → ℕ} (hx : Fast X)
    {H : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hh : Fast (fun z => (H z).val)) (hu : Fast (fun z => (U z).val)) :
    Fast (fun z : ℕ => (select (H z.unpair.1) (U z.unpair.1) z.unpair.2).val) := by sorry

theorem at_select {s : Fin (cells A C R a dual x) → ℝ} (hs : Reads A C R B a dual x s)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : ℕ) (hi : i < total (L x)) :
    let τ := ticks B a x
    let y := angle h u
    let v := s (select h u i)
    let σ := PaddedTime.scale y (repetitions (L x) (accuracy B a+1) a)
    let t := clockDepth a (quality ((accuracy B a+1)+1) a countPower) (L x) countPower
    |v| ≤ 1 ∧ clock τ v = v ∧ tape τ s ∘ row τ (select h u i) =
      BitCircuit.code (clockWord τ v) ∧
      |v-traceTimes (L x) dual y σ i| ≤ ((2:ℝ)^t)⁻¹ := by sorry

theorem loaded_gate (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ z, Circuit (width A C R B a dual z),
    Generation.Uniform SmallEraseTM.parameters _ Q ∧
    Generation.Uniform SmallEraseTM.parameters _ (fun z => dagger (Q z)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ d z →
      (Q z).length + (dagger (Q z)).length ≤ 4*price A C R B a dual z ∧
      ∃ s, Reads A C R B a dual z s ∧
      Model.run (Q z) (ket (zeros (width A C R B a dual z))) = ket (tape (ticks B a z) s) ∧
      Model.run (dagger (Q z)) (ket (tape (ticks B a z) s)) =
        ket (zeros (width A C R B a dual z)) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Clocked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printed evolution using a prepared bank, with its actual clock cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.PulseAddress (accuracy slope total)
open OriginalAlphabet.PulseAddress.Bank.All
variable {A C R B a : ℝ} {dual : Bool} {x p b m h : ℕ}

/-- A digit and an outer pulse share the same physically generated bank.
The body is addressed in chronological order and runs for the entire period. -/
def clocked (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x)) (p b m h : ℕ)
    (U : ℕ → Circuit (2*p+4+b+m)) :=
  Timer.withBank Q (2*p+4) b m h
    (circuit (accuracy B a) a (L x) (ticks B a x) p b m h (Timer.select j u) U)

theorem clocked_cost (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x)) (p b m h : ℕ)
    (U : ℕ → Circuit (2*p+4+b+m)) :
    (clocked (B:=B) j u Q p b m h U).length =
      (circuit (accuracy B a) a (L x) (ticks B a x) p b m h (Timer.select j u) U).length +
      (Q.length + (dagger Q).length) := by sorry

variable {X P Y M H : ℕ → ℕ}

theorem clocked_print {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q)
    (hx : Fast X) (hp : Fast P) (hy : Fast Y) (hm : Fast M) (hh : Fast H)
    {J : ∀ z, Fin (digits A C (X z))} {V : ∀ z, Fin (outer R a dual (X z))}
    (hj : Fast (fun z => (J z).val)) (hv : Fast (fun z => (V z).val))
    {U : ∀ z, ℕ → Circuit (2*P z+4+Y z+M z)}
    (hu : Uniform parameters _ (indexed U)) :
    let W := fun z => width A C R B a dual (X z) + (2*P z+4) + Y z + M z + H z
    let S := fun z => clocked (B:=B) (J z) (V z) (Q (X z)) (P z) (Y z) (M z) (H z) (U z)
    Fast W ∧ Uniform parameters W S ∧ Uniform parameters W (fun z => dagger (S z)) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Dual Selected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same physical call retains its trace on the exact input padding. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

open DigitalPulse.Edge.Guard (Trace)
variable {k m : ℕ}

theorem route_trace (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    {F : Circuit (s+e+u)} {T : Circuit m} (h : Trace T F k) :
    Trace T (route s d a e n bankSide wordSide hu hn F) k := by sorry

theorem full_read (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :
    full n z x y scratch f g ∘ pins s d a e n B H hu hn =
      join (join z (side B f g)) (PulseSlot.padInput hu (side H x y)) := by sorry

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Flow Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions of the chronological circuit, including all calls in
the body, timer copy, restoration, and every subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Model Control
open DigitalPulse.Edge.Guard (Trace primitive inverted unmarked)
open PaddedPhysical (countPower smallPower)
variable {b n m M h e τ p i q w j c K L : ℕ} {A a : ℝ}

theorem Timer.fire_trace {F : Circuit w} (f : Fin (τ+2) → Fin e)
    {U : Circuit (2*p+4+b+m)} (hu : Trace F U j) :
    Trace F (Timer.fire b m p f U) j := by sorry

namespace Program

variable {s : ℕ}

theorem gates_trace (V : ℕ → Circuit m) (t : ℕ) (U : Circuit s)
    (hV : ∀ i < t, Trace U (V i) j) : Trace U (gates V t) (t*j) := by sorry

theorem batch_trace (V : ℕ → Circuit m) (t h : ℕ) (U : Circuit s)
    (hV : ∀ i < t, Trace U (V i) j) : Trace U (batch V t h) (h*t*j) := by sorry

def roundsExponent (A a : ℝ) :=
  countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower+1

def pulses (A a : ℝ) (L : ℕ) := period A a L * OriginalAlphabet.PulseAddress.total L

theorem pulses_bound (A a : ℝ) (hL : 240 ≤ L) : pulses A a L ≤ L^roundsExponent A a := by sorry

variable (A a : ℝ) (L : ℕ) (layout : Layout M (e+(2*p+4)+b+m) h)
  (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m))

theorem segment_trace {F : Circuit w}
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace F (U i) j) :
    Trace F (segment A a L layout address U) (pulses A a L * j) := by sorry

theorem segment_length (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q) :
    (segment A a L layout address U).length ≤ pulses A a L * (q+2*(2*p+4)) := by sorry

theorem segment_invoice (F : Circuit w) (hL : 240 ≤ L)
    (ht : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace F (U i) j)
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q+j*F.length)
    (hcost : q+2*(2*p+4) ≤ K*L^c) (harea : j*n^2 ≤ K*L^c) :
    let S := segment A a L layout address U
    let J := pulses A a L*j
    let B := K*L^(roundsExponent A a+c)
    Trace F S J ∧ Trace (dagger F) (dagger S) J ∧ J*n^2 ≤ B ∧
      ∃ fee ≤ B, S.length = fee+J*F.length ∧ (dagger S).length = fee+J*(dagger F).length := by sorry

end Program
end FourierSchur.ExteriorFlow

end
end
