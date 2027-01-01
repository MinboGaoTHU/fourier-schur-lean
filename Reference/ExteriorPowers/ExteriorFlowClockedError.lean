import Reference.CollectiveSwaps.WideStamp
import Reference.CollectiveSwaps.WideCeiling
import Reference.PulseCircuits.PaddedClock
import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.PulseCircuits.RegisterLoadingPatch
import Reference.PulseCircuits.RegisterLoadingFrontTM

-- Exterior Flow Clocked Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From a physically loaded bank on clean ancillary bits to the exterior
evolution for any digit and either outer parity.  The accuracy needed from
the local gate list is only on the joint retained subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit Bits Space Layout)
open Control (flat)
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open PaddedPhysical (countPower blockHamiltonian SetZero)
open HaarDynamics (chosen_count)
open OriginalAlphabet.PulseAddress (total accuracy accuracy_large)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseGrid (quality evolutionReady)
open NandCompiler (ket zeros)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {A C R B a G : ℝ} {dual : Bool} {x p b m h e k l K g r : ℕ}

theorem load_encoded (Q : Circuit e) (D : Haar.Design (g*r)) (tags : Fin D.n → Bits h)
    (t s : Bits e) (ht : Model.run Q (ket t) = ket s)
    (f : W k l g r → Space b) (ψ : States k l g r) :
    let E := flat (e+(2*p+4)+b+m) h
    Model.run (Timer.loadAt (2*p+4) b m h Q)
      (encoded (p:=p) (m:=m) dual D E tags t f ψ) = encoded (p:=p) (m:=m) dual D E tags s f ψ := by sorry

variable [NeZero g] [NeZero r]

theorem clocked_error
    (hg : g = Moments.groupCount K (bits (L x) countPower (d x)))
    (hr : r = Moments.groupSize K (bits (L x) countPower (d x)))
    (hL : evolutionReady a (accuracy B a) (L x)) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hd : 1 ≤ d x) (hd' : (d x:ℝ) ≤ Real.exp (a*L x)) (hG : 128*(a+1) ≤ G)
    (D : Haar.Design (g*r))
    (hD : D.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))))
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (tags : Fin D.n → Bits h) (htags : Function.Injective tags)
    (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {Q : Circuit (width A C R B a dual x)} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s)
    (hq : Model.run Q (ket (zeros _)) = ket (Timer.tape (ticks B a x) s))
    (hp : ticks B a x+1 ≤ p)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : ℕ → Circuit (2*p+4+b+m))
    {P : W k l g r → Prop}
    (hP : ∀ (v : States k l g r) (y u : ℝ) (i : ℕ), i < total (L x) → ∀ z q,
      let y' := prefixState (chosen_count hg) dual (L x) y u (ready dual D v) i z
      P (y' - discard k l r (chosen_count hg) dual (L x) q y'))
    (hu : ∀ i < total (L x), ∀ (v : ℝ), |v| ≤ 1 → PulseCompact.clock (ticks B a x) v = v →
      let q := OriginalAlphabet.PulseAddress.choice (L x) i
      let loc := fun z => Timer.rack m (BitCircuit.code (ElementaryFixed.quant p (v/2))) (f z)
      let ε := Real.exp (-(quality ((accuracy B a+1)+1) a countPower+1)*L x)
      ∀ z, P z → discard k l r (chosen_count hg) dual (L x) q z = 0 →
        ‖Model.run (U i) (loc z) -
          loc (phase (generator k l g r dual (choice q)) (-(signed q (v/2))) z)‖ ≤ ε * ‖z‖)
    (ψ : States k l g r) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let E := flat (width A C R B a dual x + (2*p+4) + b + m) h
    let J := encoded (p:=p) (m:=m) dual D E tags (zeros _) f
    let S := clocked (B:=B) j u Q p b m h U
    let y := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) (angle j u) ψ
    ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
    ‖Model.run (Model.dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assemble the printed preparer, left and right phases, routing
circuit, actual binary pulse, and both inverse routes. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open EffectiveLibraryBits EffectiveLibraryBinary
open SmallUniform (nplus)
open RegisterBus (itemPhase itemPhase_printed itemPhase_trace)
open CircuitPrinter (Family requestAt itemDepth itemKey itemDepth_fast requestAt_fast
  cap cap_bound boundedAt lift_bound
  retainAt retainAt_fast retain frame frame_printed bandAt_itemKey requestAt_itemKey)
variable {V A B : Family} {lib : Library} {N M d w D a b i j r c k t G : ℕ} {δ : ℝ}
    {n : ℕ → ℕ}

def itemPulse (V : Family) (t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  let q := requestAt z
  pair V t (reqN q) (reqD q) (reqM q-1+1) (reqd q) (itemDepth z) (n z)

theorem itemPulse_printed (hv : Printed V) (t : ℕ) (hn : Fast n) : Printed (itemPulse V t n) := by sorry

theorem itemPulse_trace (hi : Pool V lib N M D G δ) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c k
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^(t+6))
      (cap M D N (t+6)) (itemPulse V t n z) l := by sorry

theorem retainAt_bound (hi : Pool V lib N M D G δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    retainAt n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^(t+2) := by sorry

def unit (V A B : Family) (t : ℕ) (n : ℕ → ℕ) :=
  let F := CircuitPrinter.frame B (itemPulse V (t+2) (retainAt n))
  CircuitPrinter.frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem unit_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (t : ℕ) (hn : Fast n) : Printed (unit V A B t n) := by sorry

theorem unit_trace (hi : Pool V lib N M D G δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k,
      let z := itemKey (request N M d w D a b) i j r c k
      n z ≤ M*N^t ∧ boundedAt A z (M*N^t) ∧ boundedAt B z (M*N^t)) :
    ItemTrace V (unit V A B t n) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial logical price for the entire mounted stream. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family bandSize ticks phaseCeiling visitCount_bound degree tariff rank
  coreFee fee_bound size_eq lift_bound rank_ge cap cap_bound)
open InteractionLayerLedger.Comb (band_price)

variable {s e a N M d w D x y B r G R t : ℕ} {V A U : Family} {lib : Library} {δ : ℝ}

theorem core_bound (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    coreFee N M d s (M*N^s) ≤ M*N^tariff s := by sorry

theorem mounted_bound (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N)
    (ha : Trace V lib (extra V N M D) N M d D (M*N^s) (cap M D N s) (A (request N M d w D x y)) [])
    (hu : ItemTrace V U lib N M d w D x y s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^CircuitPrinter.rank s) (cap M D N (CircuitPrinter.rank s))
      (mounted V A U s (request N M d w D x y)) l := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match the gate printer's literal item index with its two
possible physical behaviours. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (width)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus (Fired itemPhase changed)
open RegisterBus.Clock (header)
open scoped Classical

variable {N M d w D m t G R : ℕ} {V : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X} {en : ℕ → Bool}

theorem itemPulse_eq (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    itemPulse V t n z = pair V t N D M d (depth M d k) (n z) := by sorry

theorem turn_device (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt width) z)
      (turnTarget N g.val e.val l.val side en τ hd α x)
      (turnTarget N g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

theorem cut_device (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (hk : l.val % Nat.clog 2 d ≤ Nat.clog 2 d)
    {rs : InteractionLayerLink.Strips M d} (ha : Panel.Assigned rs en l.val)
    (hb : ∀ k, InteractionLayerLink.Branch D w p (rs k)
      (if en k.val.val then -τ else 0) (x k) (y k)) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt width) z)
      (cutPacked N l.val en τ hd hk rs α (changed rs p true x))
      (cutPacked N l.val en τ hd hk rs α (changed rs p true y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute each normalized branch in the larger workspace, preserving
the cumulative error asserted for the compact input. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family phaseCeiling stream visitCount stream_normalized point point_zero
  point_last step issue visit_tolerance)
open InteractionLayerLength (UnitInput)
open scoped Classical
variable {V U : Family} {N M d w D a b s : ℕ} [Nonempty (Fin d)]

def Visits (V U : Family) (N M d w D a b s : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let h := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (CircuitPrinter.issue (body V U s) q r) (point N hd h x r) (point N hd h x (r+1))
      (Real.exp (-5*N))

theorem core_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s*(extra V N M D+1)+1)
    (hv : Visits V U N M d w D a b s (by omega)) :
    PortAction (core V U s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

theorem mounted_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s*(extra V N M D+1)+1)
    (hv : Visits V U N M d w D a b s (by omega)) :
    PortAction (mounted V Order.adapter U s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same printed word-order circuit handles all three idle
conditions and active powers. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family phaseCeiling cap rank rank_min OrderedAction)
open scoped Classical

def printedLayer (V U : Family) (s : ℕ) := machine V Order.adapter U s

theorem printedLayer_printed {V U : Family} (hv : Printed V) (hu : Printed U) (s : ℕ) :
    Printed (printedLayer V U s) := by sorry

def OrderedBill (V T : Family) (N M d w D a b e : ℕ) (lib : Library) :=
  let v := T (request N M d w D a b)
  ∃ l, Trace V lib (extra V N M D) N M d D (M*N^e) (cap M D N e) v l

variable {V U : Family} {lib : Library} {N M d w D a b s G : ℕ} {δ : ℝ}

theorem ordered_idle (hi : Pool V lib N M D G δ)
    (h : M = 0 ∨ d = 1 ∨ a = 0) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (s : ℕ) :
    OrderedBill V (printedLayer V U s) N M d w D a b (CircuitPrinter.rank s) lib ∧
      OrderedAction (printedLayer V U s) N M d w D a b := by sorry

theorem ordered_live [Nonempty (Fin d)] (hi : Pool V lib N M D G δ)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s) (hM : 0 < M) (hd : 2 ≤ d) (ha : 0 < a)
    (hm : (M:ℝ) ≤ Real.exp N) (hdD : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hu : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hv : Visits V U N M d w D a b s (by omega)) :
    OrderedBill V (printedLayer V U s) N M d w D a b (CircuitPrinter.rank s) lib ∧
      OrderedAction (printedLayer V U s) N M d w D a b := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Current
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The public preparation is fixed independently of every exchange.
Its workspace carries the active-key, capacity and chronology inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt lift_bound cap)
open CircuitPrinter.Prepare (ready ready_budget)
open RegisterBus.Schedule (width width_fast)
variable {V B : Family} {lib : Library} {N M d D w a b t G R : ℕ} {δ : ℝ}
  {u : ℕ → ℝ}

def current (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  unit V (ready u) B t width

theorem current_print {V B : Family} (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good CircuitPrinter.funded u ∧ Printed (current V B u t) := by sorry

theorem current_trace (hi : Pool V lib N M D G δ)
    (ht : 10 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hb : ∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) :
    ItemTrace V (current V B u t) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Visits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual, unrounded width in the chronological execution. The exponent
used in the trajectory lemma is a local upper bound and is never printed. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family size_eq bandSize cap placeKey)
open InteractionLayerGeneral (Firing progress Unsigned execute_track iterations packed packed_relative
  row_bound slotError total_error slab_run)
open InteractionLayerLedger (err)
open scoped Classical
variable {N M d w D a b s G : ℕ} {lib : Library} {V U : Family} {δ : ℝ}

theorem visits_of_firing [Nonempty (Fin d)] (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : 2 ≤ d) (hj : d ≤ D)
    (hD : (D:ℝ) ≤ Real.exp N) (hs : 4 ≤ s)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10)
    (hb : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hf : Firing U N M d w D a b δ (by omega)) :
    Visits V U N M d w D a b s (by omega) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary timing source, the actual wide-slot circuit and its
two generated directions all use the same word positions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt funded rank phaseCeiling)
open MainPhysical (inModel interpret interpret_size interpret_request inModel_acts)
open InteractionLayerGeneral (Signal actual_clock)
open scoped Classical

variable {V T B : Family} {N M d w D a b s G K t : ℕ} {lib : Library} {δ : ℝ}

theorem interpreted_trace {P B : ℕ} {H : ℝ} {v : Σ n, Circuit n} {l : List ℕ}
    (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,inModel M d v⟩ l := by sorry

def Load (V B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ → 0 < a → ∀ hd : 2 ≤ d,
    (∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) ∧
    ∀ u, RegisterBus.Schedule.Good funded u →
      Signal (current V B u t) u N M d w D a b δ (by omega)

theorem compiled (ht : 10 ≤ t) {u : ℕ → ℝ} (hu : RegisterBus.Schedule.Good funded u)
    (hl : Load V B t K) :
    Layer V (interpret (printedLayer V (current V B u t) (t+17))) t
      (max (max K (Slot.bits 1)) phaseCeiling) (CircuitPrinter.rank (t+17)) := by sorry

theorem installed (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧
    let T := printedLayer V (current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := CircuitPrinter.rank (t+17)
    Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧ Layer V (interpret T) t J e ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Recursive Compiler Market Exact Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expose the printed gate list before the interpretation used by the abstract transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt funded rank phaseCeiling)
open MainPhysical (inModel interpret interpret_size interpret_request inModel_acts)
open InteractionLayerGeneral (Signal actual_clock)
open scoped Classical

variable {V T B : Family} {N M d w D a b s G K t : ℕ} {lib : Library} {δ : ℝ}

def Raw (V T : Family) (t K e : ℕ) :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    let v := T (request N M d w D a b)
    (∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    MainPhysical.PhysicalAction v M d w (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem raw_compiled (ht : 10 ≤ t) {u : ℕ → ℝ} (hu : RegisterBus.Schedule.Good funded u)
    (hl : Load V B t K) :
    Raw V (printedLayer V (current V B u t) (t+17)) t
      (max (max K (Slot.bits 1)) phaseCeiling) (CircuitPrinter.rank (t+17)) := by sorry

theorem raw_installed (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧
    let T := printedLayer V (current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := CircuitPrinter.rank (t+17)
    Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧ Raw V T t J e ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Bus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the two bus halves using the same physical pulse whose
width and ordinary-gate accounting were checked separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (width active rowClock prec)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open scoped Classical

variable {N M d w D t G R K a b : ℕ} {V A B : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X}

theorem unit_action {n m l z : ℕ} {ε : ℝ} {V B : Family} {w : ℕ → ℕ} {t : ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (RegisterBus.itemPhase w true z).2 u i 0)
    (h₂ : PortAction (RegisterBus.itemPhase w false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : PortAction (itemPulse V (t+2) (retainAt w) z).2 a b ε) :
    PortAction (unit V A B t w z).2 x y ε := by sorry

theorem whole {n m l z : ℕ} {W : ℕ → ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (itemPhase W true z).2 u i 0)
    (h₂ : PortAction (itemPhase W false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (itemPulse V (t+2) (retainAt W) z) a b δ) :
    Pointwise (unit V A B t W z) x y δ := by sorry

theorem current_action (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : Turns B N M d w D a b (by omega)) (hc : Splits B N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (current V B u t) u N M d w D a b δ (by omega) := by sorry

theorem connected (h : Loader B t K) : Load V B t K := by sorry

end FourierSchur.MainSwap.Wide

end
end
