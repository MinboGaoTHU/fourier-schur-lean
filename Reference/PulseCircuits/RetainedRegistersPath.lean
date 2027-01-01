import Reference.PulseCircuits.RegisterBusProgram
import Reference.Interactions.NextTracePlan
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.CircuitPrimitives.ElementarySeries
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Gaussian.StatePreparation
import Reference.Interactions.NextPrintGrid
import Reference.TensorPowers.ControlledTransform
import Reference.Gaussian.Sign
import Reference.Hecke.InitialState
import Reference.RowOperations.RowHalvingPaidAssembly

-- Retained Registers Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One schedule for the entire quantum clock register. The gate bill
and error carry a factor equal to the number of wires, never the size
of the set of clock values or the number of branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open QueryPhysical (Library)
open InteractionLayerShare (Positive FullFamily)
open InteractionLayerLedger (Guard Path)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (Bus Column tick_norm)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap)
variable {n a M k d m w D p G R g L t : ℕ} {X J : Type} [Fintype J]
  {δ : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

theorem intact (ht : Function.Injective τ) (hd : 2 ≤ d)
    {u v : FullFamily M d (X × J)} (b : X × J → ℂ)
    (hv : ∀ k z, ‖v k z‖ = ‖u k z‖)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    ∀ z, ‖bus τ (by omega : 1 ≤ d) b v z‖ ≤ 1 := by sorry

def DColumn (τ : J → Bits a) (D w m : ℕ) (u v : FullFamily M d (X × J)) :=
  ∀ k, ScaledTick τ D w m (u k) (v k)

theorem split_column (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w (m+a) M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : DColumn τ D w m u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (a*(22*fee M d g G)) (a*(work M d * G)) (cap M G)
      (a * loss (slotBits p) D M d δ) := by sorry

omit [Fintype J] in
theorem dnorm {u v : FullFamily M d (X × J)} (h : DColumn τ D w m u v) :
    ∀ k z, ‖v k z‖ = ‖u k z‖ := by sorry

theorem replay (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w (m+a) M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : Path (DColumn τ D w m) n u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (n*(a*(22*fee M d g G))) (n*(a*(work M d * G))) (cap M G)
      (n * (a * loss (slotBits p) D M d δ)) := by sorry

theorem live_clock (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D) (hw : w ≤ D)
    {T : ℝ} {r : ℕ} (hL : QueryPulseThreshold.threshold T 1 r ≤ L) (ht' : 2 ≤ t)
    (hm' : (M : ℝ) ≤ Real.exp L) (hd' : (d : ℝ) ≤ Real.exp L)
    (hp : slotBits p ≤ L^t) (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)}
    (h : ∀ k, Path (ScaledTick τ D w m) n (u k) (v k)) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (n*(a*(22*fee M d (M * L^(4*t+44)) G))) (n*(a*(work M d * G))) (cap M G)
      (n * (a * loss (slotBits p) D M d δ)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No branch or clock-value factor in the total endpoint error. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open InteractionLayerShare (Positive FullFamily collect collect_mass collect_dist stacked fullBox_norm fullBox_dist)
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
variable {n a M d : ℕ} {X J : Type} [Fintype J]
  {ε H : ℝ} {lib : Library} {τ : J → Bits a}

theorem nearby {x y : X → Space n} (h : ∀ i, ‖x i-y i‖ ≤ ε) :
    Paid lib x y 0 0 H ε := by sorry

theorem relative (ht : Function.Injective τ) (hd : 2 ≤ d)
    {u v z : FullFamily M d (X × J)} (b : X × J → ℂ)
    (he : 0 ≤ ε) (h : ∀ k i, ‖z k i-v k i‖ ≤ ε * ‖u k i‖)
    (hn : ∀ x, ‖bus τ (by omega : 1 ≤ d) b u x‖ ≤ 1) :
    Paid lib (bus τ (by omega : 1 ≤ d) b z) (bus τ (by omega : 1 ≤ d) b v) 0 0 H ε := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Entire phase-repair chronology with a single retained clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open InteractionLayerPrice (Paid)
open InteractionLayerLedger (reflect)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
variable {X J : Type} [Fintype J] {M d a w D L r B F : ℕ} {H δ h : ℝ} {lib : Library}
    {τ : J → Bits a} [Nonempty (Fin d)]

def Allowed (f : J → ℝ) (w : ℕ) (l : List Query) (x : FullFamily M d (X × J)) :=
  ∀ k : Positive M, QuerySegmentsFlags.Ready f (family k.val.val d) (QueryNarrow.domain w) l
    (fun i j => x k (i,j))

def result (f : J → ℝ) (l : List Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => op k.val.val d (PhaseLogCalls.run (family k.val.val d)
    (l.map (scale (-(f z.2))))) (x k z)

theorem script (ht : Function.Injective τ) (hd : 2 ≤ d) (s : J → ℝ)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hvalid : ∀ j, -1 ≤ h*s j ∧ h*s j ≤ 0 ∧ D * |h*s j| ≤ (L:ℝ)^r)
    (hc : ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
      ∀ (u : FullFamily M d (X × J)) (b : X × J → ℂ),
      (∀ k i, QueryNarrow.Supported w (u k i)) →
      (∀ i, ‖bus τ (by omega : 1 ≤ d) b u i‖ ≤ 1) →
      Paid lib (bus τ (by omega : 1 ≤ d) b u)
        (bus τ (by omega) b (fun k z =>
          op k.val.val d (family k.val.val d (t*s z.2)) (u k z))) B F H δ)
    (l : List Query) (hl : Inside (-1) l) (x : FullFamily M d (X × J)) (b : X × J → ℂ)
    (hr : Allowed (fun j => h*s j) w l x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b x i‖ ≤ 1) :
    Paid lib (bus τ (by omega : 1 ≤ d) b x)
      (bus τ (by omega) b (result (fun j => h*s j) l x))
      (l.length*B) (l.length*F) H (l.length*δ) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Common all-length, all-parameter execution of a connection table.
Both ordinary gates and slot billing use the number of clock wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model
open QueryPhysical (Library)
open InteractionLayerShare (Positive FullFamily)
open InteractionLayerLedger (Guard Path)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap)
variable {n a M k d m w D p G R g L t c : ℕ} {X J : Type} [Fintype J]
  {δ ε : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

def Line (τ : J → Bits a) (D w m n : ℕ) (ε : ℝ)
    (u v : FullFamily M d (X × J)) :=
  ∀ k, ClockRow τ D w m n ε (u k) (v k)

theorem table (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D) (hw : w ≤ D)
    {T : ℝ} {r : ℕ} (hL : QueryPulseThreshold.threshold T 1 r ≤ L) (ht' : 2 ≤ t)
    (hm' : (M : ℝ) ≤ Real.exp L) (hd' : (d : ℝ) ≤ Real.exp L)
    (hp : slotBits p ≤ L^t) (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (he : 0 ≤ ε)
    (h : ∀ k, Path (ClockRow τ D w m n ε) c (u k) (v k)) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (c*(n*(a*(22*fee M d (M * L^(4*t+44)) G))))
      (c*(n*(a*(work M d * G)))) (cap M G)
      (c * (n * (a * loss (slotBits p) D M d δ) + ε)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 6.1. Keep the arguments to the installed pulse slots linear in
the public length parameter even when the polynomial time degree changes.
The two clocks serve different purposes. The analytic clock pays for
the input size and accuracy. The device clock pays for the degree of
the formula and the slot rounding error. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerNext (slotBits)
open QueryPhysical (roundoff)

abbrev target := ((1:ℝ)+4+6)

def dilation (A C : ℝ) := ⌈max A C⌉₊ + 1
def multiplier (r : ℕ) := callBits 1 target 1 r + ⌈callExponent target 1 r⌉₊ + 1
def factor (A C : ℝ) (r : ℕ) := multiplier r * dilation A C
def analytic (A C : ℝ) (L : ℕ) := dilation A C * L
def device (A C : ℝ) (r L : ℕ) := factor A C r * L

variable {L N M D d r t G : ℕ} {A C δ : ℝ}

theorem clock (A C : ℝ) (r L : ℕ) :
    L ≤ analytic A C L ∧ A*L ≤ analytic A C L ∧ C*L ≤ analytic A C L ∧
      device A C r L = multiplier r * analytic A C L ∧
      analytic A C L ≤ device A C r L := by sorry

theorem callBits_mul (L r : ℕ) : callBits L target 1 r = callBits 1 target 1 r * L := by sorry

theorem slotBits_linear (A C : ℝ) (r L : ℕ) :
    slotBits (device A C r L) = (slotBits 1 * factor A C r) * L := by sorry

theorem enough (hn : multiplier r * L ≤ N)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10 * N)) :
    callBits L target 1 r ≤ slotBits N ∧
    δ ≤ Real.exp (-callExponent target 1 r * L) := by sorry

theorem rounded {p q : ℕ} (hp : p ≤ q) (M d D : ℕ) :
    roundoff q M d D ≤ roundoff p M d D := by sorry

theorem exponent (ht : multiplier r ≤ L) (hg : G ≤ (multiplier r * L)^t) :
    G ≤ L^(2*t) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous removal of the transport phases. The endpoint is the
actual Wref tableau transform on each positive-length word space. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model PrefixCoordinates InteractionLayerShare
open QuerySegmentsTargets (Coeff data data_apply op_data)
open PhaseLogCoherent (Wref)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (act)
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open scoped Matrix Classical
variable {J X : Type} [Fintype J] {a M d w L n p : ℕ}
    {τ : J → Bits a} {A H : ℝ} {lib : Library}

abbrev Coeffs (X J : Type) (M d : ℕ) :=
  ∀ k : Positive M, X → Coeff J k.val.val d

def basis (f : J → ℝ) (x : Coeffs X J M d) : FullFamily M d (X × J) :=
  fun k z => data f (x k z.1) z.2

def Narrow (w : ℕ) (x : Coeffs X J M d) : Prop :=
  ∀ (k : Positive M) (i : X) (j : J) (u : HeckeEncoding.Labels k.val.val d), w < Tableaux.width u.1.val → x k i j u = 0

omit [Fintype J] in
theorem amplitude {k : ℕ} (x : Coeff J k d) (f : J → ℝ) (j : J) :
    ‖data f x j‖ ^ 2 = ∑ a, ‖x j a‖ ^ 2 := by sorry

theorem mass (ht : Function.Injective τ) (hd : 2 ≤ d)
    (b : X × J → ℂ) (x : Coeffs X J M d)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1) (i : X) :
    ∑ k, ∑ j, ∑ u, ‖x k i j u‖ ^ 2 ≤ 1 := by sorry

variable [Nonempty (Fin d)]

theorem corrected (ht : Function.Injective τ) (hd : 2 ≤ d)
    (f : J → ℝ)
    (hs : ∀ j, program n p (f j) = (program n p (-1)).map (scale (-(f j))))
    (b : X × J → ℂ) (x : Coeffs X J M d)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1)
    (he : ∀ (k : Positive M) (i : X), (∑ j, ∑ u, ‖(act k.val.val d n p (f j) *ᵥ
      (Wref k.val.val d 0 *ᵥ x k i j) - Wref k.val.val d (f j) *ᵥ x k i j) u‖^2) ≤
        Real.exp (-A*L)^2 * ∑ j, ∑ u, ‖x k i j u‖^2) :
    Paid lib (bus τ (by omega : 1 ≤ d) b (result f (program n p (-1)) (basis (fun _ => 0) x)))
      (bus τ (by omega : 1 ≤ d) b (basis f x)) 0 0 H (Real.exp (-A*L)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equation (6.1) on the actual occurrence history, including adjoints,
conjugation and placements. An admissible seed contains the requested
printer output and its digital pulse specification. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (callExponent)

def coefficient (A C : ℝ) (r : ℕ) := callExponent target 1 10 * factor A C r

theorem coefficient_pos (A C : ℝ) (r : ℕ) : 0 < coefficient A C r := by sorry

theorem fixed_rate (A C : ℝ) (r L : ℕ) :
    Real.exp (-callExponent target 1 10 * device A C r L) =
      Real.exp (-coefficient A C r * L) := by sorry

def Legal (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ) (δ : ℝ) : Library :=
  fun n K c => ∃ j, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧
    (K:ℝ)/D ≤ (M:ℝ)/d ∧ (⟨n,c⟩ : Σ m, Circuit m) = V (slotKey N K D j) ∧
    Slot (V (slotKey N K D j)) lib (slotBits N) K j D G δ

def Calls (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G B : ℕ)
    (δ : ℝ) (v : Σ n, Circuit n) : Prop :=
  ∃ k ≤ B, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ B ∧ ks.reverse.sum ≤ B ∧
    Billed (Extended (Legal V lib N M d D G δ)) v.2 k ks ∧
    Billed (Extended (Legal V lib N M d D G δ)) (dagger v.2) k ks.reverse ∧
    ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d

variable {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
  {N M d D G R K n k B : ℕ} {δ H : ℝ} {c : Circuit n} {l ks : List ℕ}

theorem legal_call (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    Extended (Legal V lib N M d D G δ) n K c ∧
    0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

theorem legal_bill (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    Billed (Extended (Legal V lib N M d D G δ)) c k ks ∧ ks.length ≤ ks.sum ∧
    ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

theorem eq61 (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (tr : Trace V lib N M d D B H v l) :
    Calls V lib N M d D G B δ v := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! General time degree for the physical bus. The common address schedule,
with all lengths present simultaneously, is built at the actual larger
slot width. No device rate is charged as an ordinary gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model (Circuit)
open QueryPhysical
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (align table_depth)
open InteractionLayerVoucher (book path cap)
open InteractionLayerPanel (common control_price)
open InteractionLayerLedger (Forward priceBound cycles err evolveAll wide_price wide_precision)
open InteractionLayerLedger.Comb (band_price)
open RowHalvingPaid (rank shared_finish)
open QueryPulseThreshold (threshold)
open InteractionLayerPrice (peak)
open PhaseLogResult (program)

variable {M d w D L N r G R t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem forward [Nonempty (Fin d)] {X : Type} (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hV : Installed V lib N M D G R δ) :
    Forward (book V N M d D G) M d w L r D
      (priceBound M L r (4*t+51) (1+4)) (priceBound M L r (4*t+51) (1+4))
      (cap M G) (Real.exp (-((1:ℝ)+4)*L)) (by omega) X := by sorry

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w L N r G R t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ L → threshold target 1 r ≤ L → multiplier r * L ≤ N →
    ∀ hd : 2 ≤ d, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    w ≤ D → d ≤ D → (D:ℝ) ≤ Real.exp L →
    (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
    2 ≤ t → G ≤ L^t → Installed V lib N M D G R δ →
    RowHalvingScale.Sector (book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*L^rank 1 r (4*t+51)) (M*L^rank 1 r (4*t+51))
      (peak M M (M*G)) (Real.exp (-(L:ℝ))) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the ordered list of real capacities under each one-wire
control, including its exact controlled action and adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerVoucher (book recover sqrt_cost)
open InteractionLayerGeneral (Legal legal_call)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R n k b : ℕ} {δ : ℝ} {c : Circuit n} {l : List ℕ}

theorem base_charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (book V N M d D G) n b c) :
    ∃ K, Extended (Legal V lib N M d D G δ) n K c ∧ b = Nat.sqrt (K*G) ∧
      0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

theorem control_charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (Guard (book V N M d D G)) n b c) :
    ∃ K, Extended (Guard (Legal V lib N M d D G δ)) n K c ∧ b = Nat.sqrt (K*G) ∧
      0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

theorem charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (Guard (book V N M d D G))) c k l) :
    ∃ ks, Billed (Extended (Guard (Legal V lib N M d D G δ))) c k ks ∧
      ks.sum * G ≤ 4 * squares l ∧ ks.length ≤ ks.sum ∧
      ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single circuit for all lengths at the prescribed real deformation.
The output of the installed device is not reselected when extracting
the forward and adjoint subspace estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open InteractionLayerVoucher (book close)
open RowHalvingPaid (rank)
open QueryPulseThreshold (threshold base digits)
open RectRegisters (A)

def stageDegree (r t : ℕ) := rank 1 r (4*t+51) + 2
def power (r t : ℕ) := 2 * stageDegree r (2*t)

theorem stage_ge (r t : ℕ) : 3 ≤ stageDegree r t ∧ t ≤ stageDegree r t := by sorry

theorem price {L d : ℕ} (hL : 4 ≤ L) (hd : Nat.clog 2 d ≤ L^2) (M r t : ℕ) :
    A M d + A M d + M*L^rank 1 r (4*t+51) + 4*(M*L^rank 1 r (4*t+51)) ≤
      M*L^stageDegree r t := by sorry

structure Input (C : ℝ) (r L M d w D : ℕ) (h : ℝ) : Prop where
  alphabet : 1 ≤ d
  letters : d ≤ D
  width : w ≤ D
  capacity : M ≤ D^2
  sites : (M:ℝ) ≤ Real.exp (C*L)
  size : (D:ℝ) ≤ Real.exp (C*L)
  lower : -1 ≤ h
  upper : h ≤ 0
  time : (D:ℝ)*|h| ≤ (L:ℝ)^r

variable {V : ℕ → Σ n, Circuit n} {L M d w D r t : ℕ} {A C h : ℝ}

theorem stretch (h₀ : Input C r L M d w D h) (A : ℝ) :
    (M:ℝ) ≤ Real.exp (analytic A C L) ∧ (D:ℝ) ≤ Real.exp (analytic A C L) ∧
    -1 ≤ h ∧ h ≤ 0 ∧ (D:ℝ)*|h| ≤ (analytic A C L:ℝ)^r := by sorry

theorem cost_degree (hx : factor A C r ≤ L) :
    analytic A C L ^ stageDegree r (2*t) ≤ L^power r t := by sorry

theorem cost_device {G : ℕ} (hx : factor A C r ≤ L) (hg : G ≤ device A C r L ^ t) :
    G ≤ L^(2*t) := by sorry

def Witness (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ)
    (v : Σ n, Circuit n) : Prop :=
  let N := device A C r L
  let B := M*L^power r t
  v.1 ≤ B ∧
  (∃ k ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-A*L))

theorem points (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, max 4 (factor A C r) ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Input C r L M d w D h →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    ∃ v, Witness V A C r t L M d w D h v := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary counting of the chronological calls.  A marker is emitted after
each occurrence so the list generator can pay for its binary counter even
when the underlying call is empty.  The marker acts as identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open QueryPhysical

abbrev Family := ℕ → Σ n, Circuit n

def entry (w : ℕ) (v : Σ n, Circuit n) : Circuit (w+1) :=
  reserve v (w+1) ++ Slot.stamp (Nat.succ_pos w)

def stream (w count : ℕ) (f : Family) : Σ n, Circuit n :=
  ⟨w+1,(List.range count).flatMap (fun i => entry w (f i))⟩

def loop (w count : ℕ → ℕ) (U : Family) (q : ℕ) :=
  stream (w q) (count q) (fun i => U (Nat.pair q i))

theorem entry_length (w : ℕ) (v : Σ n, Circuit n) :
    1 ≤ (entry w v).length := by sorry

theorem entry_print {w : ℕ → ℕ} {U : Family} (hw : Fast w) (hu : Printed U) :
    Uniform parameters (fun q => w q+1) (fun q => entry (w q) (U q)) := by sorry

theorem loop_printed {w count : ℕ → ℕ} {U : Family} (hw : Fast w) (hc : Fast count)
    (hu : Printed U) : Printed (loop w count U) := by sorry

theorem stream_zero (w : ℕ) (f : Family) :
    (stream w 0 f).2 = [] := by sorry

theorem stream_succ (w r : ℕ) (f : Family) :
    (stream w (r+1) f).2 = List.append (stream w r f).2 (entry w (f r)) := by sorry

section
variable {X : Type} {w r n m : ℕ} {ε : ℝ}
    {v : Σ n, Circuit n} {f : Family} {x : X → Space n} {y : X → Space m}

theorem entry_action (h : PortAction v.2 x y ε) (hv : v.1 ≤ w+1) :
    PortAction (entry w v) x y ε := by sorry

theorem stream_action (x : ℕ → X → Space n) (hn : n ≤ w+1)
    (h : ∀ i < r, (f i).1 ≤ w+1 ∧ PortAction (f i).2 (x i) (x (i+1)) ε) :
    PortAction (stream w r f).2 (x 0) (x r) (r*ε) := by sorry

end

section
variable {V : Family} {lib : Library} {N M d D w r B : ℕ} {H : ℝ}
    {l : List ℕ} {v : Σ n, Circuit n} {f : Family}

theorem entry_trace (h : Trace V lib N M d D B H v l) (hv : v.1 ≤ w+1) :
    Trace V lib N M d D (w+1 + (B+2)) H ⟨w+1,entry w v⟩ l := by sorry

def fee (w r B : ℕ) := w+1 + r*(w+1+(B+2))

theorem stream_trace
    (h : ∀ i < r, (f i).1 ≤ w+1 ∧ ∃ l, Trace V lib N M d D B H (f i) l) :
    ∃ l, Trace V lib N M d D (fee w r B) H (stream w r f) l := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the explicit linear-order theorem on the real connection product.
These integers are computed by the same binary machine for all word
lengths. This also fixes the endpoints used by the angle generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open PhaseLogResult (program)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open scoped Classical Matrix.Norms.L2Operator

def nLevel (N : ℕ) := 6022*N
def pLevel (N : ℕ) := 2*(181105*N)+1

theorem nLevel_fast {α : Type} [Data α] {N : α → ℕ} (h : Fast N) :
    Fast (fun z => nLevel (N z)) := by sorry

theorem pLevel_fast {α : Type} [Data α] {N : α → ℕ} (h : Fast N) :
    Fast (fun z => pLevel (N z)) := by sorry

theorem nLevel_eq (N : ℕ) : PhaseLogOrder.depth (3000+8) N = nLevel N := by sorry

theorem pLevel_eq (N : ℕ) : PhaseLogOrder.degree 5 (3000+8) 3 N = pLevel N := by sorry

def phaseList (N : ℕ) (h : ℝ) := program (nLevel N) (pLevel N) h

theorem pLevel_odd (N : ℕ) : Odd (pLevel N) := by sorry

theorem phaseList_retained (N : ℕ) (h : ℝ) :
    phaseList N h = (phaseList N (-1)).map (scale (-h)) := by sorry

theorem phaseList_inside (N : ℕ) {h : ℝ} (hh : h ≤ 0) : Inside h (phaseList N h) := by sorry

theorem phaseList_count (N : ℕ) (h : ℝ) :
    (phaseList N h).length = (nLevel N + 1)*((pLevel N-1)*2)+1 := by sorry

def phaseCeiling := (6022+1)*(2*181105*2)+1

theorem phaseList_bound {N : ℕ} (hN : phaseCeiling ≤ N) (h : ℝ) :
    (phaseList N h).length ≤ N^3 := by sorry

section
open Set Matrix
open TwoGroupsCoherent (family canonical tree)
open TwoGroupsConclusion (compiled exponential)
open TwoGroupsCount (budget_ge)
open HolomorphicPhase (matrix run_eq)
open PhaseLogComplete (Accurate)
open HeckeCharacter (realization)
open InteractionLayerLength (result basis UnitInput)

variable {N M d k w : ℕ} {h : ℝ} [Nonempty (Fin d)]

theorem phaseList_accurate (hn : 1 ≤ N) (hk : (k:ℝ) ≤ Real.exp N)
    (hd : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Icc (-1:ℝ) 0) :
    Accurate (realization k d) (PhaseLogCalls.run (family k d) (phaseList N h))
      h (Real.exp (-5*N)) := by sorry

theorem phaseList_error (hn : 1 ≤ N) (hd : 2 ≤ d) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Icc (-1:ℝ) 0) (x : UnitInput M d w) :
    ‖result (by omega) ((phaseList N (-1)).map (scale (-h))) x -
      basis (by omega) (Real.exp (-Real.pi*h)) x‖ ≤ Real.exp (-5*N) := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integer decoding of the exact order used by BandTree.grouped. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

def turns (M : ℕ) := 2*(bandCount M * bandCount M)
def cuts (M d : ℕ) := (Nat.clog 2 M+2)*Nat.clog 2 d
def stride (M d : ℕ) := turns M + cuts M d * 3
def bandSize (M d : ℕ) := bandCount M * stride M d
def code (M d r : ℕ) := r % stride M d
def group (M d r : ℕ) := r / stride M d
def isTurn (M d r : ℕ) := decide (code M d r < turns M)
def cell (M d r : ℕ) := (code M d r - turns M) / 3
def phase (M d r : ℕ) := (code M d r - turns M) % 3
def depth (M d r : ℕ) := if isTurn M d r then 0 else cell M d r % Nat.clog 2 d
def arm (M d r : ℕ) := code M d r / (bandCount M * bandCount M)
def stage (M d r : ℕ) := code M d r / bandCount M % bandCount M
def digit (M d r : ℕ) := code M d r % bandCount M

theorem size_eq (M d : ℕ) : bandSize M d = Fintype.card (Band M d) := by sorry

theorem stride_pos (M d : ℕ) : 0 < stride M d := by sorry

theorem size_pos (M d : ℕ) : 0 < bandSize M d := by sorry

theorem depth_le (M d r : ℕ) : depth M d r ≤ Nat.clog 2 d := by sorry

def itemKey (q i j row cycle band : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair (Nat.pair (Nat.pair q i) j) row) cycle) band

section
variable {α : Type} [Data α] {M d r q i j row cycle band : α → ℕ}

theorem itemKey_fast (hq : Fast q) (hi : Fast i) (hj : Fast j)
    (hr : Fast row) (hc : Fast cycle) (hb : Fast band) :
    Fast (fun z => itemKey (q z) (i z) (j z) (row z) (cycle z) (band z)) := by sorry

theorem turns_fast (hm : Fast M) : Fast (fun z => turns (M z)) := by sorry

theorem cuts_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => cuts (M z) (d z)) := by sorry

theorem stride_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => stride (M z) (d z)) := by sorry

theorem bandSize_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => bandSize (M z) (d z)) := by sorry

theorem rem_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z % g z) := by sorry

theorem quot_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z / g z) := by sorry

theorem diff_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z - g z) := by sorry

theorem code_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => code (M z) (d z) (r z)) := by sorry

theorem group_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => group (M z) (d z) (r z)) := by sorry

theorem isTurn_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => isTurn (M z) (d z) (r z)) := by sorry

theorem cell_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => cell (M z) (d z) (r z)) := by sorry

theorem phase_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => phase (M z) (d z) (r z)) := by sorry

theorem depth_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => depth (M z) (d z) (r z)) := by sorry

theorem arm_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => arm (M z) (d z) (r z)) := by sorry

theorem stage_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => stage (M z) (d z) (r z)) := by sorry

theorem digit_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => digit (M z) (d z) (r z)) := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Numeric
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dyadic cuts are evaluated with clipped exponents. Their running time
is polynomial in the written precision even for a binary segment index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallEraseTM (Printable printable_exact printable_pi err)
open Set

namespace Numeric

variable {α : Type} [Data α] {x y : α → ℝ} {n i j p : α → ℕ}

theorem exact_nat (hn : Fast n) : Exact (fun a => (n a:ℝ)) := by sorry

theorem small_min (hn : Fast n) (hp : Small p) : Small (fun a => min (n a) (p a)) := by sorry

theorem piecewise {P : α → Prop} [DecidablePred P] (h : Fast (fun a => decide (P a)))
    (hx : Printable x) (hy : Printable y) :
    Printable (fun a => if P a then x a else y a) := by sorry

theorem clipped {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) (n p : ℕ) :
    |x / (2:ℝ)^min n p - x / (2:ℝ)^n| ≤ err p := by sorry

theorem binary_cut (hx : Exact x) (hb : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hn : Fast n) (hi : Fast i) :
    Printable (fun a => PhaseTaylorSchedule.cuts (x a) (n a) (i a)) := by sorry

theorem in_cut {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) (n i : ℕ) :
    PhaseTaylorSchedule.cuts t n i ∈ Icc (-1:ℝ) 0 := by sorry

theorem ratio {a b : ℕ} (h : a ≤ b) : (a:ℝ)/b ∈ Icc (0:ℝ) 1 := by sorry

theorem sine (hp : Fast p) (hj : Fast j) (hb : ∀ a, j a ≤ p a) :
    Printable (fun a => Real.sin (Transport.θ (p a) (j a)/2)) := by sorry

theorem node (hx : Printable x) (hy : Printable y) (hx' : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hy' : ∀ a, y a ∈ Icc (-1:ℝ) 0) (hp : Fast p) (hj : Fast j) (hb : ∀ a, j a ≤ p a) :
    Printable (fun a => Transport.node (x a) (y a) (p a) (j a)) := by sorry

end Numeric
end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded cuts need only static keys and regular rectangles. In
particular they need not constitute a fresh canonical bisection on M.
Keep the actual pulse order while extending such a cut to extra sites. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate QueryCutLevelRows
open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup table_mem split_sum)
open InteractionLayerEvolve (sweepFrame sweep_fibers cutFrame cutWidth cut_bound cut_mixture
  sweep_start sweep_end phase_stable fiber prior clocks Mixture fiberFrame)
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d w : ℕ} {X : Type} {l : List Item}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}
  (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hr : Regular Prod.fst rs ∧ QueryKey.Static rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

include hl hr hsize hw ht in
theorem fixed_hit {a : List Item} {g : Item} (hg : g ∈ table M sizes) (hn : g ∉ a) :
    let y (P : List Item) (x : X) :=
      sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Hit p (cutWidth n M d) D (table M sizes) g (y a) (y (a ++ [g])) := by sorry

include hl hr hsize hj hw ht

theorem fixed_arms (ho : l.Perm (table M sizes)) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x) (QueryFlow.embed e _ (u x))))
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem depth_fixed :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Retained Registers Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact ordered receipts for a single circuit and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerVoucher (book)
open InteractionLayerGeneral (Legal)
open InteractionLayerPrice (Paid)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
  {N M d D G R n k b : ℕ} {δ ε H : ℝ} {x y : X → Space n}

def Receipt (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ)
    (δ : ℝ) (x y : X → Space n) (b : ℕ) (ε : ℝ) : Prop :=
  ∃ m, ∃ hn : n ≤ m, m ≤ n+b ∧
  ∃ c : Circuit m, ∃ k ≤ b, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ 4*b ∧
    (∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d) ∧
    Billed (Extended (Guard (Legal V lib N M d D G δ))) c k ks ∧
    Billed (Extended (Guard (Legal V lib N M d D G δ))) (dagger c) k ks.reverse ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε ∧
      ‖run (dagger c) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ ε

theorem receipt (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hp : Paid (Guard (book V N M d D G)) x y b b H ε) :
    Receipt V lib N M d D G δ x y b ε := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Saturate all charges and errors uniformly in the bit precision.
The term from control length is polynomial even for exponentially many
distinct inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (priceBound cycles steps err wide_price wide_precision)
open InteractionLayerLedger.Comb (Band band_price)
open InteractionLayerPanel (control_price)
open InteractionLayerGeneral (target multiplier enough)
open InteractionLayerShare (layerFee)
open QueryPulseThreshold (threshold)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a : ℕ} {δ : ℝ}

abbrev credit (M L r t a : ℕ) := 22*a*priceBound M L r (4*t+51) (1+4)

theorem meters (hl : threshold target 1 r ≤ L)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (a : ℕ) :
    L^6 * (cycles L r (1+4) * (a * (22 * fee M d (M * L^(4*t+44)) G))) ≤
        credit M L r t a ∧
    L^6 * (cycles L r (1+4) * (a * (work M d * G))) ≤ credit M L r t a := by sorry

theorem precision (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hz : 0 ≤ δ) (hδ : δ ≤ Real.exp (-QueryPulseThreshold.callExponent target 1 10 * N))
    (ha : a ≤ L^t) (ht : 2*Nat.factorial (t+1) ≤ L) :
    ((L^6:ℕ):ℝ) * (((cycles L r (1+4):ℕ):ℝ) * (a * loss (slotBits N) D M d δ)
      + err L (1+4)) ≤ Real.exp (-((4:ℝ))*L) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A circuit for each real deformation, selected before the underlying
implementation of the installed calls is specified. For rational
deformations the selector has binary-computable wire count. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open InteractionLayerVoucher (reprice fit fit_exact room_fast)
open SmallUniform (widen_length)
open EffectiveLibraryBits (Fast)
open scoped Classical

def budget (r t : ℕ) := power r t + 2*t + 1

def Result (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d w D L R e : ℕ)
    (A h : ℝ) (v : Σ n, Circuit n) : Prop :=
  let B := M*L^e
  let ε := Real.exp (-A*L)
  (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(L:ℝ)^e) v l) ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) ε ∧
      AppendPort.Change M d w hd (Real.exp (-Real.pi*h)) (B*(1+R):ℕ) ε

variable {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
  {L M d w D r t N e G R : ℕ} {A C h δ : ℝ}

theorem Witness.result (hv : Witness V A C r t L M d w D h v)
    (hx : Input C r L M d w D h) (hl : max 4 (factor A C r) ≤ L) (ht : 2 ≤ t)
    (hg : G ≤ device A C r L ^ t) (hi : Installed V lib (device A C r L) M D G R δ) :
    Result V lib (device A C r L) M d w D L R (budget r t) A h v := by sorry

theorem Result.fit (hv : Result V lib N M d w D L R e A h v)
    (hD : d ≤ D) (hi : Installed V lib N M D G R δ) :
    Result V lib N M d w D L R e A h ⟨M*L^e,fit v (M*L^e)⟩ := by sorry

def pick (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  if h' : ∃ v, Witness V A C r t L M d w D h v then Classical.choose h' else ⟨0,[]⟩

def gate (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  ⟨M*L^budget r t,fit (pick V A C r t L M d w D h) (M*L^budget r t)⟩

theorem real_layer (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, max 4 (factor A C r) ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Input C r L M d w D h →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    Result V lib (device A C r L) M d w D L R (budget r t) A h
      (gate V A C r t L M d w D h) := by sorry

def family (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t q : ℕ) : Σ n, Circuit n :=
  gate V A C r t (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (-((reqa q:ℝ)/reqb q))

def Layer (V T : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L₀ e : ℕ) : Prop :=
  ∀ L ≥ L₀, ∀ M d w D a b : ℕ,
    let h := -((a:ℝ)/b)
    Input C r L M d w D h → 0 < b →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    Result V lib (device A C r L) M d w D L R e A h (T (request L M d w D a b))

theorem layer (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ (L₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
    Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
    Layer V T A C r t L₀ e := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error accumulation along a state trajectory for the literal list
of physical gates. Each visit uses the full padded norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallUniform (widen_run)

variable {n w r : ℕ} {v : Σ n, Circuit n} {f : Family}
    {x y : Space n} {ε : ℝ}

def step (v : Σ n, Circuit n) (x y : Space n) (ε : ℝ) : Prop :=
  ∃ h : n ≤ v.1, ‖run v.2 (ReachPad h x) - ReachPad h y‖ ≤ ε

theorem step_entry (hv : v.1 ≤ w+1) (h : n ≤ w+1) (hs : step v x y ε) :
    ‖run (entry w v) (ReachPad h x) - ReachPad h y‖ ≤ ε := by sorry

theorem stream_step (x : ℕ → Space n) (h : n ≤ w+1)
    (hs : ∀ i < r, (f i).1 ≤ w+1 ∧ step (f i) (x i) (x (i+1)) ε) :
    ‖run (n:=w+1) (stream w r f).2 (ReachPad h (x 0)) - ReachPad h (x r)‖ ≤ r*ε := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Lane Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A selected control is part of the active circuit, between the
payload and the length. The remaining control word is left alone.
All addresses are literal binary operations on request fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

def index (a b i m j : ℕ) :=
  if i < a ∧ b < m then
    if j < b then a+j else if j = b then i else a+(j-1)
  else a+j

def rest (a b i m j : ℕ) := if i < a ∧ b < m ∧ j = i then a+m-1 else j

theorem index_lt (a b i : ℕ) (j : Fin m) : index a b i m j.val < a+m := by sorry

theorem rest_lt (b i m : ℕ) (j : Fin a) : rest a b i m j.val < a+m := by sorry

def loc (a b i m : ℕ) : Fin m ⊕ Fin a → Fin (a+m) :=
  Sum.elim (fun j => ⟨_,index_lt a b i j⟩) (fun j => ⟨_,rest_lt b i m j⟩)

theorem loc_injective (a b i m : ℕ) : Function.Injective (loc a b i m) := by sorry

def wiring (a b i m : ℕ) : Layout (a+m) m a :=
  Equiv.ofBijective (loc a b i m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨loc_injective _ _ _ _,by simp [Nat.add_comm]⟩)

theorem wiring_active (a b i : ℕ) (j : Fin m) :
    (wiring a b i m (.inl j)).val = index a b i m j.val := by sorry

theorem wiring_idle (b i m : ℕ) (j : Fin a) :
    (wiring a b i m (.inr j)).val = rest a b i m j.val := by sorry

def attach (a b i : ℕ) (c : Σ m, Circuit m) : Σ m, Circuit m :=
  ⟨a+c.1,place (wiring a b i c.1) c.2⟩

theorem index_fast {A B I N : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hi : Fast I) (hn : Fast N) :
    Fast (fun z : ℕ × ℕ => index (A z.1) (B z.1) (I z.1) (N z.1) z.2) := by sorry

theorem attach_printed {A B I : ℕ → ℕ} {U : Family}
    (ha : Fast A) (hb : Fast B) (hi : Fast I) (hu : Printed U) :
    Printed (fun q => attach (A q) (B q) (I q) (U q)) := by sorry

theorem attach_trace {U : Σ n, Circuit n} {V : Family} {lib : QueryPhysical.Library}
    {N M d D B : ℕ} {H : ℝ} {l : List ℕ} (h : Trace V lib N M d D B H U l) (a b i : ℕ) :
    Trace V lib N M d D (a+B) H (attach a b i U) l := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coordinates of every elementary forward, conjugate and inverse
request in the chronological phase program. No list of angles or
selectors is part of the binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open PhaseLogCalls (Query series script segment pair)
open PhaseTaylorSchedule (cuts)

def indexI (p r : ℕ) := r/2/(p-1)
def indexJ (p r : ℕ) := r/2%(p-1)
def adjoint (r : ℕ) := decide (r%2 = 1)
def barred (j r : ℕ) := !decide (j%2 = r%2)

def angle (t : ℕ → ℝ) (m p i j : ℕ) :=
  if i = m then t m else Transport.node (t i) (t (i+1)) p (j+1)

def queryAt (t : ℕ → ℝ) (m p r : ℕ) : Query :=
  let i := indexI p r
  let j := indexJ p r
  ⟨angle t m p i j,barred j r,adjoint r⟩

theorem indexI_fast {p r : ℕ → ℕ} (hp : Fast p) (hr : Fast r) :
    Fast (fun z => indexI (p z) (r z)) := by sorry

theorem indexJ_fast {p r : ℕ → ℕ} (hp : Fast p) (hr : Fast r) :
    Fast (fun z => indexJ (p z) (r z)) := by sorry

theorem adjoint_fast {r : ℕ → ℕ} (hr : Fast r) :
    Fast (fun z => adjoint (r z)) := by sorry

theorem barred_fast {j r : ℕ → ℕ} (hj : Fast j) (hr : Fast r) :
    Fast (fun z => barred (j z) (r z)) := by sorry

theorem coordinate (i : ℕ) {p j b : ℕ} (hj : j < p-1) (hb : b < 2) :
    let r := i*((p-1)*2)+j*2+b
    indexI p r = i ∧ indexJ p r = j ∧ r%2 = b := by sorry

theorem pair_query (t : ℕ → ℝ) {p m i j : ℕ} (hi : i < m) (hj : j < p-1) :
    let r := i*((p-1)*2)+j*2
    [queryAt t m p r,queryAt t m p (r+1)] =
      pair j (Transport.node (t i) (t (i+1)) p (j+1)) := by sorry

theorem series_query (t : ℕ → ℝ) (p m : ℕ) {i : ℕ} (hi : i ≤ m) :
    (List.range (i*((p-1)*2))).map (queryAt t m p) =
      series (fun a => segment (t a) (t (a+1)) p) i := by sorry

theorem script_query (t : ℕ → ℝ) (m : ℕ) {p : ℕ} (hp : 0 < p-1) :
    (List.range (m*((p-1)*2)+1)).map (queryAt t m p) = script t m p := by sorry

def visitCount (N : ℕ) := (nLevel N+1)*((pLevel N-1)*2)+1

theorem visitCount_fast {N : ℕ → ℕ} (hn : Fast N) :
    Fast (fun z => visitCount (N z)) := by sorry

theorem visitCount_bound {N : ℕ} (hn : phaseCeiling ≤ N) : visitCount N ≤ N^3 := by sorry

theorem visits_exact {N : ℕ} (hn : 0 < N) (h : ℝ) :
    (List.range (visitCount N)).map
      (queryAt (PhaseTaylorSchedule.cuts h (nLevel N)) (nLevel N+1) (pLevel N)) = phaseList N h := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix induction for the actual phase program. The switch for the
current query acts on the full prefix, including its vacuum amplitude.
The height restriction and unit norm hold before every forward use. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open CircuitPrinter (phaseList phaseList_inside phaseList_retained nLevel pLevel)
open InteractionLayerShare (Positive FullFamily weight)
open InteractionLayerLedger (Admissible wave before reflect output output_cons output_nil
  action action_norm wave_norm before_norm)
open QuerySegmentsFlags (scaled)
open InteractionLayerLength (UnitInput part part_width)
open PhaseLogCalls (Query Inside)
open scoped Classical

variable {M d w D N r j : ℕ} {h : ℝ} {X : Type} [Nonempty (Fin d)]

theorem output_step (l : List Query) (q : Query) (x : FullFamily M d X) :
    output (l ++ [q]) x = action q (output l x) := by sorry

theorem available (hd : 2 ≤ d) (hh : -1 ≤ h ∧ h ≤ 0 ∧ D*|h| ≤ (N:ℝ)^r)
    (l : List Query) (hl : Inside (-1) l)
    (x : FullFamily M d X) (a : X → ℂ) (hr : Admissible h w l x)
    (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1)
    (q : Query) (hq : (l.map (PhaseLogRetained.scale (-h)))[j]? = some q) :
    let y := before q (output ((l.map (PhaseLogRetained.scale (-h))).take j) x)
    (-1 ≤ q.parameter ∧ q.parameter ≤ 0 ∧ D*|q.parameter| ≤ (N:ℝ)^r) ∧
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    (∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate a) y i‖ ≤ 1) := by sorry

theorem current (hd : 2 ≤ d) (hh : -1 ≤ h ∧ h ≤ 0 ∧ D*|h| ≤ (N:ℝ)^r)
    (q : Query) (hq : (phaseList N h)[j]? = some q) :
    let x : FullFamily M d (UnitInput M d w) := InteractionLayerLedger.data
    let y := before q (output ((phaseList N h).take j) x)
    (-1 ≤ q.parameter ∧ q.parameter ≤ 0 ∧ D*|q.parameter| ≤ (N:ℝ)^r) ∧
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    (∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate weight) y i‖ ≤ 1) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three inner binary counters run in the order of the aligned
product formula. Each call retains its original external request. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def ticks (N : ℕ) := InteractionLayerLedger.cycles N 10 (1+4)
def placeKey (q i j : ℕ) := Nat.pair (Nat.pair q i) j

theorem ticks_fast {N : ℕ → ℕ} (h : Fast N) : Fast (fun q => ticks (N q)) := by sorry

theorem placeKey_fast {q i j : ℕ → ℕ} (hq : Fast q) (hi : Fast i) (hj : Fast j) :
    Fast (fun z => placeKey (q z) (i z) (j z)) := by sorry

def slab (U : Family) (w rows cycles bands q : ℕ) :=
  stream w rows fun r => stream w cycles fun c =>
    stream w bands fun b => U (Nat.pair (Nat.pair (Nat.pair q r) c) b)

def requestOf (z : ℕ) := z.unpair.1.unpair.1

theorem requestOf_fast : Fast requestOf := by sorry

def body (U : Family) (s : ℕ) (z : ℕ) :=
  let q := requestOf z
  slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (ticks (reqN q))
    (bandSize (reqM q) (reqd q)) z

theorem body_eq (U : Family) (s q i j : ℕ) :
    body U s (placeKey q i j) =
      slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (ticks (reqN q))
        (bandSize (reqM q) (reqd q)) (placeKey q i j) := by sorry

theorem body_printed {U : Family} (hu : Printed U) (s : ℕ) :
    Printed (body U s) := by sorry

def slabFee (w rows cycles bands B : ℕ) :=
  fee w rows (fee w cycles (fee w bands B))

section
variable {V U : Family} {lib : Library} {N M d D w B i j rows cycles bands q : ℕ}
    {H ε : ℝ} {X : Type} {n : ℕ}

theorem slab_trace
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (itemKey q i j r c b)
      v.1 ≤ w+1 ∧ ∃ l, Trace V lib N M d D B H v l) :
    ∃ l, Trace V lib N M d D (slabFee w rows cycles bands B) H
      (slab U w rows cycles bands (placeKey q i j)) l := by sorry

theorem slab_action (x : ℕ → X → Space n) (hn : n ≤ w+1)
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (itemKey q i j r c b)
      let j := (r*cycles+c)*bands+b
      v.1 ≤ w+1 ∧ PortAction v.2 (x j) (x (j+1)) ε) :
    PortAction (slab U w rows cycles bands (placeKey q i j)).2
      (x 0) (x (rows*cycles*bands)) (rows*(cycles*(bands*ε))) := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Projections from ordinary integers agree with the finite mixed-radix
ordering, including repeated capacities and the final ragged cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

variable {M d : ℕ}

def turnPos (M : ℕ) (b : Bool) (e j : Fin (bandCount M)) : Fin (turns M) :=
  finProdFinEquiv (finTwoEquiv.symm b,finProdFinEquiv (e,j))

def cutPos (M d : ℕ) (i : Fin (cuts M d)) (k : Fin 3) : Fin (cuts M d * 3) :=
  finProdFinEquiv (i,k)

def packBand (M d : ℕ) (u : Band M d) : Fin (stride M d) :=
  match u.2 with
  | .inl (b,e,j) => Fin.castAdd _ (turnPos M b e j)
  | .inr (i,k) => Fin.natAdd _ (cutPos M d i k)

theorem enumerate_eq (u : Band M d) :
    (enumerate M d u).val = (packBand M d u).val + stride M d * u.1.val := by sorry

theorem code_eq (u : Band M d) :
    code M d (enumerate M d u).val = (packBand M d u).val := by sorry

theorem group_eq (u : Band M d) :
    group M d (enumerate M d u).val = u.1.val := by sorry

theorem turn_eq (g : Fin (bandCount M)) (b : Bool) (e j : Fin (bandCount M)) :
    let r := (enumerate M d (g,.inl (b,e,j))).val
    isTurn M d r = true ∧ depth M d r = 0 ∧ arm M d r = (finTwoEquiv.symm b).val ∧
    stage M d r = e.val ∧ digit M d r = j.val := by sorry

theorem cut_eq (g : Fin (bandCount M)) (i : Fin (cuts M d)) (k : Fin 3) :
    let r := (enumerate M d (g,.inr (i,k))).val
    isTurn M d r = false ∧ cell M d r = i.val ∧ phase M d r = k.val ∧
      depth M d r = i.val % Nat.clog 2 d := by sorry

def getDepth (M d : ℕ) (b : Band M d) :=
  match b.2 with
  | .inl _ => 0
  | .inr (i,_) => i.val % Nat.clog 2 d

theorem exact_depth (r : Fin (Fintype.card (Band M d))) :
    depth M d r.val = getDepth M d ((enumerate M d).symm r) := by sorry

def bandAt (z : ℕ) := z.unpair.2
theorem bandAt_fast : Fast bandAt := by sorry

@[simp] theorem bandAt_itemKey (q i j row cycle band : ℕ) :
    bandAt (itemKey q i j row cycle band) = band := by sorry

def cycleAt (z : ℕ) := z.unpair.1.unpair.2
theorem cycleAt_fast : Fast cycleAt := by sorry

@[simp] theorem cycleAt_itemKey (q i j row cycle band : ℕ) :
    cycleAt (itemKey q i j row cycle band) = cycle := by sorry

def rowAt (z : ℕ) := z.unpair.1.unpair.1.unpair.2
theorem rowAt_fast : Fast rowAt := by sorry

@[simp] theorem rowAt_itemKey (q i j row cycle band : ℕ) :
    rowAt (itemKey q i j row cycle band) = row := by sorry

def nodeAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.2
theorem nodeAt_fast : Fast nodeAt := by sorry

@[simp] theorem nodeAt_itemKey (q i j row cycle band : ℕ) :
    nodeAt (itemKey q i j row cycle band) = j := by sorry

def pieceAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.1.unpair.2
theorem pieceAt_fast : Fast pieceAt := by sorry

@[simp] theorem pieceAt_itemKey (q i j row cycle band : ℕ) :
    pieceAt (itemKey q i j row cycle band) = i := by sorry

def requestAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.1.unpair.1
theorem requestAt_fast : Fast requestAt := by sorry

@[simp] theorem requestAt_itemKey (q i j row cycle band : ℕ) :
    requestAt (itemKey q i j row cycle band) = q := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Main Physical Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An input-field permutation preserves the charge at every slot.
It acts trivially on all clean ancillas. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters PulseRoutePlace
open InteractionLayerNext.Slot (stack)
open SchurControl (store)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X J : Type}
  {N M d D G a n b : ℕ} {δ ε : ℝ} {x y : X → Space n}

theorem inverse (u : Circuit n) (v w : Space n) :
    ‖run (dagger u) w - v‖ = ‖run u v - w‖ := by sorry

theorem perm_receipt (σ : Equiv.Perm (Fin n)) (h : Receipt V lib N M d D G δ x y b ε) :
    Receipt V lib N M d D G δ (fun i => transport σ (x i)) (fun i => transport σ (y i)) b ε := by sorry

theorem restore [Fintype J] (σ : Equiv.Perm (Fin a)) (τ : J → Bits a)
    (u v : X → J → Space n)
    (h : Receipt V lib N M d D G δ
      (fun i => store (fun j => τ j ∘ σ) (u i)) (fun i => store (fun j => τ j ∘ σ) (v i))
      b ε) :
    Receipt V lib N M d D G δ (fun i => store τ (u i)) (fun i => store τ (v i)) b ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Retained Registers Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent all-length word-sector change of basis under a retained
dyadic parameter. One and the same circuit implements the entire map,
with a gate bill linear in the input register length. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerShare (FullFamily)
open InteractionLayerLedger (Guard cycles err digits)
open InteractionLayerGeneral (target multiplier Legal)
open InteractionLayerVoucher (book cap)
open InteractionLayerPrice (Paid)
open QueryPulseThreshold (threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ h : ℝ} {τ : J → Bits a}

def changeAll [Nonempty (Fin d)] (τ : J → Bits a) (h : ℝ) (u : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => op k.val.val d (family k.val.val d (h * clock τ z.2)) (u k z)

theorem forward [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hτ : Function.Injective τ) (hc : ∀ j, |clock τ j| ≤ 1)
    (u : FullFamily M d (X × J)) (b : X × J → ℂ)
    (hu : ∀ k i, QueryNarrow.Supported w (u k i))
    (hx : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V N M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b (changeAll τ h u))
      (credit M L r t a) (credit M L r t a) (cap M G)
      (Real.exp (-((4:ℝ))*L)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The general parameter range in Lemma 6.1. The height, width and
capacity need only be bounded in terms of D. A fixed coefficient in
the device error suffices for every fixed real time exponent. The
digital interface uses the seven public integer fields and includes
the vacuum. The width function is uniform, the selection of gates is
noncomputable. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (threshold)
open EffectiveLibraryBits (Fast)
open scoped Classical

structure Range (C a : ℝ) (L M d w D : ℕ) (h : ℝ) : Prop where
  alphabet : 1 ≤ d
  letters : d ≤ D
  width : w ≤ D
  capacity : M ≤ D^2
  size : (D:ℝ) ≤ Real.exp (C*L)
  lower : -1 ≤ h
  upper : h ≤ 0
  time : (D:ℝ)*|h| ≤ (L:ℝ)^a

def sizeRate (C : ℝ) := max C (2*C)
def scale (A C a : ℝ) := factor A (sizeRate C) ⌈a⌉₊
def required (A C a : ℝ) := coefficient A (sizeRate C) ⌈a⌉₊

variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {L M d w D a b t e G R N : ℕ} {A C p h δ : ℝ}

theorem Range.input (hx : Range C p L M d w D h) (hl : 1 ≤ L) :
    Input (sizeRate C) ⌈p⌉₊ L M d w D h := by sorry

/-- The device assumptions used by the proof. No slot is needed at
zero capacity. The rate R for dense physical gates may depend on M,D. -/
def Ready (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G R : ℕ) (δ : ℝ) : Prop :=
  0 < M →
  (∀ j, 0 < j → j ≤ D → QuerySegmentsBank.Bank lib (slotBits N) M j D G R δ) ∧
  ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (slotKey N K D j)) lib (slotBits N) K j D G δ

theorem ready_of_installed (hi : Installed V lib N M D G R δ) :
    Ready V lib N M D G R δ := by sorry

theorem vacuum (V : ℕ → Σ n, Circuit n) (lib : Library) (N d w D L R G e : ℕ) (δ A h : ℝ) :
    Result V lib N 0 d w D L R e A h (idle 0 d) ∧
    Calls V lib N 0 d D G (0*L^e) δ (idle 0 d) := by sorry

def circuit (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  if M = 0 then idle 0 d else gate V A (sizeRate C) ⌈p⌉₊ t L M d w D h

def Certified (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t L M d w D e : ℕ) (h : ℝ)
    (v : Σ n, Circuit n) : Prop :=
  let N := scale A C p * L
  ∀ lib G R δ, G ≤ N^t → δ ≤ Real.exp (-required A C p * L) →
  Ready V lib N M D G R δ →
    Result V lib N M d w D L R e A h v ∧ Calls V lib N M d D G (M*L^e) δ v

theorem precision (A C p : ℝ) (L : ℕ) :
    0 < required A C p ∧
    Real.exp (-(required A C p)*L) =
      Real.exp (-QueryPulseThreshold.callExponent target 1 10 * (scale A C p * L:ℕ)) ∧
    slotBits (scale A C p * L) = (slotBits 1 * scale A C p) * L := by sorry

theorem general (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Range C p L M d w D h →
      Certified V A C p t L M d w D (budget ⌈p⌉₊ t) h (circuit V A C p t L M d w D h) := by sorry

def binary (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t q : ℕ) :=
  circuit V A C p t (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (-((reqa q:ℝ)/reqb q))

theorem width (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t : ℕ) :
    (fun q => (binary V A C p t q).1) = InteractionLayerVoucher.room (budget ⌈p⌉₊ t) := by sorry

theorem lemma_6_1 (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (ht : 2 ≤ t) :
    ∃ (L₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
    Fast (fun q => (T q).1) ∧ 0 < required A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
      let h := -((a:ℝ)/b)
      Range C p L M d w D h →
      Certified V A C p t L M d w D e h (T (request L M d w D a b)) := by sorry

open EffectiveLibraryBits (fast_const)
open SmallUniform (nprod)

theorem parameters_fast (A C p : ℝ) :
    Fast (fun q => (scale A C p*reqN q,slotBits (scale A C p*reqN q),reqa q,reqb q)) := by sorry

theorem pulse_printed (hv : Printed V) (A C p : ℝ) {K j : ℕ → ℕ} (hk : Fast K)
    (hj : Fast j) :
    Printed (fun q => V (slotKey (scale A C p * reqN q) (K q) (reqD q) (j q))) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Atom
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent input vectors index the families in the layer schedule.
Each such vector is arbitrary. Slot.correct supplies its two individual
bounds, which we transport through the exact wire changes. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open scoped Classical

variable {n m r s A N M d D G R : ℕ} {X : Type} {ε δ : ℝ}
  {V : Family} {lib : Library}

def Pointwise (v : Σ n, Circuit n) (x : X → Space n) (y : X → Space m) (ε : ℝ) :=
  ∀ i, PortAction v.2 (fun _ : Unit => x i) (fun _ => y i) ε

theorem single_ports {v : Σ n, Circuit n} {x : X → Space n} {y : X → Space m}
    (h : PortAction v.2 x y ε) : Pointwise v x y ε := by sorry

theorem one_correct {x y : X → Space n} {c : Circuit (n+A)} (h : Slot.correct A c x y ε) :
    Pointwise ⟨n+A,c⟩ x y ε := by sorry

theorem shipment {x y : X → Space n} {c : Circuit (n+A)}
    (h : Slot.delivered V lib N M d D G R A δ c x y) :
    Pointwise ⟨n+A,c⟩ x y (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

theorem Pointwise.step {v : Σ n, Circuit n} {x y : X → Space n}
    (h : Pointwise v x y ε) (he : 0 ≤ ε) (hx : ∀ i, ‖x i‖ ≤ 1) (i : X) :
    CircuitPrinter.step v (x i) (y i) ε := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insert one retained bit after the payload. The operation is an
isometry on arbitrary superpositions of the payload and length. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

theorem prefix_wiring (n : ℕ) : wiring 1 0 1 n = GridFlagAux.turn (flat 1 n) := by sorry

theorem attach_one (c : Σ n, Circuit n) :
    attach 1 0 1 c = ⟨1+c.1,place (GridFlagAux.turn (flat 1 c.1)) c.2⟩ := by sorry

def splice (b n : ℕ) : Fin (b+n) ⊕ Fin 1 → Fin (b+(1+n)) :=
  Sum.elim (fun j => ⟨if j.val < b then j.val else j.val+1,by split <;> omega⟩)
    (fun _ => ⟨b,by omega⟩)

theorem splice_injective (b n : ℕ) : Function.Injective (splice b n) := by sorry

def spliceLayout (b n : ℕ) : Layout (b+(1+n)) (b+n) 1 :=
  Equiv.ofBijective (splice b n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨splice_injective b n,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩)

def insert (b n : ℕ) (s : Bool) : Space (b+n) →ₗᵢ[ℂ] Space (b+(1+n)) :=
  slot (spliceLayout b n) (fun _ => s)

theorem splice_left (j : Fin b) :
    spliceLayout b n (.inl (NandCompiler.left b n j)) = NandCompiler.left b (1+n) j := by sorry

theorem splice_right (j : Fin n) :
    spliceLayout b n (.inl (NandCompiler.right b n j)) =
      NandCompiler.right b (1+n) (NandCompiler.right 1 n j) := by sorry

theorem splice_mid (j : Fin 1) :
    spliceLayout b n (.inr j) =
      NandCompiler.right b (1+n) (NandCompiler.left 1 n j) := by sorry

theorem insert_ket (s : Bool) (x : Bits b) (y : Bits n) :
    insert b n s (ket (join x y)) = ket (join x (join (fun _ : Fin 1 => s) y)) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! This is the chronological generator. Each address occurs on the
actual physical tape. Conjugation and inversion affect the complete
product, including all of its load and unload operations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def issue (F : Family) (q r : ℕ) :=
  let p := pLevel (reqN q)
  let i := indexI p r
  let j := indexJ p r
  Slot.selectCall (F (placeKey q i j)) (barred j r) (adjoint r)

def core (U : Family) (s q : ℕ) :=
  stream (reqM q*reqN q^s) (visitCount (reqN q)) (issue (body U s) q)

def mounted (A U : Family) (s q : ℕ) :=
  chain (chain (A q) (core U s q)) (Slot.undoCall (A q))

def machine (A U : Family) (s : ℕ) := dispatch (mounted A U s)

section
variable {A U F : Family}

theorem issue_printed (hf : Printed F) {q r : ℕ → ℕ} (hq : Fast q) (hr : Fast r) :
    Printed (fun z => issue F (q z) (r z)) := by sorry

theorem core_printed (hu : Printed U) (s : ℕ) : Printed (core U s) := by sorry

theorem machine_printed (ha : Printed A) (hu : Printed U) (s : ℕ) :
    Printed (machine A U s) := by sorry

theorem issued_width (U : Family) (s q r : ℕ) :
    (issue (body U s) q r).1 = reqM q*reqN q^s+1 := by sorry

end

def coreFee (N M d s B : ℕ) :=
  let w := M*N^s
  fee w (visitCount N) (slabFee w (N^6) (ticks N) (bandSize M d) B)

section
variable {V A U : Family} {lib : Library} {N M d w D a b s B C : ℕ}
    {H : ℝ} {l : List ℕ}

def ItemTrace (V U : Family) (lib : Library) (N M d w D a b s B : ℕ) (H : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < ticks N, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s+1 ∧ ∃ l, Trace V lib N M d D B H v l

theorem issued_trace (h : ItemTrace V U lib N M d w D a b s B H) (r : ℕ) :
    let q := request N M d w D a b
    ∃ l, Trace V lib N M d D (slabFee (M*N^s) (N^6) (ticks N) (bandSize M d) B) H
      (issue (body U s) q r) l := by sorry

theorem core_trace (h : ItemTrace V U lib N M d w D a b s B H) :
    ∃ l, Trace V lib N M d D (coreFee N M d s B) H
      (core U s (request N M d w D a b)) l := by sorry

theorem mounted_trace (h : ItemTrace V U lib N M d w D a b s B H)
    (ha : Trace V lib N M d D C H (A (request N M d w D a b)) l) :
    ∃ v, Trace V lib N M d D (C+coreFee N M d s B+C) H
      (mounted A U s (request N M d w D a b)) v := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The band counter controls the actual installed slot table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def itemDepth (z : ℕ) :=
  depth (reqM (requestAt z)) (reqd (requestAt z)) (bandAt z)

theorem itemDepth_fast : Fast itemDepth := by sorry

def itemPulse (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  Slot.pulsePrinter V t (Slot.pulseKey (requestAt z) (itemDepth z) (n z))

variable {V : ℕ → Σ n, Circuit n} {n : ℕ → ℕ} {lib : Library}
    {N M d w D a b i j r c k t G R : ℕ} {δ : ℝ}

theorem itemPulse_printed (hv : Printed V) (t : ℕ) (hn : Fast n) : Printed (itemPulse V t n) := by sorry

theorem itemPulse_eq (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    itemPulse V t n z = Slot.depthGrid V t N D M d (depth M d k) (n z) := by sorry

theorem itemPulse_actual (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c : ℕ) (k : Fin (Fintype.card (Band M d))) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k.val
    itemPulse V t n z =
      Slot.depthGrid V t N D M d (getDepth M d ((enumerate M d).symm k)) (n z) := by sorry

theorem itemPulse_trace (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c k
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) (itemPulse V t n z) l) ∧
      (itemPulse V t n z).2.length ≤ B*(1+R) := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Register Bus Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The public row and pulse address select a single generator and time.
The coherent length is consulted only when deciding group membership. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter
open QueryPulseThreshold (threshold base params)
open QuerySegments (Mesh meshSize horizon stepSize)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerNext (bandCount)
open Program

abbrev A : ℝ := 1+4+6
/-- The exponent of the permitted polynomial bound on the total time.
It is fixed for the whole printing machine and never supplied as an oracle. -/
class Timing where
  power : ℕ

instance (priority := 10) standard : Timing := ⟨10⟩
variable [Timing]

abbrev least := threshold A 1 Timing.power
abbrev n (N : ℕ) := meshSize N 2 9 Timing.power (A+1) (5*(1+1)+1)
abbrev T (N : ℕ) := horizon N (A+1) (1+12*(1+1))
abbrev δ (N : ℕ) := stepSize N 2 9 Timing.power (A+1) (5*(1+1)+1)
abbrev prec (N : ℕ) := InteractionLayerLedger.digits N Timing.power (1+4)

theorem mesh {N : ℕ} (h : least ≤ N) : Mesh (T N) (δ N) (n N) := by sorry

def turnCount (N g : ℕ) := 3*n N*PulseTable.total N 2 (g+1)
def cutCount (N : ℕ) := 4*n N*PulseTable.total N 2 3
def turnLetter (N g c : ℕ) := direction N 2 (Nat.succ_pos g) c
def cutLetter (N c : ℕ) := direction N 2 (Nat.succ_pos 2) c

def turnTime (N g c : ℕ) (b : ℝ) :=
  clock N 2 (Nat.succ_pos g) (finiteAt g (n N) (T N) b) c

def cutTime (N c : ℕ) (b : ℝ) :=
  clock N 2 (Nat.succ_pos 2) (splitAt (n N) (T N) b) c

def turnWord (N g : ℕ) (b : ℝ) := compile N 2 (finitePlan g (n N) (T N) b)
def cutWord (N : ℕ) (b : ℝ) := compile N 2 (splitPlan (n N) (T N) b)

theorem turn_size (N g : ℕ) (b : ℝ) : (turnWord N g b).length = turnCount N g := by sorry

theorem cut_size (N : ℕ) (b : ℝ) : (cutWord N b).length = cutCount N := by sorry

theorem turn_at {N g c : ℕ} (b : ℝ) (hc : c < turnCount N g) :
    (turnWord N g b)[c]? = some (turnLetter N g c,turnTime N g c b) := by sorry

theorem cut_at {N c : ℕ} (b : ℝ) (hc : c < cutCount N) :
    (cutWord N b)[c]? = some (cutLetter N c,cutTime N c b) := by sorry

def value (N M d c s : ℕ) (b : ℝ) :=
  if isTurn M d s then turnTime N (group M d s) c b else cutTime N c b

def target (N M d r c s : ℕ) : Bool :=
  let g := group M d s
  if isTurn M d s then
    decide (stage M d s < g) && decide (r = CircuitPrinter.arm M d s*g+stage M d s) &&
      decide (c < turnCount N g) && decide (digit M d s = (turnLetter N g c).val)
  else
    decide (cell M d s < (g+2)*Nat.clog 2 d) && decide (r = 2*g+cell M d s) &&
      decide (c < cutCount N) && decide (CircuitPrinter.phase M d s = (cutLetter N c).val)

def active (N M d r c s k : ℕ) : Bool :=
  decide (0 < k) && decide (Nat.clog 2 k = group M d s) && target N M d r c s

theorem turn_value {N M d c : ℕ} (g : Fin (bandCount M)) (a : Bool)
    (e j : Fin (bandCount M)) (b : ℝ) :
    value N M d c (enumerate M d (g,.inl (a,e,j))).val b = turnTime N g.val c b := by sorry

theorem cut_value {N M d c : ℕ} (g : Fin (bandCount M)) (i : Fin (cuts M d))
    (j : Fin 3) (b : ℝ) :
    value N M d c (enumerate M d (g,.inr (i,j))).val b = cutTime N c b := by sorry

theorem active_turn {N M d r c k : ℕ} (g : Fin (bandCount M)) (a : Bool)
    (e j : Fin (bandCount M)) :
    active N M d r c (enumerate M d (g,.inl (a,e,j))).val k = true ↔
      0 < k ∧ Nat.clog 2 k = g.val ∧ e.val < g.val ∧
      r = (finTwoEquiv.symm a).val*g.val+e.val ∧
      c < turnCount N g.val ∧ j.val = (turnLetter N g.val c).val := by sorry

theorem active_cut {N M d r c k : ℕ} (g : Fin (bandCount M)) (i : Fin (cuts M d))
    (j : Fin 3) :
    active N M d r c (enumerate M d (g,.inr (i,j))).val k = true ↔
      0 < k ∧ Nat.clog 2 k = g.val ∧ i.val < (g.val+2)*Nat.clog 2 d ∧
      r = 2*g.val+i.val ∧ c < cutCount N ∧ j = cutLetter N c := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Circuit Printer Angle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform dyadic interpolation. Invalid inputs are clamped before
evaluation. The requested precision is unary, every other parameter
enters in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallEraseTM (Printable)
open Numeric
open Set

def sampleAngle (z : ℕ) :=
  let q := requestAt z
  angle (PhaseTaylorSchedule.cuts (-((reqa q:ℝ)/reqb q)) (nLevel (reqN q))) (nLevel (reqN q)+1)
    (pLevel (reqN q)) (pieceAt z) (nodeAt z)

namespace Numeric

def safeH (z : ℕ) :=
  let q := requestAt z
  (-((min (reqa q) (reqb q):ℕ):ℝ) / (reqb q:ℝ))

def safeJ (z : ℕ) := min (nodeAt z+1) (pLevel (reqN (requestAt z)))
def cutAt (z i : ℕ) := PhaseTaylorSchedule.cuts (safeH z) (nLevel (reqN (requestAt z))) i

def bounded (z : ℕ) :=
  let N := reqN (requestAt z)
  if pieceAt z = nLevel N+1 then cutAt z (nLevel N+1)
  else Transport.node (cutAt z (pieceAt z)) (cutAt z (pieceAt z+1)) (pLevel N) (safeJ z)

theorem safeH_range (z : ℕ) : safeH z ∈ Icc (-1:ℝ) 0 := by sorry

theorem cutAt_range (z i : ℕ) : cutAt z i ∈ Icc (-1:ℝ) 0 := by sorry

theorem bounded_range (z : ℕ) : bounded z ∈ Icc (-1:ℝ) 0 := by sorry

theorem bounded_eq (z : ℕ) (ha : reqa (requestAt z) ≤ reqb (requestAt z))
    (hj : nodeAt z < pLevel (reqN (requestAt z))) : bounded z = sampleAngle z := by sorry

theorem safeH_exact : Exact safeH := by sorry

theorem cutAt_print {α : Type} [Data α] {z i : α → ℕ} (hz : Fast z) (hi : Fast i) :
    Printable (fun a => cutAt (z a) (i a)) := by sorry

theorem interp {α : Type} [Data α] {i n p j : α → ℕ} {x : α → ℝ}
    (hx : Exact x) (hb : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hi : Fast i) (hn : Fast n) (hp : Fast p) (hj : Fast j) :
    Printable (fun a =>
      if i a = n a+1 then PhaseTaylorSchedule.cuts (x a) (n a) (n a+1)
      else Transport.node (PhaseTaylorSchedule.cuts (x a) (n a) (i a))
        (PhaseTaylorSchedule.cuts (x a) (n a) (i a+1)) (p a) (min (j a+1) (p a))) := by sorry

theorem bounded_print {α : Type} [Data α] {z : α → ℕ} (hz : Fast z) :
    Printable (fun a => bounded (z a)) := by sorry

theorem numerators : ∃ f : ℕ × Ix → ℤ, Fast f ∧
    ∀ z p, AccurateReal (-(bounded z)) (f (z,Ix.mk p)) p := by sorry

def numer := Classical.choose numerators
theorem numer_fast : Fast numer := by sorry

def crop (p : ℕ) (z : ℤ) := min z.toNat (2^p)

theorem crop_error {x : ℝ} {z : ℤ} {p : ℕ} (hx : x ∈ Icc (0:ℝ) 1)
    (hz : AccurateReal x z p) : AccurateReal x (crop p z) p := by sorry

end Numeric

def approx (z p : ℕ) := crop p (numer (z,Ix.mk p))

theorem approx_fast {α : Type} [Data α] {z p : α → ℕ} (hz : Fast z) (hp : Small p) :
    Fast (fun a => approx (z a) (p a)) := by sorry

theorem approx_bound (z p : ℕ) : approx z p ≤ 2^p := by sorry

theorem approx_error (z p : ℕ) (ha : reqa (requestAt z) ≤ reqb (requestAt z))
    (hj : nodeAt z < pLevel (reqN (requestAt z))) :
    |sampleAngle z + (approx z p:ℝ)/2^p| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Retained Registers Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full phase-corrected positive-length action, together with the
vacuum and every control label. The actual circuit and its reversed
call list are both exhibited by Receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerShare (Positive)
open InteractionLayerLedger (Guard)
open InteractionLayerGeneral (target multiplier)
open InteractionLayerVoucher (book cap)
open InteractionLayerPrice (Paid)
open QueryPulseThreshold (threshold)
open PhaseLogResult (program)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ h : ℝ} {τ : J → Bits a}

omit [Fintype J] in
theorem legal (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hc : ∀ j, |clock τ j| ≤ 1) (j) :
    -1 ≤ h*clock τ j ∧ h*clock τ j ≤ 0 ∧ D*|h*clock τ j| ≤ (L:ℝ)^r := by sorry

def scriptBase := (TwoGroupsCoherent.coherent (by norm_num : (0:ℝ) ≤ 4)).choose

theorem lemma61 [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hb : scriptBase ≤ L) (h24 : 2*Nat.factorial (3+1) ≤ L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hτ : Function.Injective τ) (hc : ∀ j, |clock τ j| ≤ 1)
    (x : Coeffs X J M d) (b : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1) :
    Receipt V lib N M d D G δ (bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x))
      (bus τ (by omega) b (basis (fun j => h * clock τ j) x))
      (L^3 * credit M L r t a) (Real.exp (-((3:ℝ))*L)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Main Physical Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters
open InteractionLayerGeneral (target dilation analytic multiplier factor device sizeRate)
open InteractionLayerLedger (priceBound Guard)
open QueryPulseThreshold (pulseDegree)
variable {L M d D r t a G N n b : ℕ} {A C δ ε : ℝ}

def power (r t : ℕ) := pulseDegree target 1 (r+1) + 4*(4*(2*t)+51) + 18
def total (r t : ℕ) := 2*(1 + 3 + 2*t + power r t)

theorem book_bound (hL : 88 ≤ L) (hA : dilation A C ≤ L)
    (ha : a ≤ L^t) (r M : ℕ) :
    let H := analytic A C L
    4 * (H^3 * credit M H (r+1) (2*t) a) ≤ M * L^total r t := by sorry

theorem tolerance (A C : ℝ) (L : ℕ) :
    Real.exp (-(3:ℝ)*analytic A C L) ≤ Real.exp (-A*L) := by sorry

def Exact (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ)
    (δ : ℝ) {X : Type} {n : ℕ} (x y : X → Space n) (b : ℕ) (ε : ℝ) : Prop :=
    ∃ m, ∃ hn : n ≤ m, m ≤ n+b ∧
    ∃ c : Circuit m, ∃ k ≤ b, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ b ∧
      (∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d) ∧
      Billed (Extended (Guard (InteractionLayerGeneral.Legal V lib N M d D G δ))) c k ks ∧
      Billed (Extended (Guard (InteractionLayerGeneral.Legal V lib N M d D G δ))) (dagger c) k ks.reverse ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε ∧
        ‖run (dagger c) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ ε

theorem room {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
    {x y : X → Space n} {b' : ℕ} {ε' : ℝ}
    (hx : Receipt V lib N M d D G δ x y b ε) (h : 4*b ≤ b') (he : ε ≤ ε') :
    Exact V lib N M d D G δ x y b' ε' := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete states at the two faces of the loaded alphabet pulse.
These definitions expose the padded slot order and every tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate sizes live_sizes)
open InteractionLayerLink (Branch Strips full phased lift_level lift_regular lift_static
    static_of_cut grow_sector extend_evolution)
open InteractionLayerEvolve (cutWidth cutFrame clocks)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevel (Level)
open InteractionLayerWire (hamiltonian)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ : ℝ} {x y : FullFamily M d X}

def cutState (N : ℕ) (hd : 1 ≤ d) (hm : m ≤ Nat.clog 2 d)
    (rs : Strips M d) (τ : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (a : X → ℂ) (x : FullFamily M d X) :=
  let ho := Slot.ordered_perm M (Slot.widthsAt_perm hd hm)
  let enc := Slot.realize (Slot.bits N) (cutWidth n M d)
    (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) ho
  collect a fun z => enc (cutFrame (Slot.bits N) (clocks (τ z.2)) (ordering M) (full rs z.2)
    m (sizes d m) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem cut_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (Slot.depthGrid V t N D M d m (cutWidth n M d))
      (cutState N hd hm rs τ tag a (phased rs j x))
      (cutState N hd hm rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pulse action after loading an enabled rotation. Both endpoints use
exactly the digit, side and hop mask from the public address. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate)
open InteractionLayerRoute (fullFrame rotating)
open InteractionLayerAddress (readKeys)
open InteractionLayerCommon (index)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ τ : ℝ} {x y : FullFamily M d X}

def turnState (N : ℕ) (hd : 1 ≤ d) (g e j : ℕ) (b : Bool) (en : ℕ → Bool)
    (τ : ℝ) (tag : X × Positive M → Bits n) (a : X → ℂ) (x : FullFamily M d X) :=
  let enc := Slot.realize (Slot.bits N) n (Slot.orderedNodup M (Slot.two_nodup d d))
    (Slot.ordered_one M d)
  collect a fun z =>
    enc (fullFrame (Slot.bits N) (fun _ => if en z.2.val.val then -τ else 0)
      (readKeys (ordering M) e b (index g j) (en z.2.val.val) z.2.val)
      (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem turn_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D)
    {g e j : Fin (bandCount M)} {b : Bool} {en : ℕ → Bool}
    (h : ∀ k : Positive M, RegisterBus.Fired D w m (g,.inl (b,e,j))
      (en k.val.val) τ (x k) (y k)) (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (Slot.depthGrid V t N D M d 0 n)
      (turnState N hd g.val e.val j.val b en τ tag a x)
      (turnState N hd g.val e.val j.val b en τ tag a y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Placing the active plane in a larger control word commutes with
clean padding and preserves the spectator coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

def padded (x : Bits n) (j : Fin m) := if h : j.val < n then x ⟨j.val,h⟩ else false

def clear (τ : Bits a) (i j : Fin a) := if j = i then false else τ j

theorem pad_join (τ : Bits a) (x : Bits n) (j : Fin m) :
    padded (join τ x) j = if h : j.val < a then τ ⟨j.val,h⟩
      else if hx : j.val < a+n then x ⟨j.val-a,by omega⟩ else false := by sorry

theorem pad_insert (s : Bool) (x : Bits (b+n)) (j : Fin m) :
    padded (Control.pack (spliceLayout b n) (fun _ => s) x) j =
      if h : j.val < b then x ⟨j.val,by omega⟩
      else if he : j.val = b then s
      else if h' : j.val < b+(1+n) then x ⟨j.val-1,by omega⟩ else false := by sorry

theorem place_bits (τ : Bits a) (x : Bits (b+n)) (k : Fin a) (hw : b+(1+n) ≤ m) :
    Control.pack (wiring a b k.val m) (clear τ k)
      (padded (Control.pack (spliceLayout b n) (fun _ => τ k) x)) =
    padded (join τ x) := by sorry

theorem place_vector (τ : Bits a) (x : Space (b+n)) (k : Fin a)
    (hw : b+(1+n) ≤ m) (ha : a+(b+n) ≤ a+m) :
    slot (wiring a b k.val m) (clear τ k) (ReachPad hw (insert b n (τ k) x)) =
      ReachPad ha (RectShift.front τ x) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Retained Registers Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact preservation of the selected qubit during the middle circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerNext ShuffleLift CircuitPrinter.Planes
variable {n m : ℕ} {X : Type} {c : Σ l, Circuit l}
    {x : X → Space n} {y : X → Space m} {ε : ℝ}

theorem spectator (s : Bool) (h : PortAction c.2 x y ε) :
    PortAction (attach 1 0 1 c).2
      (fun i => RectShift.front (fun _ : Fin 1 => s) (x i))
      (fun i => RectShift.front (fun _ : Fin 1 => s) (y i)) ε := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological execution with separate public and device lengths.
The third argument to the pulse counter is the fixed time degree.
The case p = 10 is definitionally the original loop printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open EffectiveLibraryBits (Fast)
open SmallUniform (nprod npow)
open scoped Classical

def iterations (N p : ℕ) := InteractionLayerLedger.cycles N p (1+4)

def sweep (U : Family) (p s z : ℕ) :=
  let q := requestOf z
  slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (iterations (reqN q) p)
    (bandSize (reqM q) (reqd q)) z

def script (U : Family) (p s q : ℕ) :=
  stream (reqM q*reqN q^s) (visitCount (reqN q)) (issue (sweep U p s) q)

def mountedScript (A U : Family) (p s q : ℕ) :=
  chain (chain (A q) (script U p s q)) (Slot.undoCall (A q))

def emitter (A U : Family) (p s : ℕ) := dispatch (mountedScript A U p s)

theorem original (A U : Family) (s : ℕ) :
    emitter A U 10 s = machine A U s := by sorry

theorem sweep_at (U : Family) (p s N M d w D a b i j : ℕ) :
    let q := request N M d w D a b
    sweep U p s (placeKey q i j) =
      slab U (M*N^s) (N^6) (iterations N p) (bandSize M d) (placeKey q i j) := by sorry

variable {A U V : Family} {p s N M d w D a b H B : ℕ} {J : ℝ} {lib : Library}

theorem sweep_printed (hu : Printed U) (p s : ℕ) : Printed (sweep U p s) := by sorry

theorem script_printed (hu : Printed U) (p s : ℕ) : Printed (script U p s) := by sorry

theorem emitter_printed (ha : Printed A) (hu : Printed U) (p s : ℕ) :
    Printed (emitter A U p s) := by sorry

theorem issue_width (U : Family) (p s N M d w D a b r : ℕ) :
    (issue (sweep U p s) (request N M d w D a b) r).1 = M*N^s+1 := by sorry

def Bill (V U : Family) (lib : Library) (H p N M d w D a b s B : ℕ) (J : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s+1 ∧ ∃ l, Trace V lib H M d D B J v l

def cost (N M d p s B : ℕ) :=
  let w := M*N^s
  CircuitPrinter.fee w (visitCount N) (slabFee w (N^6) (iterations N p) (bandSize M d) B)

theorem bill_script (h : Bill V U lib H p N M d w D a b s B J) :
    ∃ l, Trace V lib H M d D (cost N M d p s B) J
      (script U p s (request N M d w D a b)) l := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The polynomial price includes all repeated marker gates. The
physical device latency remains independent of the polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical
open InteractionLayerLedger.Comb (band_price)

def degree := QueryPulseThreshold.pulseDegree (1+4+6) 1 10
def tariff (s : ℕ) := (((s+8+2)+degree+2)+6+2)+3+2
def rank (s : ℕ) := tariff s+1

variable {s e a N M d w D x y B r G R t : ℕ} {V A U : Family} {lib : Library} {δ : ℝ}

theorem fee_bound (hn : 4 ≤ N) (hm : 1 ≤ M)
    (hw : w ≤ M*N^e) (hr : r ≤ N^a) (hb : B ≤ M*N^e) :
    fee w r B ≤ M*N^(e+a+2) := by sorry

theorem lift_bound (hm : 0 < N) {k : ℕ} (h : s ≤ k) : M*N^s ≤ M*N^k := by sorry

theorem core_bound (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    coreFee N M d s (M*N^s) ≤ M*N^tariff s := by sorry

theorem rank_ge (s : ℕ) : s ≤ rank s := by sorry

theorem rank_min (s : ℕ) : 3 ≤ rank s := by sorry

def cap (M D N s : ℕ) := max 1 ((M:ℝ)/D)*(N:ℝ)^s

theorem cap_bound (hN : 4 ≤ N) (hs : s ≤ e) : cap M D N s ≤ cap M D N e := by sorry

theorem mounted_bound (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N)
    (ha : Trace V lib N M d D (M*N^s) (cap M D N s) (A (request N M d w D x y)) [])
    (hu : ItemTrace V U lib N M d w D x y s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib N M d D (M*N^rank s) (cap M D N (rank s))
      (mounted A U s (request N M d w D x y)) l := by sorry

theorem pulse_item (n : ℕ → ℕ) (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k, n (itemKey (request N M d w D x y) i j r c k) ≤ M*N^t) :
    ItemTrace V (itemPulse V t n) lib N M d w D x y (t+6) (M*N^(t+6)) (cap M D N (t+6)) := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Register Bus Schedule TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selector uses only binary indices. Computing a selected time also
uses the unary input accuracy. No mesh or pulse list is materialized. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open SmallUniform (nplus nprod npow max_fast small_of_cap)
open Numerics (natural branch)
variable {α : Type} [Data α] {N M d r c s k : α → ℕ}

theorem both {x y : α → Bool} (hx : Fast x) (hy : Fast y) :
    Fast (fun z => x z && y z) := by sorry

variable [Timing]

theorem n_fast (hN : Fast N) : Fast (fun z => n (N z)) := by sorry

theorem fixed (hN : Small N) : Small (fun z => max least (N z)) := by sorry

theorem prec_small (hN : Small N) : Small (fun z => prec (N z)) := by sorry

theorem target_fast (hN : Fast N) (hM : Fast M) (hd : Fast d)
    (hr : Fast r) (hc : Fast c) (hs : Fast s) :
    Fast (fun z => target (N z) (M z) (d z) (r z) (c z) (s z)) := by sorry

theorem active_fast (hN : Fast N) (hM : Fast M) (hd : Fast d)
    (hr : Fast r) (hc : Fast c) (hs : Fast s) (hk : Fast k) :
    Fast (fun z => active (N z) (M z) (d z) (r z) (c z) (s z) (k z)) := by sorry

omit [Timing] in
theorem T_natural (N : ℕ) : T N = ((38*N:ℕ):ℝ) := by sorry

theorem value_printable {b : α → ℝ} (hN : Small N) (h₀ : ∀ z, least ≤ N z)
    (hM : Fast M) (hd : Fast d) (hc : Fast c) (hs : Fast s) (hb : Printable b) :
    Printable (fun z => value (N z) (M z) (d z) (c z) (s z) (b z)) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end
