import Reference.PulseCircuits.RegisterLoadingCut
import Reference.CircuitAssembly.PhysicalIdle
import Reference.PulseCircuits.RetainedRegistersPath
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.AlphabetCircuits.GridRequestTM
import Reference.PulseCircuits.RegisterBusProgram
import Reference.ExteriorPowers.WireOperations
import Reference.Interactions.LedgerChosen

-- Register Loading Patch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tile the on-wire cut controller over a complete bucket. The mux
reads both signed clocks, and takes its selector from the sorted notice.
The data input is the low part of each full shifted word. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open InteractionLayerRoute
open InteractionLayerEvolve (lane)
variable {n N K j w b p : ℕ} {H : DataBank} {F : Bool → ℕ → ℕ} {D : Bool → DataBank}
  {X Y : ℕ → ℕ} {v : ℕ → Bool}

def patchCost (p K j : ℕ) := count (2*p+4) ((K+K)*1+(K+K)*Nat.clog 2 j)
def patchBank (n p K j i : ℕ) := bank (n+patchCost p K j*i) (2*p+4) ((K+K)*1)
def patchPorts (K j i : ℕ) (F : Bool → ℕ → ℕ) (D : Bool → DataBank) :=
  joinAt ((K+K)*1) (maskPort i K F) (digitPort i K (Nat.clog 2 j) D)
def patchRows (n p K j : ℕ) (H : DataBank) (X Y : ℕ → ℕ) (F : Bool → ℕ → ℕ)
    (D : Bool → DataBank) :=
  tile (patchCost p K j) (fun i => runRows (n+patchCost p K j*i) (2*p+4)
    (H i 0) (H i 1) (H i 2) X Y (patchPorts K j i F D))

theorem patch_safe (hh : Available n N 3 H) (hx : Accepts n (2*p+4) X)
    (hy : Accepts n (2*p+4) Y) (hf : ∀ c, Accepts n (N*K) (F c))
    (hd : ∀ c, Available n (N*K) b (D c)) (hj : Nat.clog 2 j ≤ b) :
    Live n (patchCost p K j*N) (patchRows n p K j H X Y F D) := by sorry

theorem patch_before (n p K j N : ℕ) :
    Available (n+patchCost p K j*N) N (InteractionLayerNext.Slot.width p K j) (patchBank n p K j) := by sorry

theorem switch_digits (x : RoutingRecord.Word 2) : RectMark.digits 2 x = BitCircuit.code (switch.symm x) := by sorry

theorem patch_run {h : Fin N → Cell 2} {f : Bool → Fin (N*K) → Cell b} (t : ClockPair p)
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (h i)))
    (hx : Reads v X (code t.1)) (hy : Reads v Y (code t.2))
    (hf : ∀ c (i : Fin (N*K)), v (F c i.val) = (f c i).1)
    (hd : ∀ c (i : Fin (N*K)), Encodes v b (D c i.val) (f c i).2.val) (hj : Nat.clog 2 j ≤ b)
    (hr : Runs n (patchCost p K j*N) (patchRows n p K j H X Y F D) v) (a : Fin N) :
    let r := receive N K h (f false) (f true) a
    Reads v (patchBank n p K j a.val)
      (out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
        (code t.1) (code t.2) (maskInput r) (lowLetters j r)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A full bucket of turns in a single generated network. Starting at
the computed marks, a clock and the letter bank, output all physical
slots, including the masks and the zero-time slots with absent ranks. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open QueryScan (marks Input len)
open QueryCapacity (buckets)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext.Slot (payload payload_at)
open InteractionLayerDynamic (Buffer sheet packet buffer packet_code packet_sign sheet_exact)
open ElementaryFixed (W quant)
open RectMark (digits addr)
variable {S : Type} {n z p d w M N K : ℕ} {A Y : DataBank} {T : ℕ → ℕ}
    {v : ℕ → Bool}

def turnCount (M N K p d : ℕ) :=
  bookCount M N (2*p+4) + shelfCount M N K (Nat.clog 2 d)

def turnRows (n z M N K p d : ℕ) (A : DataBank) (T : ℕ → ℕ) (Y : DataBank) :=
  concatAt (bookCount M N (2*p+4)) (bookRows n z M N K (2*p+4) A (fun _ => T))
    (shelfRows (n+bookCount M N (2*p+4)) z M N K (Nat.clog 2 d) A Y)

def turnCell (n z M N K p d a : ℕ) :=
  let t := n+bookCount M N (2*p+4)
  let b := Nat.clog 2 d
  joinAt (2*p+4+(1+(K+K)*1))
    (joinAt (2*p+4) (beyond 1 (bookCell n M N (2*p+4) a))
      (joinAt 1 (fun _ => z) (maskPort a K (shelfFlag t M N K b))))
    (digitPort a K b (shelfWord t M N K b))

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
  (ht : Accepts n (2*p+4) T) (hy : Available n (2*M) (Nat.clog 2 d) Y)
include hz ha ht hy

theorem turn_safe (N K : ℕ) :
    Live n (turnCount M N K p d) (turnRows n z M N K p d A T Y) := by sorry

theorem turn_before (N K : ℕ) : Available (n+turnCount M N K p d) N
    (InteractionLayerNext.Slot.width p K d) (turnCell n z M N K p d) := by sorry

end

def turnCode (r : Buffer N p K d) (a : Fin N) : Bits (InteractionLayerNext.Slot.width p K d) :=
  let u := sheet r a
  join (join (digits (2*p+4) u.1) (join (code false) (masks u.2.1 u.2.2.1)))
    ((GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 d))).symm
      (fun i => digits (Nat.clog 2 d) (u.2.2.2 i)))

theorem turn_eq {q : Input (2*M) w} (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    turnCode (buffer q (quant p t) (x ∘ e) K N) a = payload
      (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,a.val⟩ := by sorry

theorem turn_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (t : W p) (x : Tableaux.Word (2*M) d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (ht : Reads v T (code t))
    (hy : ∀ i : Fin (2*M), Reads v (Y i.val) (code (x i)))
    (hr : Runs n (turnCount M N K p d) (turnRows n z M N K p d A T Y) v) (a : Fin N) :
    Reads v (turnCell n z M N K p d a.val) (turnCode (buffer q t x K N) a) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Cost TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printer uses binary arithmetic on M and the three word widths. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
variable {M t s : ℕ → ℕ}

theorem extent_fast (hm : Fast M) (ht : Fast t) :
    Fast (fun q => extent (M q) (t q)) := by sorry

theorem price_fast (hm : Fast M) (hs : Fast s) : Fast (fun q => price (M q) (s q)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Return TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary slot addresses and a common price for the inverse join. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast bits_fast)
open RegisterLoading (price extent restoreCost indexCount_fast pullCount_fast lookupFlag_fast
  lookupBank_fast pick_fast indexRows_fast indexCell_fast pullRows_fast stripePort_fast conj_fast)
open QueryKey (bits)

theorem return_rate {M K j d s : ℕ} (hm : 0 < M) (hw : extent M (Nat.clog 2 j) ≤ s)
    (hd : bits d ≤ s) : returnCount M K j d ≤ 22*price M s := by sorry

variable {n z M K j d p i : ℕ → ℕ} {A B X : ℕ → DataBank} {c : ℕ → Bool}

theorem rawCost_fast (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => restoreCost (M q) (K q) (j q)) := by sorry

theorem rawRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hk : Fast K) (hj : Fast j)
    (hp : Fast p) (ha : BinaryBank A) (hb : BinaryBank B) (hc : Fast c) :
    TableRows (fun q =>
      RegisterLoading.restoreRows (n q) (z q) (M q) (K q) (j q) (p q) (A q) (B q) (c q)) := by sorry

theorem rawFlag_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    TableBits (fun q => RegisterLoading.restoreFlag (n q) (M q) (K q) (j q)) := by sorry

theorem rawWord_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) :
    BinaryBank (fun q => RegisterLoading.restoreWord (n q) (M q) (K q) (j q)) := by sorry

theorem returnCount_fast (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    Fast (fun q => returnCount (M q) (K q) (j q) (d q)) := by sorry

theorem mid_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    Fast (fun q => returnMid (n q) (M q) (K q) (j q) (d q)) := by sorry

theorem returnFlag_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    TableBits (fun q => returnFlag (n q) (M q) (K q) (j q) (d q)) := by sorry

theorem returnBank_fast (hn : Fast n) (hm : Fast M) (hk : Fast K) (hj : Fast j) (hd : Fast d) :
    BinaryBank (fun q => returnBank (n q) (M q) (K q) (j q) (d q)) := by sorry

theorem returnRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hk : Fast K) (hj : Fast j)
    (hd : Fast d) (hp : Fast p) (ha : BinaryBank A) (hb : BinaryBank B)
    (hx : BinaryBank X) (hc : Fast c) : TableRows (fun q =>
      returnRows (n q) (z q) (M q) (K q) (j q) (d q) (p q) (A q) (B q) (X q) (c q)) := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Main Physical Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two-word public request uses the last two fields for the
rescaling budget and the number of retained clock wires. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open CircuitPrinter (step Family)
open CircuitPrinter.Planes (register)
open InteractionLayerGeneral (Calls eq61)
open QueryPhysical (Library)
open InteractionLayerShare (Positive)
variable {N M d w D B a G R t b : ℕ} {T V : Family}
  {H δ ε : ℝ} {lib : Library} {J : Type} [Fintype J] {τ : J → Bits a}

def driver (T : Family) (q : ℕ) :=
  wrap (reqM q) (reqd q) (reqb q) (rotor (reqb q) (shift (reqD q) (reqa q))
    (T (address (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q))))

theorem driver_print (hp : Printed T) : Printed (driver T) := by sorry

theorem driver_eq (T : Family) (N M d w D B a : ℕ) :
    driver T (request N M d w D B a) =
      wrap M d a (rotor a (shift D B) (T (address N M d w D B a))) := by sorry

def driverCost (M N a b : ℕ) := a + M*N^4 + b + (a + M*N^4)

theorem driver_charge (hi : Installed V lib N M D G R δ)
    (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : 1 ≤ d) (hj : d ≤ D) (hd' : Nat.clog 2 d ≤ N^2)
    {l : List ℕ} (h : Trace V lib N M d D b H (T (address N M d w D B a)) l) :
    let c := driver T (request N M d w D B a)
    Calls V lib N M d D G (driverCost M N a b) δ c ∧
      Trace V lib N M d D (driverCost M N a b) H c l ∧
      Trace V lib N M d D (driverCost M N a b) H (Slot.undoCall c) l.reverse := by sorry

theorem charge_bound (hm : 1 ≤ M) (hn : 4 ≤ N) (ht : 4 ≤ t) (ha : a ≤ N^t) :
    driverCost M N a (M*N^t) ≤ M*N^(t+2) := by sorry

theorem reverse_step {c : Σ n, Circuit n} {n : ℕ} {u v : Space n}
    (h : step c u v ε) : step c u v ε ∧ step (Slot.undoCall c) v u ε := by sorry

theorem driver_run (hB : 0 < B) (ht : Function.Injective τ)
    (hm : ∀ j, magnitude τ j ≤ 1) (hc : ∀ j, (D:ℝ)*magnitude τ j ≤ B)
    (hd : 1 ≤ d) (x : Raw J M d) (hx : ‖ordered τ hd x (fun _ => 0)‖ ≤ 1)
    (hs : ∀ ρ : J → Bits a, Function.Injective ρ → (∀ j, |clock ρ j| ≤ 1) →
      ‖register ρ hd x (fun _ => 0)‖ ≤ 1 →
      step (T (address N M d w D B a)) (register ρ hd x (fun _ => 0))
        (register ρ hd x (fun j => -((1:ℝ)/denominator D B) * clock ρ j)) ε) :
    let c := driver T (request N M d w D B a)
    let u := ordered τ hd x (fun _ => 0)
    let v := ordered τ hd x (fun j => -magnitude τ j)
    step c u v ε ∧ step (Slot.undoCall c) v u ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Row Recursion Print Planes Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete traversal of the physical list at a single accelerated
time slice. Every label uses the same gate address. Only the stored
vector needs to have norm at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (err)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus.Schedule (Timing lanes)
open scoped Classical

variable [Timing] {X J : Type} {a N M d D w s l h₀ r A B : ℕ}
  {U : Family} {τ : J → Bits a} {ε : ℝ}

theorem scaled_trace_norm {u : ℕ → ℕ → ℝ} {f : ℕ → FullFamily M d X}
    (h : ScaledTrace a N M d D w r u f)
    {t : ℕ} (ht : t ≤ iterations N Timing.power * lanes M d) (k : Positive M) (x : X) :
    ‖f t k x‖ = ‖f 0 k x‖ := by sorry

variable [Fintype J] {x y : J → FullFamily M d X} {u : ℕ → ℕ → ℕ → ℝ}

theorem scaled_sweep (ht : Function.Injective τ) (hd : 2 ≤ d) (z : J → X → ℂ) (v : J → X)
    (hw : a + Order.compactSize M d ≤ M*N^s+1)
    (hx : ‖plane τ (by omega : 1 ≤ d) z x v‖ ≤ 1)
    (h : ScaledTrack τ N M d D w u x y)
    (hu : ScaledUnitStep (d:=d) τ U (request N M d w D A B) l h₀ N M w D s (by omega) ε u X) :
    step (sweep U Timing.power s (placeKey (request N M d w D A B) l h₀))
      (plane τ (by omega : 1 ≤ d) z x v) (plane τ (by omega) z y v)
      ((N:ℝ)^6*(iterations N Timing.power*(bandSize M d*ε) + err N (1+4))) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Play
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The endpoint of the signed chronological program on every raw
column. The analytic defect is relative to the coefficient norm of
each length and label, so there is no loss from summing over labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model PrefixCoordinates QuerySegmentsTargets
open InteractionLayerLedger (output)
open MainPhysical.Digital (Raw)
open InteractionLayerGeneral (plane_relative)
open RetainedRegisters (amplitude)
open scoped Classical Matrix
variable {J : Type} [Fintype J] {M d a N : ℕ} [Nonempty (Fin d)] {τ : J → Bits a}

theorem play_error (ht : Function.Injective τ) (hN : 1 ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (q : Raw J M d) (f : J → ℝ) (hf : ∀ j, f j ∈ Set.Icc (-1:ℝ) 0)
    (hx : ‖register τ (by omega) q (fun _ => 0)‖ ≤ 1) :
    ‖play τ (by omega) q (fun j => phaseList N (f j)) -
      register τ (by omega) q f‖ ≤ Real.exp (-5*N) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integration of the signed visit loop. The upper bound is for the
actual tape at the public key, including each cleanup and adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open QueryPhysical (Library)
open RegisterBus.Schedule (Timing least)
open InteractionLayerGeneral (TurnLayout CutLayout Bill Calls amount)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
    {N M d w D α β G R t a : ℕ}

structure Config (V B : Family) (lib : Library)
    (N M d w D α β G R t a : ℕ) (δ : ℝ) : Prop where
  installed : Installed V lib N M D G R δ
  size : G ≤ N^t
  exponent : 11 ≤ t
  clock : least ≤ N
  bits : Slot.bits 1 ≤ N
  length : a ≤ N^t
  labels : 2 ≤ d
  sites : M ≤ D^2
  width : w ≤ D
  letters : d ≤ D
  sites_bound : (M:ℝ) ≤ Real.exp N
  cap_bound : (D:ℝ) ≤ Real.exp N
  visits : phaseCeiling ≤ N
  budget : precision Timing.power t ≤ N
  tables : ∀ i j r c k, boundedAt B (itemKey (request N M d w D α β) i j r c k) (M*N^t)
  turns : TurnLayout B N N M d w D α β (Nat.le_trans (by decide) labels)
  cuts : CutLayout B N N M d w D α β (Nat.le_trans (by decide) labels)

namespace Config

variable (h : Config V B lib N M d w D α β G R t a δ)
include h

theorem hd : 1 ≤ d := by sorry

theorem hm : 0 < M := by sorry

theorem hn : 4 ≤ N := by sorry

theorem bound : (d:ℝ) ≤ Real.exp N := by sorry

theorem width_in (i j r c k : ℕ) (u : ℕ → ℝ) :
    let z := itemKey (request N M d w D α β) i j r c k
    (item V B u t a z).1 ≤ M*N^Planes.exponent t+1 ∧
    ∃ l, Trace V lib N M d D (M*N^Planes.exponent t) (cap M D N (Planes.exponent t))
      (item V B u t a z) l := by sorry

theorem room : a + Order.compactSize M d ≤ M*N^Planes.exponent t+1 := by sorry

theorem billed (u : ℕ → ℝ) :
    Bill V (item V B u t a) lib N Timing.power N M d w D α β (Planes.exponent t)
      (M*N^Planes.exponent t) (cap M D N (Planes.exponent t)) := by sorry

theorem digital_trace (u : ℕ → ℝ) :
    let q := Nat.pair (request N M d w D α β) a
    let y := amount Timing.power (Planes.exponent t)
    let v := digital V B u t Timing.power (Planes.exponent t) q
    Calls V lib N M d D G (M*N^y) δ v ∧
      ∃ l, Trace V lib N M d D (M*N^y) (cap M D N y) v l := by sorry

end Config

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both signed phase sweeps and the middle pulse are taken from the
same item address, with the same retained tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (registerWidth)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus (Fired itemPhase changed)
open RegisterBus.Clock (header)
open scoped Classical

variable (L : ℕ) {N M d w D m t G R : ℕ} {V : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X} {en : ℕ → Bool}

theorem turn_phase (hm : 0 < M) (hd : 1 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M)) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase (registerWidth L) back z).2
      (turnBus (L*N) en τ hd α x) (turnBus (L*N) en τ hd α x) 0 := by sorry

theorem cut_phase (hm : 0 < M) (hd : 2 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) {rs : InteractionLayerLink.Strips M d}
    (ha : Panel.Assigned rs en l.val) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase (registerWidth L) back z).2
      (cutBus (L*N) l.val en τ (by omega : 1 ≤ d) α x)
      (cutBus (L*N) l.val en τ (by omega) α (changed rs p back x)) 0 := by sorry

variable {P : ℕ}

theorem largePulse_eq (V : Family) (t : ℕ) (n : ℕ → ℕ)
    (P N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    largePulse V P t n z =
      Slot.depthGrid V t (multiplier P*N) D M d (depth M d k) (n z) := by sorry

theorem turn_device (hi : Installed V lib (multiplier P*N) M D G R δ) (hg : G ≤ (multiplier P*N)^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (largePulse V P t (retainAt (registerWidth (multiplier P))) z)
      (turnTarget (multiplier P*N) g.val e.val l.val side en τ hd α x)
      (turnTarget (multiplier P*N) g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits (multiplier P*N)) M d D δ) := by sorry

theorem cut_device (hi : Installed V lib (multiplier P*N) M D G R δ) (hg : G ≤ (multiplier P*N)^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (hk : l.val % Nat.clog 2 d ≤ Nat.clog 2 d)
    {rs : InteractionLayerLink.Strips M d} (ha : Panel.Assigned rs en l.val)
    (hb : ∀ k, InteractionLayerLink.Branch D w p (rs k)
      (if en k.val.val then -τ else 0) (x k) (y k)) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (largePulse V P t (retainAt (registerWidth (multiplier P))) z)
      (cutPacked (multiplier P*N) l.val en τ hd hk rs α (changed rs p true x))
      (cutPacked (multiplier P*N) l.val en τ hd hk rs α (changed rs p true y))
      (QueryPhysical.accuracy (Slot.bits (multiplier P*N)) M d D δ) := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Interaction Layer General Transmit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode the actual padded clock address into the length, time,
enable and arm bits consumed at the two loaded ports. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (least active rowClock width)
open InteractionLayerLedger.Comb (enumerate)
open scoped Classical

open RegisterBus.Schedule (Timing)
variable [Timing] (L : ℕ) {M d N : ℕ} {X : Type}

attribute [local irreducible] RegisterBus.Schedule.active RegisterBus.Schedule.rowClock
  RegisterBus.Schedule.table RegisterBus.Schedule.limit Prepare.alphabet RegisterBus.Schedule.width

theorem prepare (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (bus (L*N) (cell M d s / Nat.clog 2 d) (if isTurn M d s then fun _ => false else en)
        en τ hd α x) 0 := by sorry

theorem prep_turn (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (turnBus (L*N) (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by sorry

theorem prep_cut (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.Wide.ready L u z).2 (packed hd α x)
      (cutBus (L*N) l.val (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Retained Registers Adapter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete output fields after one indexed, bit-controlled load. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open Model InteractionLayerNext CircuitPrinter
open RegisterBus.Schedule
open NandCompiler (join zeros)
open InteractionLayerShare (Positive FullFamily collect)
open Selection (line row adapter)
variable [Timing] {q i t : ℕ} {X : Type}

def presented (q i : ℕ) (s : Bool) (u : ℕ → ℝ) (hd : 1 ≤ Prepare.alphabet q)
    (b : X → ℂ) (x : FullFamily (limit q) (Prepare.alphabet q) X) :=
  collect b (RegisterBus.packed hd
    (fun l => Panel.value (limit q) (Prepare.path q) (mask q) l.val.val)
    (fun z => header u q i s z.2.val) x)

theorem header_zero (u : ℕ → ℝ) (q i : ℕ) (s : Bool) :
    header u q i s 0 = zeros (width q) := by sorry

theorem adapter_eq (q : ℕ) (hm : 0 < limit q) (T Z : RegisterBus.Clock.Plan) :
    panel q T Z = adapter (limit q) (Prepare.alphabet q) (Prepare.path q)
      (width q) (mask q) T Z := by sorry

theorem action (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t) (s : Bool)
    (hm : 0 < limit q) (hd : 1 ≤ Prepare.alphabet q)
    (b : X → ℂ) (x : FullFamily (limit q) (Prepare.alphabet q) X) :
    PortAction (physical t u (Nat.pair q i)).2
      (fun z => line (limit q) (Prepare.alphabet q) s (InteractionLayerGeneral.packed hd b x z))
      (fun z => RectShift.front (fun _ : Fin 1 => s) (presented q i s u hd b x z)) 0 := by sorry

end FourierSchur.RetainedRegisters.Address

end
end

-- Interaction Layer General Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The phase query positions used by the nominal device (time degree
ten). Only the unflagged physical item requires a local calculation.
The width of each such item is taken from its own occurrence bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (lanes active prec Track)
open scoped Classical

variable {V U : Family} {N M d w D a b t K s G R : ℕ} {lib : Library} {δ : ℝ}

def Firing (U : Family) (N M d w D a b : ℕ) (δ : ℝ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10) →
    ∃ u : ℕ → ℕ → ℕ → ℝ,
      (∀ x : FullFamily M d (UnitInput M d w), (∀ k t, QueryNarrow.Supported w (x k t)) →
        Track N M d D w (-(D:ℝ)*z) u x (advance z x)) ∧
      ∀ r < N^6, ∀ c < ticks N, ∀ l : Fin (lanes M d),
        ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
        (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
          (active N M d r c l.val k.val.val) (u r c l.val) (x k) (y k)) →
        (∀ i, ‖wave hd α x i‖ ≤ 1) →
        ∀ t, step (U (itemKey (request N M d w D a b) i j r c l.val))
          (packed hd α x t) (packed hd α y t) (slotError N M d D δ)

theorem visits_of_firing [Nonempty (Fin d)] (hi : Installed V lib N M D G R δ)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : 2 ≤ d) (hj : d ≤ D)
    (hD : (D:ℝ) ≤ Real.exp N) (hs : 4 ≤ s)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10)
    (hb : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hf : Firing U N M d w D a b δ (by omega)) :
    Visits U N M d w D a b s (by omega) := by sorry

def Raw (V U : Family) (t K s : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s) ∧
    Firing U N M d w D a b δ (by omega)

theorem steps (hs : 4 ≤ s) (h : Raw V U t K s) :
    MainPhysical.steps V U t K s := by sorry

theorem issued (hu : Printed U) (hs : 4 ≤ s) (h : Raw V U t K s) :
    let T := printedLayer U s
    let B := max K phaseCeiling
    Printed T ∧ MainPhysical.Ordered V T t B (rank s) ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t B (rank s) ∧
    Rows52 V (MainPhysical.interpret T) t B (rank s) ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Turn TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary access to the generated row-major turn bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits

variable {n z M N K p d : ℕ → ℕ} {A Y : ℕ → DataBank} {T : ℕ → ℕ → ℕ}

theorem precision_fast (hp : Fast p) : Fast (fun i => 2*p i+4) := by sorry

theorem turnWidth_fast (hp : Fast p) (hk : Fast K) (hd : Fast d) :
    Fast (fun q => InteractionLayerNext.Slot.width (p q) (K q) (d q)) := by sorry

theorem turnCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d) :
    Fast (fun i => turnCount (M i) (N i) (K i) (p i) (d i)) := by sorry

theorem turnRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hp : Fast p) (hd : Fast d) (ha : BinaryBank A) (ht : TableBits T)
    (hy : BinaryBank Y) : TableRows (fun i =>
      turnRows (n i) (z i) (M i) (N i) (K i) (p i) (d i) (A i) (T i) (Y i)) := by sorry

theorem turnCell_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hp : Fast p) (hd : Fast d) : BinaryBank (fun i =>
      turnCell (n i) (z i) (M i) (N i) (K i) (p i) (d i)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Main Physical Empty
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained digit field is an input, including when the payload is empty.
There are no device calls and no work gates in this branch. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters EffectiveLibraryBits
open CircuitPrinter (step Family)
open CircuitPrinter.Planes (original)
open InteractionLayerGeneral (Calls)
open QueryPhysical (Library)
open SmallUniform (nplus nprod)
open EffectiveLibraryBinary (nat_eq)
variable {N M d w D B a G b : ℕ} {T V : Family}
  {H δ ε : ℝ} {lib : Library} {J : Type} [Fintype J] {τ : J → Bits a}

def rest (M d a : ℕ) : Σ n, Circuit n := ⟨a + Order.pairSize M d,[]⟩

def resting (q : ℕ) := rest (reqM q) (reqd q) (reqb q)

theorem resting_printed : Printed resting := by sorry

def exceptional (q : ℕ) := decide (reqM q = 0) || decide (reqd q = 1)
def complete (T : Family) := pick exceptional resting T

theorem complete_printed (ht : Printed T) : Printed (complete T) := by sorry

theorem complete_key (T : Family) (N M d w D B a : ℕ) :
    complete T (request N M d w D B a) =
      if M = 0 ∨ d = 1 then rest M d a else T (request N M d w D B a) := by sorry

theorem original_idle (h : M = 0 ∨ d = 1) (x : Raw J M d) (f : J → ℝ) (j : J) :
    original (X:=Unit) x f j = original x (fun _ => 0) j := by sorry

theorem ordered_idle (h : M = 0 ∨ d = 1) (τ : J → Bits a) (hd : 1 ≤ d)
    (x : Raw J M d) (f : J → ℝ) :
    ordered τ hd x f = ordered τ hd x (fun _ => 0) := by sorry

theorem rest_calls (M d a : ℕ) :
    Calls V lib N M d D G b δ (rest M d a) := by sorry

theorem rest_step (he : 0 ≤ ε) (x : Space (a + Order.pairSize M d)) :
    step (rest M d a) x x ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Retained Registers Tick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two alphabet cases see the same selected, signed pulse value. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing least active rowClock width node_active)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerGeneral (packed turnBus cutBus)
open Address (mask header physical presented)
open scoped Classical
variable [Timing] {M d N t l : ℕ} {X : Type}

def source (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) :=
  fun z => line M d s (packed hd a x z)

def target {m : ℕ} (s : Bool) (x : X → Space m) :=
  fun z => RectShift.front (fun _ : Fin 1 => s) (x z)

theorem metadata (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by sorry

theorem stamp (u : ℕ → ℝ) (b : Bool) (q i : ℕ) (k : Fin (RegisterBus.Schedule.limit q+1)) :
    header u q i b k = NandCompiler.join (BitCircuit.code k)
      (RegisterBus.Clock.pair (RegisterBus.Schedule.digits q) (RegisterBus.Schedule.enabled q k.val)
        (if RegisterBus.Schedule.enabled q k.val then delay b i (u (CircuitPrinter.extend q)) else 0)) := by sorry

attribute [local irreducible] Address.physical RegisterBus.Schedule.active
  RegisterBus.Schedule.limit Prepare.alphabet Address.mask delay

theorem prepare_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (β : Bool) (hl : l ≤ N^t)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := delay β l (rowClock u q i j r c s)
    PortAction (Address.physical t u (Nat.pair z l)).2 (source β hd α x)
      (target β (InteractionLayerGeneral.bus N (cell M d s / Nat.clog 2 d)
        (if isTurn M d s then fun _ => false else en) en τ hd α x)) 0 := by sorry

variable {l' : ℕ}

theorem prep_turn_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (β : Bool) (hl : l' ≤ N^t) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Address.physical t u (Nat.pair z l')).2 (source β hd α x)
      (target β (turnBus N (active N M d r c s) (delay β l' (rowClock u q i j r c s)) hd α x)) 0 := by sorry

theorem prep_cut_bit (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (β : Bool) (hl : l' ≤ N^t) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Address.physical t u (Nat.pair z l')).2 (source β hd α x)
      (target β (cutBus N l.val (active N M d r c s) (delay β l' (rowClock u q i j r c s)) hd α x)) 0 := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Interaction Layer General Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock words of the compiled feeder supply the mathematical
trajectory. Only one local use of the actual load/pulse/unload list
remains in the interface below. Neither trajectories nor interpolation
or composition estimates are inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily)
open RegisterBus (Fired)
open RegisterBus.Schedule (lanes active prec least Good rowClock)
open scoped Classical

variable {V U B : Family} {lib : Library} {N M d w D a b G R t K : ℕ}
  {δ : ℝ} {u : ℕ → ℝ}

def Signal (U : Family) (u : ℕ → ℝ) (N M d w D a b : ℕ) (δ : ℝ) (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  ∀ i j, j < pLevel N → ∀ r < N^6, ∀ c < ticks N, ∀ l : Fin (lanes M d),
    ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
        (active N M d r c l.val k.val.val) (rowClock u q i j r c l.val) (x k) (y k)) →
      (∀ x₀, ‖wave hd α x x₀‖ ≤ 1) →
      ∀ x₀, step (U (itemKey q i j r c l.val)) (packed hd α x x₀) (packed hd α y x₀)
        (slotError N M d D δ)

theorem actual_clock [Nonempty (Fin d)] (hu : Good funded u) (hN : least ≤ N)
    (hd : 1 ≤ d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hab : a ≤ b) (hs : Signal U u N M d w D a b δ hd) : Firing U N M d w D a b δ hd := by sorry

def Load (V B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    (∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) ∧
    ∀ u, Good funded u →
      Signal (CircuitPrinter.current V B u t) u N M d w D a b δ (by omega)

theorem clocked (ht : 10 ≤ t) (hu : Good funded u) (hl : Load V B t K) :
    Raw V (CircuitPrinter.current V B u t) t (max K (Slot.bits 1)) (t+17) := by sorry

theorem generated (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, Good funded u ∧
    let T := printedLayer (CircuitPrinter.current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := rank (t+17)
    Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t J e ∧
    Rows52 V (MainPhysical.interpret T) t J e ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Patch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary wire access and charge for a bank of clock selectors and
letter masks, including the possibly truncated last bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading
open A2TM EffectiveLibraryBits SmallUniform InteractionLayerWindow

theorem patch_rate {M N K : ℕ} (hn : N ≤ 4*M/K) (p j : ℕ) :
    patchCost p K j*N ≤ M*(4*(17+6*p)+16*(1+Nat.clog 2 j)) := by sorry

variable {n p K j : ℕ → ℕ} {H : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}
    {F : ℕ → Bool → ℕ → ℕ} {D : ℕ → Bool → DataBank}

theorem patchCost_fast (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => patchCost (p q) (K q) (j q)) := by sorry

theorem patchBank_fast (hn : Fast n) (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    BinaryBank (fun q => patchBank (n q) (p q) (K q) (j q)) := by sorry

theorem patchRows_fast (hn : Fast n) (hp : Fast p) (hk : Fast K) (hj : Fast j)
    (hh : BinaryBank H) (hx : TableBits X) (hy : TableBits Y)
    (hf : ∀ c, TableBits (fun q => F q c)) (hd : ∀ c, BinaryBank (fun q => D q c)) :
    TableRows (fun q => patchRows (n q) (p q) (K q) (j q) (H q) (X q) (Y q) (F q) (D q)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Turn Rule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete physical wire rule for a whole dyadic turn bucket,
with the marked sites and time packed before the data and with no
extra parameter or history in its output coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading.Turn
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open QueryScan (Input marks len)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext.Slot (payload)
open QueryCapacity (buckets)
open ElementaryFixed (W quant)
variable {S : Type} {a p b w d M K N : ℕ} {v : ℕ → Bool}

def header (M p : ℕ) := 2*p+4 + (2*M)*markWidth (2*M)
def start (M p d : ℕ) := header M p + (2*M)*Nat.clog 2 d
def finish (N K p d : ℕ) := N*InteractionLayerNext.Slot.width p K d
def steps (M N K p d : ℕ) := 2 + turnCount M N K p d

def rule (M N K p d : ℕ) : WireRule (start M p d) (finish N K p d) (steps M N K p d) :=
  let z := start M p d
  let A := wordAt (2*p+4) (markWidth (2*M))
  let Y := wordAt (header M p) (Nat.clog 2 d)
  have ha : Available (z+2) (2*M) (markWidth (2*M)) A :=
    raiseBank (wordAt_before _ _ _) (by unfold z start header; omega)
  have ht : Accepts (z+2) (2*p+4) id := (seq_safe _).weaken (by unfold z start header; omega)
  have hy : Available (z+2) (2*M) (Nat.clog 2 d) Y :=
    raiseBank (wordAt_before _ _ _) (Nat.le_add_right _ _)
  { rows := concatAt 2 firstPair (turnRows (z+2) z M N K p d A id Y)
    taps := interleave (InteractionLayerNext.Slot.width p K d) (turnCell (z+2) z M N K p d)
    live := concat_safe (firstPair_safe z) (turn_safe le_rfl ha ht hy N K)
    before := by
      rw [steps,← Nat.add_assoc]
      exact interleave_safe (turn_before le_rfl ha ht hy N K) }

def hot {n w : ℕ} (x : Fin n → Bits w) := (GridTensorCore.read (Hot.rows n w)).symm x

theorem hot_at {n : ℕ} {x : Fin n → Bits w} (h : AtBits v a (hot x)) (i : Fin n) :
    Reads v (wordAt a w i.val) (x i) := by sorry

def data (q : Input (2*M) w) (t : W p) (x : Tableaux.Word (2*M) d) : Bits (start M p d) :=
  join (join (code t) (hot (fun i => code (marks q i)))) (hot (fun i => code (x i)))

def result (N K p : ℕ) (hd : 1 ≤ d) (q : Input (2*M) w) (t : ℝ) (e : Fin (2*M) ≃ S)
    (x : S → Fin d) : Bits (finish N K p d) :=
  hot (fun a : Fin N =>
    payload (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,a.val⟩)

theorem rule_maps (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : N ≤ 4*M/K) (t : ℝ) (e : Fin (2*M) ≃ S)
    (x : S → Fin d) : (rule M N K p d).Maps (data q (quant p t) (x ∘ e))
      (result N K p hd q t e x) := by sorry

theorem steps_bound (hm : 0 < M) (hn : N ≤ 4*M/K) (p d : ℕ) :
    steps M N K p d ≤ 2+26*price M (extent M (2*p+4+Nat.clog 2 d)) := by sorry

end FourierSchur.RegisterLoading.Turn

end
end

-- Retained Registers One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Action of one actual bit-controlled time cell. The central physical
circuit is common to both values of the selected qubit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open InteractionLayerGeneral (Pointwise TurnLayout CutLayout turn_phase cut_phase cut_rows
  turn_device cut_device changed_cancel)
open scoped Classical
variable {V B : Family} {δ : ℝ} {t : ℕ} {u : ℕ → ℝ}

theorem middle {X : Type} {m l z : ℕ}
    {u v i j : X → Space m} {a b : X → Space l}
    (h₁ : PortAction (itemPhase width true z).2 u i 0)
    (h₂ : PortAction (itemPhase width false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (itemPulse V (t+2) (retainAt width) z) a b δ) :
    Pointwise (Planes.middle V B t z) u v δ := by sorry

variable [Timing]

theorem wrap {X : Type} {m n z l : ℕ} {β : Bool}
    {x y : X → Space n} {v v' : X → Space m}
    (h : PortAction (Address.physical t u (Nat.pair z l)).2 x (target β v) 0)
    (g : PortAction (Address.physical t u (Nat.pair z l)).2 y (target β v') 0)
    (hf : Pointwise (Planes.middle V B t z) v v' δ) :
    Pointwise (Planes.one V B u t (Nat.pair z l)) x y δ := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Interaction Layer General Broadcast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute a complete physical cell from the two exact loader actions.
Single-point propagation is sufficient because the points are arbitrary
coherent input amplitudes, including the vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing registerWidth active rowClock prec)
open InteractionLayerLedger (wave)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open scoped Classical

variable {N M d w D t G R K a b : ℕ} {V A B : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X}

theorem whole {P n m l z : ℕ} {W : ℕ → ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (itemPhase W true z).2 u i 0)
    (h₂ : PortAction (itemPhase W false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (largePulse V P (t+2) (retainAt W) z) a b δ) :
    Pointwise (assembly V A B P t W z) x y δ := by sorry

variable [Timing]
open RegisterBus.Schedule (lanes least Good)

def Signal (U : Family) (u : ℕ → ℝ) (N H M d w D a b : ℕ) (δ : ℝ) (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  ∀ i j, j < pLevel N → ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ l : Fin (lanes M d),
    ∀ x y : FullFamily M d (UnitInput M d w), ∀ α : UnitInput M d w → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm l)
        (active N M d r c l.val k.val.val) (rowClock u q i j r c l.val) (x k) (y k)) →
      (∀ x₀, ‖wave hd α x x₀‖ ≤ 1) →
      ∀ x₀, step (U (itemKey q i j r c l.val)) (packed hd α x x₀) (packed hd α y x₀)
        (slotError H M d D δ)

def driver (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  assembly V (Prepare.Wide.ready (multiplier Timing.power) u) B Timing.power t
    (registerWidth (multiplier Timing.power))

theorem current_action (hn : least ≤ N) (hi : Installed V lib (multiplier Timing.power*N) M D G R δ) (hg : G ≤ (multiplier Timing.power*N)^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : TurnLayout B (multiplier Timing.power*N) N M d w D a b (by omega)) (hc : CutLayout B (multiplier Timing.power*N) N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (driver V B u t) u N (multiplier Timing.power*N) M d w D a b δ (by omega) := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Register Loading Cut Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One generated cut bucket. After the site preprocessing, only marks,
notice words, shifted letters and two clocks are read. All slot bits
are then computed by sorted joins and a local clock/letter multiplexer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open BitCircuit (code)
open InteractionLayerRoute (Keys Cell times notices shifts readRows search)
open InteractionLayerNext.Slot (payload)
open InteractionLayerEvolve (fiber lane signAt cutBits)
open QueryScan (marks len)
open QueryKey (Layer Static bits)
open QueryCapacity (buckets)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
variable {S : Type} [Fintype S] [DecidableEq S] {n u M N K j d m p : ℕ}
  {A H D : DataBank} {X Y : ℕ → ℕ} {v : ℕ → Bool}
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
  {z : Keys (2*M) d}

def cutCost (M N K p d j : ℕ) :=
  bookCount M N 2 + (shelfCount M N K (bits d) + patchCost p K j*N)
def cutBase (n M N K d : ℕ) := n+bookCount M N 2 + shelfCount M N K (bits d)
def cutRows (n u M N K p d j : ℕ) (A H D : DataBank) (X Y : ℕ → ℕ) :=
  let r := n+bookCount M N 2
  concatAt (bookCount M N 2) (bookRows n u M N K 2 A H)
    (concatAt (shelfCount M N K (bits d)) (shelfRows r u M N K (bits d) A D)
      (patchRows (cutBase n M N K d) p K j (bookCell n M N 2) X Y
        (shelfFlag r M N K (bits d)) (shelfWord r M N K (bits d))))
def cutBank (n M N K p d j : ℕ) := patchBank (cutBase n M N K d) p K j

theorem cut_safe (hu : u+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n (2*M) 2 H) (hd : Available n (2*M) (bits d) D)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y)
    (hj : j ≤ d) (N K : ℕ) : Live n (cutCost M N K p d j) (cutRows n u M N K p d j A H D X Y) := by sorry

theorem cut_before (n M N K p d j : ℕ) : Available (n+cutCost M N K p d j) N
    (InteractionLayerNext.Slot.width p K j) (cutBank n M N K p d j) := by sorry

theorem cut_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (hn : N ≤ 4*M/K) (hj : 0 < j) (hd : j ≤ d) (s : Bool → ℝ)
    (hu : FixedPair v u) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hh : Carries v H (notices d j (signAt o rs ∘ e) z)) (hw : Carries v D (shifts z (x ∘ e)))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (cutCost M N K p d j) (cutRows n u M N K p d j A H D X Y) v) (a : Fin N) :
    Reads v (cutBank n M N K p d j a.val) (payload (cutBits p s e o rs m z x) ⟨K,j,a.val⟩) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Bus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All reads are from the retained header or the incoming word. In the
inverse direction the same header lies after the compact payload. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RegisterLoading.Bus
open SmallUniform Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open RegisterBus.Clock (header pair)
open InteractionLayerRoute (times)
open InteractionLayerEvolve (clocks)
open ElementaryFixed (quant)
variable {n p M d a : ℕ} {v : ℕ → Bool}

def keep (p M : ℕ) := header p M + 2*M
def size (p M d : ℕ) := RegisterBus.input (header p M) (2*M) d
def clock (p M : ℕ) (k : Fin (M+1)) (b : Bool) (τ : ℝ) :=
  join (code k) (pair p b τ)
def prefixBits (p M : ℕ) (k : Fin (M+1)) (b : Bool) (τ : ℝ) (arm : Bits (2*M)) :
    Bits (keep p M) := join (clock p M k b τ) arm

def seqAt (a j : ℕ) := a+j
def enable (a M : ℕ) := a+Nat.clog 2 (M+1)
def plus (a M : ℕ) := seqAt (enable a M+1)
def minus (a p M : ℕ) := seqAt (enable a M+1+(2*p+4))
def letters (p M d : ℕ) := wordAt (keep p M) (Nat.clog 2 d)

theorem seqAt_safe (h : a+n ≤ p) : Accepts p n (seqAt a) := by sorry

theorem front_safe (p M d : ℕ) : keep p M ≤ size p M d := by sorry

theorem letters_safe (p M d : ℕ) :
    Available (size p M d) (2*M) (Nat.clog 2 d) (letters p M d) := by sorry

theorem prefix_safe (h : a+keep p M ≤ n) :
    Accepts n (Nat.clog 2 (M+1)) (seqAt a) ∧ enable a M < n ∧
    Accepts n (2*p+4) (plus a M) ∧ Accepts n (2*p+4) (minus a p M) := by sorry

theorem prefix_read {k : Fin (M+1)} {b : Bool} {τ : ℝ} {arm : Bits (2*M)}
    (h : AtBits v a (prefixBits p M k b τ arm)) :
    Reads v (seqAt a) (code k) ∧ v (enable a M) = b ∧
    Reads v (minus a p M) (code (times p (clocks (-τ))).1) ∧
    Reads v (plus a M) (code (times p (clocks (-τ))).2) := by sorry

theorem read_input {k : Fin (M+1)} {b : Bool} {τ : ℝ} {arm : Bits (2*M)}
    {x : Fin (2*M) → Fin d} (h : AtBits v 0 (RegisterBus.bits (clock p M k b τ) arm x)) :
    Reads v id (prefixBits p M k b τ arm) ∧
    ∀ i : Fin (2*M), Reads v (letters p M d i.val) (code (x i)) := by sorry

section
open A2TM EffectiveLibraryBits InteractionLayerWindow
variable {p M d a : ℕ → ℕ}

theorem keep_fast (hp : Fast p) (hm : Fast M) : Fast (fun q => keep (p q) (M q)) := by sorry

theorem size_fast (hp : Fast p) (hm : Fast M) (hd : Fast d) :
    Fast (fun q => size (p q) (M q) (d q)) := by sorry

theorem seqAt_fast (ha : Fast a) : TableBits (fun q => seqAt (a q)) := by sorry

theorem enable_fast (ha : Fast a) (hm : Fast M) :
    Fast (fun q => enable (a q) (M q)) := by sorry

theorem plus_fast (ha : Fast a) (hm : Fast M) :
    TableBits (fun q => plus (a q) (M q)) := by sorry

theorem minus_fast (ha : Fast a) (hp : Fast p) (hm : Fast M) :
    TableBits (fun q => minus (a q) (p q) (M q)) := by sorry

theorem letters_fast (hp : Fast p) (hm : Fast M) (hd : Fast d) :
    BinaryBank (fun q => letters (p q) (M q) (d q)) := by sorry

end
end FourierSchur.RegisterLoading.Bus

end
end

-- Ordering Inverse Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact positions of the two banks, the untouched prefix, the retained
keys and the idle symbols. The suffix starts after the distinct banks. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.OrderingInverse.Back
open Model OriginalAlphabet SmallUniform RegisterLoading
open InteractionLayerNext InteractionLayerNext.Slot
open InteractionLayerRoute (Keys)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open QueryKey (keyBits)
open BitCircuit (code)
open Rack (Seen open_links secondAt)
variable {S : Type} {M p d m t : ℕ} {v : ℕ → Bool}

def table (M d m : ℕ) := orderedTable M (two (lowerSize d m) (upperSize d m))
def start (M p d m t : ℕ) := Slot.span p (cutWidth t M d) (table M d m)
def finish (M d t : ℕ) := t + 2*M*Nat.clog 2 d
def offset (M p d m : ℕ) := footprint p (table M d m)
def prefixAt (M p d m i : ℕ) := offset M p d m + i
def keysAt (M p d m t : ℕ) := wordAt (offset M p d m+t) (keyBits (2*M) d+1)
def idleAt (M p d m t : ℕ) :=
  wordAt (offset M p d m+t+2*M*(keyBits (2*M) d+1)) (Nat.clog 2 (d+1))

theorem start_eq (M p d m t : ℕ) :
    start M p d m t = offset M p d m + (t +
      (2*M*(keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1))) := by sorry

theorem ports (M p d m t : ℕ) :
    let a := start M p d m t
    Accepts a (offset M p d m) id ∧ Accepts a t (prefixAt M p d m) ∧
    Available a (2*M) (keyBits (2*M) d+1) (keysAt M p d m t) ∧
    Available a (2*M) (Nat.clog 2 (d+1)) (idleAt M p d m t) := by sorry

theorem ports_read {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d}
    {tag : Bits t} {u : Payload p}
    (h : AtBits v 0 (rows₀ p u (retag t M d (cutTag e q x tag)) (table M d m))) :
    Seen v id u 0 (perAlphabet M (lowerSize d m)) ∧
    Seen v id u (secondAt p M (lowerSize d m) (upperSize d m)) (perAlphabet M (upperSize d m)) ∧
    Reads v (prefixAt M p d m) tag ∧
    (∀ i : Fin (2*M), Reads v (keysAt M p d m t i.val) (code (q i))) ∧
    (∀ i : Fin (2*M), Reads v (idleAt M p d m t i.val) (code (idleLetter e q x i))) := by sorry

section
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast keyBits_fast)
variable {M p d m t : ℕ → ℕ}

theorem start_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    Fast (fun q => start (M q) (p q) (d q) (m q) (t q)) := by sorry

theorem finish_fast (hm : Fast M) (hd : Fast d) (ht : Fast t) :
    Fast (fun q => finish (M q) (d q) (t q)) := by sorry

theorem offset_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => offset (M q) (p q) (d q) (m q)) := by sorry

theorem prefixAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    TableBits (fun q => prefixAt (M q) (p q) (d q) (m q)) := by sorry

theorem keysAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    BinaryBank (fun q => keysAt (M q) (p q) (d q) (m q) (t q)) := by sorry

theorem idleAt_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t) :
    BinaryBank (fun q => idleAt (M q) (p q) (d q) (m q) (t q)) := by sorry

end

end FourierSchur.OrderingInverse.Back

end
end

-- Retained Registers Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete bit-controlled pulse at a physical address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open InteractionLayerGeneral (Pointwise TurnLayout CutLayout turn_phase cut_phase cut_rows
  turn_device cut_device changed_cancel)
open scoped Classical
variable {V B : Family} {δ : ℝ} {t : ℕ} {u : ℕ → ℝ}

variable [Timing] {N M d D w G R a b m : ℕ} {lib : Library}

theorem plane_action (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hN : least ≤ N) (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : TurnLayout B N N M d w D a b (by omega))
    (hc : CutLayout B N N M d w D a b (by omega))
    (u : ℕ → ℝ) (i j r c : ℕ) (l : Fin (Fintype.card (Band M d)))
    {o : ℕ} (β : Bool) (ho : o ≤ N^t)
    (x y : FullFamily M d (UnitInput M d w)) (α : UnitInput M d w → ℂ)
    (hf : ∀ k : Positive M, Fired D w m ((enumerate M d).symm l)
      (active N M d r c l.val k.val.val)
      (delay β o (rowClock u (request N M d w D a b) i j r c l.val)) (x k) (y k)) :
    Pointwise (Planes.one V B u t (Nat.pair (itemKey (request N M d w D a b) i j r c l.val) o))
      (source β (by omega) α x) (source β (by omega) α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Register Loading Cut TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary access to the exact cut bucket circuit and its total price.
The price includes both sorted arm reads and all empty positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (bits)

theorem cut_rate {M N K : ℕ} (hm : 0 < M) (hn : N ≤ 4*M/K) (p d j : ℕ) :
    cutCost M N K p d j ≤
      26*price M (extent M (bits d)) + M*(4*(17+6*p)+16*(1+Nat.clog 2 j)) := by sorry

variable {n z M N K p d j : ℕ → ℕ} {A H D : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}

theorem cutCost_fast (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    Fast (fun i => cutCost (M i) (N i) (K i) (p i) (d i) (j i)) := by sorry

theorem cutBase_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hd : Fast d) : Fast (fun i => cutBase (n i) (M i) (N i) (K i) (d i)) := by sorry

theorem cutBank_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    BinaryBank (fun i => cutBank (n i) (M i) (N i) (K i) (p i) (d i) (j i)) := by sorry

theorem cutRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hp : Fast p) (hd : Fast d) (hj : Fast j) (ha : BinaryBank A) (hh : BinaryBank H)
    (hw : BinaryBank D) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun i => cutRows (n i) (z i) (M i) (N i) (K i) (p i) (d i) (j i)
      (A i) (H i) (D i) (X i) (Y i)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Main Swap Turn Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both transfer directions recover the marks from one retained
length tag. No semantic use of the turn controls is required for the
bound on bucket length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}

abbrev keys (M g e j : ℕ) (side b : Bool) (k : Fin (M+1)) :=
  readKeys (ordering M) e side (InteractionLayerCommon.index g j) b k

theorem lengths (M g e j : ℕ) (side b : Bool) (k : Fin (M+1)) :
    ∀ i, QueryScan.len (keys M g e j side b k) i ≤ M := by sorry

def cost (M g : ℕ) := 2+turnCost M g+markCount (2*M) (TurnPair.width M g)
def base (n M g : ℕ) := n+2+turnCost M g

def rows (n a M g e j : ℕ) (side : Bool) :=
  concatAt (2+turnCost M g)
    (concatAt 2 firstPair (turnKeys (n+2) M g e j side (seqAt a) (enable a M)))
    (markRows (base n M g) n (2*M) (TurnPair.width M g) (turnBank (n+2) M g))

def bank (n M g : ℕ) :=
  markBank (base n M g) n (2*M) (TurnPair.width M g) (turnBank (n+2) M g)

theorem prepare (ha : a+keep p M ≤ n) (g e j : ℕ) (side : Bool) :
    Live n (cost M g) (rows n a M g e j side) ∧
    Available (n+cost M g) (2*M) (markWidth (2*M)) (bank n M g) := by sorry

theorem decode (hp : AtBits v a (prefixBits p M k b τ arm))
    (hr : Runs n (cost M g) (rows n a M g e j c) v) :
    FixedPair v n ∧ ∀ i, Reads v (bank n M g i.val)
      (code (QueryScan.marks (keys M g e j c b k) i)) := by sorry

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Circuit Printer Planes Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every logical vector at each retained value uses the same physical
program. Only the chosen wire differs from one visit to the next. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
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

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open RetainedRegisters.Selection (split_fired plane_action)
open RegisterBus (Fired)

theorem scaled_cell (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hN : least ≤ N) (hp : Slot.bits 1 ≤ N) (ht : 11 ≤ t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (ha : a ≤ N^t) (hτ : Function.Injective τ)
    (hturn : TurnLayout B N N M d w D α β (by omega))
    (hcut : CutLayout B N N M d w D α β (by omega))
    (u : ℕ → ℝ) (i j r c : ℕ) (l : Fin (lanes M d))
    (hb : boundedAt B (itemKey (request N M d w D α β) i j r c l.val) (M*N^t))
    {ξ : ℝ} (hu : Accurate N M d ξ (rowClock u (request N M d w D α β) i j))
    (x y : J → FullFamily M d (UnitInput M d w)) (f : J → UnitInput M d w → ℂ)
    (v : J → UnitInput M d w)
    (hf : ∀ e, ∀ k : Positive M, Fired D w (prec N+a) ((enumerate M d).symm l)
      (active N M d r c l.val k.val.val)
      (clock τ e * rowClock u (request N M d w D α β) i j r c l.val)
      (x e k) (y e k))
    (hx : ‖store τ (fun e => packed (by omega : 1 ≤ d) (f e) (x e) (v e))‖ ≤ 1) :
    let z := itemKey (request N M d w D α β) i j r c l.val
    step (item V B u t a z)
      (store τ (fun e => packed (by omega : 1 ≤ d) (f e) (x e) (v e)))
      (store τ (fun e => packed (by omega : 1 ≤ d) (f e) (y e) (v e)))
      (a * (2 * accuracy (Slot.bits N) M d D δ)) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Reserve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same number of rows fits every turn or cut at a given precision,
including a non-dyadic final size. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerNext A2TM EffectiveLibraryBits
variable {M N K j d : ℕ}

def reserve (M p d : ℕ) :=
  26*price M (extent M (2*p+4+QueryKey.bits d)) + M*(4*(17+6*p)+16*(1+Nat.clog 2 d))
def timeline (M p d : ℕ) := reserve M p d*bandCount M

theorem turn_rate (hm : 0 < M) (hn : N ≤ 4*M/K) (p d : ℕ) :
    turnCount M N K p d ≤ reserve M p d := by sorry

theorem cut_rate (hm : 0 < M) (hn : N ≤ 4*M/K) (hj : j ≤ d) (p : ℕ) :
    cutCost M N K p d j ≤ reserve M p d := by sorry

section
variable {M p d : ℕ → ℕ}

theorem reserve_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => reserve (M q) (p q) (d q)) := by sorry

theorem timeline_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => timeline (M q) (p q) (d q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Circuit Printer Planes Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single complete scaled transport factor of the chronological tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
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

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open InteractionLayerGeneral (ScaledUnitStep plane advance sweep)
open RegisterBus.Schedule (node Good accurate)

namespace Config
variable [Nonempty (Fin d)] {u : ℕ → ℝ}
    (h : Config V B lib N M d w D α β G R t a δ)
include h

omit [Nonempty (Fin d)] in
theorem cells (hτ : Function.Injective τ) (i j : ℕ)
    {ξ : ℝ} (hu : Accurate N M d ξ (rowClock u (request N M d w D α β) i j)) :
    let q := request N M d w D α β
    ScaledUnitStep τ (item V B u t a) q i j N M w D (Planes.exponent t) h.hd
      (perPlane N M d D a δ) (rowClock u q i j) (UnitInput M d w) := by sorry

theorem execute (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β) (i j : ℕ) (hj : j < pLevel N)
    (hh : let z := node N α β i j; -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : J → FullFamily M d (UnitInput M d w)) (f : J → UnitInput M d w → ℂ)
    (v : J → UnitInput M d w) (hs : ∀ j k l, QueryNarrow.Supported w (x j k l))
    (hx : ‖plane τ h.hd f x v‖ ≤ 1) :
    let q := request N M d w D α β
    step (sweep (item V B u t a) Timing.power (Planes.exponent t) (placeKey q i j))
      (plane τ h.hd f x v) (plane τ h.hd f (fun l => advance (node N α β i j * RetainedRegisters.clock τ l) (x l)) v)
      (defect N M d D a Timing.power δ) := by sorry

end Config
end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete cut alphabet with the same compact layout as the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys notices shifts times)
open InteractionLayerEvolve (fiber signAt cutBits)
open QueryKey (Layer Static bits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
variable {S : Type} [Fintype S] [DecidableEq S] {n u M j d m p : ℕ}
    {A H D : DataBank} {X Y : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def splitRows (n u M p d j : ℕ) (A H D : DataBank) (X Y : ℕ → ℕ) :=
  rows n (reserve M p d)
    (fun i => cutCost M (gridCopies M i) (bandK M i) p d j)
    (fun i k => cutRows k u M (gridCopies M i) (bandK M i) p d j A H D X Y)

def splitOut (n M p d j : ℕ) :=
  taps p M j fun i =>
    cutBank (n+reserve M p d*i) M (gridCopies M i) (bandK M i) p d j

theorem split_safe (hu : u+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n (2*M) 2 H) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hj : j ≤ d) :
    Live n (timeline M p d) (splitRows n u M p d j A H D X Y) := by sorry

theorem split_before (n p : ℕ) (hm : 0 < M) (hj : j ≤ d) :
    Accepts (n+timeline M p d) (used p M j) (splitOut n M p d j) := by sorry

theorem split_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hj : 0 < j)
    (hd : j ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hh : Carries v H (notices d j (signAt o rs ∘ e) z)) (hw : Carries v D (shifts z (x ∘ e)))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (timeline M p d) (splitRows n u M p d j A H D X Y) v) :
    Seen v (splitOut n M p d j) (payload (cutBits p s e o rs m z x)) 0 (perAlphabet M j) := by sorry

section
open A2TM EffectiveLibraryBits
variable {M n u p d j : ℕ → ℕ} {A H D : ℕ → DataBank} {X Y : ℕ → ℕ → ℕ}

theorem splitRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (ha : BinaryBank A) (hh : BinaryBank H)
    (hw : BinaryBank D) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => splitRows (n q) (u q) (M q) (p q) (d q) (j q) (A q)
      (H q) (D q) (X q) (Y q)) := by sorry

theorem splitOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => splitOut (n q) (M q) (p q) (d q) (j q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One time slot per signed capacity, followed by a scan across all
slots for each site. The reserved space is independent of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast)
open scoped Classical

def backCount (M p d : ℕ) :=
  reserve M p d * entryCount M + sweepCount M (Nat.clog 2 d)
def base (n M p d k : ℕ) := n+reserve M p d*k
def backFlag (n M p d : ℕ) := sweepFlag (base n M p d (entryCount M)) M (Nat.clog 2 d)
def backWord (n M p d : ℕ) := sweepWord (base n M p d (entryCount M)) M (Nat.clog 2 d)
def blockRows (n M p d : ℕ) (T : ℕ → ℕ) (H : ℕ → ℕ → ℕ → Step)
    (F : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ → DataBank) :=
  concatAt (reserve M p d * entryCount M) (rows n (reserve M p d) T H)
    (sweepRows (base n M p d (entryCount M)) M (Nat.clog 2 d)
      (fun k => F k (base n M p d k)) (fun k => Y k (base n M p d k)))

theorem back_before (n M p d : ℕ) :
    Accepts (n+backCount M p d) (2*M) (backFlag n M p d) ∧
    Available (n+backCount M p d) (2*M) (Nat.clog 2 d) (backWord n M p d) := by sorry

variable {n M p d : ℕ} {v : ℕ → Bool}
    {T : ℕ → ℕ} {H : ℕ → ℕ → ℕ → Step} {F : ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ → DataBank}

theorem block_safe (ht : ∀ k, T k ≤ reserve M p d)
    (hs : ∀ k < entryCount M, Live (base n M p d k) (T k) (H k (base n M p d k)))
    (hb : ∀ k < entryCount M,
      let a := base n M p d k
      Accepts (a+T k) (2*M) (F k a) ∧ Available (a+T k) (2*M) (Nat.clog 2 d) (Y k a)) :
    Live n (backCount M p d) (blockRows n M p d T H F Y) := by sorry

theorem block_run {P : Prop} [Decidable P] {K : ℕ} {c : Bool} {x : Bits (Nat.clog 2 d)}
    (h : Runs n (backCount M p d) (blockRows n M p d T H F Y) v) (i : Fin (2*M))
    (ht : ∀ k, T k ≤ reserve M p d) (hk : K ∈ QueryCapacity.buckets M)
    (hr : ∀ k < entryCount M,
      let a := base n M p d k
      Runs a (T k) (H k a) v →
        (v (F k a i.val) = true ↔ P ∧ K = entryK M k ∧ c = entrySide k) ∧
        (v (F k a i.val) = true → Reads v (Y k a i.val) x)) :
    (v (backFlag n M p d i.val) = true ↔ P) ∧
    Reads v (backWord n M p d i.val) (if P then x else NandCompiler.zeros (Nat.clog 2 d)) := by sorry

section
variable {n M p d k : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {H : ℕ → ℕ → ℕ → ℕ → Step}
    {F : ℕ → ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ → ℕ → DataBank}

theorem backCount_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => backCount (M q) (p q) (d q)) := by sorry

theorem base_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => base (n q) (M q) (p q) (d q) (k q)) := by sorry

theorem backFlag_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    TableBits (fun q => backFlag (n q) (M q) (p q) (d q)) := by sorry

theorem backWord_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    BinaryBank (fun q => backWord (n q) (M q) (p q) (d q)) := by sorry

theorem blockRows_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (ht : TableBits T)
    (hh : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → TableRows (fun q => H q (k q) (a q)))
    (hf : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → TableBits (fun q => F q (k q) (a q)))
    (hy : ∀ {k a : ℕ → ℕ}, Fast k → Fast a → BinaryBank (fun q => Y q (k q) (a q))) :
    TableRows (fun q => blockRows (n q) (M q) (p q) (d q) (T q) (H q) (F q) (Y q)) := by sorry

end
end FourierSchur.OrderingInverse

end
end

-- Register Loading Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete turn table with the same compact layout as the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks Input len)
open InteractionLayerRoute (fullBits)
open ElementaryFixed (quant)
variable {S : Type} {n z p d w M : ℕ} {A Y : DataBank} {T : ℕ → ℕ}
    {v : ℕ → Bool}

def roundRows (n z M p d : ℕ) (A : DataBank) (T : ℕ → ℕ) (Y : DataBank) :=
  rows n (reserve M p d)
    (fun i => turnCount M (gridCopies M i) (bandK M i) p d)
    (fun i k => turnRows k z M (gridCopies M i) (bandK M i) p d A T Y)

def roundOut (n z M p d : ℕ) :=
  taps p M d fun i =>
    turnCell (n+reserve M p d*i) z M (gridCopies M i) (bandK M i) p d

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (ht : Accepts n (2*p+4) T) (hy : Available n (2*M) (Nat.clog 2 d) Y)
include hz ha ht hy

theorem round_safe :
    Live n (timeline M p d) (roundRows n z M p d A T Y) := by sorry

theorem round_before (hm : 0 < M) :
    Accepts (n+timeline M p d) (used p M d) (roundOut n z M p d) := by sorry

end

theorem round_run (q : Input (2*M) w) (hm : 0 < M) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (ht : Reads v T (code (quant p t))) (hy : ∀ i : Fin (2*M), Reads v (Y i.val) (code (x (e i))))
    (hr : Runs n (timeline M p d) (roundRows n z M p d A T Y) v) :
    Seen v (roundOut n z M p d)
      (payload (fullBits p (fun _ => t) q e ⟨0,hd⟩ (fun _ => false) x)) 0 (perAlphabet M d) := by sorry

section
open A2TM EffectiveLibraryBits
variable {M n z p d : ℕ → ℕ} {A Y : ℕ → DataBank} {T : ℕ → ℕ → ℕ}

theorem roundRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (ha : BinaryBank A) (ht : TableBits T) (hy : BinaryBank Y) :
    TableRows (fun q => roundRows (n q) (z q) (M q) (p q) (d q) (A q) (T q) (Y q)) := by sorry

theorem roundOut_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    TableBits (fun q => roundOut (n q) (z q) (M q) (p q) (d q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Circuit Printer Planes Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At each visit the same public orientation is applied on the full
stored vector. Error accumulates over actual visits and bit positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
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

open QueryPhysical (Library accuracy)
open RetainedRegisters (clock)
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (Timing width active rowClock least Accurate lanes prec)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerGeneral (packed TurnLayout CutLayout)
open SchurControl (store)
variable [Timing] {V B : Family} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z s : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a}

open MainPhysical.Digital (Raw)
open InteractionLayerGeneral (plane advance sweep at_visit output_step stream_run)
open RegisterBus.Schedule (node Good)
open PhaseLogCalls (Query)
open InteractionLayerLedger (reflect)

omit [Fintype J] [Timing] in
theorem time_scale {h : ℝ} (hh : h ∈ Set.Icc (-1:ℝ) 0) (j : J) (hj : |RetainedRegisters.clock τ j| ≤ 1) :
    h * RetainedRegisters.clock τ j ∈ Set.Icc (-1:ℝ) 0 := by sorry

namespace Config

variable [Nonempty (Fin d)] {u : ℕ → ℝ}
  (h : Config V B lib N M d w D α β G R t a δ)
include h

theorem visit (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β)
    (hh : let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : Raw J M d)
    (hw : ∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ h.hd x (fun _ => 0)‖ ≤ 1) (r : ℕ) (hr : r < visitCount N) :
    let F := sweep (item V B u t a) Timing.power (Planes.exponent t)
    let state := fun p => play τ h.hd x (history N (-((α:ℝ)/β)) (RetainedRegisters.clock τ) p)
    step (issue F (request N M d w D α β) r) (state r) (state (r+1))
      (defect N M d D a Timing.power δ) := by sorry

theorem play_step (hτ : Function.Injective τ) (hb : ∀ j, |RetainedRegisters.clock τ j| ≤ 1)
    (hu : Good funded u) (hab : α ≤ β)
    (hh : let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power)
    (x : Raw J M d)
    (hw : ∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ h.hd x (fun _ => 0)‖ ≤ 1) :
    let q := Nat.pair (request N M d w D α β) a
    let v := digital V B u t Timing.power (Planes.exponent t) q
    let f := fun j => -((α:ℝ)/β) * RetainedRegisters.clock τ j
    step v (register τ h.hd x (fun _ => 0)) (register τ h.hd x f) (Real.exp (-3*N)) := by sorry

end Config

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Selecting an alphabet by its actual interval width, then preparing
every capacity. The sign of each pulse comes from the length panel. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys shifts times)
open InteractionLayerEvolve (fiber signAt cutBits decode_site)
open QueryKey (Layer Static bits keyBits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel
variable {S : Type} [Fintype S] [DecidableEq S] {n u M j d m p : ℕ}
    {A Q D : DataBank} {F X Y : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def stageFee (M p d : ℕ) := noticeCount (2*M) d + timeline M p d
def stageRows (n u M p d j : ℕ) (Q A D : DataBank) (F X Y : ℕ → ℕ) :=
  concatAt (noticeCount (2*M) d) (noticeRows n (2*M) d j Q)
    (splitRows (n+noticeCount (2*M) d) u M p d j A (noticeBank n d F) D X Y)
def stageOut (n M p d j : ℕ) := splitOut (n+noticeCount (2*M) d) M p d j

theorem stage_safe (hu : u+2 ≤ n) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (ha : Available n (2*M) (markWidth (2*M)) A) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hf : Accepts n (2*M) F) (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hj : j ≤ d) :
    Live n (stageFee M p d) (stageRows n u M p d j Q A D F X Y) := by sorry

theorem stage_before (n p : ℕ) (hm : 0 < M) (hj : j ≤ d) :
    Accepts (n+stageFee M p d) (used p M j) (stageOut n M p d j) := by sorry

theorem stage_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hj : 0 < j)
    (hd : j ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (z i)))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hw : Carries v D (shifts z (x ∘ e)))
    (hf : ∀ i : Fin (2*M), v (F i.val) = signAt o rs (e i))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    (h : Runs n (stageFee M p d) (stageRows n u M p d j Q A D F X Y) v) :
    Seen v (stageOut n M p d j) (payload (cutBits p s e o rs m z x)) 0 (perAlphabet M j) := by sorry

section
open A2TM EffectiveLibraryBits
variable {M n u p d j : ℕ → ℕ} {A Q D : ℕ → DataBank} {F X Y : ℕ → ℕ → ℕ}

theorem stageFee_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => stageFee (M q) (p q) (d q)) := by sorry

theorem stageOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => stageOut (n q) (M q) (p q) (d q) (j q)) := by sorry

theorem stageRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (hq : BinaryBank Q) (ha : BinaryBank A)
    (hw : BinaryBank D) (hf : TableBits F) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => stageRows (n q) (u q) (M q) (p q) (d q) (j q) (Q q)
      (A q) (D q) (F q) (X q) (Y q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inverse loading for one cut alphabet across *all* signed capacities.
The output is the original digit in the global alphabet, or zero off
the selected group. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth)
open InteractionLayerRoute (Keys parts)
open InteractionLayerNext
open InteractionLayerNext.Slot (payload perAlphabet used)
open InteractionLayerUnpack (groupAt)
open InteractionLayerEvolve (fiber cutBits)
open QueryScan (marks len)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (price extent raiseBank)
open RegisterLoading.Rack (reserve Seen)
open CircuitPrinter
variable {n z a M j p d m : ℕ} {A X : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def cutRows (n z a M p d j : ℕ) (R : ℕ → ℕ) (A X : DataBank) :=
  blockRows n M p d (fun k => Channel.returnCount M (entryK M k) j d)
    (fun k u => Channel.returnRows u z M (entryK M k) j d p A (slotBank R a p M j k) X (entrySide k))
    (fun k u => Channel.returnFlag u M (entryK M k) j d)
    (fun k u => Channel.returnBank u M (entryK M k) j d)

theorem cut_rate (hm : 0 < M) (hj : j ≤ d) (p k : ℕ) :
    Channel.returnCount M (entryK M k) j d ≤ reserve M p d := by sorry

theorem cut_safe (hm : 0 < M) (hj : j ≤ d) (hz : z+2 ≤ n)
    (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (used p M j) (fun b => R (a+b)))
    (hx : Available n (2*M) (keyBits (2*M) d+1) X) :
    Live n (backCount M p d) (cutRows n z a M p d j R A X) := by sorry

def active (d j : ℕ) (q : Keys (2*M) d) (i : Fin (2*M)) :=
  (q i).1 ≠ QueryKey.idle d i ∧ (parts d q i).2.2.toNat - (parts d q i).2.1.toNat = j

theorem cut_run (hm : 0 < M) (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : Seen v R (payload (cutBits p s e Prod.fst rs m q x)) a (perAlphabet M j))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i)))
    (hr : Runs n (backCount M p d) (cutRows n z a M p d j R A X) v)
    (i : Fin (2*M)) :
    (v (backFlag n M p d i.val) = true ↔ active d j q i) ∧
    Reads v (backWord n M p d i.val)
      (if active d j q i then BitCircuit.code (x (e i)) else NandCompiler.zeros (Nat.clog 2 d)) := by sorry

section
variable {n z a M p d j : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A X : ℕ → DataBank}

theorem cutRows_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (hj : Fast j) (hr : TableBits R) (hA : BinaryBank A) (hX : BinaryBank X) :
    TableRows (fun q => cutRows (n q) (z q) (a q) (M q) (p q) (d q) (j q) (R q) (A q) (X q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Ordering Inverse Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All signed buckets of a turn are read in one fixed row program.
In particular every site is recovered, including sites in zero-time jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth)
open InteractionLayerRoute (fullBits)
open InteractionLayerNext
open InteractionLayerNext.Slot (payload perAlphabet used)
open QueryScan (marks len Input)
open RegisterLoading (price extent raiseBank restoreCost restoreRows restoreFlag restoreWord)
open RegisterLoading.Rack (reserve Seen)
open CircuitPrinter
variable {S : Type} {n z a M p d w : ℕ} {A : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {q : Input (2*M) w}

def turnRows (n z a M p d : ℕ) (R : ℕ → ℕ) (A : DataBank) :=
  blockRows n M p d (fun k => restoreCost M (entryK M k) d)
    (fun k u => restoreRows u z M (entryK M k) d p A (slotBank R a p M d k) (entrySide k))
    (fun k u => restoreFlag u M (entryK M k) d)
    (fun k u => restoreWord u M (entryK M k) d)

theorem turn_rate (hm : 0 < M) (p d k : ℕ) :
    restoreCost M (entryK M k) d ≤ reserve M p d := by sorry

theorem turn_safe (hm : 0 < M) (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (used p M d) (fun b => R (a+b))) :
    Live n (backCount M p d) (turnRows n z a M p d R A) := by sorry

theorem turn_run (hm : 0 < M) (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : Seen v R (payload (fullBits p s q e blank neg x)) a (perAlphabet M d))
    (hr : Runs n (backCount M p d) (turnRows n z a M p d R A) v)
    (i : Fin (2*M)) :
    v (backFlag n M p d i.val) = true ∧
    Reads v (backWord n M p d i.val) (BitCircuit.code (x (e i))) := by sorry

section
variable {n z a M p d : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A : ℕ → DataBank}

theorem turnRows_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) (hm : Fast M)
    (hp : Fast p) (hd : Fast d) (hr : TableBits R) (hA : BinaryBank A) :
    TableRows (fun q => turnRows (n q) (z q) (a q) (M q) (p q) (d q) (R q) (A q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Circuit Printer Planes All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary printer and one choice of all clock approximants serve
the entire domain of requests. Both tariffs and the action refer to
the very same circuit produced by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open InteractionLayerGeneral (amount Calls)
open RegisterBus.Schedule (Timing)
open InteractionLayerShare (Positive)
open MainPhysical.Digital (Raw)
open RetainedRegisters (clock)
open scoped Classical
variable [Timing] {V B : Family}

attribute [local irreducible] digital Order.compactSize register

theorem implemented (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u : ℕ → ℝ,
      RegisterBus.Schedule.Good funded u ∧ A2TM.Exact u ∧
      Printed (digital V B u t Timing.power (exponent t)) ∧
      ∀ {lib : QueryPhysical.Library} {N M d w D α β G R a : ℕ} {δ : ℝ}
        [Nonempty (Fin d)]
        (h : Config V B lib N M d w D α β G R t a δ),
        α ≤ β →
        (let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power) →
        let y := amount Timing.power (exponent t)
        let q := Nat.pair (request N M d w D α β) a
        let c := digital V B u t Timing.power (exponent t) q
        ∃ hn : a + Order.compactSize M d ≤ c.1,
          Calls V lib N M d D G (M*N^y) δ c ∧
          (∃ l, Trace V lib N M d D (M*N^y) (cap M D N y) c l) ∧
          ∀ {J : Type} [Fintype J] {τ : J → Bits a}, Function.Injective τ →
            (∀ j, |clock τ j| ≤ 1) → ∀ x : Raw J M d,
            (∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
              w < Tableaux.width p.1.val → x.2 k j p = 0) →
            ‖register τ h.hd x (fun _ => 0)‖ ≤ 1 →
            let f := fun j => -((α:ℝ)/β) * clock τ j
            ‖run c.2 (ReachPad hn (register τ h.hd x (fun _ => 0))) -
              ReachPad hn (register τ h.hd x f)‖ ≤ Real.exp (-3*N) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Loading Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joining two physical alphabets with their spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (marks len)
open InteractionLayerRoute (Keys shifts times)
open InteractionLayerEvolve (fiber signAt cutBits decode_site)
open QueryKey (Layer Static bits keyBits)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel
variable {S : Type} [Fintype S] [DecidableEq S] {n u M f g d m p t : ℕ}
    {A Q D : DataBank} {F X Y Z : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def pairRows (n u M p d f g : ℕ) (Q A D : DataBank) (F X Y : ℕ → ℕ) :=
  concatAt (stageFee M p d) (stageRows n u M p d f Q A D F X Y)
    (stageRows (n+stageFee M p d) u M p d g Q A D F X Y)

def pairOut (n M p d f g : ℕ) (Z : ℕ → ℕ) :=
  links p M f g (stageOut n M p d f) (stageOut (n+stageFee M p d) M p d g) Z

def pairFee (M p d : ℕ) := stageFee M p d + stageFee M p d

theorem pair_safe (hu : u+2 ≤ n) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (ha : Available n (2*M) (markWidth (2*M)) A) (hd : Available n (2*M) (QueryKey.bits d) D)
    (hf : Accepts n (2*M) F) (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y)
    (h₁ : f ≤ d) (h₂ : g ≤ d) :
    Live n (pairFee M p d) (pairRows n u M p d f g Q A D F X Y) := by sorry

theorem pair_before (p : ℕ) (hm : 0 < M) (h₁ : f ≤ d) (h₂ : g ≤ d) (hz : Accepts n t Z) :
    Accepts (n+pairFee M p d) (Slot.span p t (orderedTable M (two f g))) (pairOut n M p d f g Z) := by sorry

theorem pair_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M)
    (h₁ : 0 < f ∧ f ≤ d) (h₂ : 0 < g ∧ g ≤ d) (s : Bool → ℝ) (hu : FixedPair v u)
    (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (z i)))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks z i)))
    (hw : Carries v D (shifts z (x ∘ e)))
    (hf : ∀ i : Fin (2*M), v (F i.val) = signAt o rs (e i))
    (ht : Reads v X (code (times p s).1)) (ht' : Reads v Y (code (times p s).2))
    {tag : Model.Bits t} (hv : Reads v Z tag)
    (h : Runs n (pairFee M p d) (pairRows n u M p d f g Q A D F X Y) v) :
    Reads v (pairOut n M p d f g Z)
      (rows₀ p (payload (cutBits p s e o rs m z x)) tag (orderedTable M (two f g))) := by sorry

section
open A2TM EffectiveLibraryBits
variable {M n u p d f g : ℕ → ℕ} {A Q D : ℕ → DataBank} {F X Y Z : ℕ → ℕ → ℕ}

theorem pairFee_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => pairFee (M q) (p q) (d q)) := by sorry

theorem pairOut_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (hf : Fast f) (hg : Fast g) (hz : TableBits Z) :
    TableBits (fun q => pairOut (n q) (M q) (p q) (d q) (f q) (g q) (Z q)) := by sorry

theorem pairRows_fast (hn : Fast n) (hu : Fast u) (hm : Fast M) (hp : Fast p)
    (hd : Fast d) (h₁ : Fast f) (h₂ : Fast g) (hq : BinaryBank Q) (ha : BinaryBank A)
    (hw : BinaryBank D) (hf : TableBits F) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => pairRows (n q) (u q) (M q) (p q) (d q) (f q) (g q) (Q q)
      (A q) (D q) (F q) (X q) (Y q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover all the original letters of a cut in a single fixed program.
Read the deduplicated pair of compact banks and the retained idle field. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast)
open InteractionLayerRoute (Keys parts)
open InteractionLayerNext InteractionLayerNext.Slot
open InteractionLayerEvolve (fiber cutBits idleLetter)
open QueryScan (marks len)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (raiseBank)
open RegisterLoading.Rack (Seen secondAt secondAt_fast)
variable {n z M p d m f g : ℕ} {A X Y : DataBank} {R : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def recoverCount (M p d : ℕ) :=
  backCount M p d + (backCount M p d + blendCount (2*M) (Nat.clog 2 d))
def recoverRows (n z M p d m : ℕ) (R : ℕ → ℕ) (A X Y : DataBank) :=
  let f := lowerSize d m
  let g := upperSize d m
  let a := n+backCount M p d
  concatAt (backCount M p d) (cutRows n z 0 M p d f R A X)
    (concatAt (backCount M p d) (cutRows a z (secondAt p M f g) M p d g R A X)
      (blendRows (a+backCount M p d) (Nat.clog 2 d) (backFlag n M p d) (backFlag a M p d)
        (backWord n M p d) (backWord a M p d) Y))
def recovered (n M p d : ℕ) := blendWord (n+backCount M p d+backCount M p d) (Nat.clog 2 d)

theorem recover_before (n M p d : ℕ) :
    Available (n+recoverCount M p d) (2*M) (Nat.clog 2 d) (recovered n M p d) := by sorry

theorem pair_spans (hr : Accepts n (footprint p (orderedTable M (two f g))) R) :
    Accepts n (used p M f) (fun b => R (0+b)) ∧
    Accepts n (used p M g) (fun b => R (secondAt p M f g+b)) := by sorry

theorem width_bounds (hd : 0 < d) (m : ℕ) :
    (0 < lowerSize d m ∧ lowerSize d m ≤ d) ∧ (0 < upperSize d m ∧ upperSize d m ≤ d) := by sorry

theorem recover_safe (hm : 0 < M) (hd : 0 < d) (hz : z+2 ≤ n)
    (ha : Available n (2*M) (markWidth (2*M)) A)
    (hr : Accepts n (footprint p (orderedTable M (two (lowerSize d m) (upperSize d m)))) R)
    (hx : Available n (2*M) (keyBits (2*M) d+1) X)
    (hy : Available n (2*M) (Nat.clog 2 (d+1)) Y) :
    Live n (recoverCount M p d) (recoverRows n z M p d m R A X Y) := by sorry

theorem active_size (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d) (hl : Level m rs) (hs : Static rs)
    (hx : fiber e rs m q x) (hq : ∀ i, len q i ≤ M) (i : Fin (2*M))
    (hi : (q i).1 ≠ QueryKey.idle d i) :
    active d (lowerSize d m) q i ∨ active d (upperSize d m) q i := by sorry

theorem recover_run (hm : 0 < M) (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d)
    (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hf : Seen v R (payload (cutBits p s e Prod.fst rs m q x)) 0 (perAlphabet M (lowerSize d m)))
    (hg : Seen v R (payload (cutBits p s e Prod.fst rs m q x))
      (secondAt p M (lowerSize d m) (upperSize d m)) (perAlphabet M (upperSize d m)))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i)))
    (hY : ∀ i : Fin (2*M), Reads v (Y i.val) (BitCircuit.code (idleLetter e q x i)))
    (hr : Runs n (recoverCount M p d) (recoverRows n z M p d m R A X Y) v)
    (i : Fin (2*M)) : Reads v (recovered n M p d i.val) (BitCircuit.code (x (e i))) := by sorry

section
variable {n z M p d m : ℕ → ℕ} {R : ℕ → ℕ → ℕ} {A X Y : ℕ → DataBank}
theorem recoverCount_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => recoverCount (M q) (p q) (d q)) := by sorry

theorem recovered_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    BinaryBank (fun q => recovered (n q) (M q) (p q) (d q)) := by sorry

theorem recoverRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast M) (hp : Fast p) (hd : Fast d)
    (he : Fast m) (hr : TableBits R) (ha : BinaryBank A) (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => recoverRows (n q) (z q) (M q) (p q) (d q) (m q) (R q) (A q) (X q) (Y q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Main Swap Turn Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer into every signed turn slab, and gather the same
physical words by scanning all buckets on the reverse pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}
open RegisterLoading.Bus (size letters)
open RegisterLoading.Rack (roundOut roundRows timeline)
open InteractionLayerNext.Slot (footprint)
open OrderingInverse (backCount backWord)

def offset (M p d : ℕ) := footprint p (orderedTable M (two d d))

def space (M p d : ℕ) := InteractionLayerNext.Slot.span p (keep p M) (orderedTable M (two d d))

theorem space_eq (M p d : ℕ) : space M p d = offset M p d + keep p M := by sorry

theorem offset_eq (M p d : ℕ) : offset M p d = used p M d := by sorry

def fwd (M p d g e j : ℕ) (side : Bool) :=
  let n := size p M d
  concatAt (cost M g) (rows n 0 M g e j side)
    (roundRows (n+cost M g) n M p d (bank n M g) (minus 0 p M) (Bus.letters p M d))

def exits (M p d g : ℕ) :=
  let n := size p M d
  let T := roundOut (n+cost M g) n M p d
  links p M d d T T id

theorem always (M g n : ℕ) : n+2 ≤ n+cost M g := by sorry

def encode (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :
    WireRule (size p M d) (space M p d) (cost M g + timeline M p d) := by
  let n := size p M d
  have h : 0+keep p M ≤ n := by simpa only [zero_add] using Bus.front_safe p M d
  have hf := prepare h g e j side
  have ht := (Bus.prefix_safe (h.trans (Nat.le_add_right n (cost M g)))).2.2.2
  have hy := raiseBank (Bus.letters_safe p M d) (Nat.le_add_right n (cost M g))
  have hz := always M g n
  have hr := Rack.round_before hz hf.2 ht hy hM
  refine ⟨fwd M p d g e j side,exits M p d g,
    concat_safe hf.1 (Rack.round_safe hz hf.2 ht hy),?_⟩
  rw [← Nat.add_assoc]
  exact Rack.links_before hr hr (fun i hi => show i < _ by omega)

def bwd (M p d g e j : ℕ) (side : Bool) :=
  let n := space M p d
  concatAt (cost M g) (rows n (offset M p d) M g e j side)
    (OrderingInverse.turnRows (n+cost M g) n 0 M p d id (bank n M g))

def returns (M p d g : ℕ) :=
  joinAt (keep p M) (seqAt (offset M p d)) (interleave (Nat.clog 2 d)
    (backWord (space M p d+cost M g) M p d))

def recover (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :
    WireRule (space M p d) (size p M d) (cost M g + backCount M p d) := by
  let n := space M p d
  have h : offset M p d + keep p M ≤ n := (space_eq M p d).symm.le
  have hf := prepare h g e j side
  have hz := always M g n
  have hr : Accepts (n+cost M g) (used p M d) (fun i => id (0+i)) := by
    intro i hi
    rw [← offset_eq] at hi
    simp only [id,zero_add]
    omega
  refine ⟨bwd M p d g e j side,returns M p d g,
    concat_safe hf.1 (OrderingInverse.turn_safe hM hz hf.2 hr),?_⟩
  rw [← Nat.add_assoc]
  exact join_safe (Bus.seqAt_safe (h.trans ((Nat.le_add_right n _).trans (Nat.le_add_right _ _))))
    (interleave_safe (OrderingInverse.back_before _ _ _ _).2)

def target (p g e j : ℕ) (side b : Bool) (τ : ℝ) (k : Fin (M+1))
    (arm : Bits (2*M)) (hd : 1 ≤ d) (x : Sites M → Fin d) : Bits (space M p d) :=
  let u := fullBits p (fun _ => -τ) (keys M g e j side b k) (ordering M)
    ⟨0,hd⟩ (fun _ => false) x
  rows₀ p (payload u) (prefixBits p M k b τ arm) (orderedTable M (two d d))

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Register Loading Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full forward cut tape. It reads only the two quantized times,
the lane panel, the compact word and the retained prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Front
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open BitCircuit (code)
open QueryScan (len)
open InteractionLayerRoute (Keys panel times)
open InteractionLayerEvolve (fiber cutBits cutWidth cutTag)
open QueryKey (Layer Static)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open CircuitPrinter.Channel (shiftBank)
open Site (passFee passRows keysBank flags keepBank signs markEnd shiftEnd)
open Rack (pairRows pairOut pairFee)
variable {S : Type} [Fintype S] [DecidableEq S] {n M d m p t : ℕ}
    {P W : DataBank} {X Y Z : ℕ → ℕ} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def fee (M p d m : ℕ) := passFee (2*M) d m + pairFee M p d
def rows (n M p d m : ℕ) (P W : DataBank) (X Y : ℕ → ℕ) :=
  concatAt (passFee (2*M) d m) (passRows n (2*M) d m P W)
    (pairRows (n+passFee (2*M) d m) n M p d (lowerSize d m) (upperSize d m)
      (keysBank n (2*M) d m P) (flags n (2*M) d m P)
      (shiftBank (markEnd n (2*M) d m) d) (signs (2*M) P) X Y)

def out (n M p d m t : ℕ) (P : DataBank) (Z : ℕ → ℕ) :=
  pairOut (n+passFee (2*M) d m) M p d (lowerSize d m) (upperSize d m)
    (echo t M d Z (keysBank n (2*M) d m P) (keepBank (shiftEnd n (2*M) d m) d))

theorem lo (hd : 0 < d) (m : ℕ) : 0 < lowerSize d m ∧ lowerSize d m ≤ d := by sorry

theorem hi (hd : 0 < d) (m : ℕ) : 0 < upperSize d m ∧ upperSize d m ≤ d := by sorry

theorem ready (hm : 0 < M) (hd : 0 < d) (m : ℕ)
    (hp : Available n (2*M) (Site.head (2*M)+3) P)
    (hw : Available n (2*M) (Nat.clog 2 d) W)
    (hx : Accepts n (2*p+4) X) (hy : Accepts n (2*p+4) Y) (hz : Accepts n t Z) :
    Live n (fee M p d m) (rows n M p d m P W X Y) ∧
    Accepts (n+fee M p d m)
      (Slot.span p (cutWidth t M d) (orderedTable M (two (lowerSize d m) (upperSize d m))))
      (out n M p d m t P Z) := by sorry

theorem run (hl : Level m rs) (hs : Static rs) (hf : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hm : 0 < M) (hd : 0 < d)
    (s : Bool → ℝ)
    (hp : ∀ i : Fin (2*M), Reads v (P i.val) (code (panel e o rs i)))
    (hw : ∀ i : Fin (2*M), Reads v (W i.val) (code (x (e i))))
    (hx : Reads v X (code (times p s).1)) (hy : Reads v Y (code (times p s).2))
    {tag : Model.Bits t} (hv : Reads v Z tag)
    (h : Runs n (fee M p d m) (rows n M p d m P W X Y) v) :
    Reads v (out n M p d m t P Z)
      (rows₀ p (payload (cutBits p s e o rs m z x)) (retag t M d (cutTag e z x tag))
        (orderedTable M (two (lowerSize d m) (upperSize d m)))) := by sorry

end FourierSchur.RegisterLoading.Front

end
end

-- Ordering Inverse Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the entire inverse sweep to the same base price as one
positive sweep. This includes the flag reduction and both idle selectors. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace FourierSchur.OrderingInverse
open SmallUniform InteractionLayerNext RegisterLoading.Rack

theorem blend_reserve (M p d : ℕ) :
    blendCount (2*M) (Nat.clog 2 d) ≤ reserve M p d := by sorry

theorem sweep_reserve (M p d : ℕ) :
    sweepCount M (Nat.clog 2 d) ≤ reserve M p d * entryCount M := by sorry

theorem back_rate (M p d : ℕ) : backCount M p d ≤ 4*timeline M p d := by sorry

theorem recover_rate (M p d : ℕ) : recoverCount M p d ≤ 9*timeline M p d := by sorry

end FourierSchur.OrderingInverse

end
end

-- Main Swap Turn Live
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact positive-length action and verification of the zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform
open InteractionLayerAddress (readKeys staticMask cutoff chooseKeys blankArm keys_agree)
open InteractionLayerShare (Positive ordering)
open InteractionLayerWindow (markWidth)
open InteractionLayerNext.Slot (two span orderedTable rows₀ payload perAlphabet used)
open PrefixCoordinates (Sites)
open BitCircuit (code)
open InteractionLayerRoute (fullBits)
open RegisterLoading.Rack (Seen Peek links links_read open_links)
open RegisterLoading.Bus (keep clock prefixBits seqAt enable minus)
open scoped Classical
variable {M g e j p n a d : ℕ} {c b : Bool} {v : ℕ → Bool}
  {k : Fin (M+1)} {τ : ℝ} {arm : Bits (2*M)}
open RegisterLoading.Bus (size letters)
open RegisterLoading.Rack (roundOut roundRows timeline)
open InteractionLayerNext.Slot (footprint)
open OrderingInverse (backCount backWord)

theorem forward (hM : 0 < M) (hd : 1 ≤ d) (g e j : ℕ) (c b : Bool)
    (k : Fin (M+1)) (τ : ℝ) (arm : Bits (2*M)) (x : Sites M → Fin d) :
    (encode hM p d g e j c).Maps (RegisterBus.bits (clock p M k b τ) arm (x ∘ ordering M))
      (target p g e j c b τ k arm hd x) := by sorry

theorem backward (hM : 0 < M) (hd : 1 ≤ d) (g e j : ℕ) (c b : Bool)
    (k : Fin (M+1)) (τ : ℝ) (arm : Bits (2*M)) (x : Sites M → Fin d) :
    (recover hM p d g e j c).Maps (target p g e j c b τ k arm hd x)
      (RegisterBus.bits (clock p M k b τ) arm (x ∘ ordering M)) := by sorry

open InteractionLayerGeneral (arms headerAt turnOutput)

def gates (hM : 0 < M) (p d g e j : ℕ) (side : Bool) :=
  Guard.build M (encode hM p d g e j side) (recover hM p d g e j side)

theorem basis (hM : 0 < M) (hd : 1 ≤ d) (H g e j : ℕ) (c : Bool) (en : ℕ → Bool) (τ : ℝ) :
    RegisterBus.basisPort (arms M 0 (fun _ => false)) (headerAt H en τ)
      (turnOutput H g e j c en τ hd) (gates hM (InteractionLayerNext.Slot.bits H) d g e j c).2 := by sorry

end FourierSchur.RegisterLoading.TurnPort

end
end
