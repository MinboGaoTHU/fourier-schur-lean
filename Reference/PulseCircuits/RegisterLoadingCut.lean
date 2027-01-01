import Reference.PulseCircuits.CircuitPrinterCells
import Reference.CircuitAssembly.PhysicalIdle
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.PulseCircuits.RetainedRegistersPath
import Reference.Interactions.SharedLayers
import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.PulseCircuits.RegisterBusProgram
import Reference.AlphabetCircuits.GridRequestTM
import Reference.MainResults.TransformDefinitions
import Reference.Interactions.WindowMarks
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.ElementarySeries

-- Register Loading Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An enabled cut slot may read the low bits of each shifted letter
directly. Mismatched intervals are masked before the bits are used, so
there is no implicit narrowing oracle on an inactive lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterLoading
open Model NandCompiler OriginalAlphabet InteractionLayerRoute
open BitCircuit (code)
open QueryKey (key Static Layer)
open QueryCutLevel (Level)
open QueryCapacity (buckets)
open QueryCapacityPack (entry)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open InteractionLayerEvolve (fiber lane signAt cutBits assigned)
open InteractionLayerNext.Slot (code₀ payload payload_at)
variable {S : Type} [Fintype S] [DecidableEq S] {M K j d m p b N : ℕ}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def lowLetters (j : ℕ) (r : Patch K b) :=
  (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
    (fun i k => (InteractionLayerRoute.field r i).2.val.testBit k.val)

theorem low_eq (hj : 0 < j) (r : Patch K b)
    (h : ∀ i, (InteractionLayerRoute.field r i).2.val < j) :
    lowLetters j r = letters (located hj r) := by sorry

theorem low_output (hj : 0 < j) (t : ClockPair p) (r : Patch K b)
    (h : enable r.1 = true → ∀ i, (InteractionLayerRoute.field r i).2.val < j) :
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code t.1) (code t.2) (maskInput r) (lowLetters j r) = code₀ (build hj t r) := by sorry

theorem live_digit (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (q : Fin N) (hq : q.val < 4*M/K) (hj : 0 < j) (hd : j ≤ d) :
    let r := scanned K N j (signAt o rs ∘ e) z (x ∘ e) q
    enable r.1 = true → ∀ u, (InteractionLayerRoute.field r u).2.val < j := by sorry

theorem cut_low (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (q : Fin N) (hq : q.val < 4*M/K) (hj : 0 < j) (hd : j ≤ d) (s : Bool → ℝ) :
    let r := scanned K N j (signAt o rs ∘ e) z (x ∘ e) q
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code (times p s).1) (code (times p s).2) (maskInput r) (lowLetters j r) =
        payload (cutBits p s e o rs m z x) ⟨K,j,q.val⟩ := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Unslot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inverse addresses of the actual contiguous slot payload, without
decoding a legacy permutation or assuming a power-of-two alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model NandCompiler OriginalAlphabet
open InteractionLayerRoute (Loaded Keys)
open InteractionLayerNext.Slot (code₀ payload payload_at)
open InteractionLayerUnpack (stripe extract slot_code)
open InteractionLayerEvolve (lane cutBits)
open PrefixCoordinates (Sites)
open QueryKey (Layer)
open BitCircuit (code)
variable {n p M K N j d m : ℕ} {B : DataBank} {v : ℕ → Bool}

def stripeLane (K : ℕ) (c : Bool) (q : ℕ) := if c then K+q else q
def stripePort (p K j : ℕ) (B : DataBank) (c : Bool) (i l : ℕ) :=
  B (i/K) (2*p+4+(1+(K+K)*1)+(l+Nat.clog 2 j*stripeLane K c (i%K)))

theorem stripe_index (c : Bool) (q : Fin K) :
    stripeLane K c q.val = ((lane K).symm (c,q)).val := by sorry

theorem stripe_safe (h : Available n N (InteractionLayerNext.Slot.width p K j) B) (c : Bool) :
    Available n (N*K) (Nat.clog 2 j) (stripePort p K j B c) := by sorry

theorem stripe_cell {a : ℕ} {X : ℕ → ℕ} {x : Loaded p K j}
    (h : Reads v X (code₀ x)) (u : Fin (K+K)) (ha : a < Nat.clog 2 j) :
    v (X (2*p+4+(1+(K+K)*1)+(a+Nat.clog 2 j*u.val))) =
      (x.2 u).val.testBit a := by sorry

theorem stripe_reads (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (q : Keys (2*M) d) (x : Sites M → Fin d) (s : Bool → ℝ) (hj : 0 < j)
    (h : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool) :
    Carries v (stripePort p K j B c) (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) := by sorry

section
variable {p K j : ℕ → ℕ} {B : ℕ → DataBank} {c : ℕ → Bool}

theorem stripePort_fast (hp : Fast p) (hk : Fast K) (hj : Fast j)
    (hb : BinaryBank B) (hc : Fast c) :
    BinaryBank (fun q => stripePort (p q) (K q) (j q) (B q) (c q)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Site Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dynamic panel instructions and letters to all scan keys. The extra
two steps per lane compute live AND wide on physical wires. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow BitCircuit
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)
open InteractionLayerRoute (panel Instruction)
open A2TM

def stride (m d k : ℕ) := windowCount d k + fee m d
def keyFee (m d k : ℕ) := 2+stride m d k*m
def atSite (n m d k i : ℕ) := n+2+stride m d k*i
def inputRows (n z m d k i : ℕ) (P X : ℕ → ℕ) :=
  concatAt (windowCount d k) (windowRows n z d (letter z d X))
    (rows (n+windowCount d k) z m d i P (lowerWord n z d k) (upperWord n z d k))
def keysRows (n m d k : ℕ) (P X : DataBank) :=
  concatAt 2 firstPair (tile (stride m d k) (fun i =>
    inputRows (atSite n m d k i) n m d k i (P i) (X i)))
def keysBank (n m d k : ℕ) (P : DataBank) (i : ℕ) :=
  cell (atSite n m d k i+windowCount d k) m d (P i)
def signs (m : ℕ) (P : DataBank) (i : ℕ) := P i (head m+2)

variable {n m d k : ℕ} {P X : DataBank} {v : ℕ → Bool}
theorem signs_safe (hp : Available n m (head m+3) P) :
    Accepts n m (signs m P) := by sorry

theorem keys_safe (hp : Available n m (head m+3) P)
    (hx : Available n m (Nat.clog 2 d) X) (k : ℕ) :
    Live n (keyFee m d k) (keysRows n m d k P X) := by sorry

theorem keys_before (hp : Available n m (head m+3) P) (d k : ℕ) :
    Available (n+keyFee m d k) m (keyBits m d+1) (keysBank n m d k P) := by sorry

theorem signs_run {a : Fin m → Instruction m} (hp : ∀ i, Reads v (P i.val) (code (a i))) :
    ∀ i : Fin m, v (signs m P i.val) = (a i).2.2.2 := by sorry

theorem keys_run {S : Type} [Fintype S] [DecidableEq S] (e : Fin m ≃ S)
    (o : S → Bool) (rs : QueryKey.Layer S d) (x : Fin m → Fin d)
    (hp : ∀ i : Fin m, Reads v (P i.val) (code (panel e o rs i)))
    (hx : ∀ i : Fin m, Reads v (X i.val) (code (x i)))
    (hr : Runs n (keyFee m d k) (keysRows n m d k P X) v) (i : Fin m) :
    Reads v (keysBank n m d k P i.val) (code (QueryKey.encode e rs k x i)) := by sorry

theorem budget (m d k : ℕ) : keyFee m d k + markCount m (keyBits m d) =
    marksCount m d k + 2*m := by sorry

theorem keys_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    keyFee m d k + markCount m (keyBits m d) ≤ m*(10000*QueryKey.size m d^3+2) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Adapter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lift the exact pair/compact conversion to a coherent retained-time
register. Only the actual positions of the payload wires change. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control SchurControl InteractionLayerNext
open InteractionLayerNext.Order (gather gather_left gather_right compactLoad load gather_amplitudes)
open EffectiveLibraryBits
open SmallUniform (carry_uniform nplus)
open ShuffleLift (slot slot_run)
open GridFlagAux (turn)
open InteractionLayerLength (Amps)
open scoped Classical
variable {X J : Type} [Fintype J] {a M d w N m n : ℕ}

def front (a : ℕ) (v : Σ n, Circuit n) : Σ n, Circuit n := ⟨a+v.1,carry a v.2⟩

theorem front_print {U : ℕ → Σ n, Circuit n} {a : ℕ → ℕ}
    (hp : Printed U) (ha : Fast a) : Printed (fun q => front (a q) (U q)) := by sorry

theorem front_exact (τ : J → Bits a) (x : X → J → Space n) (y : X → J → Space m)
    {c : Circuit N} (hn : n ≤ N) (hm : m ≤ N)
    (hx : ∀ i j, run c (ReachPad hn (x i j)) = ReachPad hm (y i j)) :
    PortAction (carry a c) (fun i => store τ (x i)) (fun i => store τ (y i)) 0 := by sorry

def pairPort (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) (i : X) :=
  store τ (fun j => load hd (z i j))

def compactPort (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) (i : X) :=
  store τ (fun j => compactLoad hd (z i j))

theorem load_amplitudes (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) :
    PortAction (front a (gather M d)).2 (pairPort τ hd z) (compactPort τ hd z) 0 := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The cumulative action of the phase script on arbitrary normalized
input coefficients, including the vacuum component. Both the entrance
and the exit are the circuits printed by the order Order.adapter. -/
set_option autoImplicit false
set_option maxHeartbeats 340000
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

open InteractionLayerLength (UnitInput Amps applied encoded extend)

open scoped Classical

variable {N M d w D a b s : ℕ} {U : Family} {h : ℝ}

theorem compact_dist (hd : 1 ≤ d) (x y : Amps M d) :
    ‖Order.compactLoad hd x - Order.compactLoad hd y‖ =
      ‖InteractionLayerLength.load hd x - InteractionLayerLength.load hd y‖ := by sorry

section
variable [Nonempty (Fin d)]

def point (N : ℕ) (hd : 1 ≤ d) (h : ℝ) (x : UnitInput M d w) (r : ℕ) :=
  Order.compactLoad hd (applied ((phaseList N h).take r) (InteractionLayerLength.extend x.val))

theorem point_zero (N : ℕ) (hd : 1 ≤ d) (h : ℝ) (x : UnitInput M d w) :
    point N hd h x 0 = ∑ q, x.val q • Order.compactColumn hd 1 q := by sorry

theorem point_last (hn : 1 ≤ N) (hd : 2 ≤ d) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Set.Icc (-1:ℝ) 0) (x : UnitInput M d w) :
    ‖point N (by omega) h x (visitCount N) -
      ∑ q, x.val q • Order.compactColumn (by omega) (Real.exp (-Real.pi*h)) q‖ ≤
      Real.exp (-5*N) := by sorry

def Visits (U : Family) (N M d w D a b s : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let h := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (issue (body U s) q r) (point N hd h x r) (point N hd h x (r+1))
      (Real.exp (-5*N))

omit [Nonempty (Fin d)] in
theorem visit_tolerance (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) :
    (visitCount N:ℝ)*Real.exp (-5*N) + Real.exp (-5*N) ≤ Real.exp (-(N:ℝ)) := by sorry

omit [Nonempty (Fin d)] in
theorem stream_normalized {X : Type} [Fintype X] {n v r : ℕ} {f : Family}
    {x y : X → Space n} {ε δ η : ℝ}
    (hw : n ≤ v+1)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : RectShift.UnitVec X → ℕ → Space n)
    (hs : ∀ a, p a 0 = ∑ i, a.val i • x i)
    (he : ∀ a, ‖p a r - ∑ i, a.val i • y i‖ ≤ δ)
    (hf : ∀ i, (f i).1 ≤ v+1)
    (hc : ∀ a, ∀ i < r, step (f i) (p a i) (p a (i+1)) ε)
    (hb : r*ε + δ ≤ η) :
    PortAction (stream v r f).2 x y η := by sorry

theorem core_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Visits U N M d w D a b s (by omega)) :
    PortAction (core U s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

theorem mounted_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Visits U N M d w D a b s (by omega)) :
    PortAction (mounted Order.adapter U s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Planes Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A compact raw column, with its vacuum amplitude and all positive
lengths evaluated at the same retained address. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed)
open PhaseLogCalls (Query)
open SchurControl (store)
open scoped Classical
variable {M d w a : ℕ} {X J : Type} [Fintype J]

def original (q : Raw J M d) (f : J → ℝ) (j : J) : FullFamily M d X :=
  fun k _ => QuerySegmentsTargets.data f (q.2 k) j

def register (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d) (f : J → ℝ) :=
  store τ (fun j => packed hd (fun _ : Unit => q.1 j) (original q f j) ())

def play [Nonempty (Fin d)] (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d)
    (l : J → List Query) :=
  store τ (fun j => packed hd (fun _ : Unit => q.1 j)
    (InteractionLayerLedger.output (l j) (original q (fun _ => 0) j)) ())

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Motion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A clocked sector and the actual compact input have the same norm.
This conversion keeps the zero-length sector when its amplitude is
nonzero and does not require orthogonality of an auxiliary family. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model InteractionLayerNext
open InteractionLayerShare (Positive FullFamily stacked unpack live vacuumAmp)
open InteractionLayerGeneral (packed amplitudes)
open InteractionLayerLedger (wave)
open scoped Classical
variable {M d n m N : ℕ} {X : Type} {x : X → Space n} {y : X → Space m}

abbrev emptyUnique (M d : ℕ) : Unique (AlphabetMask.Pair (0 : Fin (M+1)).val d) := by
  change Unique (AlphabetMask.Pair 0 d)
  exact ⟨⟨(Fin.elim0,Fin.elim0)⟩,fun _ => Prod.ext (funext (fun i => Fin.elim0 i))
    (funext (fun i => Fin.elim0 i))⟩

theorem port_norm {c : Circuit N} {ε : ℝ} (h : PortAction c x y ε) (i : X) :
    ‖x i‖ = ‖y i‖ := by sorry

theorem packed_norm (hd : 1 ≤ d) (a : X → ℂ) (f : FullFamily M d X) (i : X) :
    ‖packed hd a f i‖ = ‖wave hd a f i‖ := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Row Recursion Print Planes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the digital time register at every cell of a query. The
one-step estimate is on the whole stored vector, with a common public
address and independent complex vacuum amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (err)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (Timing lanes active prec)
open scoped Classical
variable {X J : Type} {a M d : ℕ}

def plane [Fintype J] (τ : J → Bits a) (hd : 1 ≤ d) (z : J → X → ℂ)
    (x : J → FullFamily M d X) (v : J → X) :=
  SchurControl.store τ (fun j => packed hd (z j) (x j) (v j))

variable [Timing]

def ScaledTrace (a N M d D w r : ℕ) (u : ℕ → ℕ → ℝ)
    (f : ℕ → FullFamily M d X) : Prop :=
  ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d), ∀ k : Positive M,
    Fired D w (prec N + a) ((enumerate M d).symm b) (active N M d r c b.val k.val.val)
      (u c b.val) (f (c*lanes M d+b.val) k) (f (c*lanes M d+b.val+1) k)

def ScaledTrack (τ : J → Bits a) (N M d D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (v y : J → FullFamily M d X) : Prop :=
  ∀ j, ∃ (z : ℕ → FullFamily M d X) (f : ℕ → ℕ → FullFamily M d X),
    z 0 = v j ∧ z (N^6) = y j ∧ ∀ r < N^6,
      f r 0 = z r ∧ ScaledTrace a N M d D w r (fun c b => RetainedRegisters.clock τ j * u r c b) (f r) ∧
      (∀ k i, ‖f r (iterations N Timing.power*lanes M d) k i-z (r+1) k i‖ ≤
        err N (1+4) * ‖z r k i‖) ∧ (∀ k i, ‖z (r+1) k i‖ = ‖z r k i‖)

def ScaledUnitStep [Fintype J] (τ : J → Bits a) (U : Family) (q l h N M w D s : ℕ)
    (hd : 1 ≤ d) (ε : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (X : Type) : Prop :=
  ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d),
    ∀ x y : J → FullFamily M d X, ∀ z : J → X → ℂ, ∀ v : J → X,
      (∀ j (k : Positive M), Fired D w (prec N + a) ((enumerate M d).symm b)
        (active N M d r c b.val k.val.val) (RetainedRegisters.clock τ j * u r c b.val)
        (x j k) (y j k)) →
      (‖plane τ hd z x v‖ ≤ 1) →
      let p := U (itemKey q l h r c b.val)
      p.1 ≤ M*N^s+1 ∧ step p (plane τ hd z x v) (plane τ hd z y v) ε

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Query either side in parallel, and collect the same side in reverse.
The inverse uses the new slot values and retained marks only. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input bits marks)
open InteractionLayerRoute (Head Pick heads roster readRows reverseTable collectRows)
open QueryCapacityPack (Letters)
open BitCircuit (code width)
variable {n z K M N b w : ℕ} {A H Y : DataBank} {v : ℕ → Bool}

def sendCount (M N K b : ℕ) := lookupCount (2*M) (N*K) (width (Pick M)) b
def sendRows (n z M N K b : ℕ) (A H Y : DataBank) (c : Bool) :=
  lookupRows n (2*M) (N*K) (width (Pick M)) b (itemTag z M A) Y (slotTag z M K H c)
def sendFlag (n M N K b : ℕ) := lookupFlag n (2*M) (N*K) (width (Pick M)) b
def sendWord (n M N K b : ℕ) := lookupBank n (2*M) (N*K) (width (Pick M)) b

def pullCount (M N K b : ℕ) := lookupCount (N*K) (2*M) (width (Pick M)) b
def pullRows (n z M N K b : ℕ) (A H Y : DataBank) (c : Bool) :=
  lookupRows n (N*K) (2*M) (width (Pick M)) b (slotTag z M K H c) Y (itemTag z M A)
def pullFlag (n M N K b : ℕ) := lookupFlag n (N*K) (2*M) (width (Pick M)) b
def pullWord (n M N K b : ℕ) := lookupBank n (N*K) (2*M) (width (Pick M)) b

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n N (width (Head M)) H)
include hz ha hh

theorem send_safe (hy : Available n (2*M) b Y) (K : ℕ) (c : Bool) :
    Live n (sendCount M N K b) (sendRows n z M N K b A H Y c) := by sorry

theorem send_before (hy : Available n (2*M) b Y) (K : ℕ) :
    Accepts (n+sendCount M N K b) (N*K) (sendFlag n M N K b) ∧
    Available (n+sendCount M N K b) (N*K) b (sendWord n M N K b) := by sorry

theorem pull_safe (hy : Available n (N*K) b Y) (c : Bool) :
    Live n (pullCount M N K b) (pullRows n z M N K b A H Y c) := by sorry

theorem pull_before (hy : Available n (N*K) b Y) :
    Accepts (n+pullCount M N K b) (2*M) (pullFlag n M N K b) ∧
    Available (n+pullCount M N K b) (2*M) b (pullWord n M N K b) := by sorry

end

section
variable (q : Input (2*M) w) (hz : FixedPair v z) (hk : K ≤ 2*(2*M))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (heads q K N i)))
include hz hk ha hh

theorem send_run (c : Bool) (x : Letters (2*M) b) (hy : Carries v Y x)
    (hr : Runs n (sendCount M N K b) (sendRows n z M N K b A H Y c) v) (i : Fin (N*K)) :
    v (sendFlag n M N K b i.val) = (readRows q K N c x i).1 ∧
    Encodes v b (sendWord n M N K b i.val) (readRows q K N c x i).2.val := by sorry

theorem pull_run (c : Bool) (y : Letters (N*K) b) (hy : Carries v Y y)
    (hr : Runs n (pullCount M N K b) (pullRows n z M N K b A H Y c) v) (i : Fin (2*M)) :
    v (pullFlag n M N K b i.val) = (collectRows q K N c y i).1 ∧
    Encodes v b (pullWord n M N K b i.val) (collectRows q K N c y i).2.val := by sorry

end

section
variable {n z M N K b : ℕ → ℕ} {A H Y : ℕ → DataBank} {c : ℕ → Bool}

theorem sendCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => sendCount (M i) (N i) (K i) (b i)) := by sorry

theorem pullCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => pullCount (M i) (N i) (K i) (b i)) := by sorry

theorem sendRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hh : BinaryBank H) (hy : BinaryBank Y)
    (hc : Fast c) : TableRows (fun i =>
      sendRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (H i) (Y i) (c i)) := by sorry

theorem pullRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hh : BinaryBank H) (hy : BinaryBank Y)
    (hc : Fast c) : TableRows (fun i =>
      pullRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (H i) (Y i) (c i)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Site Bank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform printing for the dynamic multi-lane key panel. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerFlag (letter_fast)
variable {n m d k i : ℕ → ℕ} {P X : ℕ → DataBank}

theorem stride_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => stride (m q) (d q) (k q)) := by sorry

theorem keyFee_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => keyFee (m q) (d q) (k q)) := by sorry

theorem atSite_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hi : Fast i) :
    Fast (fun q => atSite (n q) (m q) (d q) (k q) (i q)) := by sorry

theorem keysRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) (hx : BinaryBank X) :
    TableRows (fun q => keysRows (n q) (m q) (d q) (k q) (P q) (X q)) := by sorry

theorem keysBank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hp : BinaryBank P) :
    BinaryBank (fun q => keysBank (n q) (m q) (d q) (k q) (P q)) := by sorry

theorem signs_fast (hm : Fast m) (hp : BinaryBank P) :
    TableBits (fun q => signs (m q) (P q)) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical pair-to-block conversion, a compact core, and the exact inverse
conversion. Both adapters are independent of the digit and amplitude data. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext EffectiveLibraryBits QueryPhysical
open InteractionLayerNext.Order (gather gather_printed gather_bound)
open InteractionLayerLength (Amps)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X J : Type} [Fintype J]
  {N M d D B a s : ℕ} {H ε : ℝ} {v : Σ n, Circuit n} {l : List ℕ}

def wrap (M d a : ℕ) (c : Σ n, Circuit n) :=
  let u := front a (gather M d)
  chain (chain u c) (Slot.undoCall u)

theorem wrap_print {M d a : ℕ → ℕ}
    (hm : Fast M) (hd : Fast d) (ha : Fast a) (hv : Printed V) :
    Printed (fun i => wrap (M i) (d i) (a i) (V i)) := by sorry

theorem wrap_action (τ : J → Bits a) (hd : 1 ≤ d) (x y : X → J → Amps M d)
    (h : PortAction v.2 (compactPort τ hd x) (compactPort τ hd y) ε) :
    PortAction (wrap M d a v).2 (pairPort τ hd x) (pairPort τ hd y) ε := by sorry

theorem wrap_cost (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s)
    (h : Trace V lib N M d D B H v l) (a : ℕ) :
    Trace V lib N M d D (a + M*N^s + B + (a + M*N^s)) H (wrap M d a v) l := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Visits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every call of the public printer is read at the position where it
is executed. The inverse and conjugate flags are applied to the entire
forward circuit, including its ancilla cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (FullFamily weight)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (before wave reflect output action)
open PhaseLogCalls (Query)
open scoped Classical

variable {N M d w D a b p s r : ℕ} {F U : Family}
  {h : ℝ} [Nonempty (Fin d)]

def nodeAngle (N a b i j : ℕ) :=
  angle (PhaseTaylorSchedule.cuts (-((a:ℝ)/b)) (nLevel N)) (nLevel N+1) (pLevel N) i j

def Unsigned (F : Family) (N M d w D a b p : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p) →
    ∀ (x : FullFamily M d (UnitInput M d w)) (c : UnitInput M d w → ℂ),
      (∀ k t, QueryNarrow.Supported w (x k t)) →
      (∀ t, ‖wave hd c x t‖ ≤ 1) →
      ∀ t, step (F (placeKey (request N M d w D a b) i j))
        (packed hd c x t) (packed hd c (advance z x) t) (Real.exp (-5*N))

def Progress (F : Family) (N M d w D a b : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let z := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (issue F q r) (point N hd z x r) (point N hd z x (r+1)) (Real.exp (-5*N))

omit [Nonempty (Fin d)] in
theorem at_visit (hn : 0 < N) (hr : r < visitCount N) (h : ℝ) :
    let q := queryAt (PhaseTaylorSchedule.cuts h (nLevel N)) (nLevel N+1) (pLevel N) r
    (phaseList N h)[r]? = some q ∧
    (phaseList N h).take (r+1) = (phaseList N h).take r ++ [q] := by sorry

theorem progress (hn : 0 < N) (hd : 2 ≤ d)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p)
    (hu : Unsigned F N M d w D a b p (by omega)) :
    Progress F N M d w D a b (by omega) := by sorry

theorem visits (hn : 0 < N) (hd : 2 ≤ d)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p)
    (hu : Unsigned (body U s) N M d w D a b p (by omega)) :
    Visits U N M d w D a b s (by omega) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both the ledger and the relative error refer to the concrete
ordered word ports. No noncomputable permutation enters the printer. -/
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

open scoped Classical

def printedLayer (U : Family) (s : ℕ) := machine Order.adapter U s

theorem printedLayer_printed {U : Family} (hu : Printed U) (s : ℕ) :
    Printed (printedLayer U s) := by sorry

def OrderedAction (T : Family) (N M d w D a b : ℕ) :=
  let v := T (request N M d w D a b)
  let z := -((a:ℝ)/b)
  ∀ hd : 1 ≤ d, PortAction v.2 (Order.column (M:=M) (w:=w) hd 1)
    (Order.column hd (Real.exp (-Real.pi*z))) (Real.exp (-(N:ℝ)))

def OrderedBill (V T : Family) (N M d w D a b e R : ℕ) (lib : Library) :=
  let v := T (request N M d w D a b)
  (∃ l, Trace V lib N M d D (M*N^e) (cap M D N e) v l) ∧
    v.2.length ≤ M*N^e*(1+R)

variable {V U : Family} {lib : Library} {N M d w D a b s G R : ℕ} {δ : ℝ}

theorem ordered_idle (hi : Installed V lib N M D G R δ)
    (h : M = 0 ∨ d = 1 ∨ a = 0) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (s : ℕ) :
    OrderedBill V (printedLayer U s) N M d w D a b (rank s) R lib ∧
      OrderedAction (printedLayer U s) N M d w D a b := by sorry

theorem ordered_live [Nonempty (Fin d)] (hi : Installed V lib N M D G R δ)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s) (hM : 0 < M) (hd : 2 ≤ d) (ha : 0 < a)
    (hm : (M:ℝ) ≤ Real.exp N) (hdD : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hu : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hv : Visits U N M d w D a b s (by omega)) :
    OrderedBill V (printedLayer U s) N M d w D a b (rank s) R lib ∧
      OrderedAction (printedLayer U s) N M d w D a b := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Tray
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entry map intertwines the compact sum over both words and
the length-tagged phase bus, even on the isolated vacuum sector. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model InteractionLayerNext SmallUniform
open NandCompiler (ket join zeros)

open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open LabelConversion (Packed)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T : RegisterBus.Clock.Plan}
    {X : Type} {hw : 0 < Nat.clog 2 (M+1)}

theorem zero_word (hd : 1 ≤ d) (u : Pair (0 : Clock M).val d) :
    BitCircuit.code (Packed.mk (Order.bank hd (0 : Clock M) u.1 u.2)) =
      zeros (2*M * Nat.clog 2 d) := by sorry

theorem quiet_input (hd : 1 ≤ d) (u : Pair (0 : Clock M).val d)
    (ht : RegisterBus.Clock.row T 0 h = zeros h)
    (he : en 0 = false) :
    RegisterBus.bits (RegisterBus.Clock.row T 0 h) (Panel.value M D en 0)
      (widened hd (0 : Clock M) u ∘ ordering M) = zeros (RegisterBus.input h (2*M) d) := by sorry

theorem tag_basis {t n : ℕ} (b : Bits t) (x : Bits n) :
    ShuffleLift.slot (GridFlagAux.turn (Control.flat t n)) b (ket x) = ket (join b x) := by sorry

theorem into_live (hd : 1 ≤ d) (x : FullFamily M d X) (i : X)
    (l : Positive M)
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin
      (∑ u : Pair l.val.val d, x l i ((PrefixCoordinates.β l.val.val d).symm u) •
        ket (Order.compact hd l.val u.1 u.2))) =
    ReachPad hout (RectShift.front (off l.val)
      (RegisterBus.frame hd (fun k => Panel.value M D en k.val.val)
        (RegisterBus.Clock.row T l.val.val h) l (x l i))) := by sorry

theorem into_collect (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (ht : RegisterBus.Clock.row T 0 h = zeros h)
    (he : en 0 = false)
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin (packed hd a x i)) =
    ReachPad hout (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
      (fun z => RegisterBus.Clock.row T z.2.val.val h) x) i) := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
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

variable {X : Type} {n m l : ℕ} {A F : Family} {z : ℕ} {ε : ℝ}

theorem frame_action {x y : X → Space n} {u v : X → Space m}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (hf : PortAction (F z).2 u v ε) :
    PortAction (frame A F z).2 x y ε := by sorry

theorem unit_action {V B : Family} {w : ℕ → ℕ} {t : ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (RegisterBus.itemPhase w true z).2 u i 0)
    (h₂ : PortAction (RegisterBus.itemPhase w false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : PortAction (itemPulse V (t+2) (retainAt w) z).2 a b ε) :
    PortAction (unit V A B t w z).2 x y ε := by sorry

theorem packed_step {M d : ℕ} {c : Σ n, Circuit n} {hd : 1 ≤ d}
    {x y : InteractionLayerShare.FullFamily M d X} {a : X → ℂ}
    (h : PortAction c.2 (InteractionLayerGeneral.packed hd a x) (InteractionLayerGeneral.packed hd a y) ε)
    (hε : 0 ≤ ε) (hu : ∀ i, ‖InteractionLayerLedger.wave hd a x i‖ ≤ 1) (i : X) :
    step c (InteractionLayerGeneral.packed hd a x i) (InteractionLayerGeneral.packed hd a y i) ε := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Planes Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relative errors at individual bit values sum without charging
the number of possible clock values. -/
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

open RegisterBus.Schedule (Timing)
open SchurControl (store energy)
open Prepare (payload headSize)
variable [Timing] {V B : Family} {u : ℕ → ℝ} {z : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

omit [Timing] in
theorem insert_point {v : Σ n, Circuit n} {x y : Space (b+n)} {s : Bool}
    (h : PortAction v.2 (fun _ : Unit => insert b n s x)
      (fun _ => insert b n s y) ε) :
    ‖y‖ = ‖x‖ ∧ step v (insert b n s x) (insert b n s y) (ε*‖x‖) := by sorry

theorem full_point (hτ : Function.Injective τ) (hb : payload z = b) (hn : headSize z = n)
    (hf : ∀ i, (one V B u t (Nat.pair z i)).1 ≤
      RegisterBus.Schedule.limit z * work z ^ (t+20))
    (x : ℕ → J → Space (b+n)) (hx : ‖store τ (x 0)‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i : Fin a, ∀ j, PortAction (one V B u t (Nat.pair z i.val)).2
      (fun _ : Unit => insert b n (τ j i) (x i.val j))
      (fun _ => insert b n (τ j i) (x (i.val+1) j)) ε) :
    step (full V B u t (Nat.pair z a)) (store τ (x 0)) (store τ (x a)) (a*(2*ε)) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes View
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A normalized zero-length label also exists at width zero. Family
indices select coherent amplitude vectors and do not consume wires. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output)
open SchurControl (store)
open scoped Classical
variable {M d w a : ℕ} {X J : Type} [Fintype J]

def vacuum (M d w : ℕ) (hd : 1 ≤ d) : UnitInput M d w := by
  let s : Tableaux.Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩
  let t : Tableaux.SYT s := Classical.choice (YoungIrrep.nonempty_syt s)
  let v : HeckeEncoding.Labels 0 d := ⟨⟨s,by simp [s,Tableaux.height]⟩,t,t⟩
  have hv : Tableaux.width v.1.val ≤ w := by simp [v,s,Tableaux.width]
  let x : CutWidthProjection.Inputs M d w := ⟨0,⟨v,hv⟩⟩
  refine ⟨fun y => if y = x then 1 else 0,?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

def weights (q : Raw J M d) (j : J) (_ : X) := q.1 j

variable [Nonempty (Fin d)]

def frameAt (q : Raw J M d) (l : J → List Query) (j : J) : FullFamily M d X :=
  output (l j) (original q (fun _ => 0) j)

theorem frame_eq (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d)
    (l : J → List Query) (v : J → X) :
    plane τ hd (weights q) (frameAt q l) v = play τ hd q l := by sorry

theorem play_zero (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d) :
    play τ hd q (fun _ => []) = register τ hd q (fun _ => 0) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Retained Registers Aligned
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every length, row, cycle, band and retained column is aligned with its
printed action. Idle padding through the last public address is included. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
open InteractionLayerGeneral (ScaledTrack)
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (rotations rotation_count rotation_at)
open QueryNarrow
open InteractionLayerNext.BandTree (factor_at)
open InteractionLayerShare (FullFamily Positive)
open InteractionLayerLedger (evolveAll cycles)
open TwoGroupsCoherent (family)
variable {N M d D w k : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a} {J : Type} {τ : J → Model.Bits a}

theorem chain [Nonempty (Fin d)] (hθ : |gain θ| ≤ 1) (hN : least ≤ N)
    (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hdD : d ≤ D) (hkD : k ≤ D^2) (hw : w ≤ D)
    (hk' : (k:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (x : X → Full k d) (hv : ∀ i, Supported w (x i)) :
    Chain θ N M D w u 0 (N^6) x (fun i => op k d (family k d (h * gain θ)) (x i)) := by sorry

theorem track [Nonempty (Fin d)] (hN : least ≤ N)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (hτ : ∀ j, |clock τ j| ≤ 1)
    (v : J → FullFamily M d X) (hv : ∀ j k i, Supported w (v j k i)) :
    ScaledTrack τ N M d D w u v (fun j => evolveAll (h * clock τ j) (v j)) := by sorry

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Main Physical Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical words have consecutive binary fields. The change of coordinates
below is used only in the proof. It is never passed to a printer. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {N M d w D e t K R G a b : ℕ}
  {v : Σ n, Circuit n} {lib : Library} {θ δ ε H : ℝ} {l : List ℕ}

def inModel (M d : ℕ) (v : Σ n, Circuit n) : Circuit v.1 :=
  if h : Order.pairSize M d ≤ v.1 then Order.circuit h v.2 else v.2

def interpret (T : Machine) (q : ℕ) : Σ n, Circuit n :=
  ⟨(T q).1,inModel (reqM q) (reqd q) (T q)⟩

theorem inModel_length (M d : ℕ) (v : Σ n, Circuit n) :
    (inModel M d v).length = v.2.length := by sorry

attribute [local irreducible] inModel

theorem interpret_size (T : Machine) (q : ℕ) :
    (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by sorry

theorem interpret_request (T : Machine) (N M d w D a b : ℕ) :
    let q := request N M d w D a b
    interpret T q = ⟨(T q).1,inModel M d (T q)⟩ := by sorry

theorem inModel_trace {B : ℕ} (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,inModel M d v⟩ l := by sorry

def PhysicalAction (v : Σ n, Circuit n) (M d w : ℕ) (θ ε : ℝ) : Prop :=
  ∀ hd : 1 ≤ d, PortAction v.2 (Order.column (M:=M) (w:=w) hd 1)
    (Order.column hd θ) ε

theorem inModel_acts (ha : PhysicalAction v M d w θ ε) (hd : 1 ≤ d) :
    Acts ⟨v.1,inModel M d v⟩ M d w hd θ ε := by sorry

def Ordered (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ →
    let v := T (request N M d w D a b)
    let B := M*N^e
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    PhysicalAction v M d w (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem Ordered.layer (h : Ordered V T t K e) : Layer61 V (interpret T) t K e := by sorry

theorem Ordered.rows (h : Ordered V T t K e) : Rows52 V (interpret T) t K e := by sorry

end FourierSchur.MainPhysical

end
end

-- Register Loading Shelf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the representative computation once for both arms of a bucket.
The read bank emits one occupancy bit and b little-endian bits per cell
on each side. The two sorted reads use the same retained marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input marks)
open InteractionLayerRoute (readRows collectRows)
open QueryCapacityPack (Letters)
open QueryCapacity (buckets bucket_spec)
open BitCircuit (code)
variable {n z K M N b w : ℕ} {A Y : DataBank} {v : ℕ → Bool}

def shelfCount (M N K b : ℕ) := indexCount M N + (sendCount M N K b + sendCount M N K b)
def shelfBase (n M N K b : ℕ) (c : Bool) :=
  if c then n+indexCount M N + sendCount M N K b else n+indexCount M N
def shelfRows (n z M N K b : ℕ) (A Y : DataBank) :=
  let H := indexCell n M N
  concatAt (indexCount M N) (indexRows n z M N K A)
    (concatAt (sendCount M N K b)
      (sendRows (shelfBase n M N K b false) z M N K b A H Y false)
      (sendRows (shelfBase n M N K b true) z M N K b A H Y true))
def shelfFlag (n M N K b : ℕ) (c : Bool) := sendFlag (shelfBase n M N K b c) M N K b
def shelfWord (n M N K b : ℕ) (c : Bool) := sendWord (shelfBase n M N K b c) M N K b

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
  (hy : Available n (2*M) b Y)
include hz ha hy

theorem shelf_safe (N K : ℕ) :
    Live n (shelfCount M N K b) (shelfRows n z M N K b A Y) := by sorry

theorem shelf_before (N K : ℕ) (c : Bool) :
    Accepts (n+shelfCount M N K b) (N*K) (shelfFlag n M N K b c) ∧
    Available (n+shelfCount M N K b) (N*K) b (shelfWord n M N K b c) := by sorry

end

theorem shelf_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (x : Letters (2*M) b) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (hy : Carries v Y x)
    (hr : Runs n (shelfCount M N K b) (shelfRows n z M N K b A Y) v)
    (c : Bool) (i : Fin (N*K)) :
    v (shelfFlag n M N K b c i.val) = (readRows q K N c x i).1 ∧
    Encodes v b (shelfWord n M N K b c i.val) (readRows q K N c x i).2.val := by sorry

section
variable {n z M N K b : ℕ → ℕ} {A Y : ℕ → DataBank} {c : ℕ → Bool}

theorem shelfCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => shelfCount (M i) (N i) (K i) (b i)) := by sorry

theorem shelfRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun i => shelfRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (Y i)) := by sorry

theorem shelfBase_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    Fast (fun i => shelfBase (n i) (M i) (N i) (K i) (b i) (c i)) := by sorry

theorem shelfFlag_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    TableBits (fun i => shelfFlag (n i) (M i) (N i) (K i) (b i) (c i)) := by sorry

theorem shelfWord_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    BinaryBank (fun i => shelfWord (n i) (M i) (N i) (K i) (b i) (c i)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From the retained row marks and the present slot bank, read the
physical digits and restore their site order. The live result gives
the updated site letter after restoring its alphabet offset. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast)
open InteractionLayerRoute (Keys collectRows digit up parts)
open InteractionLayerNext.Slot (payload)
open InteractionLayerUnpack (stripe live_value choose_iff groupAt)
open InteractionLayerEvolve (fiber cutBits)
open QueryScan (marks len)
open QueryCapacity (buckets bucket_spec)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open BitCircuit (code)
variable {n z K M j p d m : ℕ} {A B : DataBank} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def restoreCost (M K j : ℕ) :=
  indexCount M (4*M/K) + pullCount M (4*M/K) K (Nat.clog 2 j)
def restoreRows (n z M K j p : ℕ) (A B : DataBank) (c : Bool) :=
  let N := 4*M/K
  concatAt (indexCount M N) (indexRows n z M N K A)
    (pullRows (n+indexCount M N) z M N K (Nat.clog 2 j) A (indexCell n M N)
      (stripePort p K j B c) c)
def restoreFlag (n M K j : ℕ) :=
  pullFlag (n+indexCount M (4*M/K)) M (4*M/K) K (Nat.clog 2 j)
def restoreWord (n M K j : ℕ) :=
  pullWord (n+indexCount M (4*M/K)) M (4*M/K) K (Nat.clog 2 j)

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hb : Available n (4*M/K) (InteractionLayerNext.Slot.width p K j) B)
include hz ha hb

theorem restore_safe (c : Bool) :
    Live n (restoreCost M K j) (restoreRows n z M K j p A B c) := by sorry

theorem restore_before :
    Accepts (n+restoreCost M K j) (2*M) (restoreFlag n M K j) ∧
    Available (n+restoreCost M K j) (2*M) (Nat.clog 2 j) (restoreWord n M K j) := by sorry

end

theorem restore_run (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (q : Keys (2*M) d) (x : Sites M → Fin d) (s : Bool → ℝ)
    (hk : K ∈ buckets M) (hj : 0 < j) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K j) (restoreRows n z M K j p A B c) v) (i : Fin (2*M)) :
    let y := collectRows q K (4*M/K) c (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) i
    v (restoreFlag n M K j i.val) = y.1 ∧
      Encodes v (Nat.clog 2 j) (restoreWord n M K j i.val) y.2.val := by sorry

theorem restored_letter (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ) (hd : 0 < d)
    (hk : K ∈ buckets M) (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K j) (restoreRows n z M K j p A B c) v)
    (i : Fin (2*M)) (hi : (q i).1 ≠ idle d i) (hg : groupAt d q i = (K,j,c)) :
    v (restoreFlag n M K j i.val) = true ∧
      ∃ y : RoutingRecord.Word (Nat.clog 2 j),
      Encodes v (Nat.clog 2 j) (restoreWord n M K j i.val) y.val ∧
        up hd (digit hj y) (parts d q i).2.1 = x (e i) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Pass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single chronological tape for all cut sites. The keys stay live for
the whole loading pass, including the final transparent idle letters. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow
open QueryKey (keyBits bits Layer Static)
open CircuitPrinter.Channel
open BitCircuit (code)
open InteractionLayerRoute (panel Keys shifts)
open InteractionLayerEvolve (fiber decode_site idleLetter)
open QueryCutLevel (Level)
variable {n m d k M : ℕ} {P X : DataBank} {v : ℕ → Bool}

def passFee (m d k : ℕ) := keyFee m d k + (markCount m (keyBits m d) +
  (shiftCount m d + keepCost d*m))
def keyEnd (n m d k : ℕ) := n + keyFee m d k
def markEnd (n m d k : ℕ) := keyEnd n m d k + markCount m (keyBits m d)
def shiftEnd (n m d k : ℕ) := markEnd n m d k + shiftCount m d
def passRows (n m d k : ℕ) (P X : DataBank) :=
  let q := keysBank n m d k P
  concatAt (keyFee m d k) (keysRows n m d k P X)
    (concatAt (markCount m (keyBits m d)) (markRows (keyEnd n m d k) n m (keyBits m d) q)
      (concatAt (shiftCount m d) (shiftRows (markEnd n m d k) m d q X)
        (keepRows (shiftEnd n m d k) n d q X)))

def flags (n m d k : ℕ) (P : DataBank) :=
  markBank (keyEnd n m d k) n m (keyBits m d) (keysBank n m d k P)

theorem pass_ready (hp : Available n m (head m+3) P) (hx : Available n m (Nat.clog 2 d) X)
    (k : ℕ) : Live n (passFee m d k) (passRows n m d k P X) ∧
    let t := n+passFee m d k
    n+2 ≤ t ∧ Available t m (keyBits m d+1) (keysBank n m d k P) ∧
    Available t m (markWidth m) (flags n m d k P) ∧
    Available t m (bits d) (shiftBank (markEnd n m d k) d) ∧
    Available t m (Nat.clog 2 (d+1)) (keepBank (shiftEnd n m d k) d) := by sorry

theorem pass_run {S : Type} [Fintype S] [DecidableEq S] {e : Fin (2*M) ≃ S}
    {rs : Layer S d} {x : S → Fin d} {q : Keys (2*M) d} {o : S → Bool}
    (hl : Level k rs) (hs : Static rs) (hf : fiber e rs k q x)
    (hp : ∀ i : Fin (2*M), Reads v (P i.val) (code (panel e o rs i)))
    (hx : ∀ i : Fin (2*M), Reads v (X i.val) (code (x (e i))))
    (hr : Runs n (passFee (2*M) d k) (passRows n (2*M) d k P X) v) :
    FixedPair v n ∧ (∀ i, Reads v (keysBank n (2*M) d k P i.val) (code (q i))) ∧
    (∀ i, Reads v (flags n (2*M) d k P i.val) (code (QueryScan.marks q i))) ∧
    Carries v (shiftBank (markEnd n (2*M) d k) d) (shifts q (x ∘ e)) ∧
    (∀ i, Reads v (keepBank (shiftEnd n (2*M) d k) d i.val) (code (idleLetter e q x i))) := by sorry

theorem pass_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    passFee m d k ≤ m*(10000*QueryKey.size m d^3+2+(19*bits d+4)+keepCost d) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error composition across physical registers of different widths. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext SmallUniform
open InteractionLayerNext.Order (gather)
open InteractionLayerLength (Amps)
open CircuitPrinter (step)
variable {X J : Type} [Fintype J] {M d a n m p : ℕ} {u v : Σ n, Circuit n}
  {x : Space n} {y : Space m} {z : Space p} {ε δ : ℝ}

def walk (u : Σ k, Circuit k) (x : Space n) (y : Space m) (ε : ℝ) : Prop :=
  ∃ hn : n ≤ u.1, ∃ hm : m ≤ u.1, ‖run u.2 (ReachPad hn x) - ReachPad hm y‖ ≤ ε

theorem walk_pad (h : walk u x y ε) {k : ℕ} (hw : u.1 ≤ k) :
    walk ⟨k,SmallUniform.widen hw u.2⟩ x y ε := by sorry

theorem walk_seq {k : ℕ} {c d : Circuit k} (h : walk ⟨k,c⟩ x y ε)
    (g : walk ⟨k,d⟩ y z δ) : walk ⟨k,c++d⟩ x z (ε+δ) := by sorry

theorem walk_chain (h : walk u x y ε) (g : walk v y z δ) :
    walk (chain u v) x z (ε+δ) := by sorry

theorem walk_exact {f : X → Space n} {g : X → Space m}
    (h : PortAction u.2 f g 0) (i : X) :
    walk u (f i) (g i) 0 ∧ ‖f i‖ = ‖g i‖ := by sorry

theorem walk_conj {f g : X → Space n} {s t : X → Space m}
    (hf : PortAction u.2 f s 0) (hg : PortAction u.2 g t 0) (i : X)
    (h : step v (s i) (t i) ε) :
    step (chain (chain u v) (Slot.undoCall u)) (f i) (g i) ε := by sorry

theorem wrap_step (τ : J → Bits a) (hd : 1 ≤ d) (f g : X → J → Amps M d) (i : X)
    (h : step v (compactPort τ hd f i) (compactPort τ hd g i) ε) :
    step (wrap M d a v) (pairPort τ hd f i) (pairPort τ hd g i) ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Line
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relative analytic defects are combined over the direct sum of
lengths in the compact physical layout. An actual table entry is
charged once even for a superposition of all positive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLength (UnitInput load_dist)
open InteractionLayerShare (FullFamily Positive stacked fullBox_norm collect_mass)
open InteractionLayerLedger (wave wave_norm err)
open QueryPulseThreshold (threshold callExponent)
open PrefixCoordinates (β)
open scoped Classical

variable {X : Type} {U : Family} {N H M d w D a b p s i j : ℕ} {δ ε : ℝ}

theorem packed_relative (hd : 2 ≤ d) (a : X → ℂ) {x y z : FullFamily M d X}
    (he : 0 ≤ ε) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1)
    (h : ∀ k i, ‖y k i - z k i‖ ≤ ε*‖x k i‖) (i : X) :
    ‖packed (by omega : 1 ≤ d) a y i - packed (by omega) a z i‖ ≤ ε := by sorry

/-- The physical chronological condition. Width and action both
refer to the actual item pulled from the binary table at (r,c,k). -/
def Cells (U : Family) (q i j N p s : ℕ) (hd : 1 ≤ d) (ε : ℝ)
    (a : X → ℂ) (y : ℕ → ℕ → FullFamily M d X) :=
  ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
    let v := U (itemKey q i j r c k)
    let t := c*bandSize M d+k
    v.1 ≤ M*N^s+1 ∧ ∀ x, step v (packed hd a (y r t) x) (packed hd a (y r (t+1)) x) ε

/-- One endpoint between adjacent rows and the internal states of all
bands, including idle cells. This predicate is independent of any gates. -/
def Rows (N p : ℕ) (x z : FullFamily M d X) (f : ℕ → FullFamily M d X)
    (y : ℕ → ℕ → FullFamily M d X) :=
  f 0 = x ∧ f (N^6) = z ∧
  ∀ r < N^6, y r 0 = f r ∧ (∀ k i, ‖f (r+1) k i‖ = ‖f r k i‖) ∧
    ∀ k i, ‖y r (iterations N p * bandSize M d) k i - f (r+1) k i‖ ≤
      err N (1+4) * ‖f r k i‖

theorem row_bound {x z : FullFamily M d X} {f : ℕ → FullFamily M d X}
    {y : ℕ → ℕ → FullFamily M d X} (hd : 2 ≤ d) (a : X → ℂ)
    (h : Rows N p x z f y) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    ∀ r ≤ N^6, ∀ i, ‖wave (by omega : 1 ≤ d) a (f r) i‖ ≤ 1 := by sorry

theorem per_query {x z : FullFamily M d X} {f : ℕ → FullFamily M d X}
    {y : ℕ → ℕ → FullFamily M d X} (hd : 2 ≤ d) (a₀ : X → ℂ)
    (hn : threshold target 1 p ≤ N) (hh : Sufficient N H p)
    (hm : (M:ℝ) ≤ Real.exp N) (hl : (d:ℝ) ≤ Real.exp N) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*H))
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hr : Rows N p x z f y) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a₀ x i‖ ≤ 1)
    (hc : Cells U (request N M d w D a b) i j N p s (by omega)
      (slotError H M d D δ) a₀ y) (t : X) :
    step (sweep U p s (placeKey (request N M d w D a b) i j))
      (packed (by omega : 1 ≤ d) a₀ x t) (packed (by omega) a₀ z t) (Real.exp (-5*N)) := by sorry

variable [Nonempty (Fin d)]

def Grid (U : Family) (N H M d w D a b p s : ℕ) (δ : ℝ)
    [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p) →
    ∀ (x : FullFamily M d (UnitInput M d w)) (c : UnitInput M d w → ℂ),
      (∀ k t, QueryNarrow.Supported w (x k t)) →
      (∀ t, ‖wave hd c x t‖ ≤ 1) →
      ∃ f y, Rows N p x (advance z x) f y ∧
        Cells U (request N M d w D a b) i j N p s hd (slotError H M d D δ) c y

theorem unsigned (hd : 2 ≤ d) (hn : threshold target 1 p ≤ N) (hh : Sufficient N H p)
    (hm : (M:ℝ) ≤ Real.exp N) (hl : (d:ℝ) ≤ Real.exp N) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*H))
    (hw : Order.compactSize M d ≤ M*N^s+1) (hg : Grid U N H M d w D a b p s δ (by omega)) :
    Unsigned (sweep U p s) N M d w D a b p (by omega) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Emission
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resource accumulation and action for the explicit binary emitter.
Only the inner table positions depend on the time-degree parameter.
Public interpolation and the port circuit retain their original keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLength (UnitInput)
open QueryPulseThreshold (threshold pulseDegree)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerNext.Order (compactSize compactColumn adapter)
open scoped Classical

def degreeAt (p : ℕ) := pulseDegree (1+4+6) 1 p
def amount (p s : ℕ) := (((s+8+2)+degreeAt p+2)+6+2)+3+2
def estimate (p s : ℕ) := amount p s+1

variable {U V : Family} {p s N M d w D a b H G R : ℕ} {δ : ℝ} {lib : Library}

theorem amount_bound (hn : threshold (1+4+6) 1 p ≤ N) (hM : 1 ≤ M)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    cost N M d p s (M*N^s) ≤ M*N^amount p s := by sorry

theorem mounted_bill (hn : threshold (1+4+6) 1 p ≤ N) (hM : 1 ≤ M)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s)
    (hu : Bill V U lib H p N M d w D a b s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib H M d D (M*N^estimate p s) (cap M D N (estimate p s))
      (mountedScript adapter U p s (request N M d w D a b)) l := by sorry

section
variable [Nonempty (Fin d)]

theorem script_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Progress (sweep U p s) N M d w D a b (by omega)) :
    PortAction (script U p s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

theorem mounted_run (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : compactSize M d ≤ M*N^s+1)
    (hv : Progress (sweep U p s) N M d w D a b (by omega)) :
    PortAction (mountedScript adapter U p s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by sorry

end

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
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

namespace Prepare
open BitCircuit (code)
open NandCompiler (join zeros)
open RegisterBus.Schedule (enabled limit width table)
open InteractionLayerShare (Positive collect FullFamily)
open SmallCycleControl (registers)
open FlagFourier (join_zero)
variable {X : Type}

theorem enough {M : ℕ} (hm : 0 < M) : 0 < Nat.clog 2 (M+1) := by sorry

variable [RegisterBus.Schedule.Timing]
attribute [local irreducible] limit alphabet width RegisterBus.Schedule.table path work

theorem height_eq {z : ℕ} (hm : 0 < limit z) (T : RegisterBus.Clock.Plan) :
    feeder z T = into (limit z) (alphabet z) (path z) (width z) (mask z) T (enough hm) := by sorry

def presented (u : ℕ → ℝ) (z : ℕ) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :=
  collect a (RegisterBus.packed hd
    (fun l => Panel.value (limit z) (path z) (mask z) l.val.val)
    (fun r => RegisterBus.Clock.row (table funded u (extend z)) r.2.val.val (width z)) x)

theorem ready_action (u : ℕ → ℝ) (z : ℕ) (hm : 0 < limit z) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :
    PortAction (ready u z).2 (InteractionLayerGeneral.packed hd a x) (presented u z hd a x) 0 := by sorry

theorem ready_budget (u : ℕ → ℝ) (z : ℕ)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ work z)
    (hp : Slot.bits 1 ≤ work z)
    (hm : 0 < limit z) (hM : (limit z:ℝ) ≤ Real.exp (work z))
    (hd : (alphabet z:ℝ) ≤ Real.exp (work z)) :
    width z ≤ limit z * work z ^ 10 ∧
    (ready u z).1 ≤ limit z * work z ^ 10 ∧
    (ready u z).2.length ≤ limit z * work z ^ 10 := by sorry

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Retained Registers Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One switchable length table on the actual compact word layout. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model CircuitPrinter InteractionLayerNext
open NandCompiler (ket join zeros)
open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open LabelConversion (Packed)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T Z : RegisterBus.Clock.Plan} {X : Type}

def adapter (M d D h : ℕ) (en : Panel.Field) (T Z : RegisterBus.Clock.Plan) :=
  Choice.router (2*M*Nat.clog 2 d) (Nat.clog 2 (M+1)) M D h en T Z

def pre (M d : ℕ) := 2*M*Nat.clog 2 d + (1+Nat.clog 2 (M+1))
def post (M d h : ℕ) := 1+(registers M + RegisterBus.input h (2*M) d)

theorem bounds (M d D h : ℕ) (en : Panel.Field) (T Z : RegisterBus.Clock.Plan) :
    pre M d ≤ (adapter M d D h en T Z).1 ∧ post M d h ≤ (adapter M d D h en T Z).1 := by sorry

def line (M d : ℕ) (s : Bool) :=
  Planes.insert (2*M*Nat.clog 2 d) (Nat.clog 2 (M+1)) s

def row (T Z : RegisterBus.Clock.Plan) (s : Bool) (k h : ℕ) :=
  if s then RegisterBus.Clock.row T k h else RegisterBus.Clock.row Z k h

theorem into_word (s : Bool) (hd : 1 ≤ d) (l : Clock M) (u : Pair l.val d)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin
      (line M d s (ket (Order.compact hd l u.1 u.2)))) =
      ReachPad hout (RectShift.front (fun _ : Fin 1 => s) (ket (join (off l)
        (RegisterBus.bits (row T Z s l.val h) (Panel.value M D en l.val)
          (widened hd l u ∘ ordering M))))) := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Circuit Printer Planes Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugation affects every retained sector including the vacuum.
The inverse reverses the complete physical list at unchanged width. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output before action reflect)
open SchurControl (store energy)
open scoped Classical ComplexConjugate
variable {N M d w a : ℕ} {X J : Type} [Fintype J]
  {τ : J → Bits a} {ε : ℝ} {c : Σ m, Circuit m}

open QuerySegmentsFlags (mirror gate_start family_unitary)
open QuerySegmentsConjugate (bar bar_twice)
open InteractionLayerGeneral (packed_bar reflected undo advance)
open QueryCapacityPack (bar_sum)
open InteractionLayerLedger (bar_slot)

theorem mirror_step (hd : 1 ≤ d) (flag : Bool) (z : J → X → ℂ)
    (x y : J → FullFamily M d X) (v : J → X)
    (h : step c
      (plane τ hd (fun j => reflect flag (z j)) (fun j k i => mirror flag (x j k i)) v)
      (plane τ hd (fun j => reflect flag (z j)) (fun j k i => mirror flag (y j k i)) v) ε) :
    step (if flag then Slot.reflectCall c else c) (plane τ hd z x v) (plane τ hd z y v) ε := by sorry

variable [Nonempty (Fin d)]

def starting (f : J → ℝ) (q : Query) (x : J → FullFamily M d X) (j : J) :=
  before (scale (f j) q) (x j)

def ending (f : J → ℝ) (q : Query) (x : J → FullFamily M d X) (j : J) :=
  action (scale (f j) q) (x j)

theorem orient (hd : 1 ≤ d) (q : Query) (f : J → ℝ) (z : J → X → ℂ)
    (x : J → FullFamily M d X) (v : J → X)
    (h : step c
      (plane τ hd (fun j => reflect q.conjugate (z j)) (starting f q x) v)
      (plane τ hd (fun j => reflect q.conjugate (z j))
        (fun j => advance (q.parameter * f j) (starting f q x j)) v) ε) :
    step (Slot.selectCall c q.conjugate q.inverse)
      (plane τ hd z x v) (plane τ hd z (ending f q x) v) ε := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four binary rows of Algorithm 5.2 in the coordinates used by
the gate descriptions. All forward and reverse actions here refer to
the listed circuit itself, including at heights one and two. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Ports
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Rows
open RowRecursionPrice (Change Input changes deformation tolerance delta)
open RowHalvingScale (Bounded)
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε θ δ : ℝ} {l : List ℕ}

def acts (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (θ ε : ℝ) : Prop :=
  let n := Order.pairSize M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • Order.column hd 1 (f i)
    let y := ∑ i, a i • Order.column hd θ (f i)
    ‖x‖ = ‖y‖ ∧
    ‖run v.2 (ReachPad h x) - ReachPad h y‖ ≤ ε*‖x‖ ∧
    ‖run (dagger v.2) (ReachPad h y) - ReachPad h x‖ ≤ ε*‖y‖

theorem both {ε' : ℝ} (h : PhysicalAction v M d w θ ε) (he : ε ≤ ε') :
    acts v M d w hd θ ε' := by sorry

theorem occurrence (hT : Ordered V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, Trace V lib N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      cost T N L M u s w c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by sorry

def Flow (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (θ ε : ℝ) (b : Bool) : Prop :=
  let n := Order.pairSize M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • Order.column hd 1 (f i)
    let y := ∑ i, a i • Order.column hd θ (f i)
    let source := if b then y else x
    let target := if b then x else y
    ‖source‖ = ‖target‖ ∧
    ‖run v.2 (ReachPad h source) - ReachPad h target‖ ≤ ε*‖source‖ ∧
    ‖run (dagger v.2) (ReachPad h target) - ReachPad h source‖ ≤ ε*‖target‖

theorem directed_flow (h : acts v M d w hd θ ε) (b : Bool) :
    Flow (directed v b) M d w hd θ ε b := by sorry

def Entry (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D B : ℕ) (H θ ε : ℝ)
    (bills : Change → List ℕ) (c : Change) (v : Σ n, Circuit n) : Prop :=
  Trace V lib N M c.alphabet D B H v (orient c.inverse (bills c)) ∧
  ∀ hd : 1 ≤ c.alphabet, Flow v M c.alphabet c.limit hd θ ε c.inverse

theorem audit (ht : Printed T) (hT : Ordered V T t N₀ e) (hn : N₀ ≤ N)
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

end FourierSchur.MainPhysical.Ports

end
end

-- Register Loading Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the two sorted arms in the physical row-major slot order.
The live mask has one bit per position, even when letters use no bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open InteractionLayerEvolve (lane)
open RectMark (digits)
variable {n w K N b : ℕ} {A : DataBank} {v : ℕ → Bool}

theorem digits_read {X : ℕ → ℕ} {x : RoutingRecord.Word w} (h : Encodes v w X x.val) :
    Reads v X (digits w x) := by sorry

theorem hot_read {x : Fin n → Bits w} (h : ∀ i : Fin n, Reads v (A i.val) (x i)) :
    Reads v (interleave w A) ((GridTensorCore.read (Hot.rows n w)).symm x) := by sorry

def dual (a K : ℕ) (D : Bool → DataBank) :=
  mixBanks K (fun i => D false (i+K*a)) (fun i => D true (i+K*a))

theorem dual_at (a : Fin N) (D : Bool → DataBank) (l : Fin (K+K)) :
    dual a.val K D l.val = D (lane K l).1 (finProdFinEquiv (a,(lane K l).2)).val := by sorry

def maskPort (a K : ℕ) (F : Bool → ℕ → ℕ) :=
  interleave 1 (dual a K (fun c i _ => F c i))

def digitPort (a K b : ℕ) (D : Bool → DataBank) := interleave b (dual a K D)

theorem mask_read (a : Fin N) {F : Bool → ℕ → ℕ} {f : Bool → Fin (N*K) → Bool}
    (h : ∀ c (i : Fin (N*K)), v (F c i.val) = f c i) :
    Reads v (maskPort a.val K F) (masks
      (fun i => f false (finProdFinEquiv (a,i))) (fun i => f true (finProdFinEquiv (a,i)))) := by sorry

theorem digit_read (a : Fin N) {D : Bool → DataBank} {f : Bool → Fin (N*K) → RoutingRecord.Word b}
    (h : ∀ c (i : Fin (N*K)), Encodes v b (D c i.val) (f c i).val) :
    Reads v (digitPort a.val K b D)
      ((GridTensorCore.read (Hot.rows (K+K) b)).symm
        (fun l => digits b (f (lane K l).1 (finProdFinEquiv (a,(lane K l).2))))) := by sorry

theorem dual_safe {D : Bool → DataBank} (a : Fin N) (h : ∀ c, Available n (N*K) b (D c)) :
    Available n (K+K) b (dual a.val K D) := by sorry

theorem maskPort_safe {F : Bool → ℕ → ℕ} (a : Fin N) (h : ∀ c, Accepts n (N*K) (F c)) :
    Accepts n ((K+K)*1) (maskPort a.val K F) := by sorry

theorem digitPort_safe {D : Bool → DataBank} (a : Fin N) (h : ∀ c, Available n (N*K) b (D c)) :
    Accepts n ((K+K)*b) (digitPort a.val K b D) := by sorry

section
variable {K a b : ℕ → ℕ} {D : ℕ → Bool → DataBank} {F : ℕ → Bool → ℕ → ℕ}

theorem dual_fast (ha : Fast a) (hk : Fast K)
    (hd : ∀ c, BinaryBank (fun q => D q c)) :
    BinaryBank (fun q => dual (a q) (K q) (D q)) := by sorry

theorem maskPort_fast (ha : Fast a) (hk : Fast K)
    (hf : ∀ c, TableBits (fun q => F q c)) :
    TableBits (fun q => maskPort (a q) (K q) (F q)) := by sorry

theorem digitPort_fast (ha : Fast a) (hk : Fast K) (hb : Fast b)
    (hd : ∀ c, BinaryBank (fun q => D q c)) :
    TableBits (fun q => digitPort (a q) (K q) (b q) (D q)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common near-linear price for all bucket ranks, arm reads and
inverse gathers. Here s bounds the sum of key and payload widths. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow
open SmallValid (bits)
variable {M N K m k a b s : ℕ}

def sorting (M s : ℕ) :=
  6*M*(2*(1+11*(s+2*bits (6*M+1)+2))*bits (6*M+1)^2)
def price (M s : ℕ) := 2 + sorting M s + (60*(s+1))*(6*M)
def extent (M t : ℕ) := 2*QueryScan.bits (2*M) + 2 + t

theorem sort_rate (hm : 1 < m) (hu : m ≤ 6*M) (hw : a+b ≤ s+bits (6*M+1)+1) :
    stableCost m a b ≤ price M s := by sorry

theorem lookup_rate (hm : 1 < m+k) (hu : m+k ≤ 6*M) (hw : a+b ≤ s) :
    lookupCount m k a b ≤ 6*price M s := by sorry

theorem book_rate (hm : 0 < M) (hn : N ≤ 4*M) (hw : 1+QueryScan.bits (2*M)+b ≤ s) :
    bookCount M N b ≤ 7*price M s := by sorry

theorem shelf_rate (hm : 0 < M) (hn : N ≤ 4*M) (hk : N*K ≤ 4*M)
    (hw : extent M b ≤ s) :
    shelfCount M N K b ≤ 19*price M s := by sorry

theorem gather_rate (hm : 0 < M) (hn : N ≤ 4*M) (hk : N*K ≤ 4*M)
    (hw : extent M b ≤ s) :
    indexCount M N + (pullCount M N K b + pullCount M N K b) ≤ 19*price M s := by sorry

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reconstruct every original alphabet digit from its retained key and
the contents of a signed bucket. The final bit tests both the bucket
and the exact size, excluding false hits and inactive lanes. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast bits_fast)
open InteractionLayerRoute (Keys collectRows parts fitsCard owner collect_hit)
open InteractionLayerNext.Slot (payload)
open InteractionLayerUnpack (stripe choose_iff groupAt stripe_at)
open InteractionLayerEvolve (fiber cutBits decode_site)
open QueryScan (marks len)
open QueryCapacity (buckets bucket_spec)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits bits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (conjunction conj_safe conj_run raiseBank restoreCost restoreWord restoreFlag)
variable {n z K M j p d m : ℕ} {A B X : DataBank} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def returnCount (M K j d : ℕ) := restoreCost M K j +
  (noticeCount (2*M) d + (restoreCount (2*M) d + 2*(2*M)))
def returnMid (n M K j d : ℕ) := n+restoreCost M K j+noticeCount (2*M) d
def returnEnd (n M K j d : ℕ) := returnMid n M K j d + restoreCount (2*M) d
def returnBank (n M K j d : ℕ) := restoreBank (returnMid n M K j d) d
def returnFlag (n M K j d i : ℕ) := returnEnd n M K j d + 2*i + 1

def noticeFlag (n d i : ℕ) := testOut (n+2+fee (bits d)*i+diffFee (bits d)) (bits d)
def returnRows (n z M K j d p : ℕ) (A B X : DataBank) (c : Bool) :=
  let t := n+restoreCost M K j
  concatAt (restoreCost M K j) (RegisterLoading.restoreRows n z M K j p A B c)
    (concatAt (noticeCount (2*M) d) (noticeRows t (2*M) d j X)
      (concatAt (restoreCount (2*M) d)
        (restoreRows (returnMid n M K j d) (2*M) d j X (restoreWord n M K j))
        (tile 2 fun i => conjunction (returnEnd n M K j d+2*i)
          (noticeFlag t d i) (restoreFlag n M K j i))))

theorem noticeFlag_before {i : ℕ} (hi : i < m) (n d : ℕ) :
    noticeFlag n d i < n+noticeCount m d := by sorry

theorem return_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hb : Available n (4*M/K) (InteractionLayerNext.Slot.width p K j) B)
    (hx : Available n (2*M) (keyBits (2*M) d+1) X) (c : Bool) :
    Live n (returnCount M K j d) (returnRows n z M K j d p A B X c) := by sorry

theorem return_before (n M K j d : ℕ) :
    Accepts (n+returnCount M K j d) (2*M) (returnFlag n M K j d) ∧
    Available (n+returnCount M K j d) (2*M) (Nat.clog 2 d) (returnBank n M K j d) := by sorry

theorem restored_sum (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (hj : 0 < j) (p : ℕ)
    (s : Bool → ℝ) (i : Fin (2*M)) (c : Bool)
    (hi : (q i).1 ≠ idle d i) (hg : groupAt d q i = (K,j,c)) :
    (collectRows q K (4*M/K) c (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) i).2.val +
      (parts d q i).2.1.toNat = (x (e i)).val := by sorry

theorem return_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hk : K ∈ buckets M) (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i))) (c : Bool)
    (hr : Runs n (returnCount M K j d) (returnRows n z M K j d p A B X c) v)
    (i : Fin (2*M)) :
    (v (returnFlag n M K j d i.val) = true ↔ (q i).1 ≠ idle d i ∧ groupAt d q i = (K,j,c)) ∧
    (v (returnFlag n M K j d i.val) = true →
      Reads v (returnBank n M K j d i.val) (BitCircuit.code (x (e i)))) := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Ordering Inverse Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read physical letters for a full-alphabet turn, with no assumption
that the time, its sign or the choice of blank is fixed by the address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading
open BitCircuit (code)
open QueryScan (marks Input len)
open QueryCapacity (buckets bucket_spec)
open InteractionLayerRoute (Loaded fullBits owner fullBits_hit timeCtrl)
open InteractionLayerNext.Slot (payload payload_at code₀)
open InteractionLayerReturn (stripe probe arm probe_hit probe_miss)
open InteractionLayerLayout (off firstWord idle_code)
open InteractionLayerEvolve (lane word)
variable {S : Type} {n z M K p d w : ℕ} {v : ℕ → Bool} {A B : DataBank}
    {q : Input (2*M) w}

theorem full_slot (hq : ∀ i, len q i ≤ M) (p : ℕ) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d) (K j : ℕ) :
    ∃ y : Loaded p K d, fullBits p s q e blank neg x ⟨K,d,j⟩ = code y := by sorry

theorem turn_read (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (fullBits p s q e blank neg x) ⟨K,d,i.val⟩)) (c : Bool) :
    Carries v (stripePort p K d B c) (stripe M d K c (fullBits p s q e blank neg x)) := by sorry

theorem turn_one (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hk : K ∈ buckets M) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (fullBits p s q e blank neg x) ⟨K,d,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K d) (restoreRows n z M K d p A B c) v) (i : Fin (2*M)) :
    (v (restoreFlag n M K d i.val) = true ↔ arm q i = (K,c)) ∧
      (v (restoreFlag n M K d i.val) = true → Reads v (restoreWord n M K d i.val) (code (x (e i)))) := by sorry

end FourierSchur.OrderingInverse

end
end

-- Register Loading Pass TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to the site pass, without expanding its table. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (keyBits)
open CircuitPrinter.Channel
variable {n m d k : ℕ → ℕ} {P X : ℕ → DataBank}

theorem passFee_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => passFee (m q) (d q) (k q)) := by sorry

theorem keyEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => keyEnd (n q) (m q) (d q) (k q)) := by sorry

theorem markEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => markEnd (n q) (m q) (d q) (k q)) := by sorry

theorem shiftEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => shiftEnd (n q) (m q) (d q) (k q)) := by sorry

theorem flags_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) :
    BinaryBank (fun q => flags (n q) (m q) (d q) (k q) (P q)) := by sorry

theorem passRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) (hx : BinaryBank X) :
    TableRows (fun q => passRows (n q) (m q) (d q) (k q) (P q) (X q)) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conversion of arbitrary width-supported amplitudes from the two
ordered word registers, preserving the stored binary clock. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open InteractionLayerLength (Amps)
open CircuitPrinter (step)
open CircuitPrinter.Planes (original register)
open SchurControl (store)
open InteractionLayerGeneral (amplitudes packed)
variable {N M d D B w a n m k : ℕ} {v : Σ n, Circuit n}
    {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

def weights (x : Raw J M d) (f : J → ℝ) (_ : Unit) (j : J) : Amps M d :=
  amplitudes (fun _ : Unit => x.1 j) (original x f j) ()

def ordered (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) :=
  pairPort τ hd (weights x f) ()

theorem gather_norm (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) :
    ‖ordered τ hd x f‖ = ‖register τ hd x f‖ := by sorry

theorem spin_norm (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) (k : ℕ) :
    ‖register (fun j => τ j ∘ spin a k) hd x f‖ = ‖ordered τ hd x f‖ := by sorry

theorem arrange (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f g : J → ℝ) (k : ℕ)
    (h : let ρ := fun j => τ j ∘ spin a k
         step v (register ρ hd x f) (register ρ hd x g) ε) :
    step (wrap M d a (rotor a k v)) (ordered τ hd x f) (ordered τ hd x g) ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Fire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical item has one clock value and one enable predicate.
Conversion from the indexed pulse trajectory preserves those choices
at every positive input length. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (wave wave_norm)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (Timing lanes active prec Track)
open scoped Classical

variable [Timing] {X : Type} {U : Family} {N M d w D p s i j q r : ℕ} {ε z : ℝ}

theorem trace_norm {u : ℕ → ℕ → ℝ} {f : ℕ → FullFamily M d X}
    (h : RegisterBus.Schedule.Trace N M d D w r u f)
    {t : ℕ} (ht : t ≤ iterations N Timing.power * lanes M d) (k : Positive M) (x : X) :
    ‖f t k x‖ = ‖f 0 k x‖ := by sorry

def UnitStep (U : Family) (q i j N M w D s : ℕ) (hd : 1 ≤ d)
    (ε : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (X : Type) : Prop :=
  ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d),
    ∀ x y : FullFamily M d X, ∀ a : X → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm b)
        (active N M d r c b.val k.val.val) (u r c b.val) (x k) (y k)) →
      (∀ t, ‖wave hd a x t‖ ≤ 1) →
      let v := U (itemKey q i j r c b.val)
      v.1 ≤ M*N^s+1 ∧ ∀ t, step v (packed hd a x t) (packed hd a y t) ε

theorem execute_track {u : ℕ → ℕ → ℕ → ℝ} {x y : FullFamily M d X}
    (hd : 2 ≤ d) (a : X → ℂ) (hx : ∀ t, ‖wave (by omega : 1 ≤ d) a x t‖ ≤ 1)
    (h : Track N M d D w z u x y)
    (hu : UnitStep (d:=d) U q i j N M w D s (by omega) ε u X) :
    ∃ f g, Rows N Timing.power x y f g ∧ Cells (d:=d) U q i j N Timing.power s (by omega) ε a g := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Row Recursion Print Planes Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add squared sector errors over the length and clock registers.
The input mass is spent just once, including the leftover vacuum mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open SchurControl (store energy)
open InteractionLayerLedger (wave_norm)
open InteractionLayerShare (FullFamily Positive stacked fullBox_norm collect_mass)
open InteractionLayerLength (load_dist)
open PrefixCoordinates (β)
open scoped Classical

variable {J X : Type} {a M d : ℕ} {ε : ℝ}

theorem packed_relative_sq (hd : 2 ≤ d) (c : X → ℂ) {x y z : FullFamily M d X}
    (h : ∀ k i, ‖y k i - z k i‖ ≤ ε * ‖x k i‖) (i : X) :
    ‖packed (by omega : 1 ≤ d) c y i - packed (by omega) c z i‖^2 ≤
      ε^2 * ‖packed (by omega) c x i‖^2 := by sorry

variable [Fintype J] {τ : J → Bits a} {x y z : J → FullFamily M d X}

theorem plane_norm_le (ht : Function.Injective τ) (hd : 2 ≤ d) (c : J → X → ℂ) (v : J → X)
    (h : ∀ j k i, ‖y j k i‖ = ‖x j k i‖) :
    ‖plane τ (by omega : 1 ≤ d) c y v‖ ≤ ‖plane τ (by omega) c x v‖ := by sorry

theorem plane_relative (ht : Function.Injective τ) (hd : 2 ≤ d) (c : J → X → ℂ) (v : J → X)
    (he : 0 ≤ ε) (hx : ‖plane τ (by omega : 1 ≤ d) c x v‖ ≤ 1)
    (h : ∀ j k i, ‖y j k i - z j k i‖ ≤ ε * ‖x j k i‖) :
    ‖plane τ (by omega : 1 ≤ d) c y v - plane τ (by omega) c z v‖ ≤ ε := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Planes Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For any fixed clock degree and address length budget, the
polynomial number of bit visits fits in one extra exponential factor. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open InteractionLayerGeneral (total_error degreeAt iterations slotError)
open InteractionLayerLedger (err)
open QueryPhysical (Library)
variable {V : Family} {lib : Library} {δ : ℝ}
    {N M d D w G R r c j k α β a t p : ℕ}

def perPlane (N M d D a : ℕ) (δ : ℝ) :=
  (a:ℝ)*(2*slotError N M d D δ)

def defect (N M d D a p : ℕ) (δ : ℝ) :=
  (N:ℝ)^6 * (iterations N p * (bandSize M d * perPlane N M d D a δ) + err N (1+4))

def precision (p t : ℕ) := (2*(3+(degreeAt p+t+1)))^2

theorem relative_bill {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hN : 4 ≤ N) (ha : a ≤ N^t) :
    iterations N p * ((a:ℝ)*(2*x)) + y ≤
      (N:ℝ)^(degreeAt p+t+1) * (y + iterations N 10 * x) := by sorry

theorem defect_bound (hi : Installed V lib N M D G R δ)
    (hN : phaseCeiling ≤ N) (hh : precision p t ≤ N) (ha : a ≤ N^t)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hd₁ : 1 ≤ d) (hD : d ≤ D) :
    visitCount N * defect N M d D a p δ + Real.exp (-5*N) ≤ Real.exp (-3*N) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Deploy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two clocks appear in distinct places on the tape. Every phase
node is computed at the analytic precision. Every slot has the larger
device precision. Only the explicit ordered circuit is printed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (PhysicalAction interpret inModel inModel_trace inModel_acts)
open QueryPulseThreshold (threshold)
open InteractionLayerNext.Order (adapter)
open EffectiveLibraryBits (Fast fast_const)
open scoped Classical

variable {V U : Family} {lib : Library} {A C p δ : ℝ}
  {N H M d w D a b G R s r L : ℕ}

def keyAt (A C : ℝ) (q : ℕ) :=
  request (analytic A (sizeRate C) (reqN q)) (reqM q) (reqd q) (reqw q) (reqD q)
    (reqa q) (reqb q)

def machineAt (A C p : ℝ) (s : ℕ) (U : Family) (q : ℕ) :=
  emitter adapter U ⌈p⌉₊ s (keyAt A C q)

theorem keyAt_fast (A C : ℝ) : Fast (keyAt A C) := by sorry

theorem printed (hu : Printed U) (A C p : ℝ) (s : ℕ) :
    Printed (machineAt A C p s U) := by sorry

theorem on_request (A C p : ℝ) (s : ℕ) (U : Family) (L M d w D a b : ℕ) :
    machineAt A C p s U (request L M d w D a b) =
      emitter adapter U ⌈p⌉₊ s (request (analytic A (sizeRate C) L) M d w D a b) := by sorry

def SlotTable (V U : Family) (lib : Library) (N H M d w D a b r s : ℕ)
    (δ : ℝ) (hd : 1 ≤ d) [Nonempty (Fin d)] : Prop :=
  Bill V U lib H r N M d w D a b s (M*N^s) (cap M D N s) ∧
    Grid U N H M d w D a b r s δ hd

/-- Ordered action and both transcripts of the circuit returned by the
printer. Digit addresses at all orientations refer to the same table. -/
theorem ordered (hn : threshold target 1 r ≤ N) (hp : phaseCeiling ≤ N) (hs : 4 ≤ s)
    (hh : Sufficient N H r) (hd : 1 ≤ d) (hj : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hz : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^r)
    (avail : 0 < M → 2 ≤ d → 0 < a → ∀ [Nonempty (Fin d)],
      Installed V lib H M D G R δ ∧ SlotTable V U lib N H M d w D a b r s δ hd) :
    let v := emitter adapter U r s (request N M d w D a b)
    (∃ l, Trace V lib H M d D (M*N^estimate r s) (cap M D N (estimate r s)) v l) ∧
      PhysicalAction v M d w (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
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

namespace Prepare.Wide
open BitCircuit (code)
open NandCompiler (join zeros)
open RegisterBus.Schedule (Timing enabled limit registerWidth slots deviceTable steps active least)
open InteractionLayerShare (Positive collect FullFamily)
open SmallCycleControl (registers)
open FlagFourier (join_zero)
variable {X : Type}

variable [Timing] (L : ℕ)
attribute [local irreducible] limit alphabet registerWidth deviceTable path work

theorem height_eq {z : ℕ} (hm : 0 < limit z) (T : RegisterBus.Clock.Plan) :
    feeder L z T = into (limit z) (alphabet z) (path z) (registerWidth L z) (mask z) T (enough hm) := by sorry

def presented (u : ℕ → ℝ) (z : ℕ) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :=
  collect a (RegisterBus.packed hd
    (fun l => Panel.value (limit z) (path z) (mask z) l.val.val)
    (fun r => RegisterBus.Clock.row (deviceTable L funded u (extend z)) r.2.val.val (registerWidth L z)) x)

theorem ready_action (u : ℕ → ℝ) (z : ℕ) (hm : 0 < limit z) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :
    PortAction (ready L u z).2 (InteractionLayerGeneral.packed hd a x) (presented L u z hd a x) 0 := by sorry

theorem ready_budget (u : ℕ → ℝ) (z : ℕ)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 Timing.power ≤ work z)
    (hp : Slot.bits 1 * L ≤ work z)
    (hm : 0 < limit z) (hM : (limit z:ℝ) ≤ Real.exp (work z))
    (hd : (alphabet z:ℝ) ≤ Real.exp (work z)) :
    registerWidth L z ≤ limit z * work z ^ 10 ∧
    (ready L u z).1 ≤ limit z * work z ^ 10 ∧
    (ready L u z).2.length ≤ limit z * work z ^ 10 := by sorry

theorem mask_item {N : ℕ} (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by sorry

omit [Timing] in
theorem width_item (N M d w D a b i j r c s : ℕ) :
    registerWidth L (itemKey (request N M d w D a b) i j r c s) =
      RegisterBus.Clock.header (Slot.bits (L*N)) M := by sorry

end Prepare.Wide
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing and accounting on the same list used by the middle pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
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

open QueryPhysical (Library)
open RegisterBus.Schedule (width width_fast)
open Prepare (ready ready_budget)
variable {V B : Family} {lib : Library} {N M d D w a b t G R : ℕ} {δ : ℝ}
  {u : ℕ → ℝ}

def current (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  unit V (ready u) B t width

theorem current_print {V B : Family} (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧ Printed (current V B u t) := by sorry

theorem current_trace (hi : Installed V lib N M D G R δ)
    (ht : 10 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hb : ∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) :
    ItemTrace V (current V B u t) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by sorry

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode the actual padded clock address into the length, time,
enable and arm bits consumed at the two loaded ports. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (least active rowClock width)
open InteractionLayerLedger.Comb (enumerate)
open scoped Classical

variable {M d N : ℕ} {X : Type}

attribute [local irreducible] RegisterBus.Schedule.active RegisterBus.Schedule.rowClock
  RegisterBus.Schedule.table RegisterBus.Schedule.limit Prepare.alphabet RegisterBus.Schedule.width

theorem prepare (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (bus N (cell M d s / Nat.clog 2 d) (if isTurn M d s then fun _ => false else en)
        en τ hd α x) 0 := by sorry

theorem prep_turn (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (turnBus N (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by sorry

theorem prep_cut (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (cutBus N l.val (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selected pulse is loaded coherently on the whole length sum,
including the one-dimensional vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model CircuitPrinter InteractionLayerNext
open NandCompiler (ket join zeros)
open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T Z : RegisterBus.Clock.Plan} {X : Type}

def compactLine (M d : ℕ) (s : Bool) :
    Space (Order.compactSize M d) →ₗᵢ[ℂ] Space (pre M d) := line M d s

theorem into_live (s : Bool) (hd : 1 ≤ d) (x : FullFamily M d X) (i : X)
    (l : Positive M)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin (compactLine M d s
      (∑ u : Pair l.val.val d, x l i ((PrefixCoordinates.β l.val.val d).symm u) •
        ket (Order.compact hd l.val u.1 u.2)))) =
    ReachPad hout (RectShift.front (fun _ : Fin 1 => s)
      (RectShift.front (off l.val) (RegisterBus.frame hd (fun k => Panel.value M D en k.val.val)
        (row T Z s l.val.val h) l (x l i)))) := by sorry

theorem into_collect (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (ht : row T Z s 0 h = zeros h)
    (he : en 0 = false)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin (compactLine M d s (packed hd a x i))) =
    ReachPad hout (RectShift.front (fun _ : Fin 1 => s)
      (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
        (fun z => row T Z s z.2.val.val h) x) i)) := by sorry

theorem prepare (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X)
    (ht : row T Z s 0 h = zeros h) (he : en 0 = false) :
    PortAction (adapter M d D h en T Z).2 (fun i => line M d s (packed hd a x i))
      (fun i => RectShift.front (fun _ : Fin 1 => s)
        (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
          (fun z => row T Z s z.2.val.val h) x) i)) 0 := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Circuit Printer Planes Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each query in a common prefix is legal on its scaled branch. The
norm estimate is relative to that branch, including its vacuum sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output before action reflect)
open SchurControl (store energy)
open scoped Classical ComplexConjugate
variable {N M d w a : ℕ} {X J : Type} [Fintype J]
  {τ : J → Bits a} {ε : ℝ} {c : Σ m, Circuit m}

open InteractionLayerLedger (Admissible wave action_norm wave_norm before_norm)
open QuerySegmentsFlags (scaled)
variable [Nonempty (Fin d)] {h : ℝ} {r : ℕ}

theorem valid (hd : 2 ≤ d) (hh : h ∈ Set.Icc (-1:ℝ) 0)
    (l : List Query) (hl : PhaseLogCalls.Inside (-1) l)
    (x : FullFamily M d X) (z : X → ℂ) (hr : Admissible h w l x)
    (q : Query) (hq : (l.map (scale (-h)))[r]? = some q) :
    let y := before q (output ((l.map (scale (-h))).take r) x)
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    ∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate z) y i‖ ≤
      ‖wave (by omega : 1 ≤ d) z x i‖ := by sorry

omit [Nonempty (Fin d)] in
theorem mapped (N : ℕ) (h f : ℝ) :
    phaseList N (h*f) = (phaseList N h).map (scale f) := by sorry

def history (N : ℕ) (h : ℝ) (f : J → ℝ) (r : ℕ) (j : J) :=
  (phaseList N (h*f j)).take r

omit [Fintype J] [Nonempty (Fin d)] in
theorem next_call (f : J → ℝ) {q : Query}
    (hq : (phaseList N h).take (r+1) = (phaseList N h).take r ++ [q]) (j : J) :
    history N h f (r+1) j = history N h f r j ++ [scale (f j) q] := by sorry

theorem valid_raw (hd : 2 ≤ d) (f : J → ℝ)
    (hf : ∀ j, h*f j ∈ Set.Icc (-1:ℝ) 0)
    (q : Query) (hq : (phaseList N h)[r]? = some q)
    (x : Raw J M d) (hw : ∀ (k : InteractionLayerShare.Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (j : J) :
    let y := starting f q (frameAt (X:=X) x (history N h f r)) j
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    ∀ i, ‖packed (by omega : 1 ≤ d) (reflect q.conjugate (weights x j)) y i‖ ≤
      ‖packed (by omega : 1 ≤ d) (weights x j) (original x (fun _ => 0) j) i‖ := by sorry

theorem entrance (hd : 2 ≤ d) (ht : Function.Injective τ)
    (f : J → ℝ) (hf : ∀ j, h*f j ∈ Set.Icc (-1:ℝ) 0)
    (q : Query) (hq : (phaseList N h)[r]? = some q)
    (x : Raw J M d) (hw : ∀ (k : InteractionLayerShare.Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ (by omega : 1 ≤ d) x (fun _ => 0)‖ ≤ 1)
    (v : J → X) :
    let y := starting f q (frameAt (X:=X) x (history N h f r))
    (∀ j k i, QueryNarrow.Supported w (y j k i)) ∧
    ‖plane τ (by omega : 1 ≤ d) (fun j => reflect q.conjugate (weights x j)) y v‖ ≤ 1 := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the consecutive fields are used by the forward and adjoint
printers. One key generator also handles the two inactive cases. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical InteractionLayerNext CircuitPrinter
open TransformReduction (Machine)
open scoped Classical
variable {V U : Machine} {N M d w D a b t K s G R : ℕ} {lib : Library} {δ : ℝ}

def steps (V U : Machine) (t K s : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s) ∧
    Visits U N M d w D a b s (by omega)

theorem script (hs : 4 ≤ s) (h : steps V U t K s) :
    Ordered V (printedLayer U s) t (max K phaseCeiling) (rank s) := by sorry

theorem output (hu : Printed U) (hs : 4 ≤ s) (h : steps V U t K s) :
    let T := printedLayer U s
    let B := max K phaseCeiling
    Printed T ∧ Ordered V T t B (rank s) ∧ Printed (Rows.dynamic T) ∧
    Layer61 V (interpret T) t B (rank s) ∧ Rows52 V (interpret T) t B (rank s) ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.MainPhysical

end
end

-- Register Loading Echo
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact address layout of the reordered spectator, with no
padding between the variable key and the idle letter blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open Model OriginalAlphabet SmallUniform InteractionLayerWindow
open BitCircuit (code width)
open QueryKey (keyBits)
open InteractionLayerRoute (Keys)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
variable {S : Type} {n M d t : ℕ} {v : ℕ → Bool}
    {Z : ℕ → ℕ} {Q I : DataBank}

theorem site_width (M d : ℕ) : width (SiteKey M d) = keyBits (2*M) d + 1 := by sorry

theorem tag_width (t M d : ℕ) :
    cutWidth t M d = t + (2*M*(keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1)) := by sorry

def echo (t M d : ℕ) (Z : ℕ → ℕ) (Q I : DataBank) :=
  joinAt t Z (joinAt (2*M*width (SiteKey M d))
    (interleave (width (SiteKey M d)) Q) (interleave (Nat.clog 2 (d+1)) I))

theorem echo_before (hz : Accepts n t Z) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (hi : Available n (2*M) (Nat.clog 2 (d+1)) I) :
    Accepts n (cutWidth t M d) (echo t M d Z Q I) := by sorry

theorem echo_read {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d} {z : Bits t}
    (hz : Reads v Z z) (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (q i)))
    (hi : ∀ i : Fin (2*M), Reads v (I i.val) (code (idleLetter e q x i))) :
    Reads v (echo t M d Z Q I) (retag t M d (cutTag e q x z)) := by sorry

theorem unpack_echo {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d} {z : Bits t}
    {a : ℕ} (hh : AtBits v a (retag t M d (cutTag e q x z))) :
    AtBits v a (hotTag e q x z) := by sorry

section
open A2TM EffectiveLibraryBits
variable {M d t : ℕ → ℕ} {Z : ℕ → ℕ → ℕ} {Q I : ℕ → DataBank}

theorem tag_width_fast (ht : Fast t) (hm : Fast M) (hd : Fast d) :
    Fast (fun q => cutWidth (t q) (M q) (d q)) := by sorry

theorem echo_fast (ht : Fast t) (hm : Fast M) (hd : Fast d)
    (hz : TableBits Z) (hq : BinaryBank Q) (hi : BinaryBank I) :
    TableBits (fun q => echo (t q) (M q) (d q) (Z q) (Q q) (I q)) := by sorry

end
end FourierSchur.RegisterLoading

end
end
