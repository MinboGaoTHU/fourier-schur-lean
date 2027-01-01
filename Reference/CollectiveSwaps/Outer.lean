import Reference.PulseCircuits.PhysicalGuard
import Reference.PulseCircuits.RestrictRounding
import Reference.PulseCircuits.PaddedClock
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Interactions.NextTracePlan
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.CollectiveSwaps.Paths
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.CollectiveSwaps.WideCeiling
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.AlphabetCircuits.ActiveKeysAmplitude

-- Main Swap Outer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both signs of the retained time digit. Contractions run through
the actual sequence of phase guards. Swaps use precisely one row. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model PulseCompact
open OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseAddress.Outer (time length_eq)
open Restrict (Fits Raw act embed)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w n k l j L D : ℕ} {dual : Bool} {A a y δ t : ℝ}

theorem chain (h : j ≤ 2^p*2^w) (e : dataWidth K p w ≤ n)
    (f : ℕ → Bool) (s : ℕ → ℝ) (U : ℕ → Circuit n) (u : List ℕ)
    (hu : ∀ i ∈ u, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (s i) x))‖ ≤ δ) :
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (runRows j e f U u) e
      (state x) (state (Restrict.execute (K:=K) h (transcript f s u) x))‖ ≤ u.length*δ := by sorry

def outer (L : ℕ) (A a : ℝ) (dual : Bool) :=
  if dual then PulseAddress.Outer.length L (A+1) (a+1) else 1

def turn (L : ℕ) (A a : ℝ) (dual : Bool) (y : ℝ) (i : ℕ) :=
  if dual then time L (A+1) (a+1) y i else y

def rowList (j : ℕ) (e : dataWidth K p w ≤ n) (L : ℕ) (A a : ℝ) (dual : Bool)
    (U : ℕ → Circuit n) :=
  if dual then gates j e L (A+1) (a+1) U else U 0

theorem packet_state (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) :
    packet h hw hc x = state (Restrict.embed h hw hc x) := by sorry

theorem unit_rows (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (e : dataWidth K p w ≤ n) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (U : ℕ → Circuit n)
    (hu : ∀ i < outer L A a dual, ∀ x : inputs p w K, ‖x‖ = 1 →
      let y := t*((2^p*2^w:ℕ):ℝ)/D
      ‖defect (U i) e (state x) (state (evolveAt dual (turn L A a dual y i) x))‖ ≤
        Real.exp (-(A+1+1)*L))
    (v : Raw p w K j D) (hn : ‖v‖ = 1) :
    ‖defect (rowList j e L A a dual U) e (packet h hw hc v)
      (packet h hw hc (act dual t v))‖ ≤ Real.exp (-A*L) := by sorry

theorem rows (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (e : dataWidth K p w ≤ n) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (U : ℕ → Circuit n)
    (hu : ∀ i < outer L A a dual, ∀ x : inputs p w K, ‖x‖ = 1 →
      let y := t*((2^p*2^w:ℕ):ℝ)/D
      ‖defect (U i) e (state x) (state (evolveAt dual (turn L A a dual y i) x))‖ ≤
        Real.exp (-(A+1+1)*L)) (x : Raw p w K j D) :
    ‖defect (rowList j e L A a dual U) e (packet h hw hc x)
      (packet h hw hc (act dual t x))‖ ≤ ‖x‖ * Real.exp (-A*L) := by sorry

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Print Outer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of every threshold row at the actual number of sites.
The cutoff, number of sites and two mask widths can all vary independently. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model OriginalAlphabet PulseSlot.Variable.Physical
open Computability Model.Generation
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open SmallEraseTM (parameters)
open VacuumGrid
open SmallUniform (indexed uniform_range)
open scoped Classical

variable {K p w j N L : ℕ → ℕ} {A a : ℝ} {E : ∀ z, ℕ → Circuit (N z)}

structure Plan (K p w j : ℕ → ℕ) : Prop where
  sites : Fast K
  high : Fast p
  low : Fast w
  cutoff : Fast j
  padded : Fast (fun z => 2^(p z)*2^(w z))

def request (K p w j : ℕ → ℕ) (z : ℕ) : Threshold.Parity.Input :=
  (K z,K z,digits (p z) (w z),limit (p z) (w z) (j z))

theorem Plan.binary (h : Plan K p w j) :
    Fast (fun z => Threshold.Parity.key (request K p w j z)) := by sorry

theorem Plan.width (h : Plan K p w j) :
    Fast (fun z => dataWidth (K z) (p z) (w z)) := by sorry

theorem Plan.phase (h : Plan K p w j) :
    Uniform parameters (fun z => dataWidth (K z) (p z) (w z))
      (fun z => PulseSlot.Variable.Physical.phase (p z) (w z) (K z) (j z)) := by sorry

def protectedRow (j L : ℕ → ℕ) (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z)
    (E : ∀ z, ℕ → Circuit (N z)) (z i : ℕ) :=
  row (j z) (e z) (PulseAddress.Outer.switch (L z) i) (E z i)

theorem Plan.protect (h : Plan K p w j) (hn : Fast N) (hL : Fast L)
    (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z)
    (hE : Uniform parameters _ (indexed E)) :
    Uniform parameters _ (indexed (protectedRow j L e E)) := by sorry

theorem Plan.generate (h : Plan K p w j) (hn : Fast N) (hL : Fast L)
    (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z) (A a : ℝ) (b : Bool)
    (hE : Uniform parameters _ (indexed E)) (hl : ∀ z i, 0 < (E z i).length) :
    Uniform parameters N (fun z => rowList (j z) (e z) (L z) A a b (E z)) := by sorry

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Reprice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer at p ≥ 2. Supplying the native pulses in one fixed library
preserves the identity of every physical primitive while assembling
the actual Fourier circuit. No recursion is performed at a rank-dependent
segmentation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (Weighted bound_dimension charges scaling basis_geometry treeRate_le lift_dimension)
open InteractionLayerNext (Layer61 Installed)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb tape_clock serve)
open Recursion (radius weight)
open SmallUniform (targetCost)
open RowEncoding (names markers Lock count tree lock_shift stamp allLogs all_stamps upgrade
  script plain_level both release_tape locked_length bound_logs marker_length no_effect target)
open RowEncoding.Driver (inventory_sound)
open EffectiveLibraryBits (Fast)

variable {K t e r : ℕ} {V₀ T : Machine} {lib : ℕ → Library} {x : Instance} {v : ℝ}

/-- The clock L is the same across the tree. The installation price R
may be arbitrarily large. It will not be used to estimate the transform
length, which is charged by the actual sequence of dimensions. -/
def Cabinet (V₀ : Machine) (lib : Library) (t L : ℕ) :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ G R : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Installed V₀ lib (L^2) M D G R δ

def Source (V₀ : Machine) (lib : ℕ → Library) (t K : ℕ) (v : ℝ) (r : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
    Cabinet V₀ (lib L) t L ∧ Weighted (lib L) (charges v ((L:ℝ)^r))

theorem supplied {L d m W A : ℕ} {p : RecursionNode.Deck} {lib : Library}
    (ready : Cabinet V₀ lib t L)
    (tree : RecursionNode.Tree L d m W (A:ℝ) p) (hu : RecursionNodePrint.usable L m W)
    (he : (m:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    TransformReduction.Supply V₀ lib t L (RowCircuitGenerator.tape L d m W A) := by sorry

theorem identified (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Source V₀ lib t K v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V := 2*L^6*x.1*P
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
      Billed (Extended (Lock T)) u k (RowEncoding.names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) k (RowEncoding.names K x false) ∧
      u.length = k + ((markers K x).map (fun z => (T z.unpair.1).2.length)).sum ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧ Bounded V (Recursion.radius x.1 (width x)*P) s ∧
      Billed (Extended (lib L)) u j s ∧ Billed (Extended (lib L)) (dagger u) j s.reverse ∧
      (k:ℝ) ≤ count L x.1 e c ∧ j ≤ k+V ∧
      (u.length:ℝ) ≤ count L x.1 e c + (V:ℝ)*(1+H) ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

theorem transform (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Source V₀ lib t K v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (RowEncoding.names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (RowEncoding.names K x false) ∧
      u.length = k + (machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended (lib L)) u (2*x.1+j) s ∧ Billed (Extended (lib L)) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Inside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expand the literal basis, grid and physical library addresses in
the order of the circuit, preserving their original gate matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open RowCircuitGenerator (entries clock depth width valid capacity ticks_bounds precision cap)
open TransformReduction (Machine ready OnClock actual)
open InteractionLayerNext (Slot)
open RowHalvingPrint (decode)
open FourierSchur.Uniform (Instance)
variable {L e t K n m k g a : ℕ} {T V : Machine} {lib : Library}
  {z : RowCircuitGenerator.Ticket} {x : Instance} {c : Circuit n} {d : Circuit m}
  {f : Circuit k} {l : List ℕ}

def Inside (c : Circuit n) (d : Circuit m) :=
  ∃ r : Route m n, ∃ u v : Circuit n, c = u ++ r.apply d ++ v

theorem Inside.trans (hc : Inside c d) (hd : Inside d f) : Inside c f := by sorry

theorem Inside.size (h : Inside c d) : d.length ≤ c.length := by sorry

theorem inside_library (hc : Billed (Extended lib) c g l) (ha : a ∈ l) :
    ∃ k : ℕ, ∃ s : Circuit k, lib k a s ∧ Inside c s := by sorry

def requests (V : Machine) (L : ℕ) (z : RowCircuitGenerator.Ticket) : Library :=
  let d := decode z.1
  fun n u c => ∃ j, 0 < u ∧ u ≤ d.change.cap ∧ 0 < j ∧ j ≤ d.change.alphabet ∧
    (⟨n,c⟩ : Σ m, Circuit m) = V (rawKey L u j d.D)

theorem active {r : ℕ} {v : ℝ} {book : ℕ → Library}
    (hs : Source V book t K v r) (hx : valid x) (hz : z ∈ (entries K x).vals) :
    let L := clock K x
    OnClock L z ∧ ready V (book L) t (L^2) (decode z.1) := by sorry

def Access (V T : Machine) (lib : Library) (L t e : ℕ) (z : RowCircuitGenerator.Ticket)
    (l : List ℕ) (c : Circuit n) :=
  let d := decode z.1
  let F := TransformReduction.unit T L z.1
  let B := d.change.cap * (L^2)^e
  Inside c F.2 ∧ actual V T lib L e z l ∧
  (∀ a ∈ l, ∃ k : ℕ, ∃ s : Circuit k, lib k a s ∧ Inside F.2 s ∧ Inside c s) ∧
  ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
    Billed (Extended (requests V L z)) F.2 g ks ∧
    ∀ u ∈ ks, ∃ j : ℕ, 0 < u ∧ u ≤ d.change.cap ∧ 0 < j ∧ j ≤ d.change.alphabet ∧
      let Y := V (rawKey L u j d.D)
      Inside F.2 Y.2 ∧ Inside c Y.2 ∧
      ∃ G ≤ (L^2)^t, ∃ δ ≤ RecursionNode.digitalTolerance L,
        Slot Y lib (RecursionNode.dial L) u j d.D G δ

theorem access (hc : Inside c (TransformReduction.unit T L z.1).2)
    (hz : OnClock L z) (hr : ready V lib t (L^2) (decode z.1))
    (h : actual V T lib L e z l) : Access V T lib L t e z l c := by sorry

theorem unlock (hc : Billed (Extended (RowEncoding.Lock T)) c g l)
    (hz : RowEncoding.label L z ∈ l) : Inside c (TransformReduction.unit T L z.1).2 := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Wide Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve the full width of every issued circuit. A literal lock
can be lifted, released or inverted without charging idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open TransformReduction (Machine OnClock acts_mono)
open RowCircuitGenerator (restore Ticket)
open InteractionLayerNext (Acts)
open RowHalvingPrint (decode)
open RowEncoding (Segment Lock stamp label tag_read unlabel release total_fee Gives)
open RecursionNode (volume)
open RowHalvingScale (Bounded)
open Recursion (radius)
variable {V₀ T : Machine} {lib : Library} {L e t N₀ n g d m W A : ℕ}
  {l : List ℕ} {u : Circuit n} {ts : RowCircuitGenerator.Ticket → List ℕ}

def Actual (V₀ T : Machine) (lib : Library) (L e : ℕ) (z : RowCircuitGenerator.Ticket) (l : List ℕ) :=
  let a := decode z.1
  let F := TransformReduction.unit T L z.1
  Trace V₀ lib (extra V₀ (L^2) a.change.cap a.D) (L^2)
    a.change.cap a.change.alphabet a.D (a.change.cap*((L^2)^e))
    (max 1 ((a.change.cap:ℝ)/a.D)*((L^2)^e:ℕ)) F l ∧
  ∀ hd : 1 ≤ a.change.alphabet, Acts F a.change.cap a.change.alphabet a.change.limit hd
    (Real.exp (-Real.pi*a.z)) (restore L z).2

def Ready (V₀ : Machine) (lib : Library) (t L : ℕ) (z : RowCircuitGenerator.Ticket) :=
  let a := decode z.1
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ lib (L^2) a.change.cap a.D G δ

theorem serve {z : RowCircuitGenerator.Ticket} (layer : Layer V₀ T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hs : Ready V₀ lib t L z) :
    ∃ l, Actual V₀ T lib L e z l := by sorry

theorem lock_shift {z : RowCircuitGenerator.Ticket} (h : Actual V₀ T lib L e z l) :
    Segment (Lock T) L e z (stamp L z) := by sorry

theorem release_tape {xs : List RowCircuitGenerator.Ticket}
    (h : Billed (Extended (Lock T)) u g l) (hp : l.Perm (xs.map (label L)))
    (hs : ∀ z ∈ xs, Actual V₀ T lib L e z (ts z)) :
    ∃ j s, j ≤ g + volume (xs.map (restore L)) * ((L^2)^e) ∧
      s.Perm (xs.flatMap ts) ∧ Billed (Extended lib) u j s := by sorry

theorem bound_sum (xs : List RowCircuitGenerator.Ticket)
    (h : ∀ z ∈ xs, Actual V₀ T lib L e z (ts z)) :
    squares (xs.flatMap ts) ≤ volume (xs.map (restore L))*((L^2)^e) := by sorry

theorem bound_logs (h : Gives L d m W A ts l)
    (ha : ∀ z ∈ RowCircuitGenerator.tape L d m W A, Actual V₀ T lib L e z (ts z))
    (hb : volume ((RowCircuitGenerator.tape L d m W A).map (restore L)) ≤ 2*L^6*m)
    (hr : ∀ r ∈ (RowCircuitGenerator.tape L d m W A).map (restore L),
      max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ Recursion.radius m W) :
    Bounded (2*L^6*m*((L^2)^e)) (Recursion.radius m W*((L^2)^e:ℕ)) l := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Package
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock and one transformer over the whole domain. The two binary
lists are the actual stack and basis-call labels used by both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock width natural eps valid entries machine cost)
open TransformReduction (Machine data)
open InteractionLayerNext (Layer61 Rows52 Printed)
open RowEncoding (names markers Lock)
open SmallUniform (targetCost)
open Recursion (weight radius)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
variable {K t e r L : ℕ} {V T : Machine} {lib : ℕ → Library}
  {x : Instance} {J c v : ℝ}

def Product (V T : Machine) (lib : ℕ → Library) (K t e : ℕ) (v J c : ℝ) (x : Instance) :=
  let L := clock K x
  let D := GateBounds.narrow Main.data x.1 x.2.1
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
    (s : List ℕ),
    (∀ z ∈ (entries K x).vals, Access V T (lib L) L t e z (ts z) u ∧
      Access V T (lib L) L t e z (ts z) (dagger u)) ∧
    (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
    (∃ f, Outline (Lock T) u (2*x.1+k) (RowEncoding.names K x true) f) ∧
    (∃ b, Outline (Lock T) (dagger u) (2*x.1+k) (RowEncoding.names K x false) b) ∧
    u.length = k + (machine K (data T) x).length ∧
    s.Perm ((entries K x).vals.flatMap ts) ∧
    RowHalvingScale.Bounded (2*L^6*x.1*((L^2)^e)) (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
    (∃ f, Outline (lib L) u (2*x.1+j) s f) ∧
    (∃ b, Outline (lib L) (dagger u) (2*x.1+j) s.reverse b) ∧
    natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
    ∀ y z, D.valid y z → ‖y‖ = 1 →
      ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
      ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x

theorem assemble (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (source : Source V lib t K v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → Product V T lib K t e v J c x := by sorry

def Public (K : ℕ) :=
  Writes cost (query params) (fun q => code (RowEncoding.Driver.output K q.1)) ∧
  Writes cost (query params) (fun q => code (Rows.mk (markers K q.1)))

theorem public_program (K : ℕ) : Public K := by sorry

theorem advance {K' : ℕ} (h : K ≤ K') (layer : Layer61 V T t K e) :
    Layer61 V T t K' e := by sorry

theorem Source.advance {K' : ℕ} (hs : Source V lib t K v r) (h : K ≤ K') :
    Source V lib t K' v r := by sorry

/-- In addition to the physical circuit the layer widths are computed
from binary input. This result makes no choice of a uniform gate-printer. -/
theorem compile (ht : 2 ≤ t) (hv : 0 ≤ v) (source : Source V lib t K v r) :
    ∃ (K' e : ℕ) (T : Machine) (J c : ℝ),
      0 < J ∧ 0 < c ∧ K ≤ K' ∧ Fast (fun q => (T q).1) ∧
      Layer61 V T t K' e ∧ Rows52 V T t K' e ∧ Public K' ∧
      ∀ x : Instance, valid x → Product V T lib K' t e v J c x := by sorry

theorem delivery (hT : Printed T) (K : ℕ) :
    let C := machine K (data T)
    Generation.Uniform params _ C ∧ Generation.Uniform params _ (fun x => dagger (C x)) ∧
    Writes (charge params C) (query params) (fun q => code (RowEncoding.Driver.output K q.1)) ∧
    Writes (charge params C) (query params) (fun q => code (Rows.mk (markers K q.1))) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Dock Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rearrange the actual registers, without an extra copy of data, seeds,
or clocks. The unused tail of the prepared vacuum is a spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Bits Space Circuit Layout clean)
open Control (flat nest promote pack pack_promote pack_nest)
open GridFlagAux (turn pack_turn pack_zero)
open SmallUniform (widenLayout)
open NandCompiler (zeros ket join clean_ket)
open ShuffleLift (slot slot_ket)
variable {d h v s m n a r : ℕ}

def lanes (d h v s m : ℕ) :=
  promote (flat d (h+(v+(s+m)))) (nest (turn (flat h (v+(s+m)))) (flat v (s+m)))

def keyBits (s m : ℕ) (z : Bits h) : Bits ((s+m)+h) :=
  pack (flat (s+m) h) z (zeros (s+m))

theorem key_injective (s m h : ℕ) : Function.Injective (keyBits (h:=h) s m) := by sorry

theorem stage_bits (z : Bits h) (x : Bits d) (v s m : ℕ) :
    pack (lanes d h v s m) (keyBits s m z) (join x (zeros v)) =
      pack (flat d _) (join z (zeros (v+(s+m)))) x := by sorry

theorem stage_input (z : Bits h) (x : Space d) (v s m : ℕ) :
    slot (lanes d h v s m) (keyBits s m z) (clean d v x) =
      slot (flat d _) (join z (zeros (v+(s+m)))) x := by sorry

theorem widen_slot (ha : a ≤ n) (x : Space a) :
    slot (widenLayout ha) (zeros _) x = ReachPad ha x := by sorry

theorem nest_slot (E : Layout r n h) (F : Layout n a v) (z : Bits h) (y : Bits v)
    (x : Space a) :
    slot E z (slot F y x) = slot (nest E F) (pack (flat v h) z y) x := by sorry

def rearrange (E : Layout r a (n+((s+m)+h))) : Layout r (s+a+m+h) n :=
  let head := nest (turn E)
    (nest (turn (flat n ((s+m)+h))) (nest (flat (s+m) h) (flat s m)))
  let inner := promote head (turn (flat ((m+h)+n) a))
  let core := promote inner (nest (flat (m+h) n) (flat m h))
  promote core (flat h n)

theorem rearrange_bits (E : Layout r a (n+((s+m)+h))) (z : Bits h) (v : Bits n)
    (u : Bits s) (x : Bits a) (y : Bits m) :
    pack (rearrange E) v (pack (flat (s+a+m) h) z (join (join u x) y)) =
      pack E (pack (flat n _) (pack (flat (s+m) h) z (pack (flat s m) y u)) v) x := by sorry

theorem rearrange_slot (E : Layout r a (n+((s+m)+h))) (z : Bits h) (v : Bits n)
    (x : Space a) :
    slot (rearrange E) v (slot (flat (s+a+m) h) z (Timer.rack m (zeros s) x)) =
      slot E (pack (flat n _) (keyBits s m z) v) x := by sorry

def body (d h v s m a : ℕ) (ha : a ≤ d+v) :=
  rearrange (nest (lanes d h v s m) (widenLayout ha))

theorem at_body (ha : a ≤ d+v) (z : Bits h) (x : Space a) :
    slot (body d h v s m a ha) (zeros _)
      (slot (flat (s+a+m) h) z (Timer.rack m (zeros s) x)) =
      slot (lanes d h v s m) (keyBits s m z) (ReachPad ha x) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print both the active and passive addresses of an arbitrarily
composed register layout. Each address is calculated from its two
binary inputs without listing all spectator wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Layout)
open Model.Generation (Uniform)
open Control (flat nest promote place)
open GridFlagAux (turn)
open SmallUniform (widenLayout nplus)
open SmallUniform.MainGrover (place_print promote_left promote_right promote_passive)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open EffectiveLibraryBinary (nat_lt nat_sub)
open NandCompiler (left right)
variable {D S V M H R A N B K : ℕ → ℕ}

def Address (p : ℕ → ℕ → ℕ) :=
  ∀ {v i : ℕ → ℕ}, Fast v → Fast i → Fast (fun z => p (v z) (i z))

def mix (N : ℕ → ℕ) (p q : ℕ → ℕ → ℕ) (z i : ℕ) :=
  if i < N z then p z i else q z (i-N z)

theorem mix_fast {p q : ℕ → ℕ → ℕ} (hn : Fast N) (hp : Address p) (hq : Address q) :
    Address (mix N p q) := by sorry

theorem mix_left {p q : ℕ → ℕ → ℕ} {n m z : ℕ} (hn : N z = n) (i : Fin n) :
    mix N p q z (left n m i).val = p z i.val := by sorry

theorem mix_right {p q : ℕ → ℕ → ℕ} {n m z : ℕ} (hn : N z = n) (i : Fin m) :
    mix N p q z (right n m i).val = q z i.val := by sorry

def Printed (E : ∀ z, Layout (R z) (N z) (A z)) : Prop :=
  ∃ p q : ℕ → ℕ → ℕ, Address p ∧ Address q ∧
    (∀ z i, (E z (.inl i)).val = p z i.val) ∧
    (∀ z i, (E z (.inr i)).val = q z i.val)

variable {E : ∀ z, Layout (R z) (N z) (A z)}

theorem Printed.uniform (he : Printed E) (hr : Fast R)
    {U : ∀ z, Circuit (N z)} (hu : Uniform parameters N U) :
    Uniform parameters R (fun z => place (E z) (U z)) := by sorry

theorem flat_printed (hn : Fast N) (A : ℕ → ℕ) :
    Printed (fun z => flat (N z) (A z)) := by sorry

theorem wide_printed (hn : Fast N) (h : ∀ z, N z ≤ R z) :
    Printed (fun z => widenLayout (h z)) := by sorry

theorem Printed.flip (he : Printed E) : Printed (fun z => turn (E z)) := by sorry

theorem Printed.restrict (he : Printed E) {F : ∀ z, Layout (N z) (M z) (B z)}
    (hf : Printed F) (hb : Fast B) : Printed (fun z => nest (E z) (F z)) := by sorry

theorem Printed.extend (he : Printed E) {F : ∀ z, Layout (A z) (M z) (B z)}
    (hf : Printed F) (hn : Fast N) : Printed (fun z => promote (E z) (F z)) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Body
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the binary layout calculus for the vacuum lanes
and for the timed data, tape, work and seed registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Layout)
open SmallUniform (nplus)
open EffectiveLibraryBits (Fast)
open EffectiveLibraryBinary (nat_sub)
variable {D H V S M A R N : ℕ → ℕ}

theorem lanes_printed (hd : Fast D) (hh : Fast H) (hv : Fast V) (hs : Fast S) (hm : Fast M) :
    Printed (fun z => lanes (D z) (H z) (V z) (S z) (M z)) := by sorry

theorem rearrange_printed {E : ∀ z, Layout (R z) (A z) (N z+((S z+M z)+H z))}
    (he : Printed E) (ha : Fast A) (hn : Fast N) (hs : Fast S) (hm : Fast M) (hh : Fast H) :
    Printed (fun z => rearrange (E z)) := by sorry

theorem body_printed (hd : Fast D) (hh : Fast H) (hv : Fast V) (hs : Fast S) (hm : Fast M)
    (ha : Fast A) (h : ∀ z, A z ≤ D z+V z) :
    Printed (fun z => body (D z) (H z) (V z) (S z) (M z) (A z) (h z)) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Aggregate errors coherently across all pairs of masks and inactive
letters. Mark and unmark each sector in a fresh register. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Control
open OriginalAlphabet (dataSize)
open OriginalAlphabet.ActiveKeys (Stamp)
open PulseSlot.Variable PulseSlot.Variable.Physical
open NandCompiler (zeros join)
open PulseCompact (defect)
open HaarLoops (States)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w n k l : ℕ} {dual : Bool} {y δ : ℝ}

abbrev extent (K p w : ℕ) := dataWidth K p w + 1

theorem fit (K p w : ℕ) : dataWidth K p w ≤ Masked.total K p w := by sorry

def check (hk : 0 < K) (h : Masked.total K p w + 1 ≤ n) :
    Stamp n (extent K p w) :=
  Stamp.plan (Nat.add_pos_left hk K) (Nat.succ_pos 0)
    (show (K+K)*(digits p w+1) ≤ Masked.total K p w+0 from fit K p w) h

theorem pad_branch (h : Masked.total K p w ≤ n)
    (i : Sectors p w K) (x : Active i) :
    ReachPad ((fit K p w).trans h) (PulseRoutePlace.transport
      (wires K p w).symm (wordPart i x)) =
    ReachPad h (Masked.loaded K p w (registerPair (Stamp.entry i) (Stamp.exitWord i) x)) := by sorry

def piece (h : Masked.total K p w ≤ n) (x : inputs p w K) (i : Sectors p w K) :=
  ReachPad h (Masked.loaded K p w
    (registerPair (Stamp.entry i) (Stamp.exitWord i) (wordsAt x i)))

theorem whole (h : Masked.total K p w ≤ n) (x : inputs p w K) :
    ∑ i, piece h x i = ReachPad ((fit K p w).trans h) (state x) := by sorry

def tag (i : Sectors p w K) := Stamp.tagWord i (zeros 1)

theorem tag_injective (K p w : ℕ) : Function.Injective (fun i : Sectors p w K => tag i) := by sorry

theorem stamped (hk : 0 < K) (h : Masked.total K p w+1 ≤ n) (x : inputs p w K)
    (i : Sectors p w K) :
    (check hk h).Stamped (tag i) (piece ((Nat.le_succ _).trans h) x i) := by sorry

def Uses (F : Circuit n) (h : Masked.total K p w ≤ n) (dual : Bool) (y δ : ℝ) :=
  ∀ (i : Sectors p w K) (v : Active i), PaddedPhysical.SetZero v →
    let e := fun z => Masked.loaded K p w (registerPair (Stamp.entry i) (Stamp.exitWord i) z)
    ‖defect F h (e v) (e (OriginalAlphabet.VacuumGrid.target _ _ (2^p) (2^w) dual y v))‖
      ≤ ‖v‖*δ

theorem aggregate (hk : 0 < K) (h : Masked.total K p w + 1 ≤ n) (hδ : 0 ≤ δ)
    {F : Circuit n} (act : Uses F ((Nat.le_succ _).trans h) dual y δ)
    (x : inputs p w K) :
    let Z := (check hk h).protect F
    let h₀ := ((fit K p w).trans ((Nat.le_succ _).trans h)).trans
      (Nat.le_add_right n (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ := by sorry

end FourierSchur.MainSwap.Packet

end
end
