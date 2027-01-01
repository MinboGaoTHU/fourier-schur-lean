import Reference.PulseCircuits.VariableRepeat
import Reference.PulseCircuits.VariableScan
import Reference.PulseCircuits.TapePrinted
import Reference.PulseGeneration.EdgePhysical
import Reference.Encodings.RectCreateRoute

-- Pulse Slot Restrict Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The compiled sign on the whole direct sum of occupied words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

def reflect (h : j ≤ 2^p*2^w) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => ⟨parity _ _ (2^p*2^w) (inside h) (x.val i).val,
    parity_zero h _ (x.val i).property⟩),by
    intro i hi
    apply Subtype.ext
    change parity _ _ _ _ (x.val i).val = _
    rw [x.property i hi]
    exact map_zero _⟩

theorem twice (h : j ≤ 2^p*2^w) (x : inputs p w K) : reflect h (reflect h x) = x := by sorry

theorem phase (K : ℕ) (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ fee K p w ∧
      ∀ x : inputs p w K, run G (encodeWords x) = encodeWords (reflect h x) := by sorry

theorem reflect_norm (h : j ≤ 2^p*2^w) (x : inputs p w K) : ‖reflect h x‖ = ‖x‖ := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Diagonal action of the exact list for the augmented threshold,
including thresholds in the upper half of the letter range. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open Control
open Hot (bankLayout_at)

theorem one_site (e : d = 2^b) (h : j < 2^(b+1)) (i : Fin k)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (atSite l b j i) v x = scalar j ((pairIndex k l e x).1 i).val * v x := by sorry

theorem many (e : d = 2^b) (h : j < 2^(b+1)) (t : List (Fin k)) (ht : t.Nodup)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (t.flatMap (atSite l b j)) v x =
      (∏ i ∈ t.toFinset, scalar j ((pairIndex k l e x).1 i).val) * v x := by sorry

def phase (p w K j : ℕ) : Circuit (dataSize K K (digits p w)) := Threshold.Parity.program (K,K,digits p w,limit p w j)

theorem read (h : j ≤ 2^p*2^w) (x : Pair p w K) (v : Space (dataSize K K (digits p w))) :
    run (phase p w K j) v (words x) =
      (∏ i, if x.1.1 i then OriginalAlphabet.sign (inside h) (x.1.2 i) else 1) * v (words x) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Independent of the contents of unused sites. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open SiteWidth
theorem product (s : Bits K) (x : Source p w K) (u : CharAt p w → ℂ) :
    (∏ i, if s i then u (x i) else 1) =
      ∏ i, u ((wordEquiv (occupied s) x).2 i) := by sorry

theorem factor (c : Frame p w K k) (x : Source p w k) (u : CharAt p w → ℂ) :
    (∏ i, if (c.fill x).1 i then u ((c.fill x).2 i) else 1) = ∏ i, u (x i) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Steps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same parity conjugation acts on every summand. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
variable {Z : Circuit s}

abbrev Program := FourierSchur.Pulse.Word (Fin 2)

def step (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) :=
  if i = 0 then evolveAt true t x else reflect h (evolveAt true t (reflect h x))

noncomputable def execute (h : j ≤ 2^p*2^w) : Program → inputs p w K → inputs p w K
  | [],x => x
  | (i,t)::xs,x => execute h xs (step h i t x)

theorem step_at (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) (z : Sectors p w K) :
    ((step h i t x).val z).val = (pulseFlow _ _ h).P i t (x.val z).val := by sorry

theorem execute_at (h : j ≤ 2^p*2^w) (u : Program) (x : inputs p w K) (z : Sectors p w K) :
    ((execute h u x).val z).val = Duhamel.evolve (pulseFlow _ _ h) u 1 (x.val z).val := by sorry

theorem step_norm (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) :
    ‖step h i t x‖ = ‖x‖ := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Schur width implies the required restriction on each
nonzero sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

abbrev Block (j D : ℕ) (i : Sectors p w K) :=
  Retained.State (occupied i.1.1).card (occupied i.2.1).card j D

abbrev Raw (p w K j D : ℕ) :=
  PiLp 2 (Block (p:=p) (w:=w) (K:=K) j D)

def Fits (p w K j D : ℕ) :=
  ∀ n, n ≤ K → n ≤ j*D → n ≤ (2^p)*(2^w)*(2^w)

theorem fit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (h : j ≤ D) :
    Fits p w K j D := by sorry

theorem capacity (hc : Fits p w K j D) (x : Raw p w K j D) (i : Sectors p w K)
    (hi : ¬permitted i) : x i = 0 := by sorry

def embed (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => ⟨pad _ _ (inside h) hw (x i),pad_setZero h hw (x i)⟩),by
    intro i hi
    apply Subtype.ext
    change pad _ _ (inside h) hw (x i) = _
    rw [capacity hc x i hi]
    exact map_zero _⟩

theorem embed_norm (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) : ‖embed h hw hc x‖ = ‖x‖ := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One counted outer pulse on arbitrary superpositions of lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

def realizes (Z : Circuit s) (d q B : ℕ) (F : inputs p w K → inputs p w K) (δ : ℝ) : Prop :=
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
    ∀ x, ‖x‖ = 1 → ‖defect V e (encodeWords x) (encodeWords (F x))‖ ≤ δ

theorem of_block (hδ : 0 ≤ δ) {dual : Bool} {t : ℝ}
    (hf : cleanBlock.{0} Z d q K p w B dual t δ) :
    realizes Z d q (2*saveCost p w K+B) (evolveAt (p:=p) (w:=w) (K:=K) dual t) δ := by sorry

theorem pulse (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) (i : Fin 2) (t : ℝ)
    (hf : realizes Z d q B (evolveAt (p:=p) (w:=w) (K:=K) true t) δ) :
    realizes Z d q (2*fee K p w+B) (step (K:=K) h i t) δ := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A threshold letter program implements the first-word involution on
each frame, including arbitrary spare words. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PulseRoutePlace (transport transport_apply transport_ket)
open NandCompiler (ket)

theorem phase_ket (h : j ≤ 2^p*2^w) (x : Pair p w K) :
    Model.run (phase p w K j) (ket (words x)) =
      (∏ i, if x.1.1 i then OriginalAlphabet.sign (inside h) (x.1.2 i) else 1) • ket (words x) := by sorry

theorem phase_frame (h : j ≤ 2^p*2^w) (c : Frame p w K k) (f : Frame p w K l)
    (v : States k l (2^p) (2^w)) :
    let W := transport (wires K p w).symm
    Model.run (phase p w K j) (W (registerPair c f v)) =
      W (registerPair c f (parity k l (2^p*2^w) (inside h) v)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual width-restricted interaction, summed over pairs of masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

def act (dual : Bool) (t : ℝ) (x : Raw p w K j D) : Raw p w K j D :=
  WithLp.toLp 2 (fun i => Retained.evolution _ _ j D dual t (x i))

theorem act_zero (dual : Bool) (x : Raw p w K j D) : act dual 0 x = x := by sorry

theorem act_add (dual : Bool) (t u : ℝ) (x : Raw p w K j D) :
    act dual (t+u) x = act dual t (act dual u x) := by sorry

theorem act_norm (dual : Bool) (t : ℝ) (x : Raw p w K j D) : ‖act dual t x‖ = ‖x‖ := by sorry

theorem embed_act (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) (dual : Bool) (t : ℝ) (i : Sectors p w K) :
    ((embed h hw hc (act dual t x)).val i).val =
      QueryPrecision.evolution (restricted _ _ h dual) ((2^p*2^w:ℕ):ℝ)
        (t*((2^p*2^w:ℕ):ℝ)/D) ((embed h hw hc x).val i).val := by sorry

theorem swap (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (t : ℝ) (x : Raw p w K j D) :
    embed h hw hc (act false t x) = evolveAt false (t*((2^p*2^w:ℕ):ℝ)/D) (embed h hw hc x) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reuse clean wires across a whole word, with the actual sum of costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

theorem combine (F G : inputs p w K → inputs p w K)
    (hF : ∀ x, ‖F x‖ = ‖x‖) (h₁ : realizes Z d q B F δ)
    {Q D : ℕ} {ε : ℝ} (h₂ : realizes Z d Q D G ε) :
    realizes Z d (q+Q) (B+D) (fun x => G (F x)) (δ+ε) := by sorry

theorem series (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) (u : Program)
    (hf : ∀ z ∈ u, realizes Z d q B (evolveAt (p:=p) (w:=w) (K:=K) true z.2) δ) :
    realizes Z d (u.length*q) (u.length*(2*fee K p w+B)) (execute (K:=K) h u)
      (u.length*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On the direct sum the two explicit orientations implement the same
reflection, with no ancillas and no assumptions on spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PulseRoutePlace (transport transport_apply transport_ket)
open NandCompiler (ket)

open Restrict (reflect twice)

def state (x : inputs p w K) := transport (wires K p w).symm (encodeWords x)

theorem state_norm (x : inputs p w K) : ‖state x‖ = ‖x‖ := by sorry

theorem physical_phase (h : j ≤ 2^p*2^w) (x : inputs p w K) :
    Model.run (phase p w K j) (state x) = state (reflect h x) := by sorry

theorem backward (h : j ≤ 2^p*2^w) (x : inputs p w K) :
    Model.run (dagger (phase p w K j)) (state x) = state (reflect h x) := by sorry

theorem phase_fee (p w K j : ℕ) :
    (phase p w K j).length ≤ K*((digits p w+1)*(4*(digits p w+1)^4)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extend the homogeneous outer-word estimate to arbitrary amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

theorem homogeneous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : Module.End ℂ E) (h : ∀ u, ‖u‖ = 1 → ‖F u - G u‖ ≤ δ) (v : E) :
    ‖F v - G v‖ ≤ ‖v‖*δ := by sorry

theorem scaled {S : ℕ} (h : j ≤ S) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : S = 2^bits L countPower D) (hs' : (S:ℝ) ≤ Real.exp ((a+1)*L))
    {y : ℝ} (hy : |y| ≤ (S:ℝ)/D) (he : (2*bill A a)^2 ≤ L)
    (v : HaarPair.PairSpace k l S) :
    ‖Duhamel.evolve (pulseFlow k l h) (sequence L (A+1) (a+1) y) 1 v -
      QueryPrecision.evolution (restricted k l h true) S y v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary request for the ordered phase contains only the existing
size key and the cutoff j. No mask or occupied-word size is input. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open Computability Model.Generation
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

def field (x : ℕ) := bits (All.L x) countPower (All.d x)
def issue (z : ℕ) : Threshold.Parity.Input :=
  let x := z.unpair.1
  let b := field x+1
  (upper x,upper x,b,2^b+z.unpair.2)

theorem small_field : Small field := by sorry

theorem issue_fast : Fast (fun z => Threshold.Parity.key (issue z)) := by sorry

def size (z : ℕ) := Threshold.Parity.size (issue z)
def program (z : ℕ) : Circuit (size z) := Threshold.Parity.program (issue z)

theorem uniform : Generation.Uniform SmallEraseTM.parameters size program := by sorry

theorem uniform_inverse : Generation.Uniform SmallEraseTM.parameters size
    (fun z => dagger (program z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Approx
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Summing squared sector errors without paying a factor for the number
of possible masks or inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

theorem approximation (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    {t : ℝ} (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (v : Raw p w K j D) :
    let y := t*((2^p*2^w:ℕ):ℝ)/D
    let u := sequence L (A+1) (a+1) y
    ‖encodeWords (execute h u (embed h hw hc v)) -
      encodeWords (embed h hw hc (act true t v))‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The extra bit for the mask fits the former budget for a
controlled threshold, including the two shortest allowed digits. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

theorem field_pos (x : ℕ) : 1 ≤ field x := by sorry

theorem fifth (hn : 2 ≤ n) : (n+1)*(4*(n+1)^4) ≤ 22*(n*(4*n^4)) := by sorry

theorem fee (K j : ℕ) (hp : 1 ≤ p+w) : (phase p w K j).length ≤ Restrict.fee K p w := by sorry

theorem issued (x j : ℕ) (e : p+w = field x) :
    issue (Nat.pair x j) = (upper x,upper x,digits p w,limit p w j) := by sorry

theorem printed (x j : ℕ) (e : p+w = field x) :
    HEq (program (Nat.pair x j)) (phase p w (upper x) j) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contraction and swaps with the outer sequence charged to its actual
number of occupied visits, with workspace error on the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

open PulseAddress (Used direct of_member)

def data (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Raw p w K j D) := encodeWords (embed h hw hc v)

theorem data_norm (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Raw p w K j D) : ‖data h hw hc v‖ = ‖v‖ := by sorry

def single (Z : Circuit s) (d q B : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (t δ : ℝ) : Prop :=
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
    ∀ v, ‖v‖ = 1 → ‖defect V e (data h hw hc v) (data h hw hc (act dual t v))‖ ≤ δ

theorem transfer (e : n ≤ M) (V : Circuit M) (x y z : Space n) :
    ‖defect V e x z‖ ≤ ‖defect V e x y‖ + ‖y-z‖ := by sorry

def cost (K p w L B : ℕ) (A a : ℝ) := L^bill A a * (2*fee K p w+(2*saveCost p w K+B))

theorem actual (h : j ≤ 2^p*2^w) (hj : 1 ≤ j)
    (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    {t : ℝ} (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L) (dual : Bool)
    (hf : ∀ y, Used L A a dual (t*((2^p*2^w:ℕ):ℝ)/D) y →
      cleanBlock.{0} Z d q K p w B dual y (Real.exp (-(A+1+1)*L))) :
    single Z d (Visit.earlier L A a dual*q) (cost K p w L B A a)
      h hw hc dual t (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end
