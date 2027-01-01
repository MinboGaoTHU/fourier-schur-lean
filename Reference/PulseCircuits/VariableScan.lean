import Reference.PulseGeneration.Trace
import Reference.PulseCircuits.VariableVacuum
import Reference.PulseCircuits.Masks
import Reference.SparsePulses.SampleFull
import Reference.PulseCircuits.TapePrinted
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.GridSurround
import Reference.PulseCircuits.Run
import Reference.PulseCircuits.UseDigits
import Reference.AlphabetCircuits.BankOuter
import Reference.PulseGeneration.EdgePhysical
import Reference.PulseCircuits.PaddedClock
import Reference.PulseCircuits.VisitSparseCompile
import Reference.SparsePulses.BridgeTrajectory
import Reference.CircuitPrimitives.WidthSubset
import Reference.PulseCircuits.VariableSites
import Reference.AlphabetCircuits.ClockFan

-- Pulse Slot Variable Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single circuit for an arbitrary family of word spaces. No common
vector-space structure on the disjoint union is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse.Edge.Guard (Certified Trace chained)
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
open HaarTail PulseCompact PulseGrid
open scoped Real
universe ι
variable {n m M B P j q : ℕ} {α X : Type} {R₀ : Circuit j}
variable {g : ℕ}
theorem scan_calls (f : X → Space n) (T : List (Fin g) → X → X)
    (D : Fin g → List (Fin g) → X → ℝ)
    (e : n ≤ M) (U : Fin g → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a l v, ‖defect (U a) e (f (T l v)) (f (T (a::l) v))‖ = D a l v)
    (he : ∀ x, T [] x = x) (tr : ∀ a, Trace R₀ (U a) q)
    (y : X → Space m) (pre : Reach y f B) :
    Certified.{ι} R₀ q y (T Finset.univ.toList) D g (2*B+g*P) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordered analytic trajectory stays within its two mask sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open DigitalPulse.Edge.Guard (Trace Certified)
variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem put_trace (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M)
    (hv : Trace R₀ V q₀) (t : Word p) :
    Trace R₀ (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t) q₀ := by sorry

def advance (b : ℕ) (op : Pulse (2^p) (2^w)) (u : ℝ)
    (L : List (Word p)) (x : Bundle p w K) : Bundle p w K :=
  { x with state := groupProduct (guardedBlock x.k x.l op b u) L x.state }

theorem advance_empty (b : ℕ) (op : Pulse (2^p) (2^w)) (u : ℝ)
    (x : Bundle p w K) : advance b op u [] x = x := by sorry

def charge (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ)
    (j : Word p) (L : List (Word p)) (x : Bundle p w K) :=
  PulseCompact.Program.groupCost hr hb h U hg j dual y x.c.le x.d.le sample u
    (advance b (chosen (2^w) hg dual y) u L x).state

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single dense circuit, selected before both effective lengths,
all occupied sets, all inactive letters and all reference indices. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open DigitalPulse.Edge.Guard (Trace Certified row_compile)
variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

def totalCost (K p w b κ τ n : ℕ) :=
  2*loadCost (Pair p w K) K p w b κ τ + 2^p*n

theorem scan (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    Certified.{u} R₀ q₀ (source κ hg dual y) (advance b op u Finset.univ.toList)
      (charge hr hb h U hg dual y sample u) (2^p) (totalCost K p w b κ τ V.length) := by sorry

def price (K p w b κ τ n : ℕ) :=
  totalCost K p w b κ τ (fullPrice K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b κ τ + n)

theorem dense (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N)
    (U : Circuit N) (tv : Trace R₀ U q₀) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    Certified.{u} R₀ q₀ (source κ hg dual y) (advance b op u Finset.univ.toList)
      (charge hr hb h U hg dual y sample u) (2^p) (price K p w b κ τ U.length) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Widths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count all the labels of the actual masked sort on input and output. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

theorem pair_width_mask (p w K : ℕ) :
    width (Pair p w K) = 2*(K*(p+w+2)) := by sorry

theorem width_before (K p w κ τ : ℕ) : width (Before K p w κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2*(K*(p+w+2)) := by sorry

theorem width_after (K p w b κ τ : ℕ) : width (After K p w b κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2^p*width (Signals (2^w) κ τ) +
      (2*(K*(p+w+2))+outputWidth (p+1) w K (2^p) (b^2)) := by sorry

theorem source_tape (K p w κ : ℕ) : width (Tape p w κ × Pair p w K) =
    gridBits (2^p) (2^w) κ + 2*(K*(p+w+2)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The circuit is fixed first. The occupied lengths and the complete
preceding pulse history are quantified only after the physical gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

def framed (c : Frame p w K k) (d : Frame p w K l) (v : HaarPulse.Pulse.W k l (2^p) (2^w)) :
    Bundle p w K := ⟨k,l,c,d,v⟩

theorem table_prefix (hg : (2^p) = Moments.groupCount K (bits L c D))
    (hr : (2^w) = Moments.groupSize K (bits L c D))
    (hrb : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hw : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (dual : Bool) (y : PulseChoice) (sample s : ℝ) :
    ∃ M, ∃ e : Width K p w κ ≤ M, ∃ V : Circuit M,
      V.length ≤ price K p w b κ τ U.length ∧ Trace R₀ V ((2^p)*q₀) ∧
      ∀ {k l : ℕ} (c₁ : Frame p w K k) (c₂ : Frame p w K l) (_ : PulseCompact.Program.Resolution τ sample s) {A C : ℝ}, PulseCompact.Program.achieved.{u} hg hr hrb hb hw U A C →
      ∀ {I : Type u} {h : ℕ} (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
        (seq : ℕ → PulseChoice) (t : ℕ → ℝ),
      (letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      h ≤ cap L c → k ≤ (2^p)*(2^w)*(2^w) → l ≤ (2^p)*(2^w)*(2^w) → HasSum (fun i => ‖x i‖^2) 1 →
      (∀ i < h, |t i| ≤ duration L c) →
      let op := chosen (2^w) (chosen_count hg) dual
      let v := fun i => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i) (op ∘ seq) t h
      let f := fun v => source κ (chosen_count hg) dual y (framed c₁ c₂ v)
      let R := groupedPulse k l (op y) b s
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (((2^p:ℕ):ℝ)*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Loading
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The extra address bit costs only a constant factor in the routing
bound. Loading all masks is charged once for the whole pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

theorem address_mass (p w N : ℕ) : PulseRoute.mass (p+1) w N ≤ 2*PulseRoute.mass p w N := by sorry

theorem load_bound (hb : 0 < b) (he : K+2^p*b^2 ≤ N) (w κ τ : ℕ) :
    loadCost (Pair p w K) K p w b κ τ ≤ 4*sorting p w N κ τ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Grid changes on the two designated active words on any true pulse prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem step_reference {I : Type*} (c₁ : Frame p w K k) (c₂ : Frame p w K l)
    (hg : (2^p) = Moments.groupCount K (bits L c D)) (hr : (2^w) = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (q : PulseChoice) (d : Bool) (hA : 0 < A)
    (B : Circuit (Width K p w (2*clockDepth a A L c)))
    (hB : Changes (K:=K) (p:=p) (w:=w) (κ:=2*clockDepth a A L c) dual q d B) :
    let κ := 2*clockDepth a A L c
    let op := chosen (2^w) (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) time h
    let X := fun i z => initial κ d (framed c₁ c₂ (v i z))
    let Y := fun i z => source κ (chosen_count hg) dual q (framed c₁ c₂ (v i z))
    let e := fun i => ∑ z, ‖run B (X i z) - Y i z‖^2
    let f := fun i => ∑ z, ‖run (dagger B) (Y i z) - X i z‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Transition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A true grid-to-grid pulse on one common physical register. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

variable {I : Type*}
theorem transition (c₁ : Frame p w K k) (c₂ : Frame p w K l)
    (hg : (2^p) = Moments.groupCount K (bits L c D)) (hr : (2^w) = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h+1 ≤ cap L c) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    (B : Circuit (Width K p w (2*clockDepth a A L c)))
    (hB : Changes (K:=K) (p:=p) (w:=w) (κ:=2*clockDepth a A L c) dual (seq h) d B)
    {M : ℕ} (V : Circuit M) (hw : Width K p w (2*clockDepth a A L c) ≤ M)
    (hV : let κ := 2*clockDepth a A L c
          let op := chosen (2^w) (chosen_count hg) dual
          let v := fun i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) t h
          let f := embedding c₁ c₂ κ dual (seq h)
          let R := groupedPulse k l (op (seq h)) (HaarTail.capacity (2^w) L c) (t h)
          CoherentBound (fun i z => defect V hw (f (v i z)) (f (R (v i z)))) (((2^p:ℕ):ℝ)*Real.exp (-(A*L)))) :
    let κ := 2*clockDepth a A L c
    let op := chosen (2^w) (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) t j
    let Q := wrap hw B V
    let X := fun j i z => initial κ d (framed c₁ c₂ (v j i z))
    CoherentBound (fun i z => defect Q hw (X h i z) (X (h+1) i z))
      (4*Real.exp (-(A*L)) + ((2^p:ℕ):ℝ)*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual parity pulses and exact ancilla reset at every contraction subcall -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price b B : ℕ} {A a y δ : ℝ}

theorem pulse_call (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (i : Fin 2) (t : ℝ)
    (hb : ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true t x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q (2*parityCost k (bits L countPower d) + B) ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by sorry

theorem sequence_circuit
    (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (p : FourierSchur.Pulse.Word (Fin 2))
    (hb : ∀ z ∈ p, ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true z.2 x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (p.length*q) (p.length*(2*parityCost k (bits L countPower d)+B)) ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Joint Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the same circuit even on empty input spaces.
 Actual parity pulses and exact ancilla reset at every contraction subcall -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Joint
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price b B : ℕ} {A a y δ : ℝ}

theorem pulse_call (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (i : Fin 2) (t : ℝ)
    (hb : ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 → k ≤ g*r*r → l ≤ g*r*r →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true t x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q (2*parityCost k (bits L countPower d) + B) ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 ∧ k ≤ g*r*r ∧ l ≤ g*r*r →
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by sorry

theorem sequence_circuit
    (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (p : FourierSchur.Pulse.Word (Fin 2))
    (hb : ∀ z ∈ p, ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 → k ≤ g*r*r → l ≤ g*r*r →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true z.2 x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (p.length*q) (p.length*(2*parityCost k (bits L countPower d)+B)) ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 ∧ k ≤ g*r*r ∧ l ≤ g*r*r →
        ‖defect V hw (data k l e x)
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ := by sorry

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Reorder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Permuting the clean grid to the front and the design label to the outside. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (place flat)
open GridFlagAux (turn)
variable {N L d : ℕ} {ε δ : ℝ}
variable {I : Type*}

open ShuffleLift (slot)
open NandCompiler (zeros ket)
theorem join_identity (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Space n)
    (dual : Bool) (dist : Haar.Design (g*r)) {a : ℕ} (key : Fin dist.n → Bits a)
    (v : States k l g r) :
    PulseRoutePlace.transport (order (Equiv.refl (Fin n)) a (gridBits g r κ))
      (clean _ (gridBits g r κ)
        (∑ z, slot (flat _ _) (key z) (J (seededData dual dist v z)))) =
      PulseCompact.join key (blankData κ J dual dist v) := by sorry

variable {p w K s a₀ q B b : ℕ} {Z : Circuit s}

theorem combine_cost {C : Circuit (n+b)} (h : κ+n ≤ N) (hC : C.length ≤ d)
    {U : Circuit N} (hU : Visit.budget Z a₀ U q B) :
    Visit.budget Z a₀ (VacuumGrid.combine (Equiv.refl (Fin n)) b h C U) q (2*d+B) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Counting tensor calls in a coherent trajectory -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe w
variable {N price : ℕ}

variable {s a₀ q : ℕ}

def path (Z : Circuit s) (a₀ q : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (k l : ℕ) (a A C : ℝ) (price : ℕ) (dual d : Bool) (y : ℝ) : Prop :=
  let κ := wordBits a ((A+1)+1) L
  ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
    budget Z a₀ V q (L^(countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower) * price) ∧
    ∀ {I : Type w} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
      CoherentBound (fun i z => defect V e
        (samplePrepared κ k l g r d dual dist (x i) z)
        (samplePrepared κ k l g r d dual dist (Y (x i)) z)) (Real.exp (-A*L))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact squared error on removing the retained seed. The outer circuit is
chosen before the two active words, both masks and all inactive symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (place flat)
open GridFlagAux (turn)
variable {N L d : ℕ} {ε δ : ℝ}
variable {I : Type*}

open ShuffleLift (slot)
variable {p w K s a₀ q B : ℕ} {Z : Circuit s}

theorem decoder (e : 2^p*2^w = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (dual : Bool)
    (h : Width K p w κ ≤ N) {U : Circuit N} (hU : Visit.budget Z a₀ U q B) :
    let dist := library.sampler e hL a
    ∃ M, ∃ h' : width (Pair p w K) ≤ M, ∃ V : Circuit M,
      Visit.budget Z a₀ V q (2*designPrice K L d a + B) ∧
      ∀ {k l} (c : Frame p w K k) (f : Frame p w K l) (x y : States k l (2^p) (2^w)),
        let J := padData c f
        ‖defect V h' (J x) (J y)‖^2 =
          ∑ z, ‖defect U h (blankData κ J dual dist x z) (blankData κ J dual dist y z)‖^2 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The single chronological word produced by G.1 suffices for all repetitions -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe w
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

def word (T : Circuit o) (a₀ q : ℕ) (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (k l : ℕ) (a A C : ℝ) (h price : ℕ)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) : Prop :=
  let κ := 2*clockDepth a (quality A a c) L c
  ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M, budget T a₀ V (h*q) (h*price) ∧
    ∀ {I : Type w} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z)) (Real.exp (-A*L))

theorem repeat_count {V : Circuit N} (hV : budget T a₀ (m:=N) V q price) (n : ℕ) :
    budget T a₀ (repetition V n) (n*q) (n*price) := by sorry

theorem finite_trajectory
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD₁ : 1 ≤ D) (dual d : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (hf : let m := (schedule L dual y).length
          let t := traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))
          m ≤ cap L countPower → (∀ i < m, |t i| ≤ duration L countPower) →
          Visit.word.{w} T a₀ q hg hr k l a ((A+1)+1) C m price dual d (traceLabels L dual y) t) :
    Visit.path.{w} T a₀ (repetitions L (A+1) a * (OriginalAlphabet.PulseAddress.total L*q)) hg hr k l a A C price dual d y := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clean block evolution on the padded words using the fixed two-qubit library -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower SetZero blockHamiltonian smallPower block_self)
variable {K L d price : ℕ} {A a y : ℝ}

variable {s a₀ q : ℕ} {Z : Circuit s}

theorem finite_block
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (dual : Bool) (y : ℝ)
    (hf : Visit.path.{0} Z a₀ q hg hr k l a (A+1) (designCoefficient a) price dual false y) :
    let e := size_eq hg hr
    ∃ M, ∃ h : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q (blockPrice k l g r L d price a A) ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Joint Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the same circuit even on empty input spaces.
 A clean block evolution on the padded words using the fixed two-qubit library -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Joint
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower SetZero blockHamiltonian smallPower block_self)
variable {K L d price : ℕ} {A a y : ℝ}

variable {s a₀ q : ℕ} {Z : Circuit s}

theorem finite_block
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hD : (d:ℝ) ≤ Real.exp (a*L))
    (dual : Bool) (y : ℝ)
    (hf : Visit.path.{0} Z a₀ q hg hr k l a (A+1) (designCoefficient a) price dual false y) :
    let e := size_eq hg hr
    ∃ M, ∃ h : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V q (blockPrice k l g r L d price a A) ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 → k ≤ g*r*r → l ≤ g*r*r →
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One chronological pulse list on common wires for all active lengths and
all positions. Each trajectory has the original error and the actual call count. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

open DigitalPulse

def perStep (K p w L c κ τ n : ℕ) :=
  2*switchPrice K p w κ + price K p w (HaarTail.capacity (2^w) L c) κ τ n

theorem dense_track (hg : (2^p) = Moments.groupCount K (bits L c D))
    (hr : (2^w) = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (haL : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L)
    (hw : totalWidth K (2^w) (HaarTail.capacity (2^w) L c) (2*clockDepth a A L c) τ ≤ N) (U : Circuit N) (tu : DigitalPulse.Edge.Guard.Trace R₀ U q₀)
    (hU : PulseCompact.Program.achieved.{u} hg hr (capacity_room (2^w) hL c) (capacity_two hL c) hw U A C)
    (dual d : Bool) (seq : ℕ → PulseChoice) (t : ℕ → ℝ) (hh : h ≤ cap L c)
    (ht : ∀ i < h, |t i| ≤ duration L c) (sample : ℕ → ℝ)
    (hc : ∀ i < h, PulseCompact.Program.Resolution τ (sample i) (t i)) :
    let κ := 2*clockDepth a A L c
    ∃ M, ∃ e : Width K p w κ ≤ M, ∃ V : Circuit M,
      (V.length:ℝ) ≤ h*(perStep K p w L c κ τ U.length:ℝ) ∧ DigitalPulse.Edge.Guard.Trace R₀ V (h*((2^p)*q₀)) ∧
      ∀ {k l : ℕ} (c₁ : Frame p w K k) (c₂ : Frame p w K l) {I : Type u} (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w)),
      (letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ (2^p)*(2^w)*(2^w) → l ≤ (2^p)*(2^w)*(2^w) → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen (2^w) (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) t j
      let X := fun j i z => initial κ d (framed c₁ c₂ (v j i z))
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z))
        (h*(4*Real.exp (-(A*L)) + ((2^p:ℕ):ℝ)*Real.exp (-(A*L)))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same subdivision circuit and workspace for every active pair of words. -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (budget)
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe ι
variable {p w : ℕ}
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

def seeded (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ)
    (d dual : Bool) (dist : Haar.Design ((2^p)*(2^w)))
    (x : States k l (2^p) (2^w)) (z : Fin dist.n) :=
  initial κ d (framed c₁ c₂ ((preparation k l (2^p) (2^w) dual dist x) z))

set_option maxHeartbeats 490000 in
theorem data_distance (κ : ℕ) (d : Bool) (J : States k l g r →ₗᵢ[ℂ] Model.Space n)
    (x v : HaarPulse.Pulse.W k l g r) :
    let L := encodeBasis (2^κ) k l g r d
    ‖onGrid g r κ J (L x) - onGrid g r κ J (L v)‖ =
    ‖initialGrid κ k l g r d x - initialGrid κ k l g r d v‖ := by sorry

set_option maxHeartbeats 450000 in
theorem layout_distance (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (d : Bool)
    (x v : HaarPulse.Pulse.W k l (2^p) (2^w)) :
    ‖initial κ d (framed c₁ c₂ x) - initial κ d (framed c₁ c₂ v)‖ =
    ‖initialGrid κ k l (2^p) (2^w) d x - initialGrid κ k l (2^p) (2^w) d v‖ := by sorry

theorem seeded_repeat (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (d dual : Bool) (dist : Haar.Design ((2^p)*(2^w)))
    (U : Circuit N) (hw : Width K p w κ ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l (2^p) (2^w))
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l (2^p) (2^w), (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (seeded c₁ c₂ κ d dual dist (w i) z)
        (seeded c₁ c₂ κ d dual dist
          (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    CoherentBound (fun i z => defect (repetition U m) hw
      (seeded c₁ c₂ κ d dual dist (x i) z)
      (seeded c₁ c₂ κ d dual dist
        (QueryPrecision.evolution (blockHamiltonian k l ((2^p)*(2^w)) dual) ((2^p)*(2^w):ℕ) y (x i)) z))
      (m*ε) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Joint
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

theorem finite_restricted
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ g*r) (dual : Bool)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 → k ≤ g*r*r → l ≤ g*r*r →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by sorry

theorem finite_original (hk : k ≤ K) (hl : l ≤ K)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by sorry

theorem dense_marked (hk : k ≤ K) (hl : l ≤ K)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    marked Z a₀ (earlier L A a dual*q) k l j d dual x
      (restrictedPrice k l g r L d price a A) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Pass Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The additional mask wire is paid by a constant factor in the
sorting allowance, without an additional factor of the group count. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

theorem mask_basis (hp : p ≤ R) (hκ : κ ≤ R)
    (hg : 2^p*(2^w)^2 ≤ K*R) :
    switchPrice K p w κ ≤ 22*(K*basisAllowance R) := by sorry

theorem routing_bound (hK : 1 ≤ K) (hb : 0 < b)
    (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : K+2^p*b^2 ≤ K*R) (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    price K p w b κ τ 0 ≤ 4*(K*(2*sortingAllowance R + R*(100000*shiftAllowance R))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose a single base device before specifying the digital clock,
the direction of an interaction, or its input state. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

variable {o : ℕ} {T : Circuit o}

def solved (T : Circuit o) (r L : ℕ) (a A : ℝ) :=
  let b := capacity r L countPower
  let t := callDigits a A L
  ∀ hb : 2 ≤ b, solves T (b^2) (t+3) t hb (Real.exp (-callAccuracy a A*L))

theorem choose_tensor [NeZero r] (hs : rowTensor r L a A P) (hL : 240 ≤ L) :
    ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T r L a A := by sorry

theorem pick_tensor [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hs : solved T r L a A) :
    let b := capacity r L countPower
    let q := repeats L (degree countPower)
    let t := clockDepth a (quality ((A+1)+1) a countPower) L countPower
    ∃ N, ∃ h : totalWidth K r b (2*t) t ≤ N, ∃ U : Circuit N,
      budget T 1 U q ⌈guardedCost (K+b^2) (Price r b q t t 0)⌉₊ ∧
      works (capacity_room r H.1 countPower) (capacity_two (r:=r) H.1 countPower) h U g q
        (Real.exp (-(rowAccuracy a A)*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Playback
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the emitted clock run to the same tensor service at its declared accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

variable {o : ℕ} {T : Circuit o}

def copied (L g : ℕ) (a A : ℝ) :=
  repetitions L (A+1) a * (PulseAddress.total L * (g * repeats L (degree countPower)))

theorem dense_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : solved T r L a A) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    Visit.path.{ι} T 1 (copied L g a A) hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 0 0 0) dual grid y := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Collect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A coherent sum of padded active words. The additional label only
identifies the two masks and the inactive symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

abbrev Active (i : Sectors p w K) :=
  States (occupied i.1.1).card (occupied i.2.1).card (2^p) (2^w)

abbrev AllWords (p w K : ℕ) := (i : Sectors p w K) → Active i

def wordPart (i : Sectors p w K) :=
  padData (.sites i.1.1 i.1.2) (.sites i.2.1 i.2.2)

def collect (v : AllWords p w K) := ∑ i, wordPart i (v i)
def tagWords (v : AllWords p w K) := PulseCompact.join marks (fun i => wordPart i (v i))

def save (x : Pair p w K) := ((mark x.1,mark x.2),x)
def saveCost (p w K : ℕ) := 192*((preCost p w K+preCost p w K+0)+0)+
  3*(width (Pair p w K)+width (Pair p w K × Pair p w K))

theorem save_basis (p w K : ℕ) :
    Reach (fun x : Pair p w K => ket (code x))
      (fun x => ket (code (save x))) (saveCost p w K) := by sorry

theorem save_all (p w K : ℕ) :
    Reach (collect (p:=p) (w:=w) (K:=K)) tagWords (saveCost p w K) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

theorem original_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : solved T r L (growth C) (A+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1)
    {f : ℕ → ℕ → ℝ} (hf : ReadsAt L D (growth C) A dual (x * ((g*r:ℕ):ℝ) / D) f) :
    marked T 1 (earlier L A (growth C) dual * copied L g (growth C) (A+1+1+1))
      k l j D dual x (originalPrice K k l g r L D A C 0 0 0 0 0) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Sums
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single copy/uncompute pair protects all inactive data throughout
the approximation. The total defect is the direct sum of the defects. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

theorem words_error {V : Circuit M} (h : width (Pair p w K) ≤ M) (hv : budget Z a₀ V q B) :
    ∃ N, ∃ e : width (Pair p w K) ≤ N, ∃ U : Circuit N,
      budget Z a₀ U q (2*saveCost p w K+B) ∧
      ∀ x y : AllWords p w K, ‖defect U e (collect x) (collect y)‖^2 =
        ∑ i, ‖defect V h (wordPart i (x i)) (wordPart i (y i))‖^2 := by sorry

theorem collect_square (x : AllWords p w K) :
    ‖collect x‖^2 = ∑ i, ‖x i‖^2 := by sorry

def withinCapacity (x : AllWords p w K) : Prop := ∀ i, SetZero (x i) ∧
  (x i ≠ 0 → (occupied i.1.1).card ≤ (2^p)*(2^w)*(2^w) ∧
    (occupied i.2.1).card ≤ (2^p)*(2^w)*(2^w))

def moved (dual : Bool) (y : ℝ) (x : AllWords p w K) : AllWords p w K :=
  fun i => target _ _ (2^p) (2^w) dual y (x i)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Label Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two labels and the design walk are prepared and removed, counting
all spare wires even when the active words are short. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open OriginalAlphabet.VacuumGrid
theorem design_bound (K L D : ℕ) (a : ℝ) :
    designPrice K L D a ≤ 22*walkPrice K K L D a := by sorry

theorem label_bound (h : p+w ≤ R) :
    saveCost p w K ≤ K*(5000*(R+2)) := by sorry

theorem aggregate {x y z j b m t : ℕ}
    (h₁ : j ≤ 22*(K*x)) (h₂ : b ≤ K*y) (h₃ : t ≤ 22*(K*z)) :
    2*j+(2*b+m*t) ≤ 22*(K*(2*x+(2*y+m*z))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Dense Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact count of literal copies across the dense interaction. The
ordinary gates fit the auxiliary polynomial without charging a copy twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

theorem dense_physical (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : solved T r L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      budget T 2 V (calls K L D A C dual).length (K*(gatePoly A C).eval L) ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Hilbert direct sum of all admissible masked inputs. Components
with too many active letters vanish identically, even after evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

abbrev Carrier (i : Sectors p w K) : Type :=
  Padded.sector (occupied i.1.1).card (occupied i.2.1).card (2^p*2^w)

def permitted (i : Sectors p w K) : Prop :=
  (occupied i.1.1).card ≤ (2^p)*(2^w)*(2^w) ∧
  (occupied i.2.1).card ≤ (2^p)*(2^w)*(2^w)

def inputs (p w K : ℕ) : Submodule ℂ (PiLp 2 (Carrier (p:=p) (w:=w) (K:=K))) where
  carrier := {x | ∀ i, ¬permitted i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [PiLp.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [PiLp.smul_apply,hx i hi,smul_zero]

def wordsAt (x : inputs p w K) : AllWords p w K := fun i => (x.val i).val

theorem allowed (x : inputs p w K) : withinCapacity (wordsAt x) := by sorry

def encodeWords (x : inputs p w K) := collect (wordsAt x)

theorem encodeWords_norm (x : inputs p w K) : ‖encodeWords x‖ = ‖x‖ := by sorry

def action (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => Padded.move _ _ (2^p*2^w) D dual t (x.val i)),by
    intro i hi
    change Padded.move _ _ _ D dual t (x.val i) = 0
    rw [x.property i hi]
    apply Subtype.ext
    simp [Padded.move]⟩

theorem action_words (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) :
    wordsAt (action D dual t x) =
      moved dual (t*((2^p*2^w:ℕ):ℝ)/D) (wordsAt x) := by sorry

theorem action_zero (D : ℕ) (dual : Bool) (x : inputs p w K) :
    action D dual 0 x = x := by sorry

theorem action_add (D : ℕ) (dual : Bool) (s t : ℝ) (x : inputs p w K) :
    action D dual (s+t) x = action D dual s (action D dual t x) := by sorry

theorem action_norm (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) :
    ‖action D dual t x‖ = ‖x‖ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Time quantization without a dependence on the number of sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

theorem encoded_sub (x y : inputs p w K) :
    ‖encodeWords x - encodeWords y‖ = ‖x-y‖ := by sorry

theorem move_distance {s : ℕ} (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : Padded.sector k l s) :
    ‖Padded.move k l s D dual (digitalTime L A (a+1) z) v -
      Padded.move k l s D dual z v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

theorem precision (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : inputs p w K) :
    ‖encodeWords (action D dual (digitalTime L A (a+1) z) v) -
      encodeWords (action D dual z v)‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Adjust
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pointwise extension to real times. No promise on the numerical
time is used on zero-amplitude branches. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

theorem action_null (D : ℕ) (dual : Bool) (t : ℝ) :
    action D dual t (0 : inputs p w K) = 0 := by sorry

theorem adjust_time (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (A : ℝ)
    (hw : width (Pair p w K) ≤ M)
    (u : Bits (timePrecision L A (a+1)+2)) (v : inputs p w K) (x : ℝ)
    (hx : v ≠ 0 → |x| ≤ 1 ∧ Retained.bits (timePrecision L A (a+1)) x = u)
    (z : Space M)
    (hz : ‖z - ReachPad hw (encodeWords (action D dual (value (timePrecision L A (a+1)) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad hw (encodeWords (action D dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Sparse Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count the t successive sweeps and keep the full state defect. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open Finset
variable {p k l m K κ M N r t : ℕ}

open PulseSlot.Visit (budget)
variable {o d q : ℕ} {Z : Circuit o}

theorem path (m K t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (n : ℕ → ℕ) (hm : t*K ≤ m) (hc : ∀ i < t, PulseSparseBridge.Counted.Compiled Z d q m K (A i) (n i)) :
    ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
      PulseSlot.Visit.budget Z d C (t*q) (∑ i ∈ range t, (2*(R i).length + n i)) ∧ Follows K t A R e C := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (finish rowWidth)
open HaarDynamics (PulseChoice)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

theorem finish_path {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Basis p m k l κ) ≤ M} {C : Circuit M}
    (hc : Follows K t A R e C) (hm : t*K ≤ m)
    (hC : PulseSlot.Visit.budget Z d₀ C q₀ b₁) :
    ∃ N, ∃ j : width (Words p k l) ≤ N, ∃ W : Circuit N,
      PulseSlot.Visit.budget Z d₀ W q₀ (2*boundary p m k l κ + b₁) ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l κ),
        ‖defect W j (raw v) (raw w)‖ ≤
          Real.sqrt (t+1)*accumulated A R v x t + ‖vacuum κ w - x t‖ := by sorry

theorem circuit (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (hV : PulseSlot.Visit.budget Z d₀ V q₀ b₂) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) C (t*(t*K*q₀)) (K*allPrice p K t T u τ b₁ b₂) ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l (2*u)),
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt (t+1) * (‖vacuum (2*u) v - x 0‖ + ∑ i ∈ range t,
            digitalError K f g U V P dual (y i) (s i)
              (words (wordGate p k l (y i)) (x i)) (words (wordGate p k l (y i)) (x (i+1)))) +
            ‖vacuum (2*u) w - x t‖ := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

universe ι

theorem assemble (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (hV : PulseSlot.Visit.budget Z d₀ V q₀ b₂) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) (hu : 0 < u) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) C (t*(t*K*q₀)) (K*allPrice p K t T u τ b₁ b₂) ∧
      ∀ {I : Type ι} {d : ℕ} (v w : I → Fin d → DataState p k l)
        (x z : ℕ → I → Fin d → W k l (2^p) 1)
        (a b : ℝ) (α δ γ β : ℕ → ℝ),
        CoherentBound (fun i q => vacuum (2*u) (v i q) - sample P k l p false (x 0 i q)) a →
        CoherentBound (fun i q => vacuum (2*u) (w i q) - sample P k l p false (x t i q)) b →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x j i q)) (α j)) →
        (∀ j < t, CoherentBound (fun i q => comparison p K f g U V dual (y j) (s j)
          (x j i q) (z j i q)) (δ j)) →
        (∀ j < t, CoherentBound (fun i q => wave (2*u) p k l (y j) (z j i q) -
          wave (2*u) p k l (y j) (x (j+1) i q)) (γ j)) →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x (j+1) i q)) (β j)) →
        CoherentBound (fun i q => defect C e (raw (v i q)) (raw (w i q)))
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

theorem trace (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (hu : u = clockDepth a A L c)
    (hT : T = L^(degree c)) (hh : t ≤ cap L c)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (ht : ∀ i < t, |time i| ≤ duration L c)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (hV : PulseSlot.Visit.budget Z d₀ V q₀ b₂) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) Q (t*(t*K*q₀)) (K*allPrice p K t T u τ b₁ b₂) ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x w : I → States k l (2^p) 1)
        (δ : ℕ → ℝ) (η : ℝ),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
        HasSum (fun i => ‖x i‖^2) 1 → HasSum (fun i => ‖w i‖^2) 1 →
        (∀ j < t, ReferenceError p K L c f g U V dual y time s dist x j (δ j)) →
        CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false
          (atStep dual dist x y time t i z) -
          samplePrepared (2*u) k l (2^p) 1 false dual dist (w i) z) η →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

theorem once (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (hV : PulseSlot.Visit.budget Z d₀ V q₀ b₂) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      PulseSlot.Visit.budget Z (d₀+1) Q (t*(t*K*q₀)) (K*allPrice p K t T u τ b₁ b₂) ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
variable {o d₀ q₀ b₁ b₂ : ℕ} {Z : Model.Circuit o}
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

def finiteTrajectory (Z : Circuit o) (d₀ q₀ : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (k l : ℕ) (A C : ℝ) (price : ℕ) (dual : Bool) (y : ℝ) : Prop :=
  ∃ J, ∃ e : pairBits k l (2^p) 1 ≤ J, ∃ Q : Circuit J, PulseSlot.Visit.budget Z d₀ Q q₀ price ∧
    ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
      CoherentBound (fun i z => defect Q e
        (seedPair dual dist (x i) z) (seedPair dual dist (Y (x i)) z)) (Real.exp (-A*L))

theorem finite_mono {hg : 2^p = Moments.groupCount K (bits L countPower D)}
    {hr : 1 = Moments.groupSize K (bits L countPower D)} {price bound : ℕ}
    {dual : Bool} {y : ℝ}
    (h : Counted.finiteTrajectory.{ι} Z d₀ q₀ hg hr k l A C price dual y) (hb : price ≤ bound) :
    Counted.finiteTrajectory.{ι} Z d₀ q₀ hg hr k l A C bound dual y := by sorry

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (hD₁ : 1 ≤ D) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hsub : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hU : PulseSlot.Visit.budget Z d₀ U q₀ b₁) (hV : PulseSlot.Visit.budget Z d₀ V q₀ b₂) (s : ℕ → BitVec (τ+2))
    (href : ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    Counted.finiteTrajectory.{ι} Z (d₀+1) (repetitions L (A+1) a*(t*(t*K*q₀))) hg hr k l A C
      (repetitions L (A+1) a * (K*allPrice p K t T u τ b₁ b₂)) dual y := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse evolution uses the emitted samples for every registered pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Sparse
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

open PaddedPhysical (countPower smallPower repetitions schedule_budget)
open DigitalPulse SmallCycleControl
open PulseSparseSample (finiteTrajectory finite_trajectory gatePolynomial callPolynomial
  weightPolynomial alphabetPolynomial)
variable {a σ P : ℝ}

variable {o : ℕ} {Z : Circuit o}

def slots (K L : ℕ) (a A : ℝ) :=
  let t := OriginalAlphabet.PulseAddress.total L
  repetitions L (A+1) a * (t*(t*K*repeats L (degree countPower)))

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : budget Z 1 W₀ (repeats L (degree countPower))
      ⌈PulseSlot.entry K 1 (capacity 1 L countPower) (repeats L (degree countPower)) u 0⌉₊)
    (ha₀ : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution u (sample j)
         (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.Counted.finiteTrajectory.{ι} Z 2 (slots K L a A) hg hr k l A C (sparsePrice K L a A 0) dual y := by sorry

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Sub
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse price includes the whole program and the reference trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Sparse
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

variable {o : ℕ} {Z : Circuit o}

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : solved Z 1 L a A)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.Counted.finiteTrajectory.{ι} Z 2 (slots K L a A) hg hr k l A C (sparsePrice K L a A 0) dual y := by sorry

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparation and exact clearing of the retained design seed without a dense grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (withSeed designCoefficient size_eq dataSize)
open OriginalAlphabet.VacuumGrid (blank prepend_zero data data_room decode decode_length
  walkPrice seedSize target clear)
open Control (flat pack_right)
open GridFlagAux (pack_turn)
open ShuffleLift (slot_ket)

variable {o q₀ d₀ : ℕ} {Z : Circuit o}

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (dual : Bool) (y : ℝ)
    (hf : Counted.finiteTrajectory.{0} Z d₀ q₀ hg hr k l A (designCoefficient a) m dual y) :
    let e := size_eq hg hr
    ∃ J, ∃ h : dataSize k l (bits L countPower D) ≤ J, ∃ V : Circuit J,
      PulseSlot.Visit.budget Z d₀ V q₀ (2*walkPrice k l L D a + m) ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V h (data k l e x) (data k l e (target k l (2^p) 1 dual y x))‖ ≤
          Real.exp (-A*L) := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Counted
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient size_eq dataSize bill parityCost restricted width_le
  pulseFlow interaction sequence_cost contraction_program bill_exponent error_sum
  inside pad pad_setZero pad_norm exact_evolution)
open OriginalAlphabet.VacuumGrid (walkPrice data target sequence_circuit adjust original_room
  unpadCircuit unpad_length unpad_norm)
variable {j price : ℕ} {x y : ℝ}

open PulseSlot.Visit (earlier)
variable {o q₀ d₀ : ℕ} {Z : Circuit o}

theorem restricted_circuit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hd : 1 ≤ D) (hj : 1 ≤ j) (h : j ≤ 2^p*1) (dual : Bool)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      Counted.finiteTrajectory.{0} Z d₀ q₀ hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
      PulseSlot.Visit.budget Z d₀ V (earlier L A a dual*q₀) (specificPrice k l L D price a A) ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (2^p*1:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by sorry

theorem specific (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(2^p*1:ℕ)/D) t →
      Counted.finiteTrajectory.{0} Z d₀ q₀ hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
    PulseSlot.Visit.marked Z d₀ (earlier L A a dual*q₀) k l j D dual x (specificPrice k l L D price a A) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Full Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

theorem sparse_physical (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : solved T 1 L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      budget T 3 V (calls K L D A C dual).length (K*X.eval L) ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One circuit simultaneously witnesses the norm estimate and the
counted decomposition. The same tensor device is used in every slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open WithBank
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

variable {o : ℕ} {T : Circuit o}

def controls (K L D : ℕ) := if 2^bits L countPower D ≤ K then 2 else 3

def ordinaryBound (K L : ℕ) (A C : ℝ) :=
  K*(gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)).eval L

def installed (T : Circuit o) (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) : Prop :=
  let p := timePrecision L A C
  let b := interactionBlock K L D
  let m := allowance K L D A C
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
    Retained.correct.{ι} k l j D L A C dual hw V ∧
    budget T (controls K L D) V (calls K L D A C dual).length (ordinaryBound K L A C) ∧
    (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L ∧
    m*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L)

theorem install (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : solved T (interactionGroup K L D) L (growth C) (A+1+1+1+1+1))
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hsup : Supplies L D A C (growth C) dual bank) :
    installed.{ι} T K k l j L D A C dual := by sorry

theorem controls_factor (K L D : ℕ) : 22^(controls K L D) = factor K L D := by sorry

theorem bill_installed (hl : 240 ≤ L) {dual : Bool} (hT : (T.length:ℝ) ≤ P)
    (h : installed.{ι} T K k l j L D A C dual) :
    billed.{ι} K k l j L D A C dual ⌈P⌉₊ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose one actual implementation before selecting the lengths, the
retained time, the pulse direction or the input state. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open WithBank
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

theorem installed_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ fourierPrice b L B σ z E ∧
        solved T (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) ∧
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        installed.{ι} T K k l j L D A C dual := by sorry

theorem concrete_device (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ fourierPrice b L B σ z E ∧
        solved T (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) ∧
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        installed.{ι} T K k l j L D A C dual := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit System
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single selected tensor circuit occurs at the exact multiplicity
of the uniform visit list. Costs, time samples, and the error bound use
the same parameters in both group regimes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
universe ι
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

theorem counted_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := print T C dual Q x
           allSizes T C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (T+1+1+1+1+1) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               installed.{ι} U K k l j L D T C dual := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The section 6 transcript for a fixed embedded tensor device.
Both orientations are witnessed by the very sublists that realise
the section 7 error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model QueryPhysical
variable {o n b d k u : ℕ} {T : Circuit o} {U : Circuit n}

/-- Installed devices, including their allowed placements and their adjoints. -/
def parts (T : Circuit o) (b d : ℕ) : Library :=
  fun _ w V => w = b ∧ (Block T V d ∨ Block (dagger T) V d)

theorem parts_priced {R : ℕ} (h : 22^d*T.length ≤ b^2*R) :
    Priced (parts T b d) R := by sorry

theorem parts_paid {lib : Library} (hp : ∀ {M} {C : Circuit M}, Block T C d → lib M b C)
    (h : Tiles T d U k u) : Billed lib U u (List.replicate k b) := by sorry

theorem both_paid (b : ℕ) (h : Tiles T d U k u) :
    Billed (parts T b d) U u (List.replicate k b) ∧
    Billed (parts T b d) (dagger U) u (List.replicate k b) := by sorry

theorem parts_weight (k b : ℕ) : squares (List.replicate k b) = k*b^2 := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Aux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charges for the entire variable mask register include controlled
letter gates, two sorting passes and the actual marked calls. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse DigitalPulse.Edge DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

def ordinary (K p w b q d : ℕ) (y : PulseChoice) :=
  2*walshCost K p y + price K p w b (2*d) (ticks d) 0 +
    2^p*⌈rowCharge K (2^w) b q d 0⌉₊

theorem price_calls (K p w b κ τ n : ℕ) :
    price K p w b κ τ n = price K p w b κ τ 0 + 2^p*n := by sorry

theorem aux_charge (K p w b q d : ℕ) (y : PulseChoice) {a : ℕ}
    {T : Circuit (N+1)} {P : Circuit H}
    (hp : P.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d)) :
    2*walshCost K p y +
      price K p w b (2*d) (ticks d) (device K b a q P T).length ≤
        ordinary K p w b q d y + (2^p*q)*T.length := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical word and its iterates are chosen before the active masks. -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (budget)
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe ι
variable {p w : ℕ}
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

def word (T : Circuit o) (a₀ q : ℕ) (hg : (2^p) = Moments.groupCount K (bits L c D))
    (hr : (2^w) = Moments.groupSize K (bits L c D))
    (a A C : ℝ) (h price : ℕ)
    (dual d : Bool) (seq : ℕ → PulseChoice) (t : ℕ → ℝ) : Prop :=
  let κ := 2*clockDepth a (quality A a c) L c
  ∃ M, ∃ e : Width K p w κ ≤ M, ∃ V : Circuit M, budget T a₀ V (h*q) (h*price) ∧
    ∀ {k l : ℕ} (c₁ : Frame p w K k) (c₂ : Frame p w K l) {I : Type ι} (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w)),
      (letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ (2^p)*(2^w)*(2^w) → l ≤ (2^p)*(2^w)*(2^w) → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen (2^w) (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) t j
      let X := fun j i z => initial κ d (framed c₁ c₂ (v j i z))
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z)) (Real.exp (-A*L))

def path (Z : Circuit o) (a₀ q : ℕ) (hg : (2^p) = Moments.groupCount K (bits L countPower D))
    (hr : (2^w) = Moments.groupSize K (bits L countPower D))
    (a A C : ℝ) (price : ℕ) (dual d : Bool) (y : ℝ) : Prop :=
  let κ := wordBits a ((A+1)+1) L
  ∃ M, ∃ e : Width K p w κ ≤ M, ∃ V : Circuit M,
    budget Z a₀ V q (L^(countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower) * price) ∧
    ∀ {k l : ℕ} (c₁ : Frame p w K k) (c₂ : Frame p w K l) {I : Type ι} (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w)),
      (letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      k ≤ (2^p)*(2^w)*(2^w) → l ≤ (2^p)*(2^w)*(2^w) → (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l ((2^p)*(2^w)) dual) ((2^p)*(2^w):ℕ) y
      CoherentBound (fun i z => defect V e
        (seeded c₁ c₂ κ d dual dist (x i) z)
        (seeded c₁ c₂ κ d dual dist (Y (x i)) z)) (Real.exp (-A*L))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the common gate list after replacing each marked row. -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (budget)
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe ι
variable {p w : ℕ}
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

variable {M b τ : ℕ} {R : Circuit M} {U : Circuit N}
theorem step_price (K p w L c κ τ u : ℕ) :
    perStep K p w L c κ τ u = perStep K p w L c κ τ 0 + 2^p * u := by sorry

theorem in_word (hR : budget T a₀ R q b) (h : DigitalPulse.Edge.Guard.Trace R U (n*(2^p*1)))
    (hp : (U.length:ℝ) ≤ n*(perStep K p w L c κ τ R.length:ℝ)) :
    budget T a₀ U (n*(2^p*q)) (n*perStep K p w L c κ τ b) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Free
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the ordinary gates in one whole masked pass by K times a fixed
polynomial. The literal calls are counted separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

theorem free_charge (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L)
    (hB : bits L c D ≤ L^2) (hK : Nat.clog 2 K ≤ L^2) (ht : 2*τ ≤ L^2) :
    let p := bits L c D - Moments.groupBits K (bits L c D)
    let w := Moments.groupBits K (bits L c D)
    let b := HaarTail.capacity (2^w) L c
    let n := ⌈PulseSlot.entry K (2^w) b (DigitalPulse.repeats L (degree c)) τ 0⌉₊
    perStep K p w L c (2*τ) τ n ≤ 22*(K*gateAllowance (denseScale c L)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cleaning the grid and the design for any admitted pair of occupied
subsets, with a joint reference, one circuit, and two separately charged
passes through the physical prelude. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (place flat)
open GridFlagAux (turn)
variable {N L d : ℕ} {ε δ : ℝ}
variable {I : Type*}

open PaddedPhysical (SetZero smallPower)
variable {p w K s a₀ q price : ℕ} {Z : Circuit s} {a A : ℝ}
universe ι

def blockCost (K g r L d price : ℕ) (a A : ℝ) :=
  2*designPrice K L d a + (2*prepPrice (oscillatorDepth L a A) g r +
    L^(countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower)*price)

def cleanBlock (Z : Circuit s) (a₀ q K p w price : ℕ)
    (dual : Bool) (y ε : ℝ) : Prop :=
  ∃ M, ∃ h : width (Pair p w K) ≤ M, ∃ V : Circuit M, Visit.budget Z a₀ V q price ∧
    ∀ {k l} (c : Frame p w K k) (f : Frame p w K l) {I : Type ι}
      (x : I → States k l (2^p) (2^w)), k ≤ (2^p)*(2^w)*(2^w) →
      l ≤ (2^p)*(2^w)*(2^w) → (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := target k l (2^p) (2^w) dual y
      let t := fun i => ‖defect V h (padData c f (x i)) (padData c f (Y (x i)))‖^2
      Summable t ∧ √(∑' i, t i) ≤ ε

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower d))
    (hr : 2^w = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hD : (d:ℝ) ≤ Real.exp (a*L))
    (dual : Bool) (y : ℝ)
    (hf : Variable.path.{ι} Z a₀ q hg hr a (A+1) (designCoefficient a) price dual false y) :
    cleanBlock.{ι} Z a₀ q K p w (blockCost K (2^p) (2^w) L d price a A)
      dual y (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end
