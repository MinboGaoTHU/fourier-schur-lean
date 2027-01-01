import FourierSchur.PulseGeneration.Trace
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.PulseCircuits.Masks
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseCircuits.UseDigits
import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.VisitSparseCompile
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.PulseCircuits.VariableSites
import FourierSchur.AlphabetCircuits.ClockFan

-- Pulse Slot Variable Scan
section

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
    Certified.{ι} R₀ q y (T Finset.univ.toList) D g (2*B+g*P) := by
  have go (as : List (Fin g)) : Certified.{ι} R₀ q f (T as) D as.length (as.length*P) := by
    refine ⟨M,e,chain U as,chain_cost U as hc,chained tr as,?_⟩
    intro I d x ε hx
    let v := fun (l : List (Fin g)) (i : I) (z : Fin d) => ReachPad e (f (T l (x i z)))
    have H (l : List (Fin g)) (a : Fin g) : CircuitBound (U a) (v l) (v (a::l)) ε := by
      change CoherentBound (fun i z => defect (U a) e (f (T l (x i z)))
        (f (T (a::l) (x i z)))) ε
      simp only [CoherentBound,h]
      exact hx a l
    have eq : v [] = fun i z => ReachPad e (f (x i z)) := by
      funext i z
      simp only [v,he]
    have hs := chain_error U as v H
    rw [eq] at hs
    exact hs
  have hs := go Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_fin] at hs
  exact hs.conjugate pre

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Track
section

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
    Trace R₀ (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t) q₀ := by
  unfold put callOn PulseRoutePlace.placed
  apply Trace.permute
  unfold beside
  exact Trace.atWires _ (Trace.atWires _ hv)

def advance (b : ℕ) (op : Pulse (2^p) (2^w)) (u : ℝ)
    (L : List (Word p)) (x : Bundle p w K) : Bundle p w K :=
  { x with state := groupProduct (guardedBlock x.k x.l op b u) L x.state }

theorem advance_empty (b : ℕ) (op : Pulse (2^p) (2^w)) (u : ℝ)
    (x : Bundle p w K) : advance b op u [] x = x := rfl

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
      (charge hr hb h U hg dual y sample u) (2^p) (totalCost K p w b κ τ V.length) := by
  intro op
  let T := advance (K:=K) b op u
  let G := charge hr hb h U hg dual y sample u
  let C := put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) e V
  have hc (j : Word p) : (C j).length ≤ V.length :=
    le_of_eq (put_length (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j)
  have tr := put_trace (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V tv
  cases hy : y.1 with
  | false =>
    refine scan_calls.{u} (preLeft b κ τ hg dual y sample) T G (Nat.le_add_right _ _) C hc
      ?_ (advance_empty b op u) tr _ (beforeLeft K b κ τ hg dual y sample)
    intro j L x
    let z := groupProduct (guardedBlock x.k x.l op b u) L x.state
    have hs := playLeft x.c x.d x.c.le x.d.le hr hb h U e V hf hg dual y hy sample u j z
    dsimp only [stageLeft] at hs
    dsimp only [T,G,C,preLeft,advance,charge,groupProduct,LinearIsometryEquiv.trans_apply]
    exact hs
  | true =>
    refine scan_calls.{u} (preRight b κ τ hg dual y sample) T G (Nat.le_add_right _ _) C hc
      ?_ (advance_empty b op u) tr _ (beforeRight K b κ τ hg dual y sample)
    intro j L x
    let z := groupProduct (guardedBlock x.k x.l op b u) L x.state
    have hs := playRight x.c x.d x.c.le x.d.le hr hb h U e V hf hg dual y hy sample u j z
    dsimp only [stageRight] at hs
    dsimp only [T,G,C,preRight,advance,charge,groupProduct,LinearIsometryEquiv.trans_apply]
    exact hs

def price (K p w b κ τ n : ℕ) :=
  totalCost K p w b κ τ (fullPrice K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b κ τ + n)

theorem dense (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N)
    (U : Circuit N) (tv : Trace R₀ U q₀) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    Certified.{u} R₀ q₀ (source κ hg dual y) (advance b op u Finset.univ.toList)
      (charge hr hb h U hg dual y sample u) (2^p) (price K p w b κ τ U.length) := by
  obtain ⟨M,e,V,hV,tr,hf⟩ := row_compile K (2^p) hr hb h U tv
  exact (scan.{u} hr hb h U e V hf tr hg dual y sample u).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2^p) hV) _)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Widths
section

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
    width (Pair p w K) = 2*(K*(p+w+2)) := by
  unfold Pair
  rw [width_product,initial_width]
  ring

theorem width_before (K p w κ τ : ℕ) : width (Before K p w κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2*(K*(p+w+2)) := by
  rw [← pair_width_mask]
  rfl

theorem width_after (K p w b κ τ : ℕ) : width (After K p w b κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2^p*width (Signals (2^w) κ τ) +
      (2*(K*(p+w+2))+outputWidth (p+1) w K (2^p) (b^2)) := by
  have hw (I J X : Type) [Encoding I] [Encoding J] [Encoding X] :
      width (I × (I × J) × X) = width (I × I) + width (J × X) := by
    simp only [width_product]
    omega
  change width (Header τ) + gridBits (2^p) (2^w) κ + width (Word p → Signals (2^w) κ τ) +
    width (Initial p w K × (Initial p w K × Meta (p+1) w K (2^p)) ×
      (Word p → Cell K w (2^p) b)) = _
  rw [hw,width_function,Fintype.card_fin,← pair_width_mask,← output_width]

theorem source_tape (K p w κ : ℕ) : width (Tape p w κ × Pair p w K) =
    gridBits (2^p) (2^w) κ + 2*(K*(p+w+2)) := by
  rw [width_product,pair_width_mask]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Prefix
section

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
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (((2^p:ℕ):ℝ)*Real.exp (-(A*L))) := by
  obtain ⟨M,e,V,hV,tv,H⟩ := dense.{u} (p:=p) (w:=w) hrb hb hw U tu (chosen_count hg) dual y sample s
  refine ⟨M,e,V,hV,tv,?_⟩
  intro k l c₁ c₂ hs A C ha I h dist x seq t hd hh hk' hl' hx ht op v f R
  rw [← neg_mul]
  have hx' := H (fun i z => framed c₁ c₂ (v i z)) (Real.exp (-A*L))
  dsimp only [framed,advance,charge] at hx'
  dsimp only [f,R,framed,groupedPulse,op]
  apply hx'
  intro j as
  exact ha (k:=k) (l:=l) (h:=h) dual dist x seq t hd hh hk' hl' hx ht y j sample s as c₁.le c₂.le hs

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Loading
section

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

theorem address_mass (p w N : ℕ) : PulseRoute.mass (p+1) w N ≤ 2*PulseRoute.mass p w N := by
  unfold PulseRoute.mass
  rw [← mul_assoc 2, mul_left_comm 2 N]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold span; omega))

theorem load_bound (hb : 0 < b) (he : K+2^p*b^2 ≤ N) (w κ τ : ℕ) :
    loadCost (Pair p w K) K p w b κ τ ≤ 4*sorting p w N κ τ := by
  have hP := price_bound (p+1) w K (by positivity : 0 < 2^p) (by positivity) he
  have hN : 0 < N := (show 0 < K+2^p*b^2 by positivity).trans_le he
  have hK : K ≤ N := by omega
  have hm := mass_base p w hN
  have hA := address_mass p w N
  have hp := mass_bound (c:=1) (p:=p) (w:=w) (t:=p+w+2) hN hK (by unfold span; omega)
  have hi := mass_bound (c:=4) (p:=p) (w:=w) (t:=3*(p+w+1)+2) hN hK (by unfold span; omega)
  have hj := mass_bound (c:=6) (p:=p) (w:=w) (t:=3*(p+1+w+1)+2+(p+1)*2)
    hN hK (by unfold span; omega)
  have hh := mass_bound (c:=3) (p:=p) (w:=w) (t:=3*(p+w+1)) hN hK (by unfold span; omega)
  unfold loadCost arrangeCost outCost inCost preCost postCost sorting
  rw [source_tape,width_before,width_after,letter_width,letter_width]
  unfold PulseRoute.price inputWidth at hP
  omega

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Reference
section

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
      (Summable f ∧ √(∑' i, f i) ≤ Real.exp (-(A*L))) := by
  have he := (common_precision (k:=k) (l:=l) (h:=h) hg hr dual dist x seq time
      hL ha hD hh hk hk' hx ht d q.2.2.1 hA).1
  unfold Changes at hB
  simp only [adjoint_error,hB,framed]
  exact ⟨he,he⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Transition
section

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
      (4*Real.exp (-(A*L)) + ((2^p:ℕ):ℝ)*Real.exp (-(A*L))) := by
  intro κ op v Q X
  let f := embedding c₁ c₂ κ dual (seq h)
  let a := fun i z => f (v h i z)
  let y := fun i z => f (groupedPulse k l (op (seq h)) (HaarTail.capacity (2^w) L c) (t h) (v h i z))
  let w' := fun i z => f (v (h+1) i z)
  have hh' : h ≤ cap L c := (Nat.le_succ _).trans hh
  have ht' : ∀ i < h, |t i| ≤ duration L c := fun i hi => ht i (Nat.lt_succ_of_lt hi)
  have hz := (step_reference c₁ c₂ (h:=h) hg hr dual dist x seq t hL ha hD
      hh' hk hk' hx ht' (seq h) d hA B hB).1
  have h₀ : CircuitBound B (X h) a (Real.exp (-(A*L))) := by
    exact hz
  have hr' := (step_reference c₁ c₂ (h:=h+1) hg hr dual dist x seq t hL ha hD
      hh hk hk' hx ht (seq h) d hA B hB).2
  have h₁ : CircuitBound (dagger B) w' (X (h+1)) (Real.exp (-(A*L))) := hr'
  have h₂ := guard_transition c₁ c₂ (h:=h) κ hg hr dual dist x seq t
    hL ha hl hD hC hd hh' hk hk' hx ht' he
  have h₃ := wrap_bound hw B V (X h) a y w' (X (h+1)) h₀ hV h₂ h₁
  exact ⟨h₃.1,h₃.2.trans_eq (by ring)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Parity
section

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
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by
  obtain ⟨M,hw,V,hV,hv⟩ := hb
  by_cases hi : i = 0
  · refine ⟨M,hw,V,hV.mono (Nat.le_add_left ..),?_⟩
    intro x hx
    rw [pulse_actual,if_pos hi]
    exact hv x hx.1 hx.2
  obtain ⟨C,hC,hc⟩ := parity_circuit k l e h hj
  refine ⟨M,hw,surround hw C V,?_,?_⟩
  · exact wrapped hw hC hV
  intro x hx
  have hh := hv (parity k l (g*r) (inside h) x) (parity_zero h x hx.1)
    ((ContinuousLinearMap.norm_map_of_mem_unitary (parity_unitary _ _ _ _) x).trans hx.2)
  rw [surround_norm (le_refl _) hw,ReachPad_self,ReachPad_self,pulse_actual,if_neg hi]
  simp only [VacuumGrid.data,hc,parity_squared]
  exact hh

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
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ :=
  Visit.serial (E:=States k l g r) (pulseFlow k l h) (fun x => SetZero x ∧ ‖x‖ = 1) (data k l e)
    (fun i t x hx => ⟨pulse_zero h i t x hx.1, ((pulseFlow k l h).norm i t x).trans hx.2⟩)
    p (fun z hz => Visit.pulse_call (k:=k) (l:=l) e hj h z.1 z.2 (hb z hz))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Joint Parity
section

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
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by
  obtain ⟨M,hw,V,hV,hv⟩ := hb
  by_cases hi : i = 0
  · refine ⟨M,hw,V,hV.mono (Nat.le_add_left ..),?_⟩
    intro x hx
    rw [pulse_actual,if_pos hi]
    exact hv x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  obtain ⟨C,hC,hc⟩ := parity_circuit k l e h hj
  refine ⟨M,hw,surround hw C V,?_,?_⟩
  · exact wrapped hw hC hV
  intro x hx
  have hh := hv (parity k l (g*r) (inside h) x) (parity_zero h x hx.1)
    ((ContinuousLinearMap.norm_map_of_mem_unitary (parity_unitary _ _ _ _) x).trans hx.2.1) hx.2.2.1 hx.2.2.2
  rw [surround_norm (le_refl _) hw,ReachPad_self,ReachPad_self,pulse_actual,if_neg hi]
  simp only [VacuumGrid.data,hc,parity_squared]
  exact hh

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
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ :=
  Visit.serial (E:=States k l g r) (pulseFlow k l h) (fun x => SetZero x ∧ ‖x‖ = 1 ∧ k ≤ g*r*r ∧ l ≤ g*r*r) (data k l e)
    (fun i t x hx => ⟨pulse_zero h i t x hx.1, ((pulseFlow k l h).norm i t x).trans hx.2.1,hx.2.2⟩)
    p (fun z hz => Joint.pulse_call (k:=k) (l:=l) e hj h z.1 z.2 (hb z hz))

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Reorder
section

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
      PulseCompact.join key (blankData κ J dual dist v) := by
  simp only [PulseCompact.join,TensorCall.controlled,one_smul,map_sum]
  apply sum_congr rfl
  intro z _
  change PulseRoutePlace.transport _ (slot (flat _ _) (zeros _) (slot (flat _ _) _ _)) =
    slot _ _ (withSeed (ket (zeros _)) _)
  rw [ordered_state,prepend_zero]
  rfl

variable {p w K s a₀ q B b : ℕ} {Z : Circuit s}

theorem combine_cost {C : Circuit (n+b)} (h : κ+n ≤ N) (hC : C.length ≤ d)
    {U : Circuit N} (hU : Visit.budget Z a₀ U q B) :
    Visit.budget Z a₀ (VacuumGrid.combine (Equiv.refl (Fin n)) b h C U) q (2*d+B) := by
  unfold VacuumGrid.combine orderCircuit
  exact Visit.wrapped _ hC ((hU.embedded _).rename _)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Path
section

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
          ∑ z, ‖defect U h (blankData κ J dual dist x z) (blankData κ J dual dist y z)‖^2 := by
  intro dist
  obtain ⟨C,hC,hp⟩ := prelude K e hL a dual
  let idW := Equiv.refl (Fin (width (Pair p w K)))
  let S := seedSize L d a
  refine ⟨S+N,(Nat.le_add_right _ S).trans (seedRoom idW S h),VacuumGrid.combine idW S h C U,
    combine_cost h hC hU,?_⟩
  intro k l c f x y J
  let b := gridBits (2^p) (2^w) κ
  have ht (v : States k l (2^p) (2^w)) :
      PulseRoutePlace.transport (order idW S b) (clean _ b (Model.run C (clean _ S (J v)))) =
      PulseCompact.join (Hot.key e hL a) (blankData κ J dual dist v) := by
    unfold J S
    rw [hp]
    exact join_identity κ (padData c f) dual dist (Hot.key e hL a) v
  rw [combine_norm]
  dsimp only
  rw [ht x,ht y,PulseCompact.join_error _ (Hot.key_injective e hL a)]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Word
section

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
    budget T a₀ (repetition V n) (n*q) (n*price) := by
  induction n with
  | zero =>
    rw [repetition,Nat.zero_mul,Nat.zero_mul]
    exact ⟨0,le_rfl,.plain []⟩
  | succ n ih =>
    rw [repetition,Nat.succ_mul,Nat.succ_mul]
    exact ih.join hV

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
    Visit.path.{w} T a₀ (repetitions L (A+1) a * (OriginalAlphabet.PulseAddress.total L*q)) hg hr k l a A C price dual d y := by
  letI : NeZero g := ⟨by rw [hg,Moments.groupCount]; positivity⟩
  letI : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  let n := repetitions L (A+1) a
  let u := PaddedTime.scale y n
  let κ := wordBits a ((A+1)+1) L
  let m := (schedule L dual y).length
  have hgr : g*r = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hu : |u| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have ht : ∀ i < m, |traceTimes L dual y u i| ≤ duration L countPower :=
    fun i _ => traceTimes_bound hL hu dual y i
  obtain ⟨M,e,V,hV,hv⟩ := hf (schedule_budget hL dual y).1 ht
  refine ⟨M,e,repetition V n,?_,?_⟩
  · rw [← OriginalAlphabet.PulseAddress.count L dual y]
    have hb := repeat_count hV n
    rw [← mul_assoc n m price] at hb
    exact hb.mono (Nat.mul_le_mul_right price (schedule_count hL (A+1) a dual y))
  intro I dist x hd hk hk' hx hn Y
  let op := chosen r (chosen_count hg) dual
  have h₁ (w : I → States k l g r) (hw : ∀ i, SetZero (w i)) (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect V e
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z))
        (2*Real.exp (-((A+1)+1)*L)) := by
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (w i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
    have h₀ := hv dist w hd hk hk' hn'
    have h₂ := orbit_reference (k:=k) (l:=l) (A:=(A+1)+1) κ d hg hr dual dist w hw hn' hL ha hl
      hD hC hd hk hk' y u hu
    rw [two_mul (Real.exp (-((A+1)+1)*L))]
    exact defect_trans (I:=I) (n:=dist.n) V e
      (fun i z => samplePrepared κ k l g r d dual dist (w i) z)
      (fun i z => initialGrid κ k l g r d (v i z))
      (fun i z => samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z)
      h₀ h₂
  have h₂ := seeded_repeat (k:=k) (l:=l) (g:=g) (r:=r) κ d dual dist V e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hs)⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Block
section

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
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by
  intro e
  let B := quality (A+1+1+1) a countPower
  let κ := 2*oscillatorDepth L a A
  let D := library.sampler e hL a
  let _ : NeZero (g*r) := chosen_nonzero hg hr
  have hb : 0 < B := quality_pos (by linarith) ha
  obtain ⟨M,h,V,hV,he⟩ := hf
  obtain ⟨C,hC,_,hc⟩ := endpoints (I:=Unit) (k:=k) (l:=l) hg hr hL ha hb hD
  let U := surround h C V
  refine ⟨seedSize L d a+M,data_room e a h,VacuumGrid.decode e a dual h U,?_,?_⟩
  · exact decoded e a dual h (wrapped h hC hV)
  intro x hx hxn
  let X : Unit → States k l g r := fun _ => x
  let Y : Unit → States k l g r := fun _ => target k l g r dual y x
  have hX : HasSum (fun i => ‖X i‖^2) 1 := by simp [X,hxn]
  have hY : HasSum (fun i => ‖Y i‖^2) 1 := by
    have hy : ∀ i, ‖Y i‖ = 1 := fun _ => (target_norm dual y x).trans hxn
    simp only [hy,one_pow]
    simp
  have h₁ := (hc dual D X hX).1
  have h₂ := he D X (library.sampler_good e hL a) hk hk' (fun _ => hx) hX
  have h₃ := (hc dual D Y hY).1
  have hw := vacuum_steps (κ:=κ) (k:=k) (l:=l) dual D h C V X Y h₁ h₂ h₃
  have hn := (clear (κ:=κ) (k:=k) (l:=l) e hL a dual h U X Y hw).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn.trans (depth_error hL ha A)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Joint Block
section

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
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by
  intro e
  let B := quality (A+1+1+1) a countPower
  let κ := 2*oscillatorDepth L a A
  let D := library.sampler e hL a
  let _ : NeZero (g*r) := chosen_nonzero hg hr
  have hb : 0 < B := quality_pos (by linarith) ha
  obtain ⟨M,h,V,hV,he⟩ := hf
  obtain ⟨C,hC,_,hc⟩ := endpoints (I:=Unit) (k:=k) (l:=l) hg hr hL ha hb hD
  let U := surround h C V
  refine ⟨seedSize L d a+M,data_room e a h,VacuumGrid.decode e a dual h U,?_,?_⟩
  · exact decoded e a dual h (wrapped h hC hV)
  intro x hx hxn hk hk'
  let X : Unit → States k l g r := fun _ => x
  let Y : Unit → States k l g r := fun _ => target k l g r dual y x
  have hX : HasSum (fun i => ‖X i‖^2) 1 := by simp [X,hxn]
  have hY : HasSum (fun i => ‖Y i‖^2) 1 := by
    have hy : ∀ i, ‖Y i‖ = 1 := fun _ => (target_norm dual y x).trans hxn
    simp only [hy,one_pow]
    simp
  have h₁ := (hc dual D X hX).1
  have h₂ := he D X (library.sampler_good e hL a) hk hk' (fun _ => hx) hX
  have h₃ := (hc dual D Y hY).1
  have hw := vacuum_steps (κ:=κ) (k:=k) (l:=l) dual D h C V X Y h₁ h₂ h₃
  have hn := (clear (κ:=κ) (k:=k) (l:=l) e hL a dual h U X Y hw).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn.trans (depth_error hL ha A)

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Trajectory
section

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
        (h*(4*Real.exp (-(A*L)) + ((2^p:ℕ):ℝ)*Real.exp (-(A*L)))) := by
  intro κ
  choose W e V H using fun s : ℕ =>
    table_prefix.{u} hg hr (capacity_room (2^w) hL c) (capacity_two hL c) hw U tu dual (seq s) (sample s) (t s)
  have hκ : 0 < κ := by
    have := (clock_bounds hL ha hA).1
    unfold κ
    omega
  choose B hB hb using fun i : ℕ => prepare_step K p w hκ dual (seq i) d
  let Q := fun s => wrap (e s) (B s) (V s)
  let n := Width K p w κ
  refine ⟨trackWidth n h W,track_base n h W,timeCircuit n h Q,?_,?_,?_⟩
  · apply time_price
    intro s _
    exact Nat.cast_le.mpr (show (Q s).length ≤ perStep K p w L c κ τ U.length by
      rw [show Q s = wrap (e s) (B s) (V s) from rfl,wrap_length]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (hB s)) (H s).1)
  · exact Visit.track Q _ (fun j _ => DigitalPulse.Edge.Guard.both_sides _ (H j).2.1)
  intro k l c₁ c₂ I dist x hd hk' hl' hx op v X
  refine time_error Q (fun j _ => e j) X ?_
  intro j hj
  have hj' := Nat.le_of_lt hj
  have hf := (H j).2.2 c₁ c₂ (hc j hj) hU
    (h:=j) dist x seq t hd (hj'.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj))
  exact transition c₁ c₂ (h:=j) hg hr dual dist x seq t hL ha haL hD hC hd
    (Nat.le_trans hj hh) hk' hl' hx (fun i hi => ht i (Nat.lt_of_lt_of_le hi hj)) hA he d (B j) (hb j) (V j) (e j) hf

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Seed
section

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
    ‖initialGrid κ k l g r d x - initialGrid κ k l g r d v‖ := by
  intro L
  rw [← map_sub,LinearIsometry.norm_map]
  symm
  rw [initialGrid,initialGrid,← map_sub,LinearIsometry.norm_map]

set_option maxHeartbeats 450000 in
theorem layout_distance (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (d : Bool)
    (x v : HaarPulse.Pulse.W k l (2^p) (2^w)) :
    ‖initial κ d (framed c₁ c₂ x) - initial κ d (framed c₁ c₂ v)‖ =
    ‖initialGrid κ k l (2^p) (2^w) d x - initialGrid κ k l (2^p) (2^w) d v‖ := by
  dsimp only [initial,framed]
  exact data_distance (k:=k) (l:=l) (g:=2^p) (r:=2^w) κ d (padData c₁ c₂) x v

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
      (m*ε) := by
  exact iterate (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual (seeded c₁ c₂ κ d dual dist)
    U hw y m hm x hx hn he

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Joint
section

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
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : Used L A a dual y t) :=
    Joint.finite_block (k:=k) (l:=l) (A:=A+1+1) hg hr hL ha (by linarith) hD dual t (hf t ht)
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y (direct _ _ _ _)
    refine ⟨M,hw,V,?_,?_⟩
    · rw [earlier, if_neg (by decide), one_mul]
      exact hV.mono (block_le_price hL)
    intro x hx hn hk hk'
    exact (hv x hx hn hk hk').trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · let p := sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    obtain ⟨hp,_⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := Joint.sequence_circuit (k:=k) (l:=l) e hj h p
      (fun z hz => hb z.2 (of_member hz))
    refine ⟨M,hw,V,?_,?_⟩
    · have heq : p.length = earlier L A a true := PulseAddress.Outer.length_eq L (A+1) (a+1) y
      rw [← heq]
      exact hV.mono (Nat.mul_le_mul_right _ hp)
    intro x hx hn hk hk'
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) p 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn,hk,hk'⟩) hprog).trans (error_sum hL he hp))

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
          Real.exp (-A*L) := by
  intro e hw f
  have hs : 0 < g*r := hd.trans hw
  obtain ⟨M,hp,V,hV,hv⟩ := Joint.finite_restricted (k:=k) (l:=l)
    hg hr hL ha hA hd hD he hj (h.trans hw) dual (PaddedTime.rescale hx (g*r) d) hf
  refine ⟨M,hp,V,hV,?_⟩
  intro v hn
  have limits := lengths v (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  have hc := (chosen_regime hL ha hD hg hr).2.2
  have hu := hv (pad k l (inside (h.trans hw)) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
    (hc k j h hk limits.1) (hc l j h hl limits.2)
  rw [exact_evolution _ hw hs] at hu
  exact hu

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
      (restrictedPrice k l g r L d price a A) (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let hi := h.trans (width_le hg hr)
  obtain ⟨M,hw,V,hV,hv⟩ := Joint.finite_original hk hl
    hg hr hL ha hA hd hD he hj h dual hx hf
  refine ⟨M,original_room e hi hw,unpadCircuit e hi hw V,Visit.unpad e hi hw hV,?_⟩
  intro v hn
  rw [unpad_norm]
  exact hv v hn

end FourierSchur.PulseSlot.Visit.Joint

end
end

-- Pulse Slot Variable Pass Cost
section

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
    switchPrice K p w κ ≤ 22*(K*basisAllowance R) := by
  have h := basis_bound (le_refl K) (le_refl K) hp hκ hg
  unfold switchPrice
  rw [mul_assoc 22 K]
  unfold basisCharge at h
  rw [max_self] at h
  omega

theorem routing_bound (hK : 1 ≤ K) (hb : 0 < b)
    (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : K+2^p*b^2 ≤ K*R) (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    price K p w b κ τ 0 ≤ 4*(K*(2*sortingAllowance R + R*(100000*shiftAllowance R))) := by
  have h₁ : 2^p*b^2 ≤ K*R := (Nat.le_add_left _ _).trans hN
  have h₂ := (Nat.mul_le_mul_left (2^p) (Nat.pow_le_pow_left hr 2)).trans h₁
  have hs := router_bound hK hR hp hκ hτ hN hn h₂
  have hu := (load_bound hb (le_refl (K+2^p*b^2)) w κ τ).trans (Nat.mul_le_mul_left 4 hs)
  have hm := packed_row (le_refl K) hb hr hR hw hκ hτ hn
  have hj : 2^p*rowPrice K K p w b κ τ ≤ K*(R*(100000*shiftAllowance R)) := by
    refine (Nat.mul_le_mul_left _ hm).trans ?_
    rw [← mul_assoc (2^p) (b^2),← mul_assoc K R]
    exact Nat.mul_le_mul_right _ h₁
  change 2*loadCost (Pair p w K) K p w b κ τ + 2^p*(rowPrice K K p w b κ τ+0) ≤ _
  rw [add_zero,mul_add K (2*_) _,mul_left_comm K 2]
  omega

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Select
section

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
    ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T r L a A := by
  obtain ⟨N,hx,hy,T,hT,h⟩ := hs (capacity_two (r:=r) hL countPower)
  exact ⟨N,T,hT,fun _ => ⟨hx,fun i => (h i).1⟩⟩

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
        (Real.exp (-(rowAccuracy a A)*L)) := by
  intro b q t
  have hL := H.1
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨N,hw,U,hcost,hu⟩ := Visit.used_tensor (τ:=t) K g
    (capacity_room r hL countPower) (capacity_two (r:=r) hL countPower)
    (NeZero.pos r) (repeats_pos h₁ (degree countPower)) (rowAccuracy_pos ha hA)
    (callFactor_two ha) h₁ H.2.2.2.1 (capacity_exp hg hr hL ha hD)
    (repeats_le h₁ (callFactor_le ha)) (hs _)
  exact ⟨N,hw,U,hcost,hu⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Playback
section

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
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 0 0 0) dual grid y := by
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  have hL := H.1
  let A' := quality ((A+1)+1) a countPower
  have hp : 0 < A' := quality_pos (by linarith) ha
  have hex : Real.exp (A'+4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  obtain ⟨N,hw,U,hu,hwork⟩ := Visit.pick_tensor hg hr ha hA H hD hs
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room r H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr hL ha H.2.1 hD hC hp H.2.2.1 hw hwork
  refine Visit.finite_trajectory.{ι} (q:=g*repeats L (degree countPower)) hg hr hL ha H.2.1 hD hC hD₁ dual grid y hy H.2.2.2.2 ?_
  intro h t hh ht
  let p := traceLabels L dual y
  obtain ⟨M,e,V,hV,tV,hv⟩ := Play.dense_track.{ι} hg hr hk hl hL ha H.2.1 hD hC hp hex hw U (.call (T:=U))
    hprog dual grid p t hh ht sample hsample
  refine ⟨M,e,V,?_,?_⟩
  · unfold pulseLimit
    dsimp only
    rw [substitute_price]
    exact in_word hg hu tV hV
  intro I dist z hd hk' hl' hx op v X
  have Hx := hv dist z hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh ((A+1)+1))⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Collect
section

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
      (fun x => ket (code (save x))) (saveCost p w K) := by
  have h := From.self (fun x : Pair p w K => x)
  have hp := (pre p w K).fst
  have hf := ((h.fst.trans (hp.restrict (fun x : Pair p w K => x.1))).pair
    (h.snd.trans (hp.restrict (fun x : Pair p w K => x.2)))).pair h
  have hb := (From.self (save (p:=p) (w:=w) (K:=K))).snd
  exact Reach.of_from (hf.weaken (show _ ≤ preCost p w K+preCost p w K+0 by omega)) hb

theorem save_all (p w K : ℕ) :
    Reach (collect (p:=p) (w:=w) (K:=K)) tagWords (saveCost p w K) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := save_basis p w K
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro v
  simp only [collect,tagWords,PulseCompact.join,TensorCall.controlled,one_smul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let c₁ : Frame p w K (occupied i.1.1).card := .sites i.1.1 i.1.2
  let c₂ : Frame p w K (occupied i.2.1).card := .sites i.2.1 i.2.2
  have hh : wordPart i (v i) = registerPair c₁ c₂ (v i) := rfl
  simp only [hh,registerPair,map_sum,map_smul,ShuffleLift.slot_ket]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have he : save (paired c₁ c₂ u) = ((label i.1,label i.2),paired c₁ c₂ u) :=
    Prod.ext (Prod.ext (marked i.1 u.1) (marked i.2 u.2)) rfl
  have h := H (paired c₁ c₂ u)
  dsimp only at h
  rw [he,GridFlagAux.code_pack (label i.1,label i.2) (paired c₁ c₂ u)] at h
  rw [GridFlagAux.pack_turn]
  exact congrArg (fun y => (v i).val u • y) h

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Tape
section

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
      k l j D dual x (originalPrice K k l g r L D A C 0 0 0 0 0) (Real.exp (-A*L)) := by
  obtain ⟨hT',he⟩ := max_le_iff.mp ht
  have hready := (alphabet_ready hT').2
  have hD := hj.trans hj'
  let W := pulseLimit K k l g r L countPower D (growth C) (A+1+1+1+1+1) 0 0 0 0 0
  refine Joint.dense_marked (price:=W) hk hl
    hg hr hready.1 (le_max_right C _) hA hD (growth_bound hd) he hj hj' dual hx ?_
  intro t ht
  obtain ⟨hu,u,_,_,htime⟩ := hf t ht
  rw [← size_eq hg hr] at hu
  exact Visit.dense_from_tensor.{0} hg hr (le_max_right C _) (by linarith : 0 < A+1+1+1)
          hready (growth_bound hd) hD hs (coefficient_lower _) hk hl dual false t hu (f u) htime

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Sums
section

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
        ∑ i, ‖defect V h (wordPart i (x i)) (wordPart i (y i))‖^2 := by
  let n := width (Pair p w K)
  let E := turn (flat n M)
  obtain ⟨N,e,U,hU,he⟩ := PulseSparsePlace.Counted.exact_conjugate
    (save_all p w K) (Control.place E V) (Nat.add_le_add_left h n) (hv.embedded E)
  refine ⟨N,e,U,hU,?_⟩
  intro x y
  rw [he]
  exact join_error marks (marks_inj p w K) (fun i => wordPart i (x i))
    (fun i => wordPart i (y i)) V h

theorem collect_square (x : AllWords p w K) :
    ‖collect x‖^2 = ∑ i, ‖x i‖^2 := by
  obtain ⟨N,e,f,_,_,C,_,hc⟩ := save_all p w K
  have he := congrArg (fun y => ‖y‖^2) (hc x)
  simp only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,tagWords,
    join_mass _ (marks_inj p w K)] at he
  exact he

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
    designPrice K L D a ≤ 22*walkPrice K K L D a := by
  unfold designPrice walkPrice
  rw [mul_add 22, mul_left_comm (K+K) 22]
  omega

theorem label_bound (h : p+w ≤ R) :
    saveCost p w K ≤ K*(5000*(R+2)) := by
  unfold saveCost preCost
  rw [width_product (Pair p w K),pair_width_mask,letter_width,letter_width]
  refine le_trans (b:=K*(5000*(p+w+2))) ?_
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 2)))
  ring_nf
  omega

theorem aggregate {x y z j b m t : ℕ}
    (h₁ : j ≤ 22*(K*x)) (h₂ : b ≤ K*y) (h₃ : t ≤ 22*(K*z)) :
    2*j+(2*b+m*t) ≤ 22*(K*(2*x+(2*y+m*z))) := by
  have hb : b ≤ 22*(K*y) := by omega
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 h₁) (Nat.add_le_add (Nat.mul_le_mul_left 2 hb)
    (Nat.mul_le_mul_left m h₃))).trans_eq ?_
  ring

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Dense Full
section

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
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by
  intro p b m
  obtain ⟨hc,ho⟩ := max_le_iff.mp (max_le_iff.mp ht).1
  have hL := (alphabet_ready (max_le_iff.mp ho).1).2.1
  obtain ⟨M,hw,V,hV,hv,_⟩ := Visit.physical.{ι} hj' (hj.trans hj') hL dual hD hc
    (fun i => Visit.original_from_tensor hg hr (by linarith : 0 < A+1+1) ho hD hs hk hl hj hj' dual
      (Retained.weight_bound _ i) (hbank.row (size_eq hg hr) i))
  have hcost := retained_cost hg hr hd hk hl hA ht (hj.trans hj') hD hK 0 0 0 0 0
  have hz : unitBound b L (A+1+1) C 0 0 0 0 0 = 0 := by
    unfold unitBound
    dsimp only
    rw [substitute_price]
    simp
  have hp := hcost.1
  rw [hz,Nat.mul_zero,Nat.add_zero] at hp
  refine ⟨M,hw,V,hv,?_,hcost.2⟩
  rw [calls,size,width,if_pos hd,← hg]
  exact hV.mono hp

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Domain
section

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

theorem allowed (x : inputs p w K) : withinCapacity (wordsAt x) := by
  intro i
  refine ⟨(x.val i).property,?_⟩
  intro h
  by_contra hn
  exact h (congrArg Subtype.val (x.property i hn))

def encodeWords (x : inputs p w K) := collect (wordsAt x)

theorem encodeWords_norm (x : inputs p w K) : ‖encodeWords x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖collect (wordsAt x)‖^2 = ‖x.val‖^2
  rw [collect_square]
  exact (PiLp.norm_sq_eq_of_L2 _ x.val).symm

def action (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => Padded.move _ _ (2^p*2^w) D dual t (x.val i)),by
    intro i hi
    change Padded.move _ _ _ D dual t (x.val i) = 0
    rw [x.property i hi]
    apply Subtype.ext
    simp [Padded.move]⟩

theorem action_words (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) :
    wordsAt (action D dual t x) =
      moved dual (t*((2^p*2^w:ℕ):ℝ)/D) (wordsAt x) := rfl

theorem action_zero (D : ℕ) (dual : Bool) (x : inputs p w K) :
    action D dual 0 x = x := by
  apply Subtype.ext
  apply PiLp.ext
  exact fun i => Padded.move_zero dual (x.val i)

theorem action_add (D : ℕ) (dual : Bool) (s t : ℝ) (x : inputs p w K) :
    action D dual (s+t) x = action D dual s (action D dual t x) := by
  apply Subtype.ext
  apply PiLp.ext
  exact fun i => Padded.move_add dual s t (x.val i)

theorem action_norm (D : ℕ) (dual : Bool) (t : ℝ) (x : inputs p w K) :
    ‖action D dual t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(action D dual t x).val‖^2 = ‖x.val‖^2
  refine (PiLp.norm_sq_eq_of_L2 _ (action D dual t x).val).trans (Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 _ x.val).symm)
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun u : ℝ => u^2) (Padded.move_norm dual t (x.val i)))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Round
section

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
    ‖encodeWords x - encodeWords y‖ = ‖x-y‖ := by
  rw [← encodeWords_norm (x-y)]
  unfold encodeWords collect
  rw [← Finset.sum_sub_distrib]
  refine congrArg (fun z => ‖z‖) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← map_sub]
  rfl

theorem move_distance {s : ℕ} (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : Padded.sector k l s) :
    ‖Padded.move k l s D dual (digitalTime L A (a+1) z) v -
      Padded.move k l s D dual z v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  have h := Padded.move_precision hd hL e hs dual A hz v
  rw [Padded.signal,Padded.signal,← map_sub,LinearIsometryEquiv.norm_map] at h
  exact h

theorem precision (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : inputs p w K) :
    ‖encodeWords (action D dual (digitalTime L A (a+1) z) v) -
      encodeWords (action D dual z v)‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  rw [encoded_sub]
  let x := action D dual (digitalTime L A (a+1) z) v - action D dual z v
  change ‖x.val‖ ≤ ‖v.val‖ * _
  have h := (DigitalPulse.Edge.compare_reference
    (D:=fun i => ‖x.val i‖) (v:=fun i => ‖v.val i‖)
    (Real.exp_pos _).le (hasSum_fintype _).summable (fun i =>
      ⟨norm_nonneg _,move_distance hd hL e hs dual A hz (v.val i)⟩)).2
  simp only [tsum_fintype] at h
  have he (u : inputs p w K) : √(∑ i, ‖u.val i‖^2) = ‖u.val‖ :=
    (congrArg Real.sqrt (PiLp.norm_sq_eq_of_L2 _ u.val).symm).trans (Real.sqrt_sq (norm_nonneg _))
  rwa [he x,he v] at h

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Adjust
section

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
    action D dual t (0 : inputs p w K) = 0 :=
  norm_eq_zero.mp ((action_norm D dual t 0).trans norm_zero)

theorem adjust_time (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (A : ℝ)
    (hw : width (Pair p w K) ≤ M)
    (u : Bits (timePrecision L A (a+1)+2)) (v : inputs p w K) (x : ℝ)
    (hx : v ≠ 0 → |x| ≤ 1 ∧ Retained.bits (timePrecision L A (a+1)) x = u)
    (z : Space M)
    (hz : ‖z - ReachPad hw (encodeWords (action D dual (value (timePrecision L A (a+1)) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad hw (encodeWords (action D dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  by_cases hv : v = 0
  · simp only [hv,action_null,show ‖(0 : inputs p w K)‖ = 0 from norm_zero,zero_mul] at hz ⊢
    exact hz
  obtain ⟨h₁,h₂⟩ := hx hv
  have ht := precision hd hL e hs dual A h₁ v
  rw [← h₂,Retained.bits_exact _ h₁] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hw (encodeWords (action D dual (digitalTime L A (a+1) x) v))) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map]
  refine (add_le_add hz ht).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Retained.rounding_charge hL A) (norm_nonneg v)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Visit Sparse Path
section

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
      PulseSlot.Visit.budget Z d C (t*q) (∑ i ∈ range t, (2*(R i).length + n i)) ∧ Follows K t A R e C := by
  induction t with
  | zero => exact ⟨_,_,[],by rw [zero_mul,range_zero,sum_empty];exact ⟨0,le_rfl,.plain []⟩,follows_base m K A R⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨N,e,C,hn,hi⟩ := ih ((Nat.le_add_right _ _).trans hm)
      (fun i h => hc i (Nat.lt_succ_of_lt h))
    obtain ⟨ha,hb,M,f,D,hd,he⟩ := hc t (Nat.lt_succ_self _)
    let B := basisGate m κ (R t)
    let Q := rotated f B D
    have hW := OriginalAlphabet.VacuumGrid.serial_bound C Q e f
    refine ⟨_,e.trans (le_max_left N M),
      PulseGrid.extendCircuit (le_max_left N M) C ++ PulseGrid.extendCircuit (le_max_right N M) Q,?_,?_⟩
    · have hQ := PulseSparseRotate.Counted.conjugate f B hd
      unfold B at hQ
      rw [basisGate_length] at hQ
      rw [sum_range_succ,Nat.succ_mul]
      exact (PulseSlot.Visit.extend hn _).join (PulseSlot.Visit.extend hQ _)
    intro v x
    obtain ⟨ht,hX⟩ := hi v x
    have hs : accumulated A R v x (t+1) = accumulated A R v x t +
        gap (A t) (words (R t) (x t)) (words (R t) (x (t+1))) := by
      rw [accumulated,accumulated,sum_range_succ,add_assoc]
    rw [Nat.succ_mul,hs,Nat.cast_succ]
    have hq := word_charge he ha hb hm (R t) (x t) (x (t+1))
    obtain ⟨ht',hX'⟩ := budget_step (by positivity : 0 ≤ (t+1:ℝ)) (norm_nonneg _)
      (Real.sqrt_nonneg _) ht hX hq
    exact ⟨ht',(pow_le_pow_left₀ (norm_nonneg _) (hW _ _ _) 2).trans hX'⟩

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Boundary
section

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
          Real.sqrt (t+1)*accumulated A R v x t + ‖vacuum κ w - x t‖ := by
  obtain ⟨N,j,W,hw,he⟩ := PulseSparsePlace.Counted.finish (vacuum_setup p m k l κ) e C hC
  refine ⟨N,j,W,hw,fun v w x => ?_⟩
  rw [he _ _ _ _ (initial_matches m κ v) (initial_matches m κ w)]
  exact hc.error hm v w x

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
            ‖vacuum (2*u) w - x t‖ := by
  obtain ⟨J,e,C,hc,he⟩ := Counted.path (t*K) K t _ (fun i => wordGate p k l (y i)) _ le_rfl
    (fun i _ => PulseSparseRotate.Counted.stages hs hK ht hk hl hT f g U V hU hV hp dual (y i) (s i))
  obtain ⟨N',j,W,hw,he'⟩ := Counted.finish_path he le_rfl hc
  refine ⟨N',j,W,hw.mono ?_,fun v w x => ?_⟩
  · have h₁ : (∑ i ∈ range t, (2*(wordGate p k l (y i)).length + K*perStep p K t T u τ b₁ b₂)) ≤ t*(K*stepPrice p K t T u τ b₁ b₂) := by
      have h₂ := Finset.sum_le_sum (s:=range t) (fun i _ =>
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wordGate_price hk hl p (y i)))
          (K*perStep p K t T u τ b₁ b₂))
      refine h₂.trans_eq ?_
      rw [sum_const,card_range,smul_eq_mul]
      unfold stepPrice
      ring
    refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (boundary_bound hK hk hl _ _ _)) h₁).trans_eq ?_
    unfold allPrice
    ring
  · simpa only [accumulated,stage_gap,digitalError] using he' v w x

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Schedule
section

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
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by
  by_cases ht : 0 < t
  · obtain ⟨J,e,C,hc,he⟩ := Counted.circuit hs hK ht hk hl hT f g U V hU hV hp dual y s
    refine ⟨J,e,C,hc,?_⟩
    intro I d v w x z a b α δ γ β ha hb hα hδ hγ hβ
    let costs := fun j i q => drift p k l (2*u) (y j) (x j i q) +
      comparison p K f g U V dual (y j) (s j) (x j i q) (z j i q) +
      ‖wave (2*u) p k l (y j) (z j i q) - wave (2*u) p k l (y j) (x (j+1) i q)‖ +
      drift p k l (2*u) (y j) (x (j+1) i q)
    have hcost := sum_charges t costs (fun j => α j + δ j + γ j + β j)
      (fun j hj => coherent_add (coherent_add (coherent_add (hα j hj) (hδ j hj))
        (as_norm (hγ j hj))) (hβ j hj))
    refine dominate (coherent_add (scale (coherent_add (as_norm ha) hcost)
      (Real.sqrt_nonneg (↑t + 1))) (as_norm hb)) ?_
    intro i q
    refine (he (v i q) (w i q) (fun j => sample P k l p false (x j i q))).trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.sqrt_nonneg _)) le_rfl
    exact sum_le_sum fun j _ => local_error (by omega) K f g U V P dual (y j) (s j)
      (x j i q) (z j i q) (x (j+1) i q)
  · have hz : t = 0 := by omega
    subst t
    refine ⟨_,le_rfl,[],by rw [zero_mul]; exact ⟨0,Nat.zero_le _,.plain []⟩,?_⟩
    intro I d v w x z a b α δ γ β ha hb _ _ _ _
    simp only [Nat.cast_zero,zero_add,Real.sqrt_one,range_zero,sum_empty,add_zero,one_mul]
    refine dominate (coherent_add (as_norm ha) (as_norm hb)) fun i q => ?_
    rw [empty_defect (2*u),Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [norm_sub_rev (vacuum (2*u) (w i q)) (sample P k l p false (x 0 i q))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Trace
section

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
          (raw (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by
  subst u
  have hc := (clock_bounds hL ha hA).1
  obtain ⟨P,hp⟩ := gaussian hc
  have ht' : 0 < T := by rw [hT]; exact pow_pos (by omega) _
  obtain ⟨J,e,Q,hq,hv⟩ := Counted.assemble.{ι} hs hK hk hl ht' f g U V hU hV hp dual y s (by omega)
  refine ⟨J,e,Q,hq,?_⟩
  intro I dist x w δ η hd hx hw hδ hη
  let ε := Real.exp (-(A*L))
  let v := atStep dual dist x y time
  let z := fun j i b => grouped p k l L c dual (y j) (time j) (v j i b)
  have hs' := prep_clock hL ha hA hD hg hr
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have dr (j : ℕ) (hj : j ≤ t) (q : PulseChoice) :=
    prefix_drift (h:=j) hg hr dual dist x y time hL ha hD (hj.trans hh) hk' hl' hx
      (fun i hi => ht i (hi.trans_le hj)) q hA
  have hc' := hv (fun i b => rotatedData dual dist (x i) b)
    (fun i b => rotatedData dual dist (w i) b) v z ε (ε+η)
    (fun _ => ε) δ (fun _ => 2*ε) (fun _ => ε)
    (start_error hp dual dist x y time hx hs')
    (end_error hp dual dist w y time hw hs' (v t) hη)
    (fun j hj => dr j hj.le (y j)) hδ
    (fun j hj => prefix_guard (h:=j) (2*clockDepth a A L c) hg hr dual dist x y time hL ha hD
      (hj.le.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj)) hlg hC hd he)
    (fun j hj => dr (j+1) hj (y j))
  have e' (j : ℕ) : ε + δ j + 2*ε + ε = 4*ε + δ j := by ring
  simp only [e'] at hc'
  exact hc'

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Full
section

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
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by
  subst t
  let t := (PaddedPhysical.schedule L dual y).length
  have hh : t ≤ cap L countPower := (schedule_budget hL dual y).1
  obtain ⟨J,e,Q,hq,hv⟩ := Counted.trace.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (quality_pos hA ha) he hu hT hh dual (traceLabels L dual y) (traceTimes L dual y σ)
    (fun i _ => traceTimes_bound hL hσ dual y i) f g U V hU hV s
  refine ⟨J,e,Q,hq,?_⟩
  intro I dist x hd hx hn hδ
  let w := fun i => orbit dual y (x i) (σ^4)
  have hw : HasSum (fun i => ‖w i‖^2) 1 := by simpa only [w,orbit_norm] using hn
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have hη := orbit_reference (k:=k) (l:=l) (A:=A) (2*u) false hg hr dual dist x hx hn
    hL ha hlg hD hC hd hk' hl' y σ hσ
  let δ := fun _ : ℕ => (2:ℝ)^p * Real.exp (-(quality A a countPower*L))
  have h₁ := hv dist x w δ (Real.exp (-A*L)) hd hn hw hδ hη
  exact ⟨h₁.1,h₁.2.trans (budget hg hr hL ha hD hA he hh (fun _ _ => le_rfl))⟩

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Trajectory
section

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
    Counted.finiteTrajectory.{ι} Z d₀ q₀ hg hr k l A C bound dual y := by
  obtain ⟨J,e,Q,hq,hv⟩ := h
  exact ⟨J,e,Q,hq.mono hb,hv⟩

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
      (repetitions L (A+1) a * (K*allPrice p K t T u τ b₁ b₂)) dual y := by
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hσ : |σ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  obtain ⟨J,e,Q,hq,hv⟩ := Counted.once.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (show 0 < (A+1)+1 by linarith) he hu hT dual y ht σ hσ f g U V hU hV s
  refine ⟨J,e,repetition Q n,?_,?_⟩
  · exact PulseSlot.Visit.repeat_count hq n
  intro I dist x hd hx hn Y
  have h₁ (w : I → States k l (2^p) 1) (hw : ∀ i, SetZero (w i))
      (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect Q e (seedPair dual dist (w i) z)
        (seedPair dual dist (orbit dual y (w i) (σ^4)) z)) (2*Real.exp (-((A+1)+1)*L)) := by
    simp only [seedPair_eq]
    exact hv dist w hd hw hn' (href dist w hd hn')
  have h₂ := repeat_word (p:=p) (k:=k) (l:=l) dual dist Q e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hsub)⟩

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Rows
section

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
    PulseSparseSample.Counted.finiteTrajectory.{ι} Z 2 (slots K L a A) hg hr k l A C (sparsePrice K L a A 0) dual y := by
  let t := (PaddedPhysical.schedule L dual y).length
  let T := L^degree countPower
  let b := capacity 1 L countPower
  have hL := H.1
  have hh : t ≤ HaarFinalParam.cap L countPower := (schedule_budget hL dual y).1
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  let ρ := PaddedTime.scale y (repetitions L (A+1) a)
  have hρ : |ρ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ :=
    ((PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))).2 y hy).1
  let time := traceTimes L dual y ρ
  have ht : ∀ j, |time j| ≤ duration L countPower := traceTimes_bound hL hρ dual y
  have he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  have h₁ := capacity_room 1 hL countPower
  have h₂ := capacity_two (r:=1) hL countPower
  obtain ⟨M,f,U,hU,hf,hf'⟩ := Sparse.sparse_port k t h₁ h₂ hw W₀ hc
  obtain ⟨N,g,V,hV,hg',hg''⟩ := Sparse.sparse_port l t h₁ h₂ hw W₀ hc
  have hcost := (PulseSparseSample.charge (T:=T) (u:=u) (P:=0)
    hs hk hl hg hr ha hA H hD hK' hh rfl hu rfl le_rfl le_rfl).1
  unfold slots
  dsimp only
  rw [← OriginalAlphabet.PulseAddress.count L dual y]
  refine PulseSparseSample.Counted.finite_mono (PulseSparseSample.Counted.finite_trajectory.{ι} (T:=T) (t:=t) (τ:=u)
    hs hK hk hl hg hr hL ha hD H.2.1 hC hA he hu rfl dual y rfl hD₁ hy H.2.2.2.2
    f g U V hU hV (fun j => clockWord u (sample j)) ?_) hcost
  intro I dist x hd hx j hj
  exact Playback.sparse_reference (k:=k) (l:=l) (m:=t*K) (b:=b) (κ:=2*u) (τ:=u) (p:=p) (h:=j)
    (Nat.mul_pos (Nat.zero_lt_of_lt hj) hK) hk hl hg hr h₁ h₂ hw W₀ ha₀ f g U V hf hf' hg' hg''
    dual dist x (traceLabels L dual y) time hd (hj.le.trans hh) (by omega) (by omega)
    hx (fun i _ => ht i) (sample j) (hsample j hj)

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Sub
section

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
    PulseSparseSample.Counted.finiteTrajectory.{ι} Z 2 (slots K L a A) hg hr k l A C (sparsePrice K L a A 0) dual y := by
  obtain ⟨N,hw,U,hu,hwork⟩ := Visit.pick_tensor hg hr ha hA H hD ht
  have hp : 0 < quality ((A+1)+1) a countPower := quality_pos (by linarith) ha
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr H.1 ha H.2.1 hD hC hp H.2.2.1 hw hwork
  exact Sparse.sparse_rows.{ι} hs hK hk hl hg hr ha hA H hD hK' hC hD₁ rfl hw U hu
    hprog dual y hy sample hsample

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Close
section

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
          Real.exp (-A*L) := by
  intro e
  let dist := OriginalAlphabet.RationalPair.library.sampler e hL a
  let _ : NeZero (2^p*1) := chosen_nonzero hg hr
  obtain ⟨J,h,Q,hq,he⟩ := hf
  have hw : gridBits (2^p) 1 0 + pairBits k l (2^p) 1 ≤ J :=
    show 0 + pairBits k l (2^p) 1 ≤ J by rw [zero_add]; exact h
  refine ⟨seedSize L D a+J,data_room e a hw,decode e a dual hw Q,?_,?_⟩
  · exact PulseSlot.Visit.decoded e a dual hw hq
  intro x hx hxn
  let X : Unit → States k l (2^p) 1 := fun _ => x
  let Y : Unit → States k l (2^p) 1 := fun _ => target k l (2^p) 1 dual y x
  have hX : HasSum (fun i => ‖X i‖^2) 1 := by simp [X,hxn]
  have h₁ := he dist X (OriginalAlphabet.RationalPair.library.sampler_good e hL a) (fun _ => hx) hX
  have h₂ : CoherentBound (fun i z => defect Q hw
      (blank 0 k l (2^p) 1 dual dist (X i) z)
      (blank 0 k l (2^p) 1 dual dist (Y i) z)) (Real.exp (-A*L)) := by
    simp only [blank_eq,defect,ReachPad_comp]
    exact h₁
  have hn := (clear (κ:=0) (k:=k) (l:=l) e hL a dual hw Q X Y h₂).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Original
section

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
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : Used L A a dual y t) :
      ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
        PulseSlot.Visit.budget Z d₀ V q₀ (2*walkPrice k l L D a + price) ∧
        ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
          ‖defect V hw (data k l e x)
            (data k l e (target k l (2^p) 1 dual t x))‖ ≤ Real.exp (-(A+1+1)*L) := by
    obtain ⟨M,hw,V,hV,hv⟩ := Counted.finite_block (k:=k) (l:=l) hg hr hL dual t (hf t ht)
    refine ⟨M,hw,V,hV,fun x hx hn => (hv x hx hn).trans ?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y (direct _ _ _ _)
    refine ⟨M,hw,V,?_,fun x hx hn => (hv x hx hn).trans ?_⟩
    · rw [earlier, if_neg (by decide), one_mul]
      exact hV.mono ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < L by omega) _)))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · let q := OriginalAlphabet.sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    obtain ⟨hp,_⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := PulseSlot.Visit.sequence_circuit (k:=k) (l:=l) e hj h q
      (fun z hz => hb z.2 (of_member hz))
    refine ⟨M,hw,V,?_,?_⟩
    · have heq : q.length = earlier L A a true :=
        OriginalAlphabet.PulseAddress.Outer.length_eq L (A+1) (a+1) y
      rw [← heq]
      exact hV.mono (Nat.mul_le_mul_right _ hp)
    intro x hx hn
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) q 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn⟩) hprog).trans (error_sum hL he hp))

theorem specific (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(2^p*1:ℕ)/D) t →
      Counted.finiteTrajectory.{0} Z d₀ q₀ hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
    PulseSlot.Visit.marked Z d₀ (earlier L A a dual*q₀) k l j D dual x (specificPrice k l L D price a A) (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let hw := width_le hg hr
  let hi := hj'.trans hw
  have hd := hj.trans hj'
  obtain ⟨M,h,V,hV,hv⟩ := Counted.restricted_circuit (k:=k) (l:=l) hg hr hL ha hD he
    hd hj hi dual (PaddedTime.rescale hx (2^p*1) D) hf
  refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
  · exact PulseSlot.Visit.unpad e hi h hV
  intro v hn
  rw [unpad_norm]
  have hu := hv (pad k l (inside hi) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
  rw [exact_evolution _ hw (hd.trans hw)] at hu
  exact hu

end FourierSchur.PulseSparseSample.Counted

end
end

-- Pulse Slot Visit Sparse Full Run
section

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
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by
  intro a p b m X Q
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  obtain ⟨hc,hR⟩ := max_le_iff.mp ht''
  obtain ⟨hT,he⟩ := max_le_iff.mp ht'
  have hL := (evolution_bounds _ _ _).mp hT
  have hr := (Moments.sparse_group_size hs.le).symm
  have hg := Moments.group_partition K (bits L countPower D)
  rw [← hr,mul_one] at hg
  let n := sparsePrice K L a (A+1+1+1+1+1) 0
  obtain ⟨M,hw,V,hV,hv,_⟩ := Visit.physical.{ι}
    (R:=T) (a:=2)
    (q:=earlier L (A+1+1) a dual * Sparse.slots K L a (A+1+1+1+1+1))
    (B:=PulseSparseSample.specificPrice k l L D n a (A+1+1)) hj' (hj.trans hj') hL.1 dual hD hc (by
      intro i
      refine PulseSparseSample.Counted.specific (price:=n) hg.symm hr hL.1 ha
        (growth_bound hD) he hj hj' dual (Retained.weight_bound _ i) ?_
      intro t ht
      obtain ⟨hy,u,_,_,hsample⟩ := hbank.row (size_eq hg.symm hr) i t ht
      rw [← size_eq hg.symm hr] at hy
      exact Sparse.sparse_from_tensor.{0} hs hK hk hl hg.symm hr ha
        (by linarith : 0 < A+1+1+1+1+1) hL (growth_bound hD) (growth_bound hK')
        (coefficient_lower a) (hj.trans hj') hu dual t hy (bank i.val u) hsample)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=0) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  refine ⟨M,hw,V,hv,?_,hcost.2⟩
  rw [calls,size,Visit.width,if_neg (not_le.mpr hs)]
  have hp := hcost.1
  rw [Nat.ceil_zero,Nat.mul_zero,Nat.add_zero] at hp
  exact hV.mono hp

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Actual
section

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
    installed.{ι} T K k l j L D A C dual := by
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  unfold installed
  intro p b m
  unfold m allowance controls
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · rw [if_pos h,if_pos h]
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := Visit.dense_physical.{ι}
      (r:=interactionGroup K L D) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual hsup
    refine ⟨M,hw,V,hv,hv₁.mono ?_,(raise_dense (X:=gatePoly A C) (X':=gatePoly A C)
      (z:=0) (v:=0) (Nat.zero_le _) hv₂ hv₃ hv₄).2⟩
    rw [ordinaryBound,Polynomial.eval_add]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [if_neg (not_le.mpr h),if_neg (not_le.mpr h)]
    have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    rw [hr] at hu
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := Visit.sparse_physical.{ι} hA hs h hK hD hK' hu hk hl hj hj' dual hsup
    unfold b interactionBlock
    rw [hr]
    refine ⟨M,hw,V,hv,hv₁.mono ?_,(raise_sparse (X:=gatePoly A C) (X':=gatePoly A C)
      (z:=0) (v:=0) (Nat.zero_le _) hv₂ hv₃ hv₄).2⟩
    rw [ordinaryBound,Polynomial.eval_add]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem controls_factor (K L D : ℕ) : 22^(controls K L D) = factor K L D := by
  unfold controls factor
  split <;> rfl

theorem bill_installed (hl : 240 ≤ L) {dual : Bool} (hT : (T.length:ℝ) ≤ P)
    (h : installed.{ι} T K k l j L D A C dual) :
    billed.{ι} K k l j L D A C dual ⌈P⌉₊ := by
  obtain ⟨M,e,V,hv,⟨u,hu,tu⟩,rest⟩ := h
  refine ⟨M,e,V,hv,?_,rest⟩
  have hp := total_price tu
  rw [controls_factor,← Nat.mul_assoc] at hp
  exact hp.trans (Nat.add_le_add hu (Nat.mul_le_mul (charged hl K D A C dual)
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _)))))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Device
section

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
        installed.{ι} T K k l j L D A C dual := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  refine ⟨B,E,hB,?_⟩
  intro L ht K D hk hD hK b z hz
  let r := interactionGroup K L D
  let _ : NeZero r := ⟨by unfold r interactionGroup Moments.groupSize; positivity⟩
  have h := H K (Moments.groupCount K (bits L countPower D)) r D L rfl rfl
    (interaction_ready ht) (growth_bound hD) z hz
  obtain ⟨o,T,hT,hts⟩ := choose_tensor h (interaction_ready ht).1
  refine ⟨o,T,hT,hts,?_⟩
  intro k l j h₁ h₂ hj hj' dual f hf
  exact install.{ι} hA ht hk hD hK hts h₁ h₂ hj hj' dual hf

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
        installed.{ι} T K k l j L D A C dual := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := installed_from_fourier.{ι} hσ hA C
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D hk hD hK b z
  have hL := (interaction_ready ht).1
  let _ : NeZero (interactionGroup K L D) :=
    ⟨by unfold interactionGroup Moments.groupSize; positivity⟩
  exact H L ht K D hk hD hK z
    (H' b L (capacity_two (r:=interactionGroup K L D) hL countPower) (by omega))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit System
section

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
               installed.{ι} U K k l j L D T C dual := by
  intro a B T
  have ht : A ≤ T := aim_le A a
  obtain ⟨Q,hu,hq⟩ := generated A C dual
  obtain ⟨F,G,s,E,hF,hG,H⟩ := Visit.concrete_device.{ι} hσ (hA.trans_le ht) C
  refine ⟨ht,Q,hu,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z V hl hx hd hD hK
  have hL := (interaction_ready hl).1
  obtain ⟨o,U,hU,hsol,hrun⟩ := H L hl K D hx hD hK
  obtain ⟨t,hc,hv,hs⟩ := hq x hL hd hx
  have hw (k l j : ℕ) (hk : k ≤ K) (hl' : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) :=
    hrun k l j hk hl' hj hj' dual _ hs
  obtain ⟨hp,hr⟩ := settle hL hx hv
    (bill_installed hL hU (hw 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd))
  exact ⟨o,U,hU,hsol,t,hc,hv,hs,hp,hr,hw⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Bill
section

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
    Priced (parts T b d) R := by
  intro m w V ht
  obtain ⟨rfl,hv⟩ := ht
  rcases hv with hv|hv
  · exact (block_price hv).trans h
  · have hp := block_price hv
    rw [dagger_cost] at hp
    exact hp.trans h

theorem parts_paid {lib : Library} (hp : ∀ {M} {C : Circuit M}, Block T C d → lib M b C)
    (h : Tiles T d U k u) : Billed lib U u (List.replicate k b) := by
  induction h with
  | plain W => exact .gates W
  | one h => exact .call (hp h)
  | append _ _ hi hj =>
    rw [List.replicate_add]
    exact .seq hi hj

theorem both_paid (b : ℕ) (h : Tiles T d U k u) :
    Billed (parts T b d) U u (List.replicate k b) ∧
    Billed (parts T b d) (dagger U) u (List.replicate k b) := by
  exact ⟨parts_paid (fun h => ⟨rfl,.inl h⟩) h,
    parts_paid (fun h => ⟨rfl,.inr h⟩) (tiles_dagger h)⟩

theorem parts_weight (k b : ℕ) : squares (List.replicate k b) = k*b^2 := by
  simp [squares]

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Variable Aux
section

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
    price K p w b κ τ n = price K p w b κ τ 0 + 2^p*n := by
  unfold price totalCost
  ring

theorem aux_charge (K p w b q d : ℕ) (y : PulseChoice) {a : ℕ}
    {T : Circuit (N+1)} {P : Circuit H}
    (hp : P.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d)) :
    2*walshCost K p y +
      price K p w b (2*d) (ticks d) (device K b a q P T).length ≤
        ordinary K p w b q d y + (2^p*q)*T.length := by
  have hu : ((device K b a q P ([] : Circuit (0+1))).length:ℝ) ≤
      rowCharge K (2^w) b q d 0 :=
    device_cost K b a q (C:=([] : Circuit 0)) (F:=([] : Circuit (0+1))) hp
      (by simp) (by simp)
  have hs := Nat.cast_le.mp (hu.trans (Nat.le_ceil _))
  rw [device_length,List.length_nil,mul_zero,add_zero] at hs
  rw [price_calls,← add_assoc,device_length]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2^p) (Nat.add_le_add_right hs _)) _).trans_eq
    (by unfold ordinary; ring)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Word
section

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
    perStep K p w L c κ τ u = perStep K p w L c κ τ 0 + 2^p * u := by
  unfold perStep
  rw [price_calls K p w _ κ τ u,add_assoc]

theorem in_word (hR : budget T a₀ R q b) (h : DigitalPulse.Edge.Guard.Trace R U (n*(2^p*1)))
    (hp : (U.length:ℝ) ≤ n*(perStep K p w L c κ τ R.length:ℝ)) :
    budget T a₀ U (n*(2^p*q)) (n*perStep K p w L c κ τ b) := by
  have H : U.length ≤ n * perStep K p w L c κ τ R.length := by exact_mod_cast hp
  rw [step_price,mul_add,← mul_assoc] at H
  rw [step_price,mul_add,← mul_assoc n (2^p) b,← mul_assoc n (2^p) q]
  rw [mul_one] at h
  exact Visit.replace hR h H

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Free
section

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
    perStep K p w L c (2*τ) τ n ≤ 22*(K*gateAllowance (denseScale c L)) := by
  dsimp only

  let R := denseScale c L
  let b := HaarTail.capacity r L c
  let w := Moments.groupBits K (bits L c D)
  let p := bits L c D-w
  have hw : w ≤ bits L c D := min_le_left _ _
  have hP : g = 2^p := hg
  have hW : r = 2^w := hr
  have h₀ : 1 ≤ K := (show 1 ≤ 2^bits L c D from Nat.one_le_pow _ _ (by decide)).trans hd
  have hR : 1 ≤ R := by unfold R denseScale; omega
  have hR' : L^2+1 ≤ R := by unfold R denseScale; omega
  have h₁ : 0 < g := by rw [hP]; positivity
  have h₂ : 0 < r := by rw [hW]; positivity
  have hb : 0 < b := by
    unfold b HaarTail.capacity
    have : 0 < L := by omega
    positivity
  have hrb : r ≤ b := (Nat.le_mul_of_pos_left r (by decide : 0 < 2)).trans
    (DigitalPulse.capacity_room r hL c)
  have hslots : K+g*b^2 ≤ K*PulseRoute.overhead 0 (L^degree c) := by
    simpa only [PulseRoute.overhead,show 4*(2+0:ℕ)=8 from rfl] using dense_slots hg hr hd
  have hn : PulseRoute.logSize (K+g*b^2) ≤ R := by
    refine (Nat.clog_mono_right _ (Nat.mul_le_mul_left 2 hslots)).trans
      ((PulseRoute.scale_bound K 0 (L^degree c)).trans ?_)
    unfold R denseScale PulseRoute.scale PulseRoute.overhead
    omega
  have hN : K+g*b^2 ≤ K*R := hslots.trans
    (Nat.mul_le_mul_left K (by unfold R denseScale PulseRoute.overhead; omega))
  have ht' : Nat.clog 2 (K+b^2+1) ≤ R := by
    have hb₂ := Nat.le_mul_of_pos_left (b^2) h₁
    unfold PulseRoute.logSize at hn
    exact (Nat.clog_mono_right _ (by omega)).trans hn
  have hv : g*b^2 ≤ K*R := by omega
  have he : g*⌈PulseSlot.entry K r b (DigitalPulse.repeats L (degree c)) τ 0⌉₊ ≤ K*(R*entryAllowance R) := by
    refine (Nat.mul_le_mul_left g (entry_free _ hb hrb ht' (by omega) hR)).trans ?_
    rw [← mul_assoc g,← mul_assoc K]
    exact Nat.mul_le_mul_right _ hv
  have h₃ : g*r^2 ≤ K*R := (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hrb 2)).trans hv
  rw [hP,hW] at h₃
  have hba := mask_basis (p:=p) (w:=w) (κ:=2*τ) (by unfold p; omega) (by omega) h₃
  rw [hP] at hn hN
  have hta := routing_bound (p:=p) (w:=w) (κ:=2*τ) (τ:=τ) h₀ hb (hW ▸ hrb)
    hR (by unfold p; omega) (by omega) (by omega) (by omega) hN hn
  rw [hP,hW] at he
  unfold b at hta he
  rw [hW] at hta he
  rw [perStep,price_calls,gateAllowance,mul_add K (_+_) _,mul_add K (2*basisAllowance _) _,
    mul_left_comm K 2]
  dsimp only [R,p,w] at hta he hba
  omega

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Clean
section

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
      dual y (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let B := quality (A+1+1+1) a countPower
  let κ := 2*oscillatorDepth L a A
  let D := library.sampler e hL a
  let _ : NeZero (2^p*2^w) := chosen_nonzero hg hr
  have hb : 0 < B := quality_pos (by linarith) ha
  obtain ⟨M,h,V,hV,he⟩ := hf
  obtain ⟨C,hC,_,hc⟩ := Variable.endpoints.{ι} (width (Pair p w K)) hg hr hL ha hb hD
  obtain ⟨m,hm,U,hU,hu⟩ := decoder (κ:=κ) (K:=K) e hL a dual h (Visit.wrapped h hC hV)
  refine ⟨m,hm,U,hU,?_⟩
  intro k l c f I X hk hl hx hX Y t
  have hY : HasSum (fun i => ‖Y (X i)‖^2) 1 := by
    simp only [Y,target_norm]
    exact hX
  have h₁ := (hc (padData c f) dual D X hX).1
  have h₂ := he c f D X (library.sampler_good e hL a) hk hl hx hX
  have h₃ := (hc (padData c f) dual D (fun i => Y (X i)) hY).1
  dsimp only [seeded,initial,framed] at h₂
  have hw := Variable.vacuum_steps (κ:=κ) (padData c f) dual D h C V X (fun i => Y (X i)) h₁ h₂ h₃
  simp only [t,hu]
  exact ⟨hw.1,hw.2.trans (depth_error hL ha A)⟩

end FourierSchur.PulseSlot.Variable

end
end
