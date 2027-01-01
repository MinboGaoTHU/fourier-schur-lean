import Reference.PulseGeneration.GuardBank
import Reference.SparsePulses.SampleFull

-- Digital Pulse Edge TM Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A derivation records the literal sublists substituted for calls.
Only physical placement, permutation and sequential composition can
move a call. All remaining leaves are individual one- or two-wire gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}

inductive Trace {n : ℕ} (T : Circuit n) : {M : ℕ} → Circuit M → ℕ → Prop
  | empty {M : ℕ} : Trace T ([] : Circuit M) 0
  | elementary {M : ℕ} (g : Gate M) : Trace T [g] 0
  | call : Trace T T 1
  | join {M i j : ℕ} {U V : Circuit M} :
      Trace T U i → Trace T V j → Trace T (U ++ V) (i+j)
  | atWires {M H a i : ℕ} {U : Circuit M} (e : Layout H M a) :
      Trace T U i → Trace T (place e U) i
  | permute {M H i : ℕ} {U : Circuit M} (e : Fin M ≃ Fin H) :
      Trace T U i → Trace T (relabel e U) i

theorem primitive (T : Circuit n) (U : Circuit N) : Trace T U 0 := by sorry

theorem charged (h : Trace T U q) : q*T.length ≤ U.length := by sorry

theorem unmarked (h : Trace T U q) (hp : U.length ≤ k+q*T.length) :
    ∃ m ≤ k, U.length = m + q*T.length := by sorry

theorem inverted (h : Trace T U q) : Trace (dagger T) (dagger U) q := by sorry

theorem replicate (h : Trace T U k) (q : ℕ) : Trace T (copies U q) (q*k) := by sorry

theorem both_sides (P : Circuit N) (h : Trace T U q) : Trace T (P ++ U ++ dagger P) q := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the q calls inside the printed device and preserve them through clean conjugations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}
open SmallUniform (widen widen_run widen_length)
variable {H M B : ℕ} {X : Type}

theorem shifted (h : Trace T U q) (e : N ≤ M) : Trace T (widen e U) q := by sorry

theorem chained {α : Type} {D : α → Circuit N} (h : ∀ j, Trace T (D j) q)
    (l : List α) : Trace T (PulseGrid.chain D l) (l.length*q) := by sorry

theorem surrounding (D : Circuit N) {F : Circuit (N+1)} (h : Trace T F q) :
    Trace T (controlledAround D F) q := by sorry

theorem selected_calls (a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (selected a q P F) q := by sorry

theorem device_calls (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (device K b a q P F) q := by sorry

theorem conjugate {x : X → Space k} {y : X → Space m}
    (pre : Reach x y B) (h : m ≤ N) (ht : Trace T U q) :
    ∃ M, ∃ e : k ≤ M, ∃ V : Circuit M, V.length ≤ 2*B + U.length ∧ Trace T V q ∧
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Process
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A simultaneous error estimate and a syntactic record of every marked call in the executed list. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
open HaarTail PulseCompact PulseGrid
open scoped Real
universe ι
variable {n m M B P j q : ℕ} {α X : Type} {R₀ : Circuit j}
def Certified (R₀ : Circuit j) (q : ℕ) (f : X → Space n) (R : X → X) (D : α → List α → X → ℝ)
    (steps P : ℕ) : Prop :=
  ∃ M, ∃ e : n ≤ M, ∃ U : Circuit M, U.length ≤ P ∧ Trace R₀ U (steps*q) ∧
    ∀ {I : Type ι} {d : ℕ} (x : I → Fin d → X) (ε : ℝ),
      (∀ (a : α) (as : List α), let E := fun i => ∑ z, (D a as (x i z))^2
        Summable E ∧ √(∑' i, E i) ≤ ε) →
      CoherentBound (fun i z => defect U e (f (x i z)) (f (R (x i z)))) (steps*ε)

theorem Certified.conjugate {f : X → Space n} {g : X → Space m} {R : X → X}
    {D : α → List α → X → ℝ} {s : ℕ} (h : Certified.{ι} R₀ q g R D s P) (pre : Reach f g B) :
    Certified.{ι} R₀ q f R D s (2*B+P) := by sorry

theorem Certified.weaken {f : X → Space n} {R : X → X}
    {D : α → List α → X → ℝ} {s P' : ℕ} (h : Certified.{ι} R₀ q f R D s P) (hP : P ≤ P') :
    Certified.{ι} R₀ q f R D s P' := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sequence_calls (f : E → Space n) (T : α → E ≃ₗᵢ[ℂ] E) (D : α → E → ℝ)
    (as : List α) (e : n ≤ M) (U : α → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v) (tr : ∀ a, Trace R₀ (U a) q) :
    Certified.{ι} R₀ q f (fun x => groupProduct T as x) (fun a l x => D a (groupProduct T l x))
      as.length (as.length*P) := by sorry

variable {g : ℕ}

theorem all_calls (f : E → Space n) (T : Fin g → E ≃ₗᵢ[ℂ] E) (D : Fin g → E → ℝ)
    (e : n ≤ M) (U : Fin g → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v)
    (tr : ∀ a, Trace R₀ (U a) q) (y : E → Space m) (pre : Reach y f B) :
    Certified.{ι} R₀ q y (fun x => groupProduct T Finset.univ.toList x) (fun a l x => D a (groupProduct T l x))
      g (2*B+g*P) := by sorry

theorem Certified.pointwise {f : X → Space n} {s : ℕ} {R : X → X} {D : α → List α → X → ℝ}
    (h : Certified.{0} R₀ q f R D s P) (budget : X → ℝ)
    (hb : ∀ x, 0 ≤ budget x) (he : ∀ a as x, (D a as x)^2 ≤ (budget x)^2) :
    ∃ M, ∃ e : n ≤ M, ∃ V : Circuit M, V.length ≤ P ∧ Trace R₀ V (s*q) ∧
      ∀ x, ‖defect V e (f x) (f (R x))‖ ≤ s * budget x := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Track the actual controlled block through raw compaction and the empty-row flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}
open BitCircuit PulseSlot PulseCompact RoutingRecord
open SmallCycleControl (tagged)
open PulseRoute RoutingCircuit
variable {d r κ τ w p M : ℕ}
theorem row_payload (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : width (Raw d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ 2 * PulseSlot.price K d u r b κ τ + U.length ∧ Trace T V q ∧
      ∀ x y : Slice K d r κ τ, x.control = y.control →
        ‖defect V e (x.source b hu hp) (y.source b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by sorry

theorem row_complete (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b)
    (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : width (Port d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K d u r b κ τ + U.length ∧ Trace T V q ∧
      ∀ x y : Slice K d r κ τ, x.actual → y.actual → x.control = y.control →
        ‖defect V e (x.start b hu hp) (y.start b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by sorry

theorem row_compile (k m : ℕ) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : rowWidth k m b w κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K (2^widthN (k+m)) (2^(w+1)) (2^w) b κ τ + U.length ∧ Trace T V q ∧
      faithful hr hb h U e V := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual row locations in both left-to-right and right-to-left routing. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Actual
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem put_trace (l : ℕ) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M)
    (hv : Trace R₀ V q₀) (t : Word p) :
    Trace R₀ (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t) q₀ := by sorry

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by sorry

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by sorry

end FourierSchur.PulseSlot.Actual

end
end

-- Digital Pulse Edge TM Trace Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual row locations in both left-to-right and right-to-left routing over all allocated slots. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Actual
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by sorry

end FourierSchur.PulseSlot.Actual

end
end

-- Digital Pulse Edge TM Trace Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve the exact row list in the basis change and quantify over arbitrary physical vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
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
theorem dense_table (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (tr : Trace R₀ U q) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ V (g*q) ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by sorry

theorem physical_table (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (tr : Trace R₀ U q) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ C (g*q) ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by sorry

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Digital Pulse Edge TM Trace Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate the length of the marked sublists from all auxiliary physical gates. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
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
theorem aux_charge (K k l p w b q d : ℕ) (y : PulseChoice) {a : ℕ}
    {T : Circuit (N+1)} {P : Circuit H}
    (hp : P.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d)) :
    2*letterCharge k l p y +
      bundlePrice K k l p w b (2*d) (ticks d) (device K b a q P T).length ≤
        Edge.overhead K k l p w b q d y + (2^p*q)*T.length := by sorry

theorem multiplied {A : ℝ} {T : Circuit N} {F : Circuit (N+1)}
    (ht : (T.length:ℝ) ≤ A) (hf : F.length ≤ 22*T.length) (g q : ℕ) :
    g*q*F.length ≤ 22*g*q*⌈A⌉₊ := by sorry

end FourierSchur.DigitalPulse.Edge.Scanned

end
end
