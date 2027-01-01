import Reference.CollectiveSwaps.WideCeiling
import Reference.Interactions.NextTracePlan
import Reference.CollectiveSwaps.RatioLarge
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.PulseCircuits.Run
import Reference.PulseCircuits.RetainedRegistersPath
import Reference.CircuitAssembly.PhysicalIdle

-- Main Swap Wide Stamp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the physical charge to the actual shared-pair printer. The
two marker gates are paid for every visit, including empty table rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job paddedProgram tableJobs orderedNodup orderedTable)
open QueryCapacity (requests)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D n A G : ℕ} {δ : ℝ}

namespace Rack

theorem raw (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d) :
    Billed (Extended (slotLibrary V N M d D)) (u.code V N D A) 0 [u.K] := by sorry

theorem padded_outer (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (paddedProgram V N D A hp s)
      (2*s.length) (s.map Job.K) := by sorry

theorem padded_trace (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) {B : ℕ}
    (hw : n+A ≤ B*(P+1)) (hg : work (s.map Job.tag)*(2+G) ≤ B) :
    ∃ l, Trace V lib P N M d D B (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,paddedProgram V N D A hp s⟩ l := by sorry

theorem calls_width (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (s : List (ℕ × ℕ)) (hq : Suitable M d s) :
    (s.map fun u => Slot.width (slotBits N) u.1 u.2).sum ≤ work s*(G*(P+1)) := by sorry

theorem table_terms (h : Rack V lib P N M D G δ) (hm : 0 < M) (hD : d ≤ D)
    {js : List ℕ} (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d) (n : ℕ) :
    let m := Slot.span (slotBits N) n (orderedTable M js)
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    Suitable M d (s.map Job.tag) ∧ work (s.map Job.tag) ≤ capBill M ∧
      m ≤ capBill M*(G*(P+1))+n := by sorry

end Rack
end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Pointwise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assembling the timed circuit on every retained seed. The external
encoding may be contractive, which also accommodates sparse storage. -/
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

open Model (Circuit Bits Space Layout)
open Control (place)
open HaarTail (Flag capacity)
open PaddedPhysical (prefix_budget)
open Timer (fire fired rack)
open BitCircuit (code)
open ElementaryFixed (quant)
open PulseCompact (clock clockWord)
open NandCompiler (zeros join)
variable {m b M p τ e : ℕ} {ε : ℝ}

def physical (p m : ℕ) (tape : Bits e) (f : W k l g r → Space b) (v : W k l g r) :=
  rack m (join tape (zeros (2*p+4))) (f v)

theorem physical_distance (p m : ℕ) (tape : Bits e) (f : W k l g r → Space b)
    (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖) (v w : W k l g r) :
    ‖physical p m tape f v - physical p m tape f w‖ ≤ ‖v-w‖ := by sorry

theorem step_comparison (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : Circuit (2*p+4+b+m)) (hε : 0 ≤ ε)
    (Q : Module.End ℂ (W k l g r)) (hQ : HaarTail.Flag (U:=W k l g r) Q)
    (x : Total k l g r n) (hx : ‖x‖ ≤ 1)
    (q : PulseChoice) (u v : ℝ) (ht : clock τ u = u)
    (hread : tape ∘ address = code (clockWord τ u))
    (hu : ∀ i, let z := x i - Q (x i)
                let z' := phase (generator k l g r dual (choice q)) (-(signed q (u/2))) z
                let localize := fun w => rack m (code (quant p (u/2))) (f w)
                ‖Model.run U (localize z) - localize z'‖ ≤ ε * ‖z‖) :
    let J := bundle layout tags (physical p m tape f)
    let V := place layout (fire b m p address U)
    let F := grid k l r n hg dual
    ‖Model.run V (J x) - J (F.P q (v/2) x)‖ ≤
      ε + 2*‖diag (Fin n) Q x‖ + ‖F.P q (u/2) x - F.P q (v/2) x‖ := by sorry

theorem prefix_norm (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1)
    (L i : ℕ) (y σ : ℝ) :
    ‖prefixState hg dual L y σ (ready dual D ψ) i‖ = 1 := by sorry

def discard (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ)
    (q : PulseChoice) : Module.End ℂ (W k l g r) :=
  let op := install k l r hg dual (choice q)
  op.bad (install_data (choice q) dual) L (capacity r L countPower) ((L:ℝ)^degree countPower)

theorem discard_flag (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (L : ℕ) (q : PulseChoice) : HaarTail.Flag (U:=W k l g r) (discard k l r hg dual L q) := by sorry

theorem pointwise [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1)
    (y σ : ℝ) (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hA : 0 < A)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (hC : 128*(a+1) ≤ C) (hD : D.Good (4*cut L countPower)
      (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (hB : Real.exp (PulseGrid.quality A a countPower+1+4*(a+1)) ≤ L)
    (i : ℕ) (hi : i < OriginalAlphabet.PulseAddress.total L)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : Circuit (2*p+4+b+m)) (u : ℝ) (ht : clock τ u = u)
    (hread : tape ∘ address = code (clockWord τ u))
    (herr : |u-PulseGrid.traceTimes L dual y σ i| ≤
      ((2:ℝ)^PulseGrid.clockDepth a (PulseGrid.quality A a countPower) L countPower)⁻¹)
    (hu : ∀ j, let q := OriginalAlphabet.PulseAddress.choice L i
                let x := prefixState hg dual L y (σ/2) (ready dual D ψ) i j
                let z := x - discard k l r hg dual L q x
                let z' := phase (generator k l g r dual (choice q)) (-(signed q (u/2))) z
                let localize := fun w => rack m (code (quant p (u/2))) (f w)
                ‖Model.run U (localize z) - localize z'‖ ≤
                  Real.exp (-(PulseGrid.quality A a countPower+1)*L) * ‖z‖) :
    let B := PulseGrid.quality A a countPower
    let J := bundle layout tags (physical p m tape f)
    let V := place layout (fire b m p address U)
    let x := prefixState hg dual L y (σ/2) (ready dual D ψ)
    ‖Model.run V (J (x i)) - J (x (i+1))‖ ≤ 4*Real.exp (-(B+1)*L) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation and physical routing for the two alphabet
sizes belonging to a bisection depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job sharedPair pairJobs)
open SmallCycleControl (registers)
open SmallUniform (nprod npow nplus)
open EffectiveLibraryBits
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D n t G f g e : ℕ} {δ : ℝ}

theorem charged_space {r a s B : ℕ} (P : ℕ) (h : r+n+a+capBill M*(2+G) ≤ B)
    (h₁ : s ≤ capBill M*(G*(P+1))+n) :
    r+s+a*(P+1) ≤ B*(P+1) := by sorry

theorem shared_pair (h : Rack V lib P N M D G δ) (hm : 0 < M) (hD : d ≤ D)
    (hj : ∀ j ∈ Slot.two f g, 0 < j ∧ j ≤ d) (n : ℕ) {A B : ℕ}
    (hA : M*G ≤ A) (hb : registers M+n+A+capBill M*(2+G) ≤ B) :
    ∃ l, Trace V lib P N M d D B (max 1 ((M:ℝ)/D)*G)
      (sharedPair V N D (A*(P+1)) M n f g) l := by sorry

theorem compact_bound (hN : 4 ≤ N) (hM : 0 < M) (hc : Nat.clog 2 M + 1 ≤ N^2)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    registers M + n + M*N^t + capBill M*(2+G) ≤ M*N^(t+6) := by sorry

def pair (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ) :=
  sharedPair V N D (M*N^t*(extra V N M D+1)) M n (lowerSize d e) (upperSize d e)

theorem depth_trace (h : Pool V lib N M D G δ) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (he : e ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^(t+6))
      (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) (pair V t N D M d e n) l := by sorry

theorem extra_binary {N D M : ℕ → ℕ} (h : Fast (fun i => (V i).1))
    (hN : Fast N) (hD : Fast D) (hm : Fast M) :
    Fast (fun q => extra V (N q) (M q) (D q)) := by sorry

theorem pair_printed {N D M d e n : ℕ → ℕ}
    (hv : Printed V) (t : ℕ) (hN : Fast N) (hD : Fast D)
    (hm : Fast M) (hd : Fast d) (he : Fast e) (hn : Fast n)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => pair V t (N q) (D q) (M q) (d q) (e q) (n q)) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical budget preserved by sequence, inversion, mirroring,
and routing to a larger workspace. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical Control InteractionLayerNext
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

theorem of_receipt (h : Receipt V lib N M d D H c k g ks l)
    (hn : n ≤ B*(P+1)) (hk : k ≤ B) (hg : g ≤ B)
    (hs : ks.sum ≤ B) (hl : squares l ≤ B) :
    Trace V lib P N M d D B H ⟨n,c⟩ l := by sorry

namespace Trace
variable {v : Σ n, Circuit n}

theorem receipt (h : Trace V lib P N M d D B H v l) :
    ∃ k ≤ B, ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
      Receipt V lib N M d D H v.2 k g ks l := by sorry

theorem gates (c : Circuit n) (hn : n ≤ B*(P+1)) (hc : c.length ≤ B) :
    Trace V lib P N M d D B H ⟨n,c⟩ [] := by sorry

theorem length (h : Trace V lib P N M d D B H v l) (hr : Priced lib R) :
    v.2.length ≤ B*(1+R) := by sorry

theorem dagger (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,Model.dagger v.2⟩ l.reverse := by sorry

theorem conjugate (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩ l := by sorry

theorem place (h : Trace V lib P N M d D B H v l) (e : Layout m v.1 a) (hm : m ≤ B*(P+1)) :
    Trace V lib P N M d D B H ⟨m,Control.place e v.2⟩ l := by sorry

theorem seq (h : Trace V lib P N M d D B H ⟨n,c⟩ l)
    (h' : Trace V lib P N M d D F H ⟨n,c'⟩ l') :
    Trace V lib P N M d D (B+F) H ⟨n,c++c'⟩ (l++l') := by sorry

end Trace

theorem Trace.selectCall {v : Σ n, Circuit n} (h : Trace V lib P N M d D B H v l)
    (c inv : Bool) :
    Trace V lib P N M d D B H (Slot.selectCall v c inv) (if inv then l.reverse else l) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Segment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! End-to-end comparison of a chronological list, with every
seed label and the entire timer workspace present on both sides. -/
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

open Model (Circuit Bits Space Layout)
open Control (place)
open HaarTail (Flag capacity)
open PaddedPhysical (prefix_budget)
open Timer (fire fired rack)
open BitCircuit (code)
open ElementaryFixed (quant)
open PulseCompact (clock clockWord)
open NandCompiler (zeros join)
variable {m b M p τ e : ℕ} {ε : ℝ}

open PaddedPhysical (SetZero orbit orbit_norm blockHamiltonian)
open HaarDynamics (chosen_count chosen_regime)
open PulseGrid (quality clockDepth evolutionReady)
variable [NeZero g] [NeZero r]

def encoded (dual : Bool) (D : Haar.Design (g*r))
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (tape : Bits e) (f : W k l g r → Space b) (ψ : States k l g r) :=
  bundle layout tags (physical p m tape f) (ready dual D ψ)

theorem segment_error
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : evolutionReady a A L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : ℕ → Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : ℕ → Circuit (2*p+4+b+m)) (u : ℕ → ℝ)
    (ht : ∀ i < OriginalAlphabet.PulseAddress.total L, clock τ (u i) = u i)
    (hread : ∀ i < OriginalAlphabet.PulseAddress.total L, tape ∘ address i = code (clockWord τ (u i))) :
    let B := quality ((A+1)+1) a countPower
    let N := repetitions L (A+1) a
    let σ := PaddedTime.scale y N
    let X := prefixState (chosen_count hg) dual L y (σ/2)
    let J := encoded dual D layout tags tape f
    (∀ i < OriginalAlphabet.PulseAddress.total L, |u i-PulseGrid.traceTimes L dual y σ i| ≤
      ((2:ℝ)^clockDepth a B L countPower)⁻¹) →
    (∀ v : States k l g r, SetZero v → ‖v‖ = 1 →
      ∀ i < OriginalAlphabet.PulseAddress.total L, ∀ j,
        let q := OriginalAlphabet.PulseAddress.choice L i
        let x := X (ready dual D v) i j
        let z := x - discard k l r (chosen_count hg) dual L q x
        let z' := phase (generator k l g r dual (choice q)) (-(signed q (u i/2))) z
        let localize := fun w => rack m (code (quant p (u i/2))) (f w)
        ‖Model.run (U i) (localize z) - localize z'‖ ≤ Real.exp (-(B+1)*L) * ‖z‖) →
    ‖Model.run (segment A a L layout address U) (J ψ) -
      J (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
        Real.exp (-A*L) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Correct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norm control on the real, marked and padded uniform program, with
physical storage separated from the logical cap. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (requests)
open InteractionLayerRoute (table table_map)
open InteractionLayerShare (Positive collect)
open SmallCycleControl (registers)
variable {M N d R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {sizes : Finset ℕ} {l : List InteractionLayerNext.Slot.Item}

variable {P : ℕ}

section
variable {x y : X → Space n}

theorem scheduled_error (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {l : List (Job n (bits N))}
    (hq : Suitable M d (l.map Job.tag)) (hs : Runs D l x y) :
    correct A (program V N D A l) x y (l.length * (δ + roundoff (bits N) M d D)) := by sorry

end

theorem scheduled_perm (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hM : 0 < M) (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) :
    correct A (program V N D A s) x y (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

theorem coherent (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hM : 0 < M) (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X × Positive M → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y)
    (hw : 0 < registers M+span (bits N) n l+A) (a : X → ℂ) :
    correct A
      (paddedProgram V N D A hw ((tableJobs (bits N) n hl).map (Job.shift (registers M))))
      (collect a x) (collect a y) (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All nested loops use the full physical reserve. The charge is
proportional only to the logical reserve and ordinary loop markers. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open CircuitPrinter (entry stream stream_succ slab slabFee fee Family)
variable {V U : Family} {lib : Library} {P N M d D w r B : ℕ} {H : ℝ}
    {l : List ℕ} {v : Σ n, Circuit n} {f : Family}

theorem widened (w P B : ℕ) : w*(P+1)+1 ≤ (w+1+B)*(P+1) := by sorry

theorem entry_trace (h : Trace V lib P N M d D B H v l)
    (hv : v.1 ≤ w*(P+1)+1) :
    Trace V lib P N M d D (w+1 + (B+2)) H ⟨_,entry (w*(P+1)) v⟩ l := by sorry

theorem stream_trace
    (h : ∀ i < r, (f i).1 ≤ w*(P+1)+1 ∧ ∃ l, Trace V lib P N M d D B H (f i) l) :
    ∃ l, Trace V lib P N M d D (fee w r B) H (stream (w*(P+1)) r f) l := by sorry

theorem slab_trace {q i j rows cycles bands : ℕ}
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (CircuitPrinter.itemKey q i j r c b)
      v.1 ≤ w*(P+1)+1 ∧ ∃ l, Trace V lib P N M d D B H v l) :
    ∃ l, Trace V lib P N M d D (slabFee w rows cycles bands B) H
      (slab U (w*(P+1)) rows cycles bands (CircuitPrinter.placeKey q i j)) l := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate all slab, cycle, band and pulse directions at the actual
physical width. Charges use the independent logical count. -/
set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits A2TM InteractionLayerNext QueryPhysical
open SmallUniform (nplus nprod npow)
open CircuitPrinter (Family placeKey requestOf requestOf_fast bandSize ticks ticks_fast bandSize_fast
  stream slab loop loop_printed issue issue_printed visitCount visitCount_fast)

variable {V U A : Family}
def body (V U : Family) (s : ℕ) (z : ℕ) :=
  let q := requestOf z
  slab U (room V s q) (reqN q ^ 6) (ticks (reqN q))
    (bandSize (reqM q) (reqd q)) z

theorem body_eq (V U : Family) (s q i j : ℕ) :
    body V U s (placeKey q i j) =
      slab U (room V s q) (reqN q ^ 6) (ticks (reqN q))
        (bandSize (reqM q) (reqd q)) (placeKey q i j) := by sorry

theorem body_printed (hv : Printed V) (hu : Printed U) (s : ℕ) :
    Printed (body V U s) := by sorry

def core (V U : Family) (s q : ℕ) :=
  stream (room V s q) (visitCount (reqN q)) (CircuitPrinter.issue (body V U s) q)

def mounted (V A U : Family) (s q : ℕ) :=
  chain (chain (A q) (core V U s q)) (Slot.undoCall (A q))

def machine (V A U : Family) (s : ℕ) := dispatch (mounted V A U s)

theorem core_printed (hv : Printed V) (hu : Printed U) (s : ℕ) : Printed (core V U s) := by sorry

theorem machine_printed (hv : Printed V) (ha : Printed A) (hu : Printed U) (s : ℕ) :
    Printed (machine V A U s) := by sorry

theorem issued_width (V U : Family) (s q r : ℕ) :
    (CircuitPrinter.issue (body V U s) q r).1 = room V s q+1 := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sequence of the four orientations, fully billed even if
physical workspace exceeds the logical bound. -/
set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits InteractionLayerNext QueryPhysical
open CircuitPrinter (Family bandSize itemKey ticks issue pLevel indexI indexJ slabFee coreFee
  barred adjoint)

theorem chain_trace {P N M d D B F : ℕ} {H : ℝ} {V : Family} {lib : Library}
    {c c' : Σ n, Circuit n} {l l' : List ℕ}
    (h : Trace V lib P N M d D B H c l)
    (h' : Trace V lib P N M d D F H c' l') :
    Trace V lib P N M d D (B+F) H (chain c c') (l++l') := by sorry

section
variable {V A U : Family} {lib : Library} {N M d w D a b s B C : ℕ}
    {H : ℝ} {l : List ℕ}

def ItemTrace (V U : Family) (lib : Library) (N M d w D a b s B : ℕ) (H : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < ticks N, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s*(extra V N M D+1)+1 ∧ ∃ l, Trace V lib (extra V N M D) N M d D B H v l

theorem issued_trace (h : ItemTrace V U lib N M d w D a b s B H) (r : ℕ) :
    let q := request N M d w D a b
    ∃ l, Trace V lib (extra V N M D) N M d D (slabFee (M*N^s) (N^6) (ticks N) (bandSize M d) B) H
      (CircuitPrinter.issue (body V U s) q r) l := by sorry

theorem core_trace (h : ItemTrace V U lib N M d w D a b s B H) :
    ∃ l, Trace V lib (extra V N M D) N M d D (coreFee N M d s B) H
      (core V U s (request N M d w D a b)) l := by sorry

theorem mounted_trace (h : ItemTrace V U lib N M d w D a b s B H)
    (ha : Trace V lib (extra V N M D) N M d D C H (A (request N M d w D a b)) l) :
    ∃ v, Trace V lib (extra V N M D) N M d D (C+coreFee N M d s B+C) H
      (mounted V A U s (request N M d w D a b)) v := by sorry

end
end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Motion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two physical pulses use the public, padded packet.  A single
error estimate applies simultaneously to every positive length. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup rotating total)
open InteractionLayerEvolve (rects cutFrame cutWidth clocks)
open InteractionLayerShare (guarded Positive collect)
open QuerySegmentsLayer (Full)
open QueryCapacity (Pulse zone)
open SmallCycleControl (registers)
variable {M d w N R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

theorem turn_correct (hi : Pool V lib N M D G δ) (hM : 0 < M)
    (hA : M*(G*(extra V N M D+1)) ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    {q w : X × Positive M → ℕ} {c : X × Positive M → Bool}
    {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X × Positive M → Bits n)
    (v : X × Positive M → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) (a : X → ℂ) :
    let hjs := two_nodup d d
    let enc := realize (bits N) n (orderedNodup M hjs) (ordered_one M d)
    correct A (sharedPair V N D A M n d d).2
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

theorem pair_root (V : ℕ → Σ n, Circuit n) (t N D M n : ℕ) (hd : 0 < d) :
    pair V t N D M d 0 n = sharedPair V N D (M*N^t*(extra V N M D+1)) M n d d := by sorry

end FourierSchur.MainSwap.Wide
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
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
  (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (QuerySegmentsTemplate.sector (e i) (rs i) w)) (a : X → ℂ)
include hi hM hg hd hD hb hl hr hj hw ht

theorem retag_depth (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := (realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho).trans
      (retag (bits N) (orderedNodup M (widthsAt_valid hd hb).1) f)
    correct (M*N^t*(extra V N M D+1)) (pair V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Genuine coherent turn and retagged cut devices, including the
vacuum and common external tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate)
open InteractionLayerRoute (fullFrame rotating)
open InteractionLayerAddress (readKeys)
open InteractionLayerCommon (index)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ τ : ℝ} {x y : FullFamily M d X}

theorem turn_pulse (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D)
    {g e j : Fin (bandCount M)} {b : Bool} {en : ℕ → Bool}
    (h : ∀ k : Positive M, RegisterBus.Fired D w m (g,.inl (b,e,j))
      (en k.val.val) τ (x k) (y k)) (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (pair V t N D M d 0 n)
      (turnState N hd g.val e.val j.val b en τ tag a x)
      (turnState N hd g.val e.val j.val b en τ tag a y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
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

theorem retag_pulse (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    Pointwise (pair V t N D M d m (cutWidth n M d))
      (cutReordered N hd hm f rs τ tag a (phased rs j x))
      (cutReordered N hd hm f rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end
