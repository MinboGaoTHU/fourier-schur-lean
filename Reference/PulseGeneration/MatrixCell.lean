import Reference.PulseGeneration.MatrixInterface
import Reference.PulseGeneration.MatrixOutside
import Reference.PulseGeneration.Trace

-- Digital Pulse Edge TM Matrix Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the real-duration error theorem to the generated integer matrix circuit and the actual ordered tensor power. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

open SmallCycleControl (registers Digit)
open PulseCompact (payloadWidth totalWidth)
open PulseSparsePlace (Controls)
open Guard (port machine device selected_controls guarded_error span)
open scoped ShearGatesPhysical
variable {K : ℕ} {δ ε : ℝ} {C : Circuit N} {F : Circuit (N+1)}

abbrev cellOrder (K r b d : ℕ) := enclosing K b (payloadOrder r (2*d) (ticks d) b)
abbrev packet (r b d : ℕ) := inSize r (2*d) (ticks d) b
abbrev inletCount (r d : ℕ) := source r (2*d) (ticks d)
abbrev tensorCount (d : ℕ) := Arithmetic.work d+ticks d+3
abbrev tensor (b d : ℕ) := tensorOrder b (tensorCount d)

theorem timed (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) {z : ℤ}
    (ha : |gain r q (2*d) (Arithmetic.work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : packet r b d ≤ M} {ho : inletCount r d + outSize b (tensorCount d) ≤ M}
    {hw : Guard.packetBits b d ≤ N}
    (hp : ∀ (x : Input r (2*d) (ticks d)) (v : Space (letters b)),
      run P (ReachPad hi (tagged (inlet x) v)) =
        ReachPad ho (tagged (inlet x) (tagged (matrix (Guard.table r b d z x)) v)))
    (hc : Guard.Solves hb hw C δ) (x : Timed g r b q d) :
    let T := ordered (tensor b d) hw C
    let W := machine (inletCount r d) q P T
    let h := hi.trans (Nat.le_max_left M (inletCount r d+N))
    let E := payloadState r (2*d) (ticks d) b
    ‖defect W h (E (timedSrc hb x)) (E (timedDst hb x))‖ ≤ margin r b q d δ := by sorry

theorem cell (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    {z : ℤ} (ha : |gain r q (2*d) (Arithmetic.work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hw : Guard.packetBits b d ≤ N}
    (hp : Computes r b (2*d) (ticks d) (Arithmetic.work d) z P)
    (hc : Guard.Solves hb hw C δ) (hf : Controls (ordered (tensor b d) hw C) F)
    (hε : 0 ≤ ε) (he : margin r b q d δ ≤ ε) :
    let U := device K b (inletCount r d) q P F
    let e := cellOrder K r b d
    ∃ h, CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q ε := by sorry

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated loader, the exact same q ordered controlled tensor sublists and the original real-time CellWorks guarantee. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

open SmallCycleControl (registers Digit)
open PulseCompact (payloadWidth totalWidth)
open PulseSparsePlace (Controls)
open Guard (port machine device selected_controls guarded_error span)
open scoped ShearGatesPhysical
variable {K : ℕ} {δ ε : ℝ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (digits stageLoad)
open Guard (Trace Solves)
open Requests (shape)

def physical (Z : Arithmetic.Request → ℤ) (K g q d : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (cost δ ε : ℝ) : Prop :=
  ∃ N, ∃ C : Circuit N, ∃ F : Circuit (N+1), ∃ hw : Guard.packetBits b d ≤ N,
    let P := loader Z (index r b q d)
    let T := ordered (tensor b d) hw C
    let U := device K b (inletCount r d) q P F
    let e := cellOrder K r b d
    P.length ≤ stageLoad r b (2*d) (ticks d) (Arithmetic.work d) ∧
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧ T.length = C.length ∧
    Controls T F ∧ F.length ≤ 22*C.length ∧
    U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length ∧
    (U.length:ℝ) ≤ rowCharge K r b q d cost ∧
    Trace F U q ∧ Trace (dagger F) (dagger U) q ∧
    ∃ h, Trace F (logical e h U) q ∧
      CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q ε

theorem algorithm_cells {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      physical Z K g q d hrb hb (directCharge F B s E b σ A c L)
        (Real.exp (-(A+c+2)*L)) (Real.exp (-A*L)) := by sorry

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A second marking counts the whole device as a single unit. Substituting the internal trace counts both marked layers on one and the same physical list. -/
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

variable {j₀ i₀ : ℕ} {R₀ : Circuit j₀}
theorem substitute {U : Circuit N} (h : Trace R₀ U q)
    {V : Circuit M} (hv : Trace U V g) : Trace R₀ V (g*q) := by sorry

theorem dense_marks (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (tr : Trace R₀ U i₀) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ V (g*i₀) ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by sorry

theorem physical_marks (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (tr : Trace R₀ U i₀) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ C (g*i₀) ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by sorry

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Digital Pulse Edge TM Matrix Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix-aware Algorithm 7.2. Both directions and arbitrary reference systems use the same explicit row-major matrix circuit and marked sublists. -/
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
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem matrix_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      0 < K → k ≤ K → l ≤ K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N, ∃ R : Circuit (N+1),
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+c+2)*L)) ∧
        PulseSparsePlace.Controls (ordered (tensor b d) hw T) R ∧ R.length ≤ 22*T.length ∧
      let pre := loader Z (index r b q d)
      let U := device K b (inletCount r d) q pre R
      pre.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Trace U C g ∧ Trace (dagger U) (dagger C) g ∧
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Digital Pulse Edge TM Echo Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A seven-gate conditional exchange with the control in the last wire. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

def wire (h : 0 < n) (j : ℕ) : Fin n := ⟨min j (n-1),by omega⟩

def first (i : Fin n) := left (n+n) 1 (left n n i)
def second (i : Fin n) := left (n+n) 1 (right n n i)
def flag (n : ℕ) := right (n+n) 1 0

theorem apart (i : Fin n) : first i ≠ second i := by sorry

theorem flag_first (i : Fin n) : flag n ≠ first i := by sorry

theorem flag_second (i : Fin n) : flag n ≠ second i := by sorry

def row (i : Fin n) : Circuit (n+n+1) :=
  [controlNot (first i) (second i) (apart i)] ++
  triple (flag n) (second i) (first i) (flag_second i) (flag_first i) (apart i).symm ++
  [controlNot (first i) (second i) (apart i)]

def changeBits {m : ℕ} (x : Bits m) (i j : Fin m) (f : Bool) : Bits m :=
  if f then Function.update (Function.update x i (x j)) j (x i) else x

theorem row_run (i : Fin n) (x : Bits (n+n+1)) :
    run (row i) (ket x) = ket (changeBits x (first i) (second i) (x (flag n))) := by sorry

def exchange (h : 0 < n) := (List.range n).flatMap (fun j => row (wire h j))

theorem exchange_length (h : 0 < n) : (exchange h).length = 7*n := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sweep the controlled exchange coherently across a pair of complete circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

def partialSwap (k : ℕ) (x y : Bits n) (f : Bool) : Bits n :=
  fun i => if f ∧ i.val < k then y i else x i

def pair (k : ℕ) (x y : Bits n) (v : Bits 1) :=
  join (join (partialSwap k x y (v 0)) (partialSwap k y x (v 0))) v

theorem one_step (h : 0 < n) (x y : Bits n) (v : Bits 1) (hk : k < n) :
    run (row (wire h k)) (ket (pair k x y v)) = ket (pair (k+1) x y v) := by sorry

theorem exchange_run (h : 0 < n) (x y : Bits n) (v : Bits 1) :
    run (exchange h) (ket (join (join x y) v)) =
      ket (join (if v 0 then join y x else join x y) v) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact splitting rules for the active and inactive branches on arbitrary superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

theorem exchange_apply (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (x y : Bits n) :
    run (exchange h) ψ (join (join x y) v) =
      ψ (join (if v 0 then join y x else join x y) v) := by sorry

theorem inactive (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 ≠ true) :
    split (flat (n+n) 1) (run (exchange h) ψ) v = split (flat (n+n) 1) ψ v := by sorry

theorem active (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 = true)
    (y : Bits n) :
    split (flat n n) (split (flat (n+n) 1) (run (exchange h) ψ) v) y =
      split (turn (flat n n)) (split (flat (n+n) 1) ψ v) y := by sorry

theorem active' (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 = true)
    (x : Bits n) :
    split (turn (flat n n)) (split (flat (n+n) 1) (run (exchange h) ψ) v) x =
      split (flat n n) (split (flat (n+n) 1) ψ v) x := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform control by exchanging the data with a spare around an arbitrary circuit. Cancellation on the inactive branch is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open PulseCompact (beside)
def twin (C : Circuit n) : Circuit (n+n) :=
  beside n (dagger C) ++ place (flat n n) C

def device (h : 0 < n) (C : Circuit n) : Circuit (n+n+1) :=
  place (flat (n+n) 1) (beside n (dagger C)) ++ exchange h ++
  place (flat (n+n) 1) (beside n C) ++ exchange h

theorem twin_length (C : Circuit n) : (twin C).length = 2*C.length := by sorry

theorem device_length (h : 0 < n) (C : Circuit n) :
    (device h C).length = 2*C.length + 14*n := by sorry

theorem controls (h : 0 < n) (C : Circuit n) : PulseSparsePlace.Controls (twin C) (device h C) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From any binary-indexed gate printer to a single controlled gate printer, with no spectral synthesis or eigenbasis advice. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

variable {N J : ℕ → ℕ} {C : ∀ q, Circuit (N q)}

theorem uniform_row (hn : Fast N) (hj : Fast J) (h : ∀ q, 0 < N q) :
    Uniform parameters (fun q => N q+N q+1) (fun q => row (wire (h q) (J q))) := by sorry

theorem uniform_exchange (hn : Fast N) (h : ∀ q, 0 < N q) :
    Uniform parameters (fun q => N q+N q+1) (fun q => exchange (h q)) := by sorry

theorem uniform_twin (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) := by sorry

theorem uniform_device (hn : Fast N) (h : ∀ q, 0 < N q) (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => device (h q) (C q)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The length-zero, matrix-zero instance is literally the all-zero computational basis state, including length padding and Hamiltonian signs. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

theorem bitVec_zero (p : ℕ) : code (0 : BitVec p) = zeros p := by sorry

theorem zero_fin {b : ℕ} (h : 0 < b) : code (⟨0,h⟩ : Fin b) = zeros (Nat.clog 2 b) := by sorry

theorem zero_const {ι β : Type} [Fintype ι] [BitCircuit.Encoding β] {x : β}
    (h : code x = zeros (width β)) :
    code (fun _ : ι => x) = zeros (width (ι → β)) := by sorry

theorem zero_matrix (b p : ℕ) : code (0 : Block b p) = zeros (width (Block b p)) := by sorry

theorem zero_word (hb : 2 ≤ b) (l : ℕ) (x : Tableaux.Word 0 b) :
    SchurFront.variableWord hb (0 : Fin (l+1)) x = zeros (TensorCall.InputWidth l b) := by sorry

def vac (b : ℕ) : V 0 b := WithLp.toLp 2 fun _ => 1

theorem vac_norm (b : ℕ) : ‖vac b‖ = 1 := by sorry

theorem zero_packet (hb : 2 ≤ b) (l p : ℕ) :
    packet hb (0 : Fin (l+1)) (0 : Block b p) (vac b).ofLp =
      ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No additional promise on the tensor implementation is required for its adjoint to restore the spare on vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

theorem zero_decode (b p j : ℕ) : decode j (0 : Block b p) = 0 := by sorry

theorem vacuum_io (hb : 2 ≤ b) (l p j : ℕ) :
    ∃ x : TensorCall.Input l b p j,
       exactInput hb x = ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) ∧
       exactOutput hb x = ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) := by sorry

theorem pad_zero (h : n ≤ N) : ReachPad h (ket (zeros n)) = ket (zeros N) := by sorry

theorem restores {C : Circuit N} {hb : 2 ≤ b} {h : Guard.widthAt b j ≤ N}
    (hc : Guard.Solves hb h C δ) :
    ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end
