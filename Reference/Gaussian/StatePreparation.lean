import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Uniformity.LetterEncoding
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowRecursionPathRead
import Reference.Hecke.InitialState
import Reference.Synthesis.DenseLibrary
import Reference.Interactions.PriceChecked
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.HarmonicAnalysis.HaarBound
import Reference.TensorPowers.ControlledTransform
import Reference.CircuitPrimitives.WidthSubset
import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitPrimitives.CBuildPadding
import Reference.RowOperations.RowCutBound
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Encodings.RectCorner

-- Discrete Gaussian Main Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical threshold test and its adjoint load amplitudes by
averaging over a fresh binary draw. No register is traced out. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 3600
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (zeros ket)
open EffectiveLibraryBits
open Control (flat place)
open BinaryQFT (transform)
open scoped InnerProductSpace
variable {n t a p : ℕ}

theorem plus_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) : Fast (fun q => u q + v q) := by sorry

def raw (C : Circuit n) (D : Circuit (n+t+(1+a))) :=
  place (flat (n+t) (1+a)) (place (flat n t) C ++ draw n t) ++
  reflect false D ++
  place (flat (n+t) (1+a)) (SchurControl.carry n (dagger (transform t)))

theorem raw_cost (C : Circuit n) (D : Circuit (n+t+(1+a))) :
    (raw C D).length ≤ C.length + 2*(t^2+t) + (2*D.length+1) := by sorry

theorem flat_run (t : ℕ) (C : Circuit n) (x : Space n) :
    run (place (flat n t) C) (clean n t x) = clean n t (run C x) := by sorry

theorem raw_run (C : Circuit n) {D : Circuit (n+t+(1+a))} {f : Bits (n+t) → Bool}
    (hd : Sets f D) (x : Space n) :
    run (raw C D) (clean (n+t) (1+a) (clean n t x)) =
      clean (n+t) (1+a) (mixer f (clean n t (run C x))) := by sorry

theorem fit (n t a : ℕ) : n+t+(1+a) ≤ n+(t+a+1) := by sorry

def prepare (C : Circuit n) (D : Circuit (n+t+(1+a))) : Circuit (n+(t+a+1)) :=
  widen (fit n t a) (raw C D)

theorem prepare_cost (C : Circuit n) (D : Circuit (n+t+(1+a))) :
    (prepare C D).length ≤ C.length + 2*(t^2+t) + (2*D.length+1) := by sorry

theorem regroup (x : Space n) (t a : ℕ) :
    clean n (t+a+1) x = ReachPad (fit n t a) (clean (n+t) (1+a) (clean n t x)) := by sorry

theorem signal_at (A : Circuit (n+t)) (x : Bits n) :
    signal A x = ⟪clean n t (ket x), run A (ket (zeros (n+t)))⟫_ℂ := by sorry

theorem physical_mean (C : Circuit n) {D : Circuit (n+t+(1+a))}
    {f : Bits (n+t) → Bool} (hd : Sets f D) (x : Bits n) :
    signal (prepare C D) x = run C (ket (zeros n)) x * average f x := by sorry

variable {u v w : ℕ → ℕ}

theorem uniform_prepare {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (u q+v q+(1+w q))}
    (hu : Fast u) (hv : Fast v) (hw : Fast w) (hc : Uniform parameters u C)
    (hd : Uniform parameters (fun q => u q+v q+(1+w q)) D) :
    Uniform parameters (fun q => u q+(v q+w q+1))
      (fun q => prepare (C q) (D q)) := by sorry

theorem threshold_mean {D : Circuit (n+t+(1+a))} {k : Bits n → ℕ}
    (hd : Sets (below k t) D) (x : Bits n) (hx : k x ≤ 2^t) :
    signal (prepare (transform n) D) x =
      FlagFourier.coeff n * ((2*k x - (2:ℂ)^t) / (2:ℂ)^t) := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Uniform Logic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Concrete reversible gates and the controlled square root used by their printers -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

def bitNot (i : Fin n) := localGate (oneWire i) (.inl rfl) (perm (flipPerm 0))
def controlNot (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) (perm cx)

theorem bitNot_action (i : Fin n) (b : Bits n) :
    (bitNot i).act (basis b) = basis (flipAt i b) := by sorry

theorem controlNot_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (controlNot i j h).act (basis b) = if b i then basis (flipAt j b) else basis b := by sorry

theorem cx_twice (x : Space 2) : perm cx (perm cx x) = x := by sorry

def rootX : UnitaryOn 2 := (square_root (perm cx) cx_twice).choose
def rootXBack : UnitaryOn 2 := rootX.trans (perm cx)

theorem rootX_eq (v : Space 2) : rootX v = α • v + β • perm cx v := by sorry

theorem rootXBack_eq (v : Space 2) : rootXBack v = β • v + α • perm cx v := by sorry

def ctrlV (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) rootX
def ctrlVBack (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) rootXBack

theorem ctrlV_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (ctrlV i j h).act (basis b) =
      if b i then α • basis b + β • basis (flipAt j b) else basis b := by sorry

theorem ctrlVBack_action (i j : Fin n) (h : i ≠ j) (b : Bits n) :
    (ctrlVBack i j h).act (basis b) =
      if b i then β • basis b + α • basis (flipAt j b) else basis b := by sorry

def triple (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Circuit n :=
  [ctrlV j k hjk,controlNot i j hij,ctrlVBack j k hjk,controlNot i j hij,ctrlV i k hik]

theorem triple_action (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bits n) :
    run (triple i j k hij hik hjk) (ket b) = ket (Function.update b k (b k ^^ (b i && b j))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Carry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transporting the very same list through a spectator register, including
entangled spectators and a different number of clean input/output wires. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.InteractionLayerNext.PortAction
open Model Control RectShift GridFlagAux ShuffleLift
open scoped Classical
variable {X Y : Type} {n m t N P : ℕ} {ε : ℝ}
    {x : X → Space n} {y : X → Space m} {c : Circuit N}

theorem reindex (h : PortAction c x y ε) (f : Y → X) :
    PortAction c (x ∘ f) (y ∘ f) ε := by sorry

theorem superpose (h : PortAction c x y ε) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    PortAction c (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) ε := by sorry

theorem carry (h : PortAction c x y ε) (he : 0 ≤ ε) (b : X → Bits t) :
    PortAction (SchurControl.carry t c)
      (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) ε := by sorry

theorem block (h : PortAction c x y ε) (he : 0 ≤ ε) (b : X → Bits t)
    (hp : t+N ≤ P) :
    PortAction (SmallUniform.block t hp c)
      (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) ε := by sorry

end FourierSchur.InteractionLayerNext.PortAction

end
end

-- Row Recursion Length Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2. Coherently insert the original clock at the real
AppendPort boundary, while keeping both encoded upper words untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLength
open AppendInsert AppendRoute BitCircuit RoutingCircuit Model RectShift NandCompiler
open RowRecursion (blockOf block_code lowerClock initial start)
open AlphabetMask (Pair)
open RectMiddle (front_smul front_sum)
open RowCut (Words)
variable {M r d h w : ℕ}

abbrev Basis (M r d h w : ℕ) :=
  Σ x : Source M r d h w, Pair (restrict r d h x).1.val (r+d)

def blocks (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (blockOf hu ⟨(restrict r d h z.1).1,z.2.1⟩,
   blockOf hu ⟨(restrict r d h z.1).1,z.2.2⟩)

def original (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (lowerReg (key (r+d) z.1),blocks hu z)

def clocked (hu : 1 ≤ r+d) (z : Basis M r d h w) :=
  (lowerClock (key (r+d) z.1),blocks hu z)

theorem forward (hu : 1 ≤ r+d) :
    From (original (M:=M) (h:=h) (w:=w) hu) (clocked hu) (price M) := by sorry

theorem backward (hu : 1 ≤ r+d) :
    From (clocked (M:=M) (h:=h) (w:=w) hu) (original hu) 0 := by sorry

def cost (M : ℕ) := 16000*M*(Nat.clog 2 (M+1)+1)^2

theorem basis (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun z : Basis M r d h w => ket (code (original hu z)))
      (fun z => ket (code (clocked hu z))) (cost M) := by sorry

def before (hu : 1 ≤ r+d) (t : ℝ) (x : Source M r d h w) :=
  front (AppendPort.lower r d h x) (AppendPort.column hu t (restrict r d h x))

theorem columns (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) (t : ℝ) :
    Reach (before (M:=M) (h:=h) (w:=w) hu t) (initial hu t) (cost M) := by sorry

theorem port (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Move (fun x : Source M r d h w =>
      front (AppendPort.lower r d h x)
        (RectEncoder.output hu (AppendPort.label (restrict r d h x))))
      (initial hu 1) (cost M) 0 := by sorry

def unclocked (hu : 1 ≤ r+d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • before hu t x

theorem lift (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) (t : ℝ) :
    Reach (unclocked (M:=M) (h:=h) (w:=w) hu t) (start hu t) (cost M) := by sorry

theorem extension_entry (hu : 1 ≤ r+d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun ψ : Words (Source M r d h w) => ∑ x, ψ x •
      front (AppendPort.lower r d h x)
        (RectEncoder.output hu (AppendPort.label (restrict r d h x))))
      (start hu 1) (cost M) := by sorry

end FourierSchur.RowRecursionLength

end
end

-- Row Recursion Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2. The physical input is isometric on arbitrary coherent
superpositions. The retained register is an isometric encoding of the
width projection, so the boundary decoder pays at most the input norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler AppendInsert RowRecursionBoundary
open CutLaw (act)
open RowCut (Words)
variable {M r d h w v : ℕ} {t : ℝ}

theorem raw_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) :
    Function.Injective (rawBits (M:=M) (r:=r) (d:=d) (by omega)) := by sorry

theorem input_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖input (by omega) t ψ‖ = ‖ψ‖ := by sorry

theorem start_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖start (by omega) t ψ‖ = ‖ψ‖ := by sorry

theorem packed_norm_eq (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖packed (by omega) t v ψ‖ = ‖preGood M w r d h v t ψ‖ := by sorry

theorem packed_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖packed (by omega) t v ψ‖ ≤ ‖ψ‖ := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Move the actual trailing test bit past the decoder scratch space.
The incoming fields are parenthesized as in the clock-and-mask circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler Control ShuffleLift
open RowRecursionBoundary (branches)
variable {a b n N : ℕ}

theorem assoc_bit (x : Bits a) (y : Bits b) (z : Bits 1) :
    ReachPad (show a+(b+1) ≤ a+b+1 by omega) (ket (join x (join y z))) =
      slot (flat (a+b) 1) z (ket (join x y)) := by sorry

theorem route_last (h : n ≤ N) :
    ∃ s : Circuit (N+1), s.length ≤ 1 ∧ ∀ z : Bits 1, ∀ x : Space n,
      run s (ReachPad (Nat.add_le_add_right h 1) (slot (flat n 1) z x)) =
        slot (flat N 1) z (ReachPad h x) := by sorry

theorem empty_last (x : Space n) :
    branches x 0 = ReachPad (Nat.le_add_right n 1) x := by sorry

end FourierSchur.RowRecursion

end
end

-- Recursion Node Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, line 16. Split the physical tableau input of a node
into a pair of sparse lower paths and the actual rectangular input of
the upper child, at capacity min M ((r+d)*w). -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeSplit
open Model BitCircuit NandCompiler
open AppendInsert (Source Bus restrict key lowerReg)
open AppendRoute (fee paths Reg size)
open AppendPort (lower label resize)
open RowRecursionChild (cap fits)
variable {M r d h w : ℕ}

/-- Exchange two complete buses, charging their padding wires. -/
theorem exchange {X : Type} (a b : X → Bus M) :
    Reach (fun x => ket (code (a x,b x)))
      (fun x => ket (join (code (b x)) (code (a x)))) (fee M) := by sorry

theorem split (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M) (w : ℕ) :
    Reach (fun x : Source M r d h w => ket (RectEncoder.input (label x)))
      (fun x => ket (join (lower r d h x)
        (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (4 * fee M) := by sorry

end FourierSchur.RecursionNodeSplit

end
end

-- Row Halving
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. All alphabets use one set of narrow tableau coefficients.
The equalities are on the physical paired-word registers, including both
length fields and the padded cells. No projection or normalization loss is
charged when the alphabet changes. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalving
open Model NandCompiler HalfRoute HalfOverlap
open InitLaunch (Domain)
open InitPromise (coeff)
open HalfPhysical (state)
open CutWidthProjection (Inputs Input)
open HeckeEncoding (Labels)
open InitCoherent (Length)
variable {M d r v : ℕ} {t g δ : ℝ}

def liftLabel (hr : r ≤ d) (p : Inputs M r v) : Inputs M d v :=
  ⟨p.1,InitHalving.jump hr p.2.val,p.2.property⟩

def amplitude (x : Domain M r v) (p : Inputs M r v) : ℂ :=
  coeff r x.val ⟨p.1,p.2.val⟩

/-- The coefficient identity before summing the kets, with no real-parameter
or width assumption on the word pair. -/
theorem at_pair (hr : r ≤ d) (t : ℝ) (x : Domain M r v)
    (i : Length M) (z : AlphabetMask.Pair i.val d) :
    (image M hr t *ᵥ coeff r x.val) ⟨i,z⟩ =
      ∑ p : Input i.val r v, amplitude x ⟨i,p⟩ *
        HeckeFactor.encode i.val d t z (InitHalving.jump hr p.val) := by sorry

theorem state_columns (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r v) :
    state hd hr t x =
      ∑ p : Inputs M r v, amplitude x p •
        AppendPort.column (by omega : 1 ≤ d) t (liftLabel hr p) := by sorry

theorem state_one (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) :
    state hd hr 1 x =
      ∑ p : Inputs M r v, amplitude x p •
        RectEncoder.output (by omega : 1 ≤ d) (AppendPort.label (liftLabel hr p)) := by sorry

theorem state_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Domain M r v) :
    ‖state hd hr t x‖ = 1 := by sorry

/-- Transfer the *same* change circuit to all length-coherent input vectors
and its dagger to their images. -/
theorem change (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : AppendPort.Change M d v (by omega) t g δ) :
    Routed (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ := by sorry

theorem change_both (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : AppendPort.Change M d v (by omega) t g δ) :
    RoutedBoth (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ := by sorry

end FourierSchur.RowHalving

end
end

-- Haar Expand Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.3. Coefficients of the full matrix Heisenberg evolution -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical

variable {k l g r : ℕ}

/-- Coefficient of tⁿ in the formal action of exp(itH) on a matrix. -/
def heisenbergCoeff (p : Pulse g r) (M : Form k l g r) (n : ℕ) : Form k l g r :=
  (Complex.I ^ n / (n.factorial : ℂ)) •
    (HaarPulse.ad (Matrix.scalar _ (p.H k l)) ^ n) M

theorem heisenberg_zero (p : Pulse g r) (M : Form k l g r) :
    heisenbergCoeff p M 0 = M := by sorry

theorem data_coeff (k l : ℕ) (p : Pulse g r) (n : ℕ) :
    heisenbergCoeff p (T' k l p) n =
      (Complex.I ^ n / (n.factorial : ℂ)) •
      ∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-Z k l p)^m.1 * (T' k l p * Z k l p ^ m.2)) := by sorry

/-- Formal integration for either set orientation, including the constant
and the normalization 1/(n+1). -/
theorem field_coeff (k l : ℕ) (p : Pulse g r) (q t h : Bool) (n : ℕ) :
    heisenbergCoeff p (fieldForm k l g r q t h) (n+1) =
      (((n:ℂ)+1)⁻¹ * Complex.I * fieldCoeff p q t h) •
      ((setProj g r (rowSet t)).lift k l *
        pinchForm (heisenbergCoeff p (T' k l p) n) *
        (setProj g r (colSet t)).lift k l) := by sorry

/-- The positive-degree coefficients vanish for every stationary field. -/
theorem stationary_coeff (k l : ℕ) (p : Pulse g r) (q t h : Bool)
    (hfixed : p.momentum = q ∨ h ≠ p.array) (n : ℕ) :
    heisenbergCoeff p (fieldForm k l g r q t h) (n+1) = 0 := by sorry

end FourierSchur.HaarExpand

end
end

-- Query Narrow Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The gate and digit counts for a controlled query to the full operator S -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (∀ x j, QueryNarrow.Supported w (v x j)) →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Evolve Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Projecting and assembling all the slot and spectator registers as one
simultaneous static circuit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerEvolve.Copies
open Model BitCircuit InteractionLayerRoute
variable {X : Type} {n m p : ℕ} {x : X → Bits n} {tag : X → Bits m}
  {u : X → SlotBits p}

theorem rows_build (l : List Slot) (ht : Copies x tag)
    (h : ∀ g ∈ l, Copies x (fun a => u a g)) :
    Copies x (fun a => rows p (u a) (tag a) l) := by sorry

theorem rows_tag (u : X → SlotBits p) (tag : X → Bits m) (l : List Slot) :
    Copies (fun a => rows p (u a) (tag a) l) tag := by sorry

theorem rows_get (u : X → SlotBits p) (tag : X → Bits m) {g : Slot} {l : List Slot} (h : g ∈ l) :
    Copies (fun a => rows p (u a) (tag a) l) (fun a => u a g) := by sorry

variable {A B : Type} [Encoding A] [Encoding B]

theorem restrict (h : Copies x tag) {Y : Type} (f : Y → X) :
    Copies (fun a => x (f a)) (fun a => tag (f a)) := by sorry

theorem prod {f : X → A} {g : X → B}
    (ha : Copies x (fun t => code (f t))) (hb : Copies x (fun t => code (g t))) :
    Copies x (fun t => code (f t,g t)) := by sorry

theorem back (f : X → A) (g : X → B) :
    Copies (fun t => code (f t,g t)) (fun t => code (g t)) := by sorry

theorem head_const (a : A) {f : X → B} (h : Copies x (fun t => code (f t))) :
    Copies x (fun t => code (a,f t)) := by sorry

theorem suffix (a : A) (f : X → B) :
    Copies (fun t => code (a,f t)) (fun t => code (f t)) := by sorry

end FourierSchur.InteractionLayerEvolve.Copies

end
end

-- Interaction Layer Evolve Prior
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Which rectangles have been executed at a prefix of a physical cut
schedule? This set depends on the coherent scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot table slotOf)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
variable {M d : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
  (z : Input (2*M) (keyBits (2*M) d))

def assigned (g : Slot) (a : Fin rs.length) :=
  g.j = (item rs a).I.card ∧
    ∃ i, InteractionLayerRoute.owner z g i ∧ (z i).1 = key e m (rs.get a)

def prior (L : List Slot) :=
  univ.filter fun a => ∃ g ∈ L, assigned e rs m z g a

variable {e rs m z} {o : S → Bool} {g q : Slot} {a b : Fin rs.length}

omit [Fintype S] in
theorem assigned_slot (hz : ∀ i, len z i ≤ M)
    (hg : assigned e rs m z g a) (hq : assigned e rs m z q a) : g = q := by sorry

omit [Fintype S] in
theorem assigned_index (hz : ∀ i, len z i ≤ M) (hl : Level m rs)
    (hs : Static rs) (hr : Regular o rs)
    (ha : assigned e rs m z g a) (hb : assigned e rs m z g b) : a = b := by sorry

omit [Fintype S] in
theorem prior_idle {L : List Slot} (hn : ¬∃ a, assigned e rs m z g a) :
    prior e rs m z (L ++ [g]) = prior e rs m z L := by sorry

theorem run_first {ι : Type} [DecidableEq ι] {p : ι → QueryCapacity.Rect S (Fin d)}
    (o : S → Bool) (h : QueryCapacity.Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = QueryPrecision.evolution (H o p i) D t * run o p D t U := by sorry

theorem prior_step (hz : ∀ i, len z i ≤ M) (hl : Level m rs)
    (hs : Static rs) (hr : Regular o rs) {L : List Slot} (hn : g ∉ L)
    (ha : assigned e rs m z g a) (D t : ℝ) (v : Sector S d) :
    run o (item rs) D t (prior e rs m z (L ++ [g])) v =
      QueryPrecision.evolution (H o (item rs) a) D t (run o (item rs) D t (prior e rs m z L) v) := by sorry

theorem prior_all (hz : ∀ i, len z i ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)
    {sizes : Finset ℕ} (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes) (x : S → Fin d)
    (hx : encode e rs m (x ∘ e) = z) (D t : ℝ) (v : Sector S d) :
    run o (item rs) D t (prior e rs m z (table M sizes)) v x =
      run o (item rs) D t univ v x := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract both controls of a physical slot from the capacity-sort output.
Vacant slots contain a normalized zero-letter word, never a zero vector. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryScan (Input len)
open QueryCapacityPack QueryCapacity QueryPhysical InteractionLayerLayout
open Model
open NandCompiler (zeros)
variable {M w d t n r b p D : ℕ} {g : Slot} {i : Fin (2*M)}

def vacant (g : Slot) : g.Data :=
  ⟨false,zeros g.K,zeros g.K,
    if h : 0 < g.j then EuclideanSpace.single (firstWord g.K h) 1 else 0⟩

theorem vacant_good (D : ℕ) (g : Slot) : (vacant g).good D := by sorry

theorem vacant_still (p D : ℕ) (s : Bool → ℝ) (g : Slot) :
    (vacant g).after p D s = (vacant g).before p s := by sorry

def occupied (z : Input (2*M) w) (i : Fin (2*M)) (g : Slot) (neg : Bool) (v : Words g.K g.j) :
    g.Data := ⟨neg,mask z i g.K false,mask z i g.K true,v⟩

variable {key : Seq (2*M) d → Input (2*M) w} {u : Seq (2*M) d}
  {α : Fin (2*M) → ℕ} {neg : Fin (2*M) → Bool}

def loadSlot (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (α : Fin (2*M) → ℕ) (neg : Fin (2*M) → Bool) (g : Slot)
    (v : Fin (2*M) → Words g.K g.j) : g.Data :=
  if h : ∃ i, owner (key u) g i ∧ α i = g.j then
    ⟨neg h.choose,fun p => (readCell key τ u g p).1.1,fun p => (readCell key τ u g p).2.1,
      v h.choose⟩
  else vacant g

theorem load_eq (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M) (hi : owner (key u) g i)
    (ha : α i = g.j) (v : Fin (2*M) → Words g.K g.j) :
    loadSlot key τ u α neg g v = occupied (key u) i g (neg i) (v i) := by sorry

theorem load_good (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M)
    {v : Fin (2*M) → Words g.K g.j}
    (hv : ∀ i, owner (key u) g i → α i = g.j → (occupied (key u) i g (neg i) (v i)).good D) :
    (loadSlot key τ u α neg g v).good D := by sorry

variable {X I : Type} [Fintype I]

def loadBank (key : Seq (2*M) d → Input (2*M) w) (τ : I → Bits t) (u : I → Seq (2*M) d)
    (α : I → Fin (2*M) → ℕ) (neg : I → Fin (2*M) → Bool)
    (v : ∀ g : Slot, I → Fin (2*M) → Words g.K g.j) : BankData I :=
  fun g l => loadSlot key (τ l) (u l) (α l) (neg l) g (v g l)

theorem packed_layout {sizes : Finset ℕ} (p b : ℕ) (s : Bool → ℝ) (hs : ∀ c, |s c| ≤ 1)
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (key : Seq (2*M) d → Input (2*M) w) (τ : I → Bits t) (u : I → Seq (2*M) d)
    (α : I → Fin (2*M) → ℕ) (neg : I → Fin (2*M) → Bool)
    (v : ∀ g : Slot, I → Fin (2*M) → Words g.K g.j) (z : I → Space n)
    (hz : ∀ l x, len (key (u l)) x ≤ M)
    (hv : ∀ g ∈ table M sizes, ∀ l i, owner (key (u l)) g i → α l i = g.j →
      (occupied (key (u l)) i g (neg l i) (v g l i)).good D) (a : X → I → ℂ) :
    QuerySegmentsBank.Layout p M r D b (0+BitCircuit.width (QueryPhysical.Raw (2*M) b))
      (fun x => ∑ l, a x l • start p s (loadBank key τ u α neg v) z (table M sizes) l)
      (fun x => ∑ l, a x l • finish p D s (loadBank key τ u α neg v) z (table M sizes) l) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A full-alphabet row in physical order. Replacing one padded subword
changes precisely its own slot and leaves all other wires fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical
open NandCompiler (ket zeros)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
open InteractionLayerEvolve (word full control fixed_word occupied_word)
open ElementaryFixed (quant)
open BitCircuit (code)
variable {S : Type} {n M w d K p j : ℕ} {i : Fin (2*M)} {z : Input (2*M) w}

def timeCtrl (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (i : Fin (2*M)) (K : ℕ)
    (neg : Fin (2*M) → Bool) := control z i K (quant p (s (neg i))) (neg i)

def fullBits (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d) : SlotBits p :=
  fun g => if h : ∃ i, owner z g i then
    if hd : d = g.j then
      let bits : Bits (wiresCount p g.K d) :=
        code (timeCtrl p s z h.choose g.K neg,word z h.choose e g.K blank x)
      fun l => bits (Fin.cast (congrArg (wiresCount p g.K) hd.symm) l)
    else zeros _
  else zeros _

variable (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (x : S → Fin d)

theorem fullBits_hit (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i) :
    fullBits p s z e blank neg x ⟨K,d,j⟩ =
      code (timeCtrl p s z i K neg,word z i e K blank x) := by sorry

theorem fullBits_same (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i)
    (u : Tableaux.Word (K+K) d) (g : Slot) (hne : g ≠ ⟨K,d,j⟩) :
    fullBits p s z e blank neg ((full z i e K blank x).restore u) g =
      fullBits p s z e blank neg x g := by sorry

theorem fullBits_replace (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i)
    (u : Tableaux.Word (K+K) d) (hu : (full z i e K blank x).Padded u) :
    fullBits p s z e blank neg ((full z i e K blank x).restore u) ⟨K,d,j⟩ =
      code (timeCtrl p s z i K neg,u) := by sorry

variable [Fintype S] [DecidableEq S]

def fullFrame (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (tag : Bits n) (v : Sector S d) :=
  ∑ x, v x • ket (rows p (fullBits p s z e blank neg x) tag (table M {d}))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Idle singleton rows contain a single real site and no second arm. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Finset QueryPhysical InteractionLayerEvolve
open QueryScan (Input freq)
open InteractionLayerLayout (act fits_empty)
variable {M w d K p D : ℕ} {i : Fin (2*M)} {z : Input (2*M) w}

theorem freq_idle {S : Type} [DecidableEq S] {e : Fin (2*M) ≃ S} {x : S → Fin d}
    (ha : Arms z i e x {e i} ∅ univ) :
    freq z i false ≤ 1 ∧ freq z i true = 0 := by sorry

theorem idle_bound (h : freq z i false ≤ 1) (t : ElementaryFixed.W p) :
    (left (control z i K t false)).card ≤ 1 := by sorry

theorem idle_right (h : freq z i true = 0) (t : ElementaryFixed.W p) :
    right (control z i K t false) = ∅ := by sorry

theorem idle_good (hD : 0 < D) (h : freq z i false ≤ 1 ∧ freq z i true = 0) (v : Words K d) :
    Packet.good D ⟨false,mask z i K false,mask z i K true,v⟩ := by sorry

theorem idle_act (h : freq z i true = 0) (t : ElementaryFixed.W p) (s : ℝ) (v : Words K d) :
    act D (control z i K t false) s v = v := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dyadic rank of every representative is computed by a second
segmented scan on one eligibility bit. The lookup key includes that bit,
so a non-representative can never answer a live slot query. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks pair)
open RoutingCircuit BitCircuit
variable {M w K : ℕ} {z : Input (2*M) w} {g : Slot} {i : Fin (2*M)}

def classKey (z : Input (2*M) w) (K : ℕ) : Input (2*M) 0 :=
  fun i => (0,eligible (shell z) (stride K) i)

def ticket (z : Input (2*M) w) (K : ℕ) (i : Fin (2*M)) :=
  ((classKey z K i).2,pos (marks (classKey z K)) i)

theorem slot_class (hz : ∀ k, QueryScan.len z k ≤ M) (hk : K ∈ buckets M) :
    (classKey z K i).2 = true ↔ pair z i = i ∧ box z i = K := by sorry

theorem ticket_pos (h : (classKey z K i).2 = true) :
    (ticket z K i).2.val = CapacityOrder.rank (shell z) (stride K) i := by sorry

theorem ticket_owner (hz : ∀ k, QueryScan.len z k ≤ M) (hk : g.K ∈ buckets M)
    (hg : g.index < 4*M/g.K) :
    ticket z g.K i = (true,idx (2*M) g.index) ↔ owner z g i := by sorry

theorem bit_formula (z : Input (2*M) w) (K : ℕ) (i : Fin (2*M)) :
    (!decide ((row (marks z) i).val < i.val) &&
      Primitives.inBin (stride K) (len (marks z) i).val) = (classKey z K i).2 := by sorry

def rankFee (n w : ℕ) :=
  n * QueryScan.rate n w + n * (12*CapacityCircuit.bits n+25) + n * QueryScan.rate n 0

theorem class_from (M w K : ℕ) :
    From (@marks (2*M) w) (fun z => classKey z K) ((2*M)*(12*CapacityCircuit.bits (2*M)+25)) := by sorry

theorem append_copy {X A B : Type} [Encoding A] [Encoding B]
    {a : X → A} {b : X → B} {s : ℕ} (h : From a b s) :
    From a (fun x => (a x,b x)) s := by sorry

theorem wire_after {X A B C : Type} [Encoding A] [Encoding B] [Encoding C]
    {a : X → A} {b : X → B} {c : X → C} {s : ℕ} (h : From a b s) (hw : From b c 0) :
    From a c s := by sorry

theorem ticket_wires (M K w : ℕ) :
    From (fun z : Input (2*M) w => (classKey z K,marks (classKey z K)))
      (fun z => ticket z K) 0 := by sorry

theorem ticket_from (M w K : ℕ) :
    From (fun z : Input (2*M) w => z) (fun z => ticket z K) (rankFee (2*M) w) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A cut splits words into fibers of its complete reversible key. The
alphabet dictionary and physical slot are fixed inside one such fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel
open QueryCapacityPack (Sector)
open Tableaux (Word)
open QueryScan (Input)
variable {S : Type} [Fintype S] [DecidableEq S] {M K d j m : ℕ}
  {rs : Layer S d} {r : Item S d} {e : Fin (2*M) ≃ S}
  {z : Input (2*M) (keyBits (2*M) d)} {i : Fin (2*M)}
  {α : Fin j ↪ Fin d} (u : Fin j)
  (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs)
  (hi : (z i).1 = key e m r) (hα : univ.map α = r.1.I)

def fiber (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
    (z : Input (2*M) (keyBits (2*M) d)) (x : S → Fin d) :=
  encode e rs m (x ∘ e) = z

include hl hs hr hi
theorem fiber_hit {x : S → Fin d} (hx : fiber e rs m z x) {l : Fin (2*M)}
    (hl' : (z l).1 = (z i).1) : Hit e (x ∘ e) l r := by sorry

theorem fiber_arms {x : S → Fin d} (hx : fiber e rs m z x) :
    Arms z i e x r.1.A r.1.B r.1.I := by sorry

include hα
theorem fiber_ready (x : S → Fin d) (hx : fiber e rs m z x) (y : S → Fin d) (K : ℕ) :
    (chart z i e K α y u).Ready x := by sorry

theorem fiber_closed (y : S → Fin d) (K : ℕ) :
    (chart z i e K α y u).Closed (fiber e rs m z) := by sorry

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem fiber_expand (y : S → Fin d) (K : ℕ) (v : Sector S d) (f : (S → Fin d) → E) :
    (∑ x : {x // fiber e rs m z x}, v x.val • f x.val) =
      ∑ a : (chart z i e K α y u).Kept (fiber e rs m z), ∑ w : Word (K+K) j,
        (chart z i e K α a.val u).slice v w • f ((chart z i e K α a.val u).restore w) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Idle singleton records keep their letter. Their second physical mask
is empty and the first mask has only its initial position enabled. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
open QueryPhysical (left right fits)
variable {M n d K p : ℕ} {P Q : Fin n → Finset (Sites M)}
    {e : Fin (2*M) ≃ Sites M} {i : Fin (2*M)}

theorem idle_arms (hn : ¬ ∃ l, e i ∈ P l ∪ Q l) (x : Sites M → Fin d) :
    Arms (rotationKey e P Q) i e x {e i} ∅ univ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each occupied group of a rotation acts on the stable subword read
from that group. The order of other disjoint groups is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
variable {M n d K p : ℕ} {P Q : Fin n → Finset (Sites M)}
    {b : Bool} {e : Fin (2*M) ≃ Sites M}

theorem rotation_pulse (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l)
    (hK : QueryScan.len (rotationKey e P Q) i ≤ K) (blank : Fin d)
    (x : Sites M → Fin d) (t : ElementaryFixed.W p) (D : ℕ) (s : ℝ)
    (v : Sector (Sites M) d) :
    let z := rotationKey e P Q
    let c := full z i e K blank x
    c.slice (QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v) =
      InteractionLayerLayout.act D (control z i K t false) s (c.slice v) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Steps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assigning actual scan rows to the listed occurrences of the physical
slot requests. Labels of unused sites select the identity operator. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
open InteractionLayerRoute (Slot slotOf table)
variable {M n d D : ℕ} (e : Fin (2*M) ≃ Sites M)
    (P Q : Fin n → Finset (Sites M)) {b : Bool}

def group (g : Slot) : Option (Fin n) :=
  if h : ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i then
    (owner e P Q h.choose).getLeft?
  else none

def rotStep (g : Slot) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :=
  match group e P Q g with
  | none => v
  | some l => QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v

variable {e P Q} {g : Slot} {i : Fin (2*M)} {l : Fin n}

theorem group_eq (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) :
    group e P Q g = (owner e P Q i).getLeft? := by sorry

theorem group_hit (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) (hl : e i ∈ P l ∪ Q l) :
    group e P Q g = some l := by sorry

theorem rotStep_hit (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i) (hl : e i ∈ P l ∪ Q l)
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rotStep e P Q g D s v = QueryPrecision.evolution (H Prod.fst (rects P Q d) l) D s v := by sorry

theorem rotStep_idle (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (hi : InteractionLayerRoute.owner (rotationKey e P Q) g i)
    (hl : ¬ ∃ l, e i ∈ P l ∪ Q l) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rotStep e P Q g D s v = v := by sorry

theorem rotStep_empty (hn : ¬ ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i)
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) : rotStep e P Q g D s v = v := by sorry

theorem group_witness (hg : group e P Q g = some l) :
    ∃ i, InteractionLayerRoute.owner (rotationKey e P Q) g i ∧ owner e P Q i = .inl l := by sorry

theorem group_unique (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {r : Slot} (hg : group e P Q g = some l) (hr : group e P Q r = some l)
    (hd : g.j = r.j) : g = r := by sorry

theorem group_all (h : Separated P Q) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (d : ℕ) (l : Fin n) (s : Sites M) (hs : s ∈ P l) :
    ∃ g ∈ table M {d}, group e P Q g = some l := by sorry

def chosen (e : Fin (2*M) ≃ Sites M) (P Q : Fin n → Finset (Sites M)) (L : List Slot) :=
  univ.filter fun l => ∃ g ∈ L, group e P Q g = some l

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every partial product of the split pulse stays in the parent sector. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset InteractionLayerRoute QuerySegmentsTemplate QuerySegmentsParents
open QuerySegmentsStatic QueryFlow TransportBlocks
open QueryKey (Layer Item Hit encode Static)
variable {S : Type} [Fintype S] [DecidableEq S] {M K d w D m : ℕ}
    {rs : Layer S d} {o : S → Bool} {e : Fin (2*M) ≃ S}

theorem cut_stable (hr : Regular o rs) (i : Fin rs.length) (D t : ℝ)
    (u : Sector (sector e rs w)) : ∃ v : Sector (sector e rs w),
    QueryPrecision.evolution (H o (item rs) i) D t (embed e _ u) = embed e _ v := by sorry

theorem run_cut (hr : Regular o rs) (D t : ℝ) (U : Finset (Fin rs.length))
    (u : Sector (sector e rs w)) : ∃ v : Sector (sector e rs w),
    run o (item rs) D t U (embed e _ u) = embed e _ v := by sorry

theorem cut_fits (hr : Regular o rs) (hs : Static rs) (hl : QueryCutLevel.Level m rs)
    (x : S → Fin d) (i : Fin (2*M)) (a : Fin rs.length)
    (hi : Hit e (x ∘ e) i (rs.get a))
    (hK : QueryScan.len (encode e rs m (x ∘ e)) i ≤ K) (neg : Bool)
    (hw : w ≤ D) (t : ℝ) (U : Finset (Fin rs.length)) (u : Sector (sector e rs w)) :
    let z := encode e rs m (x ∘ e)
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (cutChart e rs m x i K).slice (run o (item rs) D t U (embed e _ u))⟩ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Live rotation packets at every intermediate subset of a sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity InteractionLayerRoute
open PrefixCoordinates (Sites)
open QueryFlow (embed coord Sector)
variable {M n d K w D : ℕ} {P Q : Fin n → Finset (Sites M)}
    {b : Bool} {e : Fin (2*M) ≃ Sites M}

theorem run_zone (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (D t : ℝ) (U : Finset (Fin n)) (u : Sector (zoneSpace e (zone M b) d w)) :
    ∃ u' : Sector (zoneSpace e (zone M b) d w),
      run Prod.fst (rects P Q d) D t U (embed e _ u) = embed e _ u' := by sorry

theorem turn_fits (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l)
    (hK : QueryScan.len (rotationKey e P Q) i ≤ K) (blank : Fin d)
    (x : Sites M → Fin d) (hw : w ≤ D) (t : ℝ) (U : Finset (Fin n))
    (u : Sector (zoneSpace e (zone M b) d w)) :
    let z := rotationKey e P Q
    Packet.good D ⟨false,mask z i K false,mask z i K true,
      (chart z i e K (Function.Embedding.refl _) x blank).slice (run Prod.fst (rects P Q d) D t U (embed e _ u))⟩ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Digits Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single precision suffices at all recursive levels. Work in absolute
operator norm, including the entire ancilla bank. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.SmallDigits
open Model
open SmallGrowth (errorLayer)
open SmallCornersBits (cap)
open SmallLayer (calls)
variable {n j k D : ℕ}

theorem per_stage (h : j+1 ≤ n) (p : ℕ) :
    errorLayer j p p ≤ 256 * n^2 * ((2:ℝ)^p)⁻¹ := by sorry

theorem total_loss (h : k+1 ≤ n) (p : ℕ) :
    loss p p (k+1) ≤ (k:ℝ) * (256*n^2*((2:ℝ)^p)⁻¹) := by sorry

theorem accuracy (k D : ℕ) :
    loss (precision (k+1) D) (precision (k+1) D) (k+1) ≤ ((2:ℝ)^D)⁻¹ := by sorry

theorem implement (k D : ℕ) :
    let p := precision (k+1) D
    Fourier (k+1) (space p p (k+1)) (cost p p (k+1)) (((2:ℝ)^D)⁻¹) := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Cost Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common width and gate scale at all smaller positive lengths.
The new terms involving the precision alone enter the width additively. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits blocks)
open SmallRows (scale storeSize opSize)
open LabelConversion (digits)
variable {n L i k : ℕ}

theorem basics (hn : 1 ≤ n) (h : bits n ≤ L) :
    n ≤ memory n L ∧ poly L ≤ memory n L ∧ memory n L ≤ 2*work n L ∧
    poly L ≤ work n L ∧ n ≤ work n L := by sorry

theorem bits_le (hi : i ≤ n) : bits i ≤ bits n := by sorry

theorem block_le (hi : i ≤ n) (h : bits n ≤ L) : blocks i ≤ block L := by sorry

theorem store_bound (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    storeSize i ≤ 6*memory n L ∧ storeSize i ≤ n * span L := by sorry

theorem op_bound (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    opSize i ≤ work n L := by sorry

theorem test_base (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    i+blocks i ≤ 2*memory n L ∧ blocks i ^ 2 * (i+blocks i) ≤ work n L := by sorry

end FourierSchur.SmallCost

end
end

-- Small Uniform Logic TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary TM2 descriptions of the NOT, controlled NOT and square-root gates -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

def Printed (U : UnitaryOn n) :=
  ∃ A : Ix → Numerators n, Fast A ∧ ∀ i, Accurate U (A i) i.val

theorem print_perm (σ : Equiv.Perm (Bits n)) : Printed (perm σ) := by sorry

theorem print_scalar (z : ℂ) (hz : z = 0 ∨ z = 1 ∨ z = α ∨ z = β) :
    Printable (fun _ : Ix => z.re) ∧ Printable (fun _ : Ix => z.im) := by sorry

theorem root_values (U : UnitaryOn 2) (a b : ℂ)
    (ha : a = α ∨ a = β) (hb : b = α ∨ b = β) (hs : a+b = 1)
    (he : ∀ x : Space 2, U x = a • x + b • perm cx x) :
    Printed U := by sorry

theorem print_rootX : Printed rootX := by sorry

theorem print_rootXBack : Printed rootXBack := by sorry

variable {w : ℕ → ℕ} {i j k : ∀ q, Fin (w q)}

theorem uniform_single (g : ∀ q, Gate (w q)) (hw : Fast w)
    (s : ℕ × Ix → Tape) (hs : Fast s)
    (h : ∀ q p, Describes p (g q) (s (q,⟨p⟩))) :
    Uniform parameters w (fun q => [g q]) := by sorry

theorem uniform_two (U : UnitaryOn 2) (h : Printed U)
    (hw : Fast w) (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val))
    (hij : ∀ q, i q ≠ j q) :
    Uniform parameters w (fun q => [localGate (pair (i q) (j q) (hij q)) (.inr rfl) U]) := by sorry

theorem describe_not (i : Fin n) (A : Numerators 1) (h : Accurate (perm (flipPerm 0)) A p) :
    Describes p (bitNot i) (recordOne i.val A) := by sorry

theorem uniform_not (hw : Fast w) (hi : Fast (fun q => (i q).val)) :
    Uniform parameters w (fun q => [bitNot (i q)]) := by sorry

theorem uniform_triple (hw : Fast w) (hi : Fast (fun q => (i q).val))
    (hj : Fast (fun q => (j q).val)) (hk : Fast (fun q => (k q).val))
    (hij : ∀ q, i q ≠ j q) (hik : ∀ q, i q ≠ k q) (hjk : ∀ q, j q ≠ k q) :
    Uniform parameters w (fun q => triple (i q) (j q) (k q) (hij q) (hik q) (hjk q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, lines 3 and 4. Lift the actual parameter change under
the sparse path and apply a clean split and a strict length test. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model RectShift AppendInsert BitCircuit
open RowCut (Words)
variable {M r d h w Δ : ℕ} {t A C L G δ : ℝ}

theorem shift (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : AppendPort.Change M (r+d) w hu t G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (start hu 1) (start hu t) G δ := by sorry

def splitPrice (M : ℕ) := 2 * AppendRoute.fee M + 5000*M*(Nat.clog 2 (M+1)+1)

theorem prefix_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := CutWidth.cutoff M (r+2*Δ) w
    Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start (by omega) t)
      (ideal (by omega) t v) (splitPrice M) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 7. Physical split words for the enlarged alphabet.
The only shared data are the full length and the two retained masks.
Both residual words carry their own length on capacity-M registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionTail
open Model NandCompiler BitCircuit AppendInsert
open RowRecursionSplit (marks)
open RowRecursion (liftWords lift_norm)
open CutLaw (act)
open RowCut (Words)
variable {M r c d h w : ℕ} {t : ℝ}

abbrev TagReg (M : ℕ) := Fin (M+1) × Bus M

def clock (i : Slots M r c) : TagReg M :=
  (i.1,marks M c i.2.1.2.1,marks M c i.2.1.2.2)

def lengthField (i : Slots M r c) : Fin (M+1) :=
  ⟨i.2.1.1.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.2.1.1.isLt) i.1.isLt⟩

def bits (hc : 1 ≤ c) (i : Slots M r c) :=
  NandCompiler.join (code (clock i))
    (NandCompiler.join (RectOne.variableWord hc (lengthField i) i.2.2.1)
      (RectOne.variableWord hc (lengthField i) i.2.2.2))

theorem bits_inj (hc : 2 ≤ c) (hs : r+c ≤ 2*M) :
    Function.Injective (bits (M:=M) (r:=r) (c:=c) (by omega)) := by sorry

def state (hc : 1 ≤ d+h) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (bits hc) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ))

def target (hs : 1 ≤ r+(d+h)) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)

theorem full_norm (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    ‖CutLaw.full M w r d h t ψ‖ = ‖ψ‖ := by sorry

theorem state_norm (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖state (by omega) t ψ‖ = ‖ψ‖ := by sorry

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Extend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1. Carry the lower pair of paths as spectators through
the upper recursive call. Restore its capacity before the extension. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeRows
open Model NandCompiler RectShift
open AppendInsert (Source restrict)
open AppendPort (label lower resize)
open RowRecursionChild (Encoder fits cap restore)
variable {m M r d h w : ℕ} {G H δ ε : ℝ}

theorem upper (hu : 1 ≤ r+d) (h : ℕ) (hδ : 0 ≤ δ)
    (he : Encoder M (r+d) w hu G δ) :
    Move (fun x : Source M r d h w => ket (join (lower r d h x)
      (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (fun x => front (lower r d h x) (RectEncoder.output hu (label (restrict r d h x))))
      (G+RowRecursionBoundary.price M (cap M (r+d) w) (r+d)) δ := by sorry

def charge (M u w : ℕ) (G H : ℝ) : ℝ :=
  4*(AppendRoute.fee M : ℝ) + (G + RowRecursionBoundary.price M (cap M u w) u) + H

theorem extend (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M)
    (hm : M = min m ((r+(d+h))*w)) (hδ : 0 ≤ δ)
    {hu' : 1 ≤ r+d} {hs' : 1 ≤ r+(d+h)}
    (he : Encoder M (r+d) w hu' G δ) (hx : AppendPort.Extension M r d h w hu' hs' H ε) :
    ∀ hy : 1 ≤ r+(d+h), Encoder m (r+(d+h)) w hy (charge M (r+d) w G H) (δ+ε) := by sorry

end FourierSchur.RecursionNodeRows

end
end

-- Row Halving End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Terminal readout in Algorithm 5.3. V is the direct sum of the physical
permutation encoders of (5.1), without any external flags or masks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalving
open Model NandCompiler RectShift
open HalfPhysical (state)
open InitLaunch (Domain)
open CutWidthProjection (Inputs)
open InitCoherent (Length)
open RectRegisters (A)
variable {M r d h v : ℕ} {g δ : ℝ}

def permutation (hd : 2 ≤ r) (x : Domain M r v) : Space (A M r + A M r) :=
  GateBounds.load (HalfRoute.enc M r hd)
    (Matrix.blockDiagonal' (fun i : Length M => HeckePermutation.V i.val r) *ᵥ x.val.val)

theorem target (hd : 2 ≤ r) (x : Domain M r v) :
    state hd le_rfl 1 x = permutation hd x := by sorry

theorem target_norm (hd : 2 ≤ r) (x : Domain M r v) : ‖permutation hd x‖ = 1 := by sorry

theorem empty_source (hd : 2 ≤ r+d) (h : ℕ) (x : Domain M (r+d) v) :
    (∑ p : Inputs M (r+d) v, amplitude x p •
      front (AppendPort.lower r d h (AppendPort.weaken r d h p))
        (RectEncoder.output (by omega : 1 ≤ r+d)
          (AppendPort.label (AppendInsert.restrict r d h (AppendPort.weaken r d h p))))) =
    front (zeros (BitCircuit.width (AppendInsert.Bus M))) (permutation hd x) := by sorry

theorem extended (_hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h)) (x : Domain M (r+d) v) :
    (∑ p : Inputs M (r+d) v, amplitude x p •
      RectEncoder.output (by omega : 1 ≤ r+(d+h))
        (AppendPort.label (AppendPort.weaken r d h p))) =
      state hs (by omega) 1 x := by sorry

def prefixPrice (M j : ℕ) :=
  A M j + A M j + BitCircuit.width (AppendInsert.Bus M)

/-- Specialize the actual row-extension circuit to empty lower rows, then
reverse that circuit and dispose of the empty physical path registers. -/
theorem readout (hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h))
    (he : AppendPort.Extension M r d h v (by omega) (by omega) g δ) :
    RoutedBoth (fun x : Domain M (r+d) v => state hs (by omega) 1 x)
      (permutation hd) (g + prefixPrice M (r+d)) δ := by sorry

end FourierSchur.RowHalving

end
end

-- Row Halving Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, lines 5-11. The dyadic schedule shares the original
Fourier label register. Each step returns to t=1 so successive steps may
use different parameters. Every upper and lower change is priced separately. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowHalving
open InitSchedule (size)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {M v r d B j b J : ℕ} {A C L g g' : ℝ}

def loss (A L : ℝ) := Real.exp (-A*L)
def stepFee (M b : ℕ) (g g' : ℝ) := g + ((200000*M*(b+1) : ℕ) : ℝ) + g'

theorem one_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : AppendPort.Change M (2*j) v (by omega) (parameter B j L) g (loss A L))
    (low : AppendPort.Change M j v (by omega) (parameter B j L) g' (loss A L)) :
    Routed (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) := by sorry

theorem base_le (d i : ℕ) : d ≤ size d i := by sorry

theorem size_next (d i : ℕ) : size d (i+1) = 2 * size d i := by sorry

def price (M b : ℕ) (G H : ℕ → ℝ) (J : ℕ) :=
  ∑ i ∈ Finset.range J, stepFee M b (G i) (H i)

def Calls (M v B d : ℕ) (A L : ℝ) (G H : ℕ → ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    AppendPort.Change M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) (loss A L) ∧
    AppendPort.Change M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (H i) (loss A L)

theorem cast_alphabet {d' n : ℕ} {hd : 2 ≤ d} {hd' : 2 ≤ d'} {hr : r ≤ d} {hr' : r ≤ d'}
    {y : Domain M r v → Model.Space n} {g δ : ℝ} (he : d = d') :
    Routed (state hd' hr' 1) y g δ → Routed (state hd hr 1) y g δ := by sorry

theorem halving_loop (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ d) (hw : size d J + M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (G H : ℕ → ℝ) (calls : Calls M v B d A L G H J hd) :
    Routed (fun x : Domain M r v =>
        state (hd.trans (base_le d J)) (by have := base_le d J; omega) 1 x)
      (state hd (by omega) 1) (price M b G H J)
      (J * (loss A L + loss A L + loss A L)) := by sorry

end FourierSchur.RowHalving

end
end
