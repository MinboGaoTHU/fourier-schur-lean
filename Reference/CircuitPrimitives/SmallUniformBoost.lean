import Reference.Recursion.RecursionNodeTreeCost
import Reference.RowOperations.RowRecursionPathRead
import Reference.Interactions.SharePulse
import Reference.Interactions.NextBandFinish
import Reference.Recursion.RecursionNodeBatch
import Reference.Interactions.AlphabetTransport
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Interactions.ShareNarrow
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Interactions.ApproximateDesigns
import Reference.RowOperations.RowHalvingPaidAssembly

-- Small Uniform Boost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An actual list for amplification and exact interpretation on the full clean subspace -/
set_option autoImplicit false
set_option maxHeartbeats 130000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallReflectionTM (reflect reflect_run reflect_length uniform_reflect)
open SmallReflection (phase)
open SmallAmplify (program run_program)
open SmallLayer (Vec before src dst first goal calls walkCost aux)
open SmallCycleControl (wires bits)

def boost (c : Circuit n) (S D : Circuit (n+(1+a))) (p : ℕ) :=
  program (widen (Nat.le_add_right _ (1+a)) c) (reflect true S) (reflect false D) p

theorem boost_run {g f : Bits n → Bool} {S D : Circuit (n+(1+a))}
    (hs : Sets g S) (hd : Sets f D) (c : Circuit n) (p : ℕ) (x : Space n) :
    run (boost c S D p) (clean n (1+a) x) =
      clean n (1+a) ((SmallAmplify.step (run c) (phase g true) (phase f false))^[p] (run c x)) := by sorry

theorem boost_cost {G s d : ℕ} {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hc : c.length ≤ G) (hs : S.length ≤ s) (hd : D.length ≤ d) (p : ℕ) :
    (boost c S D p).length ≤ (2*p+1)*G + p*((2*s+1)+(2*d+1)) := by sorry

theorem uniform_boost {w t v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    {S D : ∀ q, Circuit (w q+(1+t q))} (hw : Fast w) (ht : Fast t)
    (hc : Uniform parameters w C)
    (hs : Uniform parameters (fun q => w q+(1+t q)) S)
    (hd : Uniform parameters (fun q => w q+(1+t q)) D)
    (hv : Fast v) (hv' : ∀ q, 1 ≤ v q) :
    Uniform parameters (fun q => w q+(1+t q)) (fun q => boost (C q) (S q) (D q) (v q)) := by sorry

theorem boost_accuracy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X Y : E →ₗᵢ[ℂ] Space n} {g f : Bits n → Bool} {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hs : Sets g S) (hd : Sets f D)
    (hx : SmallReflection.Range X f) (hy : SmallReflection.Range Y g)
    (hc : SmallAmplify.Accuracy (run c) X Y p δ) (hr : 1 ≤ p) (x : E) :
    ‖run (boost c S D p) (clean n (1+a) (X x)) - clean n (1+a) (Y x)‖ ≤ 8*p*δ*‖x‖ := by sorry

theorem lift_stage {δ : ℝ} {hx : before k ≤ N} {hy : wires k ≤ N} {c : Circuit (N+t)}
    (hc : ∀ x, ‖run c (clean N t (src hx x)) - clean N t (dst hy x)‖ ≤ δ * ‖x‖) :
    StageExec k c δ := by sorry

theorem boost_exec {δ : ℝ} (hδ : 0 ≤ δ) (hx : before k < N) (hy : wires k < N)
    {Q : PathTest (k+1)} {P : PathTest k} (hq : PathValid (k+1) Q) (hp : PathValid k P)
    {c : Circuit N}
    (hc : SmallAmplify.Accuracy (run c) (src hx.le) (dst hy.le) (calls k) δ) :
    StageExec k (boost c (destCheck hy Q) (sourceCheck hx P) (calls k)) (8*calls k*δ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact input/output boundaries and the two physical passes of Young diagram growth -/
set_option autoImplicit false
set_option maxHeartbeats 140000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (registers wires budget)
open SmallGrowth (bankSize widthLayer room mapRoom mapCost loss loss_nonneg intermediate)
open SmallLayer (before src branched Vec)
open SmallFourier (branch)
open SmallYoung (input)
open SmallCornersBits (cap)
open Tableaux (FourierLabel)
open BitCircuit (width)

theorem label_mono (k : ℕ) : labelBits k ≤ labelBits (k+1) := by sorry

theorem budget_pos (k p : ℕ) : 0 < budget k p := by sorry

theorem wiring_bound (k L p : ℕ) : cycleWidth k p ≤ widthLayer k L p := by sorry

theorem output_space (k L p : ℕ) : wires k < widthLayer k L p := by sorry

theorem input_space (k L p : ℕ) : before k < widthLayer k L p := by sorry

theorem growth_fits (k L p : ℕ) : SmallGrowth.room k L ≤ bankSize k L p := by sorry

theorem old_fits (k L p : ℕ) : labelBits k ≤ bankSize k L p := by sorry

theorem mid_fits (k L p : ℕ) : width (SmallGrowth.Input k) ≤ bankSize k L p := by sorry

theorem new_fits (k L p : ℕ) : labelBits (k+1) ≤ bankSize k L p := by sorry

def InitialPass (k L : ℕ) (hi : labelBits k ≤ n) (hm : width (SmallGrowth.Input k) ≤ n)
    (a : Circuit n) : Prop :=
  a.length ≤ SmallColumn.labelCost k L ∧ ∀ z : FourierLabel k → ℂ,
    ‖run a (ReachPad hi (input z)) - ReachPad hm (SmallGrowth.intermediate z)‖ ≤
      loss k L * ‖(WithLp.toLp 2 z : SmallGrowth.Vector k)‖

def MapPass (k : ℕ) (hm : width (SmallGrowth.Input k) ≤ n) (ho : labelBits (k+1) ≤ n)
    (c : Circuit n) : Prop :=
  c.length ≤ mapCost k ∧ ∀ z : FourierLabel k → ℂ,
    run c (ReachPad hm (SmallGrowth.intermediate z)) = ReachPad ho (input (branch z))

theorem initial_pass {L : ℕ} (hk : 0 < k) (h : cap k ≤ 2^L)
    (hn : SmallGrowth.room k L ≤ n) (hi : labelBits k ≤ n) (hm : width (SmallGrowth.Input k) ≤ n) :
    ∃ a, InitialPass k L hi hm a := by sorry

theorem map_pass (hk : 0 < k) {L : ℕ} (hn : SmallGrowth.room k L ≤ n)
    (hm : width (SmallGrowth.Input k) ≤ n) (ho : labelBits (k+1) ≤ n) :
    ∃ c, MapPass k hm ho c := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Units
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matrix units and strict flags on each physically routed subword -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace HaarPair Collective Finset Tableaux WordCasimir
open HaarTail PulseCoordinate SiteWidth
open scoped Classical InnerProductSpace Matrix ComplexConjugate
attribute [local instance 9000] space_complete
variable {k l g r d : ℕ}

open DigitalPulse (unitMatrix)

theorem takeLeft_flag (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (b : ℕ) (v : States k l g r) :
    takeLeft p a s x y (routeFlag k l p b a v) =
      if b^2 < s.card then takeLeft p a s x y v else 0 := by sorry

theorem takeLeft_unit (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (i j : Fin (2*r)) (v : States k l g r) :
    takeLeft p a s x y (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix s.card) i j *ᵥ takeLeft p a s x y v := by sorry

theorem takeRight_flag (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (b : ℕ) (v : States k l g r) :
    takeRight p a s x y (routeFlag k l p b a v) =
      if b^2 < s.card then takeRight p a s x y v else 0 := by sorry

theorem takeRight_unit (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (i j : Fin (2*r)) (v : States k l g r) :
    takeRight p a s x y (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix s.card) i j *ᵥ takeRight p a s x y v := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Routing a letter into a group key and a local symbol

The bit order is the order of HaarExpand.alphabet, including the set bit.
Only static wire permutations are needed for dyadic groups.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseCompact (letters)
namespace FourierSchur.PulseRoute

variable {d g r p w k : ℕ}

theorem prod_width (d w : ℕ) [NeZero d] :
    width (Fin (d*2^w)) = width (Fin d) + w := by sorry

variable [NeZero d]

theorem high_bit (v : Fin (d*2^w)) (i : Fin (width (Fin d))) :
    code (finProdFinEquiv.symm v).1 i =
      code v ⟨i.val+w,by change _ < width (Fin (d*2^w)); rw [prod_width]; omega⟩ := by sorry

theorem low_bit (v : Fin (d*2^w)) (i : Fin (width (Word w))) :
    code (finProdFinEquiv.symm v).2 i =
      code v ⟨i.val,by change _ < width (Fin (d*2^w)); rw [prod_width]; have := i.isLt.trans_eq (SortedJoin.width_word w); omega⟩ := by sorry

theorem split_cost (d w : ℕ) [NeZero d] :
    HasCost (fun x : Fin (d*2^w) => finProdFinEquiv.symm x) 0 := by sorry

theorem join_cost (d w : ℕ) [NeZero d] :
    HasCost (fun x : Fin d × Word w => finProdFinEquiv x) 0 := by sorry

abbrev Symbol (g r : ℕ) := Fin (2*(g*r))
abbrev Input (k g r : ℕ) := Fin k → Symbol g r

def outer (v : Symbol g r) : Fin g := ((HaarExpand.alphabet g r).symm v).2.1

def inner (v : Symbol g r) : Fin (2*r) :=
  let z := (HaarExpand.alphabet g r).symm v
  finProdFinEquiv (z.1,z.2.2)

theorem outer_letters (a : Fin g) (v : Fin (2*r)) : outer (letters r a v) = a := by sorry

theorem inner_letters (a : Fin g) (v : Fin (2*r)) : inner (letters r a v) = v := by sorry

theorem letters_recover (v : Symbol g r) : letters r (outer v) (inner v) = v := by sorry

theorem split_pow (d r : ℕ) [NeZero d] (hr : ∃ w : ℕ, r = 2^w) :
    HasCost (fun x : Fin (d*r) => finProdFinEquiv.symm x) 0 := by sorry

theorem join_pow (d r : ℕ) [NeZero d] (hr : ∃ w : ℕ, r = 2^w) :
    HasCost (fun x : Fin d × Fin r => finProdFinEquiv x) 0 := by sorry

theorem decode_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => (outer x,inner x)) 0 := by sorry

theorem encode_cost (p w : ℕ) :
    HasCost (fun x : Word p × Fin (2*2^w) => letters (2^w) x.1 x.2) 0 := by sorry

theorem cast_cost {n m : ℕ} (h : n = m) : HasCost (Fin.cast h) 0 := by sorry

def body (v : Symbol g (2^w)) : Word (w+1) := Fin.cast (pow_succ' 2 w).symm (inner v)

def bodyInv (v : Word (w+1)) : Fin (2*2^w) := Fin.cast (pow_succ' 2 w) v

theorem body_eq (a : Fin g) (z : Fin (2*2^w)) :
    body (letters (2^w) a z) = Fin.cast (pow_succ' 2 w).symm z := by sorry

theorem body_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => body x) 0 := by sorry

theorem outer_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => outer x) 0 := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Boxes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Identifying full reconstruction with the joint sampling adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

def cellValue (f : Point g r → V) (z : Axis g r → ZMod N) :=
  (Grid.spacing N)⁻¹ ^ Fintype.card (Axis g r) • ∫ u in cube z, f u

theorem on_box (N : ℕ) [NeZero N] (z : Axis g r → ZMod N)
    (u : Point g r) (hu : u ∈ cube z) (v : Domain V g r) :
    hybrid N univ u v = cellValue (fun t => read false t v) z := by sorry

omit [CompleteSpace V] in
theorem off_box (N : ℕ) [NeZero N] (u : Point g r)
    (hu : ∀ z : Axis g r → ZMod N, u ∉ cube z) (v : Domain V g r) :
    hybrid N univ u v = 0 := by sorry

theorem hybrid_sum (N : ℕ) [NeZero N] (u : Point g r) (v : Domain V g r) :
    hybrid N univ u v =
      ∑ z : Axis g r → ZMod N, (cube z).indicator
        (fun _ => cellValue (fun t => read false t v) z) u := by sorry

theorem box_pairing (N : ℕ) [NeZero N] (v : Domain V g r) (w : Waves V g r) :
    ⟪hybridField N univ v,w⟫_ℂ =
      ∑ z : Axis g r → ZMod N, ⟪cellValue (fun t => read false t v) z, ∫ x in cube z, w x⟫_ℂ := by sorry

theorem box_adjoint (N : ℕ) [NeZero N] (v : Domain V g r) :
    hybridField N univ v = ContinuousLinearMap.adjoint (boxE (Axis g r) N V)
      (boxE (Axis g r) N V (waves false v)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Energy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fubini and the error of a single fresh coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

abbrev marginal (m : Axis g r) (f : Point g r → V) (y : Off m → ℝ) :=
  ∫ t, ‖f (join m t y)‖^2

omit [CompleteSpace V] in
theorem marginal_energy (m : Axis g r) (u : Waves V g r) {f : Point g r → V}
    (hf : MemLp f 2 volume) (he : ⇑u =ᵐ[volume] f) :
    Integrable (marginal m f) ∧ (∫ y, marginal m f y) = ‖u‖^2 := by sorry

omit [CompleteSpace V] in
theorem hybrid_energy (N : ℕ) [NeZero N] (m : Axis g r)
    (s t : Finset (Axis g r)) (v : Domain V g r) :
    let z := marginal m (fun u => hybrid N s u v - hybrid N t u v)
    Integrable z ∧ (∫ y, z y) = ‖hybridField N s v - hybridField N t v‖^2 := by sorry

theorem simultaneous_step (N : ℕ) [NeZero N] (m : Axis g r)
    (s t : Finset (Axis g r)) (hs : m ∉ s) (ht : m ∉ t) (v : Domain V g r) :
    ‖hybridField N (insert m s) v - hybridField N (insert m t) v‖ ≤
      ‖hybridField N s v - hybridField N t v‖ := by sorry

omit [CompleteSpace V] in
theorem read_slope (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) (t : ℝ) :
    HasDerivAt (fun x => read false (join m x y) v)
      (Complex.I • read false (join m t y) (fockMap V g r (Q true m) v)) t := by sorry

omit [CompleteSpace V] in
theorem read_line_continuous (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) :
    Continuous (fun t => read false (join m t y) v) := by sorry

omit [CompleteSpace V] in
theorem read_along (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) :
    Integrable (fun t => ‖read false (join m t y) v‖^2) := by sorry

theorem scalar_gap (N : ℕ) [NeZero N] (hN : Even N) (m : Axis g r)
    (y : Off m → ℝ) (v : Domain V g r) :
    marginal m (fun u => hybrid N ∅ u v - hybrid N {m} u v) y ≤
      Grid.spacing N ^ 2 * (marginal m (fun u => read false u (fockMap V g r (Q true m) v)) y +
        marginal m (fun u => read false u (fockMap V g r (Q false m) v)) y) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.1. The two-sector instance of the bracket estimate of F.6

On a pair of fixed width sectors every collective matrix unit preserves
the sector. We can therefore use the constant filtration, with the two
sector bounds for the defining and contragredient blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset
open scoped Matrix
variable {s k l : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def column (s : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Seminorm ℂ (Fin s → H) :=
  let e : (Fin s → H) →ₗ[ℂ] PiLp 2 (fun _ : Fin s => H) :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (normSeminorm ℂ _).comp e

theorem column_sq (v : Fin s → H) : column s H v ^ 2 = HaarTrace.energy v := by sorry

theorem column_coordinates (s : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Coordinates (column s H) (normSeminorm ℂ H) := by sorry

theorem column_phase (a : Fin s → ℂ) (ha : Small a) (v : Fin s → H) :
    column s H (phase a v) ≤ column s H v := by sorry

theorem run_column {M : Matrix (Fin s) (Fin s) (HaarTrace.Op H)} {b : ℝ} (hb : 0 ≤ b)
    (h : HaarTrace.BlockBound M b) (v : Fin s → H) :
    column s H (HaarTrace.run M v) ≤ b * column s H v := by sorry

def orientation (A B : Fin s → Fin s → HaarTrace.Op H) : Bool → Fin s → Fin s → Op H
  | false, i, b => (A i b).toLinearMap
  | true, i, b => -(B b i).toLinearMap

theorem factor_action (A B : Fin s → Fin s → HaarTrace.Op H)
    (a : Bool → ℂ) (δ : ℂ) (v : Fin s → H) :
    act (factor (orientation A B) δ a) v =
      δ • (a false • HaarTrace.run (Matrix.of A)ᵀ v - a true • HaarTrace.run (Matrix.of B) v) := by sorry

theorem signed_norm {a : Bool → ℂ} (ha : Signed a) (i : Bool) : ‖a i‖ ≤ 1 := by sorry

theorem orientation_controls (A B : Fin s → Fin s → HaarTrace.Op H)
    (hs : 0 < s) (hA : HaarTrace.BlockBound (Matrix.of A)ᵀ (3*(s:ℝ)))
    (hB : HaarTrace.BlockBound (Matrix.of B) (3*(s:ℝ))) (K : ℕ) :
    Controls (orientation A B) (s:ℂ)⁻¹ (fun _ => ⊤) (column s H) 6 K := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Exterior Power Wire Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The swap uses alphabet b, with both width promises b. Any alphabet
embedding, including the initial letters, gives exactly the same amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux WordCasimir Collective HaarPair HaarTrace PaddedPhysical Finset
open OriginalAlphabet QueryPrecision
open scoped Classical
variable {l n j w b : ℕ}

theorem embed_swap (e : Fin j ↪ Fin b) (hw : w ≤ b) (x : Space l n j w) :
    interaction l n b b false (pad l n e hw x) =
      pad l n e hw (interaction l n j w false x) := by sorry

theorem embed_flow (e : Fin j ↪ Fin b) (hw : w ≤ b) {D : ℝ} (hD : 0 < D) (t : ℝ) (x : Space l n j w) :
    evolution (interaction l n b b false) D t (pad l n e hw x) =
      pad l n e hw (evolution (interaction l n j w false) D t x) := by sorry

theorem unit_flow (neg : Bool) (D t : ℝ) (x : Space l n j w) :
    ‖evolution (interaction l n j w neg) D t x‖ = ‖x‖ := by sorry

theorem caps (hj : j ≤ b) (x : Space l n j b) (hx : ‖x‖ = 1) :
    l ≤ b^2 ∧ n ≤ b^2 := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Padded Coherence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent retained times and arbitrary reference systems

All columns use the same repetition count. The time value can vary
between columns. The error is independent of the reference dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam GridSymbol
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L K d : ℕ} {C a A σ : ℝ}

theorem sum_control {I : Type*} (m n : I → ℝ) (hn : HasSum (fun i => n i ^ 2) 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, 0 ≤ m i ∧ m i ≤ n i * ε) :
    (Summable fun i => m i ^ 2) ∧ Real.sqrt (∑' i, m i ^ 2) ≤ ε := by sorry

def discrepancy (k l g r L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    States k l g r →ₗ[ℂ] Space k l g r D.n :=
  let n := repetitions L A a
  let σ := PaddedTime.scale y n
  let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual))
    (schedule L dual y) σ
  let e := preparation k l g r dual D
  let U := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
  (T^n).comp e - e.comp U.toLinearMap

theorem discrepancy_apply (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n
    let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual))
      (schedule L dual y) σ
    discrepancy k l g r L A a hg dual D y x =
      (T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y x) := by sorry

variable [NeZero g] [NeZero r]

theorem unit_discrepancy
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : SetZero ψ) (hn : ‖ψ‖ = 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ‖discrepancy k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ Real.exp (-A*L) := by sorry

theorem scaled_discrepancy
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ‖discrepancy k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ ‖ψ‖ * Real.exp (-A*L) := by sorry

theorem continuous_coherent {I : Type*}
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : I → ℝ) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : ∀ i, SetZero (ψ i)) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : ∀ i, |y i| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    let v := fun i => discrepancy k l g r L A a (chosen_count hg) dual D (y i) (ψ i)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Batch Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Per-site compilation of all physical changes of basis. The circuit
that realizes the subspace operator supplies the ordinary and tensor
transcript used to compute its price. Repeated sites and calls are kept. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call Sector Bounded Shift)
open InteractionLayerPrice (peak)
open QueryPhysical (Library squares squares_append)
variable {L m W J b P : ℕ} {A δ : ℝ} {q : Site} {lib : Library} {w : ℕ → ℝ}

theorem batch_alphabet (hL : 100 ≤ L) (hq : q.Valid L m W)
    (a : Call) (ha : a ∈ batch L m J q) : 2 ≤ a.change.alphabet := by sorry

theorem batch_size (hL : 100 ≤ L) (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : timed L m A J b q) : (batch L m J q).length ≤ L^2 := by sorry

def Devices (lib : Library) (P : ℕ) (δ : ℝ) (a : Call) : Prop :=
  ∀ h : 1 ≤ a.change.alphabet, Sector lib a.change.cap a.change.alphabet
    a.change.limit h (Real.exp (-Real.pi*a.z)) (a.change.cap*P) (a.change.cap*P)
      (peak a.change.cap a.D P) δ

theorem bounded_flat {xs : List Call} {T : Call → List ℕ} {M : ℕ} {H : ℝ}
    (h : ∀ a ∈ xs, Bounded M H (T a)) :
    Bounded (xs.length*M) H (xs.flatMap T) := by sorry

theorem charge_flat (xs : List Call) (T : Call → List ℕ) (w : ℕ → ℝ) (M : ℕ) :
    (xs.map (fun a => (M:ℝ) + ((T a).map w).sum)).sum =
      ((xs.length*M:ℕ):ℝ) + ((xs.flatMap T).map w).sum := by sorry

theorem make_receipt (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (hp : ∀ a ∈ batch L m J q, Devices lib P δ a) :
    ∃ T : Call → List ℕ,
      let z := batch L m J q
      let M := q.cap m * P
      Receipt m (L^2*P) q ⟨q.cap m,q.divisor m,z.flatMap T,z.length*M⟩ ∧
      ∀ a ∈ z, ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet
        a.change.limit h (Real.exp (-Real.pi*a.z)) M δ (T a) := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The uncontrolled extension used by the recursion in Algorithm 5.1.
This accounting includes both capacity changes and the upper split.
The four basis changes remain visible, one charge per occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionPrice (Input width delta rows changes Change linearCost)
open RowRecursionChild (cap)
open RowRecursionCosts (boundary_le length_le split_le fee_poly)
open AppendRoute (fee)
variable {L M u s w : ℕ}

def rowRate (L : ℕ) (C : ℝ) (c : ℕ) :=
  24 * 15000000 * (2*|(1:ℝ)|+3)^3 * (L:ℝ)^3 + |C| * (L:ℝ)^c

theorem row_local_le (hi : Input L M u s w) (he : (M:ℝ) ≤ Real.exp L)
    (G : Change → ℝ) (C : ℝ) (c : ℕ) :
    RecursionNodeRows.localCost L M u s w G 0 C c ≤
      M * rowRate L C c + ((changes L M u s w).map fun x => |G x|).sum := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to the emitted table. The input ordinal is binary, even
when it exceeds the table length. Equal child capacities and equal sites
are still accessible by different ordinals. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (Token)

section
variable {α β : Type} [Data α]

def locate (z : β) (xs : Rows β) (i : ℕ) := xs.vals[min i xs.vals.length]?.getD z

theorem locate_fast [Data β] (z : β) {xs : α → Rows β} {i : α → ℕ}
    (hx : Fast xs) (hi : Fast i) : Fast (fun a => locate z (xs a) (i a)) := by sorry

theorem locate_eq (z : β) (xs : Rows β) (i : ℕ) (hi : i < xs.vals.length) :
    locate z xs i = xs.vals[i] := by sorry

end

def blank : Record := (0,0,0,⟨[]⟩,⟨[]⟩)
def noSite : Statement := (.small,⟨[]⟩)
def noCall : Token := ((0,0,0,false),0,0,0)

def childKey (r : Record) (i : ℕ) :=
  let z := locate (0,0) r.2.2.2.2 i
  (r.2.2.1+7,z.1,z.2)
def basisKey (r : Record) (i j : ℕ) :=
  let z := locate noSite r.2.2.2.1 i
  (r.2.2.1+4,z.1,locate noCall z.2 j)

theorem childKey_fast :
    Fast (fun x : Rows Record × ℕ × ℕ => childKey (locate blank x.1 x.2.1) x.2.2) := by sorry

theorem basisKey_fast :
    Fast (fun x : Rows Record × ℕ × ℕ × ℕ =>
      basisKey (locate blank x.1 x.2.1) x.2.2.1 x.2.2.2) := by sorry

theorem childKey_eq {L m W : ℕ} (h : usable L m W) (a i : ℕ)
    (hi : i < (fourierChildren L m W).length) :
    childKey (record L m W a) i = (a+7,(fourierChildren L m W)[i]) := by sorry

theorem basisKey_eq {L m W : ℕ} (h : usable L m W) (a i j : ℕ)
    (hi : i < (program L m W).length)
    (hj : j < (tickets L m (a+4) (program L m W)[i]).length) :
    basisKey (record L m W a) i j =
      (a+4,(program L m W)[i],(tickets L m (a+4) (program L m W)[i])[j]) := by sorry

end FourierSchur.RecursionNodePrint

end
end

-- Recursion Node Print Report
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Alignment of the printed chronology with the ledger of circuit charges. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

variable {L m W d a : ℕ}

theorem site_order (h : usable L m W) (a : ℕ) :
    ((record L m W a).2.2.2.1.vals.map Prod.fst) = program L m W := by sorry

theorem child_list (h : usable L m W) (a : ℕ) :
    (record L m W a).2.2.2.2.vals = fourierChildren L m W := by sorry

theorem all_records (h : usable L m W) (d a : ℕ) :
    ∀ z ∈ table L d m W a, usable L z.1 z.2.1 ∧
      z.2.2.2.1.vals.map Prod.fst = program L z.1 z.2.1 ∧
      z.2.2.2.2.vals = fourierChildren L z.1 z.2.1 := by sorry

theorem ledger_order {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) (G : RecursionNode.Request → ℝ) :
    (table L d m W a).map Prod.fst = (p.ledger G).map Prod.fst := by sorry

theorem ledger_agreement {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) (G : RecursionNode.Request → ℝ) :
    (table L d m W a).length = (p.ledger G).length := by sorry

end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Book Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary computation of the score and corner workspace -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCornersBits (cap)
open BitCircuit (width)
variable {α : Type} [Data α] {x y : α → ℕ}

theorem score_price_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallProbability.scorePrice (x q) (y q)) := by sorry

theorem column_space_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallColumn.space (x q) (y q)) := by sorry

theorem slot_width_fast : Fast (fun k => width (SmallGrowth.Slot k)) := by sorry

theorem cell_width_fast : Fast (fun k => width (SmallGrowth.CellPos k)) := by sorry

theorem item_width_fast : Fast (fun k => width (SmallCornersBits.Item k)) := by sorry

theorem book_width_fast : Fast (fun k => width (SmallCornersBits.Data k)) := by sorry

theorem path_width_fast : Fast (fun k => width (SmallValid.Path k)) := by sorry

theorem label_space_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallColumn.labelSpace (x q) (y q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Growth Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Superposed growth at a fixed width and the corresponding binary gate printer -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (registers wires off off_injective)
open SmallGrowth (loss loss_nonneg)
open SmallLayer (before src branched Vec)
open SmallFourier (branch)
open SmallYoung (input)
open SmallCornersBits (cap)
open Tableaux (FourierLabel)
open BitCircuit (width)
open SchurControl (carry store)
variable {L : ℕ} {hi : labelBits k ≤ n} {hm : width (SmallGrowth.Input k) ≤ n}
  {ho : labelBits (k+1) ≤ n}

theorem growth_pair {a c : Circuit n} (ha : InitialPass k L hi hm a)
    (hc : MapPass k hm ho c) (z : FourierLabel k → ℂ) :
    ‖run (a++c) (ReachPad hi (input z)) -
      ReachPad ho (input (branch z))‖ ≤ loss k L * ‖input z‖ := by sorry

def growth (k : ℕ) (a c : Circuit n) := carry (registers k) (a++c)

theorem growth_length {a c : Circuit n} (ha : InitialPass k L hi hm a) (hc : MapPass k hm ho c) :
    (growth k a c).length ≤ SmallGrowth.cost k L := by sorry

theorem growth_run (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n)
    {a c : Circuit n} (ha : InitialPass k L hi hm a) (hc : MapPass k hm ho c) (x : Vec (k+1)) :
    ‖run (growth k a c) (src hx x) - ReachPad hy (branched x)‖ ≤ loss k L * ‖x‖ := by sorry

theorem uniform_growth {u w : ℕ → ℕ} (hu : Fast u) {A C : ∀ q, Circuit (w q)}
    (hA : Uniform parameters w A) (hC : Uniform parameters w C) :
    Uniform parameters (fun q => registers (u q) + w q) (fun q => growth (u q) (A q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The routed physical group exponential is the tensor-call target -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r n : ℕ}

theorem exp_read {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] [Fintype I] [DecidableEq I]
    (F : E →ₗ[ℂ] (I → ℂ)) (A : E →L[ℂ] E) (B : Matrix I I ℂ)
    (h : ∀ v, F (A v) = B *ᵥ F v) (v : E) :
    F (NormedSpace.exp A v) = NormedSpace.exp B *ᵥ F v := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The word-wide group bank

The mask is a vector of group numbers, one per input letter. A single sort
of these numbers and the slot requests produces all within-group ranks and
all group lengths. Two batched joins move the payload and detect which
positions need to stay in the spectator register on overflow.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop)
namespace FourierSchur.PulseRoute

variable {k m B p w : ℕ}

abbrev Source (p w k : ℕ) := Input k (2^p) (2^w)
abbrev Count (n : ℕ) := Word (widthN n)
abbrev Key (p n : ℕ) := Word (p+1+widthN n)
abbrev Layout (p w k m B : ℕ) :=
  ((Fin m → Word (p+1)) × (Fin k → Word p × Count (k+m) × Word (w+1))) ×
    (Fin m → Count (k+m) × (Fin B → Word (w+1)))

def mask (x : Source p w k) (i : Fin k) := outer (x i)

def tape (q : Requests p m) (x : Source p w k) : Fin (k+m) → Word (p+1) :=
  Fin.append (fun i => key (mask x i)) (codeQ q)

def position (q : Requests p m) (x : Source p w k) (i : Fin k) : Count (k+m) :=
  rank (tape q x) (Fin.castAdd m i)

def length (q : Requests p m) (x : Source p w k) (s : Fin m) : Count (k+m) :=
  if decide (codeQ q s < stop p) then rank (tape q x) (Fin.natAdd k s) else 0

def num (n j : ℕ) : Count n := ⟨min j n,(min_le_right _ _).trans_lt (room n)⟩

def index (q : Requests p m) (x : Source p w k) (i : Fin k) : Key p (k+m) :=
  zipKey (key (mask x i),position q x i)

def fit (B : ℕ) (q : Requests p m) (x : Source p w k) (s : Fin m) : Bool :=
  !(decide (num (k+m) B < length q x s))

def destination (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B) : Key p (k+m) :=
  zipKey ((if j.val ≤ k+m then if fit B q x s then codeQ q s else stop p else stop p),
    num (k+m) j.val)

def cells (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) : Key p (k+m) :=
  destination q x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def original (q : Requests p m) (x : Source p w k) (i : Fin k) :=
  (index q x i,body (x i))

def payload (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) :=
  (lookup (original q x) (cells B q x) i).2

def placed (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) :=
  (cells B q x i,payload B q x i)

def back (B : ℕ) (q : Requests p m) (x : Source p w k) :=
  lookup (placed B q x) (index q x)

def spill (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :=
  if (back B q x i).1 then (0 : Word (w+1)) else body (x i)

def bank (B : ℕ) (q : Requests p m) (x : Source p w k) : Layout p w k m B :=
  ((codeQ q,fun i => (mask x i,position q x i,spill B q x i)),
    fun s => (length q x s, fun j => payload B q x (finProdFinEquiv (s,j))))

def allGroups (p : ℕ) : Requests p (2^p) := fun a => some a

def dense (B : ℕ) (x : Source p w k) := bank B (allGroups p) x

def packed (a : Word p) (x : Source p w k) :=
  (PulseCompact.order k (PulseCompact.letters (2^w) a)).symm x

theorem packed_insert (a : Word p) (x : Source p w k) :
    PulseCompact.insert (PulseCompact.letters (2^w) a) (packed a x).1
      (packed a x).2.1.val (packed a x).2.2 = x := by sorry

theorem packed_mem (a : Word p) (x : Source p w k) (i : Fin k) :
    i ∈ (packed a x).1 ↔ mask x i = a := by sorry

theorem packed_at (a : Word p) (x : Source p w k) (j : Fin (packed a x).1.card) :
    x ((packed a x).1.orderIsoOfFin rfl j).val =
      PulseCompact.letters (2^w) a ((packed a x).2.2 j) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Telescoping joint reconstruction without a factor for each grid point -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem read_marginal (m : Axis g r) (v : Domain V g r) :
    let z := marginal m (fun u => read false u v)
    Integrable z ∧ (∫ y, z y) = ‖v‖^2 := by sorry

theorem one_axis_restore (N : ℕ) [NeZero N] (hN : Even N) (m : Axis g r)
    (v : Domain V g r) :
    ‖hybridField N ∅ v - hybridField N {m} v‖ ≤
      Grid.spacing N * (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

theorem partial_restore (N : ℕ) [NeZero N] (hN : Even N) (s : Finset (Axis g r))
    (v : Domain V g r) :
    ‖hybridField N ∅ v - hybridField N s v‖ ≤
      ∑ m ∈ s, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Brackets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The bracket estimate on the actual set-zero letter matrices -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset HaarPair PaddedPhysical
open scoped Matrix
variable {s k l L : ℕ} {C : ℝ}

def matrices (k l s : ℕ) :=
  orientation (blockEntry k l s false) (blockEntry k l s true)

theorem block_law (k l s : ℕ) (u : Bool) :
    UnitsLaw (fun i b => (blockEntry k l s u i b).toLinearMap) := by sorry

theorem block_independent (k l s : ℕ) :
    Independent (fun i b => (blockEntry k l s false i b).toLinearMap)
      (fun i b => (blockEntry k l s true i b).toLinearMap) := by sorry

theorem matrices_laws (k l s : ℕ) : Laws (matrices k l s) := by sorry

theorem matrices_controls (k l K : ℕ) (hs : 0 < s) :
    Controls (matrices k l s) (s:ℂ)⁻¹ (fun _ => ⊤) (column s (PairSpace k l s)) 6 K := by sorry

theorem nest_is_nested {ι R : Type} [Ring R] (X : ι → R) (p : List ι) (i : ι) :
    Duhamel.nest X p i = nested (X i) (p.map X) := by sorry

theorem bracket_uniform {ι : Type} (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) (X : ι → Op (PairSpace k l s))
    (hX : ∀ i, Generator (matrices k l s) (s:ℂ)⁻¹ (X i)) :
    DuhamelComparison.Uniform X L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Hybrid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Hybrid estimate on the whole physical pulse sequence

Each grouped pulse uses the full t/q repetition count. Its local error
is tested on exactly the ideal prefix with the same seed, labels and
signed times. No moment assumption is imposed on a computed state.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

def groupRepeats (L c : ℕ) := 2 * L^(degree c)

theorem groupRepeats_pos (hL : 240 ≤ L) (c : ℕ) : 0 < groupRepeats L c := by sorry

def groupRun (k l n L c : ℕ) (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) :
    ℕ → Space k l g r n ≃ₗᵢ[ℂ] Space k l g r n
  | 0 => 1
  | m+1 => repeatU (Fin n) (repeatedGroups k l (p m) (capacity r L c)
      (groupRepeats L c) (t m)) * groupRun k l n L c p t m

theorem groupRun_succ (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) (x : Space k l g r n)
    (hL : 240 ≤ L) (c m : ℕ) :
    groupRun k l n L c p t (m+1) x = repeatU (Fin n)
      (groupedPulse k l (p m) (capacity r L c) (t m)) (groupRun k l n L c p t m x) := by sorry

theorem pulseState_succ (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) (h : ℕ) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t (h+1) =
      repeatU (Fin D.n) (((p h).groupH k l).U (t h))
        (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h) := by sorry

variable [NeZero g] [NeZero r]

theorem groupStep_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hn : ‖ψ‖ = 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t h
    ‖repeatU (Fin D.n) (groupedPulse k l (op (p h)) (capacity r L c) (t h)) v -
      repeatU (Fin D.n) (((op (p h)).groupH k l).U (t h)) v‖ ≤ 2*Real.exp (-(A*L)) := by sorry

theorem groupRun_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hn : ‖ψ‖ = 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    ‖groupRun k l D.n L c (op ∘ p) t h v -
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t h‖ ≤
      (h:ℝ) * (2*Real.exp (-(A*L))) := by sorry

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock L² suffices at all depths. This avoids evaluating a
pulse degree at a precision constant growing with the recursion. The
proof uses the size of the actual initialized alphabet in each batch. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InitCapacity (factor)
open InitSchedule (size)
open RowRecursionPrice (changes)
variable {L M r v J b m W : ℕ} {A C : ℝ}

theorem fixed_clock (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hc' : C+2 ≤ (L:ℝ)) (hb : 16*(factor A C + 1) ≤ (L:ℝ))
    (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) :
    Valid M r (L^2) c := by sorry

open RecursionNode (Site batch program timed)
theorem batch_clock (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(factor A 2 + 1) ≤ (L:ℝ))
    {q : Site} (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (a : Call) (ha : a ∈ batch L m J q) :
    Valid (q.cap m) (q.divisor m) (L^2) a := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Batch Transcript
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read a single price function on the expanded request table.
The sum eliminates every absolute value using nonnegativity obtained
from the actual compiled gates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
open QueryPhysical (Library)
variable {L m W P : ℕ} {A δ : ℝ} {lib : Library} {w : ℕ → ℝ}
  {J b : Site → ℕ}

def requestPrice (L m : ℕ) (J : Site → ℕ) (G : Site → Call → ℝ) (q : Site) :=
  ((batch L m (J q) q).map (fun a => |G q a|)).sum

theorem table_sum {xs : List Site} {G : Site → Call → ℝ} {t : Site → Chunk}
    (h : ∀ q ∈ xs, requestPrice L m J G q =
      ((t q).gates:ℝ) + ((t q).tensors.map w).sum) :
    (xs.map (requestPrice L m J G)).sum =
      (((xs.map t).map Chunk.gates).sum:ℝ) +
      (((xs.map t).flatMap Chunk.tensors).map w).sum := by sorry

theorem all_transcripts (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hp : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q, Devices lib P δ a) :
    ∃ xs : List Chunk, List.Forall₂ (Receipt m (L^2*P)) (program L m W) xs ∧
    ∀ w, Weighted lib w → ∃ G : Site → Call → ℝ,
      (∀ q ∈ program L m W, feed L m (J q) q (G q) δ) ∧
      ((program L m W).map (requestPrice L m J G)).sum =
        ((xs.map Chunk.gates).sum:ℝ) + ((xs.flatMap Chunk.tensors).map w).sum := by sorry

end FourierSchur.RecursionNode
end

/-! The segmented implementation in physical registers. A segment may
share wires (in particular the Hamiltonian controls) with other segments.
The coordinates off these wires are arbitrary quantum spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Control
open TensorCall (Input exactInput exactOutput exact_norm InputWidth)
open ShearGatesWords (Block)
open scoped ShearGatesPhysical
variable {X : Type} {n a b d l t : ℕ} {δ B : ℝ} {x y : X → Space n}

abbrev segmentWires (l a b : ℕ) := BitCircuit.width (Block a b) + InputWidth l a

def Slice (l b d : ℕ) (ha : 2 ≤ a) (u v : Space (segmentWires l a b)) : Prop :=
  (u = 0 ∧ v = 0) ∨ ∃ r : ℂ, ∃ z : Input l a b d,
    u = r • exactInput ha z ∧ v = r • exactOutput ha z

theorem Slice.norm {ha : 2 ≤ a} {u v : Space (segmentWires l a b)}
    (h : Slice l b d ha u v) : ‖v‖ = ‖u‖ := by sorry

def Slices (l b d : ℕ) (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (x y : X → Space n) : Prop :=
  ∀ i s, Slice l b d ha (split e (x i) s) (split e (y i) s)

theorem Slices.norm {ha : 2 ≤ a} {e : Layout n (segmentWires l a b) t}
    (h : Slices l b d ha e x y) (i : X) : ‖y i‖ = ‖x i‖ := by sorry

open RowHalvingScale (Trace)
open QueryPhysical (Library Billed Extended)

def Atom (ha : 2 ≤ a) (b d : ℕ) (f : ℕ × ℕ → ℝ) (δ : ℝ) : Library :=
  fun N l c => (c.length:ℝ) ≤ f (a,l) ∧ ∃ h : segmentWires l a b ≤ N,
    ∀ z : Input l a b d,
      ‖run c (ReachPad h (exactInput ha z)) - ReachPad h (exactOutput ha z)‖ ≤ δ

theorem Slices.run {ha : 2 ≤ a} {e : Layout n (segmentWires l a b) t}
    (h : Slices l b d ha e x y) (hx : ∀ i, ‖x i‖ ≤ 1) (hδ : 0 ≤ δ) (f : ℕ × ℕ → ℝ)
    (hc : RoutedBoth (fun z : Input l a b d => exactInput ha z)
      (fun z => exactOutput ha z) (f (a,l)) δ) :
    Trace (Atom ha b d f δ) x y 0 δ [l] := by sorry

inductive Wiring (b d : ℕ) (ha : 2 ≤ a) :
    List ℕ → (X → Space n) → (X → Space n) → Prop
  | done (x : X → Space n) : Wiring b d ha [] x x
  | idle {ls : List ℕ} {x y : X → Space n}
      (h : Wiring b d ha ls x y) : Wiring b d ha (0::ls) x y
  | next {l t : ℕ} {ls : List ℕ} {x y z : X → Space n} (hl : 0 < l)
      {e : Layout n (segmentWires l a b) t} (hx : Slices l b d ha e x y)
      (h : Wiring b d ha ls y z) : Wiring b d ha (l::ls) x z

def positiveRows (a : ℕ) (ls : List ℕ) :=
  (ls.map fun l => (a,l)).filter (fun z => decide (0 < z.2))

theorem Wiring.route {ha : 2 ≤ a} {ls : List ℕ} (h : Wiring b d ha ls x y)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ 1) (f : ℕ × ℕ → ℝ)
    (hc : ∀ z ∈ positiveRows a ls, RoutedBoth
      (fun r : Input z.2 a b d => exactInput ha r) (fun r => exactOutput ha r) (f z) δ) :
    Trace (Atom ha b d f δ) x y 0 ((positiveRows a ls).length * δ)
      ((positiveRows a ls).map Prod.snd) := by sorry

theorem positive_rows (s a : ℕ) :
    positiveRows a (segmentList s (a^2)) = liveRows s [a] := by sorry

theorem active_member {s : ℕ} {z : ℕ × ℕ} (h : z ∈ liveRows s [a]) :
    z.1 = a ∧ 0 < z.2 ∧ z.2 ∈ segmentList s (a^2) := by sorry

/-- Physical tensor devices consist entirely of the specified positive
segments. The Billed derivation retains every lifted gate and occurrence,
with no uncharged ordinary gates. -/
def DevicesAt (s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) : Library :=
  fun _ a c => ∃ (ha : 2 ≤ a) (b d : ℕ), 1 ≤ b ∧ (b:ℝ) ≤ bits ∧ d ≤ b ∧
    Billed (Extended (Atom ha b d (reserve B p g) δ)) c 0 ((liveRows s [a]).map Prod.snd)

theorem devices_weighted (s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    Weighted (DevicesAt s B p δ bits g) (devicePrice s B p g) := by sorry

end FourierSchur.RecursionNode
end

/-! Map the invoice of actual controlled devices to the two additive
terms of the recurrence of Section 3. The allowance for ordinary gates
is distinct from the charge for each nonempty tensor segment. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open RowHalvingScale (Call)
open QueryPhysical (Library)
open InteractionLayerLedger (Guard)
variable {L m W P : ℕ} {A B δ p X : ℝ} {lib : Library} {xs : List Chunk}
  {J b : Site → ℕ}

theorem copies_filter {α : Type} (n : ℕ) (t : List α) (f : α → Bool) :
    (copies n t).filter f = copies n (t.filter f) := by sorry

theorem repeated_invoice (n : ℕ) (l : List ℕ) (W : ℕ) (g : ℕ → ℕ → ℝ) :
    invoice g ((copies n l).map (fun i => (i,min W i))) =
      n * invoice g (l.map (fun i => (i,min W i))) := by sorry

theorem repeated_device (n s : ℕ) (l : List ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((liveRows s (copies n l)).map (reserve B p g)).sum =
      n * ((liveRows s l).map (reserve B p g)).sum := by sorry

theorem controlled_bill (D : Node m W B) (g : ℕ → ℕ → ℝ)
    (hd : List.ofFn D.d = copies 22 (capacities L m W))
    (ha : List.ofFn D.a = copies 484 (xs.flatMap Chunk.tensors))
    (hb : 0 ≤ B) (R : ℝ)
    (hR : m*R + 22*((xs.map Chunk.gates).sum:ℝ) ≤ m*B) :
    let s := segmentSize (radius m W) X
    m*R + 22*(((xs.map Chunk.gates).sum:ℝ) +
      ((xs.flatMap Chunk.tensors).map (fun a => 22 * devicePrice s B p g a)).sum) +
      22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by sorry

theorem segment_cost (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hp : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q, Devices (Guard lib) P δ a)
    (hB : controlledBudget L (L^2*P) ≤ B) :
    ∃ D : Node m W B,
      List.ofFn D.d = copies 22 (capacities L m W) ∧
    ∀ (X p : ℝ) (g : ℕ → ℕ → ℝ),
      Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
      ∃ G : Site → Call → ℝ, (∀ q ∈ program L m W, feed L m (J q) q (G q) δ) ∧
        ∀ R : ℝ, R + 22*multiplier L (L^2*P) ≤ B →
          m*R + 22*((program L m W).map (requestPrice L m J G)).sum +
            22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by sorry

end FourierSchur.RecursionNode
end

/-! Uniform version of the tensor circuit needed during the weight
induction. The outer accuracy exponent may change at each depth.
For the internal shear and arithmetic use (A+10)L as the scale and
the fixed exponent 1. This keeps the increment for the Fourier children
at 12 and gives an ordinary gate allowance independent of the depth. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open TensorCall (Input exactInput exactOutput)
open ShearEndEncoder (threshold)
open scoped Classical ShearGatesPhysical
variable {p c A L : ℝ}

theorem uniform_tensor (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ (l a b d : ℕ) (A L g : ℝ) (ha : 2 ≤ a), 1 ≤ l → l ≤ a^2 → 1 ≤ L →
      0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) → 1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      (full Main.data l).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun x : Input l a b d => exactInput ha x) (fun x => exactOutput ha x)
        (4*g+F*(a:ℝ)^(2+p)*L^E) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

/-! A uniform implementation of a full device. Every requested matrix,
bit precision and spectator configuration uses the same per-segment
charge and receives the cumulative error for the positive rows only. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open TensorCall (Input exactInput exactOutput)
open RowHalvingScale (Trace)
open QueryPhysical (Billed Extended)
variable {X : Type} {n a b d s : ℕ} {B p c A δ L : ℝ}
    {x y : X → Space n} {ha : 2 ≤ a}

theorem row_singleton (hs : 0 < s) (l : ℕ) (hl : l ∈ segmentList s (a^2))
    (g : ℕ → ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j, 2 ≤ j → j ≤ s → (narrow Main.data j j).has (g j j) ε) :
    (full Main.data l).has (activePrice g l) ε := by sorry

theorem Wiring.build (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {a b d n s : ℕ} {L B A : ℝ} {ha : 2 ≤ a} {x y : X → Space n},
      0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      Wiring b d ha (segmentList s (a^2)) x y → (∀ i, ‖x i‖ ≤ 1) →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l) (Real.exp (-(A+12)*L))) →
      ∃ N, ∃ hn : n ≤ N, ∃ C : Circuit N,
        let δ := Real.exp (-A*L)
        DevicesAt s B p δ (L^c) g N a C ∧ (C.length:ℝ) ≤ devicePrice s B p g a ∧
        ∀ i, ‖run C (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ (liveRows s [a]).length * δ ∧
          ‖run (dagger C) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ (liveRows s [a]).length * δ := by sorry

theorem single_slice (l b d : ℕ) (ha : 2 ≤ a) :
    Slices l b d ha (Control.flat (segmentWires l a b) 0)
      (fun x : Input l a b d => exactInput ha x) (fun x => exactOutput ha x) := by sorry

theorem single_wiring (ha : 2 ≤ a) (hs : a^2 ≤ s) (b d : ℕ) :
    Wiring b d ha (segmentList s (a^2))
      (fun x : Input (a^2) a b d => exactInput ha x) (fun x => exactOutput ha x) := by sorry

end FourierSchur.RecursionNode
end

/-! Direct construction of segment steps on unnormalised slices. The
normalisation takes place only in the proof and the chosen circuit is
shared by all spectator values and matrix controls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model
open TensorCall (Raw Input exactInput exactOutput transform vector vector_smul)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {l a b d n t : ℕ} {X : Type}

abbrev Entries (l a b : ℕ) := Block a b → Raw l a

def Supports (d : ℕ) (v : Entries l a b) : Prop :=
  ∀ h, v h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1

theorem physical_smul (ha : 2 ≤ a) (r : ℂ) (v : Entries l a b) :
    TensorCall.physical ha BitCircuit.code (r • v) = r • TensorCall.physical ha BitCircuit.code v := by sorry

theorem transform_smul (d : ℕ) (r : ℂ) (v : Entries l a b) :
    transform (target d) (r • v) = r • transform (target d) v := by sorry

def amp (v : Entries l a b) : ℂ :=
  ‖(WithLp.toLp 2 (fun h => TensorCall.weight (v h)) : EuclideanSpace ℂ (Block a b))‖

theorem amp_sq (v : Entries l a b) :
    ‖amp v‖^2 = ∑ h, ∑ k, ∑ y, ‖v h k y‖^2 := by sorry

theorem zero_amp {v : Entries l a b} (h : amp v = 0) : v = 0 := by sorry

theorem unnormalized (ha : 2 ≤ a) (v : Entries l a b) (hv : Supports d v) :
    Slice l b d ha (TensorCall.physical ha BitCircuit.code v)
      (TensorCall.physical ha BitCircuit.code (transform (target d) v)) := by sorry

def frame (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (v : X → Bits t → Entries l a b) (i : X) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun s => TensorCall.physical ha BitCircuit.code (v i s)))

theorem wired_frame (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (v : X → Bits t → Entries l a b) (h : ∀ i s, Supports d (v i s)) :
    Slices l b d ha e (frame ha e v)
      (frame ha e (fun i s => transform (target d) (v i s))) := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An ordinary gate allowance for every site in Algorithm 5.1. Prices
for doubling the alphabet, preparing and reversing V, sign corrections,
and the direct branches are charged at the clipped capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call overhead)
open RowRecursionChild (cap)
variable {L m W J b : ℕ} {A : ℝ} {q : Site}

def permRate (L : ℕ) (A : ℝ) (k : Rates) :=
  overhead L 1 A 2 k.K k.C k.e k.c + (L:ℝ)^9

def rawPrice (L : ℕ) (A : ℝ) (k : Rates) :=
  (20*(L:ℝ))^k.node.smallPower + |k.node.leaf| * (L:ℝ)^k.node.leafPower +
    rowRate L k.node.row k.node.rowPower + permRate L A k

theorem raw_nonneg (L : ℕ) (A : ℝ) (k : Rates) : 0 ≤ rawPrice L A k := by sorry

theorem raw_bounds (L : ℕ) (A : ℝ) (k : Rates) :
    (20*(L:ℝ))^k.node.smallPower ≤ rawPrice L A k ∧
    k.node.leaf * (L:ℝ)^k.node.leafPower ≤ rawPrice L A k ∧
    rowRate L k.node.row k.node.rowPower ≤ rawPrice L A k ∧
    permRate L A k ≤ rawPrice L A k := by sorry

theorem perm_local_le {r v : ℕ} {inv : Bool}
    (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) (hw : W ≤ m)
    (hq : Site.Valid L m W (.perm r v inv)) (ht : timed L m A J b (.perm r v inv))
    (k : Rates) (G : Call → ℝ) :
    bill L m W A k J b G 0 (.perm r v inv) ≤
      (cap m r v:ℝ) * permRate L A k +
        22*((batch L m J (.perm r v inv)).map fun a => |G a|).sum := by sorry

theorem bill_zero_le (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (hq : q.Valid L m W) (ht : timed L m A J b q)
    (k : Rates) (G : Call → ℝ) :
    bill L m W A k J b G 0 q ≤ (q.cap m:ℝ)*rawPrice L A k +
      22*((batch L m J q).map (fun a => |G a|)).sum := by sorry

theorem bill_global_le (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (hq : q.Valid L m W) (ht : timed L m A J b q)
    (k : Rates) (G : Call → ℝ) (F : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ q.requests L m, 0 ≤ clipped W F i) :
    bill L m W A k J b G F q ≤ (q.cap m:ℝ)*rawPrice L A k +
      22*((batch L m J q).map (fun a => |G a|)).sum +
      22*((q.requests L m).map (clipped W F)).sum := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary reciprocal request. The reciprocal r contributes its input
bit length only: neither decoding nor printing uses r as a unary counter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open SmallEraseTM (parameters)
open EffectiveLibraryTime (Writes charge query)
open Polynomial (X eval_X)

def request (k : ℕ) := Rows.mk (top (bits (argN k) (argT k)) (argN k) (argW k))
def requestTime (q : ℕ × ℕ) := argN q.1 + argW q.1 + q.2 + (parameters.encode q.1).length

theorem request_eq (n W r : ℕ) :
    (request (index r n W)).vals = top (bits n r) n W := by sorry

theorem parseRequest :
    Writes requestTime (query parameters) (fun q => code (request q.1)) := by sorry

theorem request_charged {w : ℕ → ℕ} (C : ∀ k, Model.Circuit (w k))
    (h : ∀ k, argN k + argW k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (request q.1)) := by sorry

end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Layer Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact binary header arithmetic for every stage, independent of its subcircuits -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallGrowth
open BitCircuit (width Encoding)

theorem via_space_fast {B : ℕ → Type} [∀ k, Encoding (B k)] {H : ℕ → ℕ}
    (hb : Fast (fun k => width (B k))) (hh : Fast H) :
    Fast (fun k => viaSpace k (B k) (H k)) := by sorry

theorem fetch_fast : Fast fetchPrice := by sorry

theorem locate_fast : Fast locatePrice := by sorry

theorem forward_space_fast : Fast forwardSpace := by sorry

theorem inverse_space_fast : Fast inverseSpace := by sorry

theorem input_width_fast : Fast (fun k => width (SmallGrowth.Input k)) := by sorry

theorem map_room_fast : Fast mapRoom := by sorry

variable {α : Type} [Data α] {x y z : α → ℕ}

theorem growth_room_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallGrowth.room (x q) (y q)) := by sorry

theorem bank_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => bankSize (x q) (y q) (z q)) := by sorry

theorem layer_width_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => widthLayer (x q) (y q) (z q)) := by sorry

theorem layer_space_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => spaceLayer (x q) (y q) (z q)) := by sorry

theorem stageSize_fast : Fast (fun z : ℕ => stageSize z.unpair.1 z.unpair.2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Intertwine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tensor powers on a fixed length sector, in both orientations -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] {n m : ℕ}

theorem tensor_intertwine (dual : Bool) (t : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (U : Fin m → Fin m → Op E) (F : E →ₗ[ℂ] (Word n m → ℂ))
    (h : ∀ i j v, F (U i j v) = Haar.oriented dual (unitMatrix n) i j *ᵥ F v) (v : E) :
    F (orbit ((-Complex.I) • ∑ i, ∑ j, Z i j • U i j) t v) =
      powerMatrix n (ideal dual t Z) *ᵥ F v := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Exact all-group lengths and local ordinal numbers

The ordered enumerations here are the very equivalences used in
PulseCompact.insert. No post-sorting permutation of a subword is hidden.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop key_inj key_lt)
namespace FourierSchur.PulseRoute

variable {k m p w : ℕ}

def Unique (q : Requests p m) :=
  ∀ s t a, q s = some a → q t = some a → s = t

theorem all_unique (p : ℕ) : Unique (allGroups p) := by sorry

theorem key_of_some {q : Requests p m} {s : Fin m} {a : Word p} (h : q s = some a) :
    codeQ q s = key a := by sorry

theorem some_of_key {q : Requests p m} {s : Fin m} {a : Word p} (h : codeQ q s = key a) :
    q s = some a := by sorry

theorem tape_left (q : Requests p m) (x : Source p w k) (i : Fin k) :
    tape q x (Fin.castAdd m i) = key (mask x i) := by sorry

theorem tape_right (q : Requests p m) (x : Source p w k) (s : Fin m) :
    tape q x (Fin.natAdd k s) = codeQ q s := by sorry

theorem length_le (q : Requests p m) (x : Source p w k) (s : Fin m) :
    (length q x s).val ≤ k+m := by sorry

theorem length_zero (q : Requests p m) (x : Source p w k) (s : Fin m) (h : q s = none) :
    length q x s = 0 := by sorry

theorem length_exact (q : Requests p m) (hu : Unique q) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : q s = some a) : (length q x s).val = (packed a x).1.card := by sorry

theorem position_at (q : Requests p m) (x : Source p w k) (a : Word p)
    (j : Fin (packed a x).1.card) :
    (position q x ((packed a x).1.orderIsoOfFin rfl j).val).val = j.val := by sorry

theorem within (q : Requests p m) (x : Source p w k) (i : Fin k) (a : Word p)
    (h : mask x i = a) :
    ∃ j : Fin (packed a x).1.card, ((packed a x).1.orderIsoOfFin rfl j).val = i ∧
      (position q x i).val = j.val := by sorry

theorem index_inj (q : Requests p m) (x : Source p w k) :
    Function.Injective (index q x) := by sorry

theorem dense_length (B : ℕ) (x : Source p w k) (a : Word p) :
    ((dense B x).2 a).1.val = (packed a x).1.card := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint sampling followed by its adjoint, in either quadrature basis -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]
open Oscillator FockFields

theorem turn_other {M : Type} [Fintype M] [DecidableEq M] (m : M) :
    turn true * Q (X:=Unit) false m = -(Q true m * turn true) := by sorry

theorem turn_norm (v : Domain V g r) :
    ‖fockMap V g r (turn true) v‖ = ‖v‖ := by sorry

theorem turn_components (m : Axis g r) (v : Domain V g r) :
    let w := fockMap V g r (turn true) v
    ‖fockMap V g r (Q false m) w‖ + ‖fockMap V g r (Q true m) w‖ =
      ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖ := by sorry

omit [CompleteSpace V] in
theorem turn_waves (v : Domain V g r) :
    waves false (fockMap V g r (turn true) v) = waves true v := by sorry

def recover (N : ℕ) [NeZero N] (M V : Type) [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :
    Field M V →L[ℂ] Field M V :=
  (ContinuousLinearMap.adjoint (boxE M N V)).comp (boxE M N V) -
    ContinuousLinearMap.id ℂ _

theorem restore_position (N : ℕ) [NeZero N] (hN : Even N) (v : Domain V g r) :
    ‖recover N (Axis g r) V (waves false v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

theorem restore_core (N : ℕ) [NeZero N] (hN : Even N) (q : Bool) (v : Domain V g r) :
    ‖recover N (Axis g r) V (measureBasis (H:=V) (g:=g) (r:=r) q v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by sorry

end FourierSchur.PulseGrid

end
end
