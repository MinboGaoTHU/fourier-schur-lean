import Reference.Interactions.ShareNarrow
import Reference.MainResults.TransformDefinitions
import Reference.QueryCircuits.QueryScanSort
import Reference.RowOperations.RowRecursionSplitLength
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.HarmonicAnalysis.HaarActionPin
import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.Discretization.GridGroverInput
import Reference.Gaussian.StatePreparation
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.AlphabetCircuits.DensePair
import Reference.Interactions.PriceChecked
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RowOperations.RowRecursionPathRead
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Synthesis.UniformSynthesis
import Reference.QueryCircuits.QueryNarrowBoth

-- Discrete Gaussian Main Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generated sign extension, including the equal-width case.
An unused spare wire makes every indexed row a valid CNOT, even off the loop. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform Toffoli
open SmallEraseTM (parameters)
open NandCompiler (ket join left right zeros bits_ext join_left join_right right_inj separate)
open EffectiveLibraryBits
variable {w l j : ℕ}

def source (w l : ℕ) := left (w+1) (l+1) (Fin.last w)
def target (w l j : ℕ) := right (w+1) (l+1) (item l j)

theorem distinct (w l j : ℕ) : source w l ≠ target w l j := by sorry

def copyRow (w l j : ℕ) : Circuit (w+1+(l+1)) :=
  [controlNot (source w l) (target w l j) (distinct w l j)]

def copyPrefix (w l j : ℕ) := (List.range j).flatMap (copyRow w l)

def extendSign (w l : ℕ) := copyPrefix w l l

theorem copy_length (w l j : ℕ) : (copyPrefix w l j).length = j := by sorry

def copying (x : Bits (w+1)) (l j : ℕ) :=
  join x (fun i : Fin (l+1) => if i.val < j then x (Fin.last w) else false)

theorem step_copy (x : Bits (w+1)) (hj : j < l) :
    run (copyRow w l j) (ket (copying x l j)) = ket (copying x l (j+1)) := by sorry

theorem prefix_run (x : Bits (w+1)) (h : j ≤ l) :
    run (copyPrefix w l j) (clean (w+1) (l+1) (ket x)) = ket (copying x l j) := by sorry

theorem extension (x : Bits (w+1)) (l : ℕ) :
    run (extendSign w l) (clean (w+1) (l+1) (ket x)) =
      clean (w+1+l) 1 (ket (join x (fun _ : Fin l => x (Fin.last w)))) := by sorry

theorem extension_uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+1+(v q+1)) (fun q => extendSign (u q) (v q)) := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Uniform Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary bit selection and guarded generation of two bounded subcircuits -/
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

open Polynomial (X eval_X eval_add eval_C)
open SmallCycleControl (bits)
variable {w : ℕ → ℕ} {C D : ∀ i, Circuit (w i)}

theorem small_of_cap {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Small g)
    (h : ∀ a, f a ≤ g a) : Small f := by sorry

theorem bit_clamp (x j : ℕ) :
    x.testBit j = x.testBit (min j (bits x)) := by sorry

theorem bit_fast : Fast (fun x : ℕ × ℕ => x.1.testBit x.2) := by sorry

theorem uniform_branch (hC : Uniform parameters w C) (hD : Uniform parameters w D)
    {f : ℕ → Bool} (hf : Fast f) (B : ℕ)
    (hc : ∀ i, (C i).length ≤ B) (hd : ∀ i, (D i).length ≤ B) :
    Uniform parameters w (fun i => if f i then C i else D i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical, adjoint, and time bounds for the ordered machine output -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss)
variable {W : ℕ}

theorem sound_at {C : Circuit (spaceLayer k p p)}
    (h : prewidth n (k+1) + spaceLayer k p p ≤ W)
    (g : prewidth n (k+1) + wires k ≤ W)
    (hc : C.length ≤ costLayer k p p) (ec : StageExec k C (errorLayer k p p)) :
    RowSound n p k (block _ h C ++ block _ g (drop k)) := by sorry

def stageSize (q j : ℕ) := spaceLayer (level q j) (timeBits q) (timeBits q)
def stageCost (q j : ℕ) := costLayer (level q j) (timeBits q) (timeBits q)
def stageError (q j : ℕ) := errorLayer (level q j) (timeBits q) (timeBits q)
abbrev Stages := ∀ q j : ℕ, Circuit (stageSize q j)

def Correct (C : Stages) : Prop :=
  ∀ q j, (C q j).length ≤ stageCost q j ∧
    StageExec (level q j) (C q j) (stageError q j)

theorem stage_core {G : ℕ} {δ : ℝ} (h : SmallGrowth.Implements k N G δ) :
    ∃ c : Circuit N, c.length ≤ G ∧ StageExec k c δ := by sorry

theorem exists_stages : ∃ C : Stages, Correct C := by sorry

theorem stage_fit (q j : ℕ) : offset q j + stageSize q j ≤ work q := by sorry

def cell (C : Stages) (q j : ℕ) : Circuit (work q) :=
  block (offset q j) (stage_fit q j) (C q j) ++ onRow drop q j

def assemble (C : Stages) := rows (cell C) count

theorem cell_sound {C : Stages} (h : Correct C) (q j : ℕ) (hj : j < count q) :
    RowSound (degree q) (timeBits q) (j+1) (cell C q j) := by sorry

theorem assembled {C : Stages} (h : Correct C) (q : ℕ) :
    ((assemble C q).length:ℝ) ≤ SmallCost.gates (degree q) (timeBits q) ∧
    SmallQFT.Action (degree q) (work q) (assemble C q) (((2:ℝ)^q.unpair.2)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the common program at an arbitrary change site. Use the
physical control/word embedding to obtain a single size table across
all controls, including every occurrence in the phase program. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer
open QuerySegmentsFlags QuerySegmentsBank QuerySegmentsSession
open QuerySegmentsTargets (Coeff energy data_norm)
open QueryPhysical (TwoWay Proposition71)
open QueryPulseThreshold (callExponent pulseDegree)
open QueryPulse PhaseLogCalls
open RowRecursionPrice (Table TableOK RowOK Covers layerDegree)
open InitCapacity (factor)
open InitSchedule (size)
variable {M r v L J k b n u G R t : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}
  {I X : Type} [Fintype I] [Nonempty I]

abbrev alpha (A : ℝ) := A+1+1
abbrev degree (A : ℝ) := 3+(6+layerDegree (alpha A+4) 10)

theorem phase (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b) (c : Call) (hc : c ∈ calls L M r v J)
    [Nonempty (Fin c.change.alphabet)] (hk : 0 < k) (hkm : k ≤ M)
    (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (l : List Query) (hl : Common (scale A C L) (alpha A+1) l)
    (hp : Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : QueryPhysical.Priced lib R) (hδ : 0 ≤ δ)
    (hd : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L))
    (ht : 2 ≤ t) (hG : G ≤ (scale A C L)^t) (hR : R ≤ (scale A C L)^t) :
    let P := QueryCapacityPack.embed c.change.alphabet e hτ
    let N := scale A C L
    let z : I → ℝ := fun _ => c.z
    ∃ (ys : Query → Layers I k c.change.alphabet c.change.limit N 10 (alpha A+4))
      (rows : Query → Table),
      (∀ q ∈ l, WellFormed P X c.D N 10 (alpha A+4) (ys q)) ∧
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers c.D y.s a ∧ RowOK c.change a)
        (ys q) (rows q)) ∧
      (∀ j : I, TableOK (N^degree A) c.change
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten)) ∧
      ((∀ q ∈ l, Priced P X M c.D N 10 t (alpha A+4) (ys q)) →
        ∀ x : X → Coeff I k c.change.alphabet, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, c.change.limit < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => pack P (QuerySegmentsTargets.data (fun _ => 0) (x i)))
          (fun i => pack P (QuerySegmentsTargets.data z (x i)))
          (M * N^(pulseDegree (power A) 1 10 + 4*t + 21)) (Real.exp (-(alpha A)*N))) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assembly of a single gate sequence, retaining charges through
initialization, serial halving and inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open InitLaunch (Domain)
open InitSchedule (size precision fits)
open InitCapacity (factor)
open HalfPhysical (state)
open RowHalving (permutation charge prefixPrice loss)
open QueryPhysical (Library)
variable {M v u r d B h : ℕ} {A C L g δ : ℝ} {lib : Library} {l : List ℕ}

theorem terminal_trace (hu : 2 ≤ u) (e : u = r+d)
    (ext : Extend lib M r d h v (by omega) (by omega) g δ l) :
    Trace lib (fun x : Domain M u v => state (by omega : 2 ≤ u+h) (by omega) 1 x)
      (permutation hu) (g + prefixPrice M u) δ l.reverse := by sorry

theorem traced_assembly (lib : Library) (hu : 2 ≤ u) (hm : u ≤ M) (hb : 16 ≤ B) (hbu : B ≤ u)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 16*(factor A C+1) ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let Δ := Encoding.up u B
    let a := u + Δ
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size a j)) ∧ fits M q (size a J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size a J + M ≤ 2^b ∧
      ∃ hcut : u = (u-2*Δ) + 2*Δ,
      ∀ (G H : ℕ → ℝ) (U V : ℕ → List ℕ) (g : ℝ) (l : List ℕ),
      Receipts lib U V M v B a (A+1) L G H J (by unfold a; omega) →
      Extend lib M (u-2*Δ) (2*Δ) Δ v (by omega) (by omega)
        g (loss (A+1) L) l →
      Trace lib (fun x : Domain M u v => InitWires.src x.val) (permutation hu)
        (charge M b J u A C L G H g) (Real.exp (-A*L)) (history U V J ++ l.reverse) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Padded Physical Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.1 on the padded alphabet. The strongly differentiable
flow used by G.4 is the pulse group on the common graph domain. All
products in the smoothness condition are lifts of occupation polynomials.
The pulse index and its duration are shared by all the design seeds. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics HaarPulse
open Filter
open scoped Topology
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] Pulse.realNormed

variable {g r : ℕ} {ι : Type} (k l n : ℕ) (p : ι → HaarPulse.Pulse g r)
abbrev Space (k l g r n : ℕ) := Multi (Fin n) (Pulse.W k l g r)

def gen (i : ι) : Module.End ℂ (Space k l g r n) :=
  replicateOp (Fin n) (Pulse.W k l g r) ((p i).physicalH k l)

def unitary (i : ι) (s : ℝ) : Space k l g r n ≃ₗᵢ[ℂ] Space k l g r n :=
  repeatU (Fin n) (((p i).groupH k l).U s)

theorem unitary_apply (i : ι) (s : ℝ) (x : Space k l g r n) (z : Fin n) :
    unitary k l n p i s x z = ((p i).groupH k l).U s (x z) := by sorry

/-! On any common graph domain, polynomials can be transported before
or after amplifying the domain with the finite seed. -/
section Generic
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Ring A] [Algebra ℂ A]
  (φ : A →ₐ[ℂ] Module.End ℂ E) (X : ι → A)

def ampGen (i : ι) : Module.End ℂ (Multi (Fin n) E) := replicateOp (Fin n) E (φ (X i))

theorem amp_mon (w : List ι) :
    Duhamel.mon (E:=Multi (Fin n) E) (ampGen n φ X) w =
      replicateOp (Fin n) E (φ (w.map X).prod) := by sorry

theorem deriv_of_complex_slope {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ → V} {v : V} {s : ℝ}
    (h : Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) • (f (s+t) - f s)) (𝓝[≠] 0) (𝓝 v)) :
    HasDerivAt f v s := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (P : ∀ i, FockUnitary.Flow (E:=E) (φ (X i)))
  (hP : ∀ i Q x s, HasDerivAt (fun t => φ Q ((P i).U t x)) (φ Q (φ (X i) ((P i).U s x))) s)

include hP in
theorem amp_slope (Q : A) (i : ι) (x : Multi (Fin n) E) (s : ℝ) :
    Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) •
      (diag (Fin n) (φ Q) (repeatU (Fin n) ((P i).U (s+t)) x) -
       diag (Fin n) (φ Q) (repeatU (Fin n) ((P i).U s) x))) (𝓝[≠] 0)
      (𝓝 (diag (Fin n) (φ Q) (ampGen n φ X i (repeatU (Fin n) ((P i).U s) x)))) := by sorry

def ampFlow : Duhamel.Flow (E:=Multi (Fin n) E) (ampGen n φ X) where
  P i s := (repeatU (Fin n) ((P i).U s)).toLinearEquiv.toLinearMap
  norm i s x := (repeatU (Fin n) ((P i).U s)).norm_map x
  zero i := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro z
    exact (P i).zero (x z)
  inv i s := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro z
    change (P i).U s ((P i).U (-s) (x z)) = x z
    rw [← FockUnitary.Flow.add,add_neg_cancel,FockUnitary.Flow.zero]
  smooth w i x s := by
    rw [amp_mon n φ X w]
    exact deriv_of_complex_slope (amp_slope n φ X P hP (w.map X).prod i x s)
  intertwine i t x := by
    apply PiLp.ext
    intro z
    exact (P i).commute t (x z)

end Generic

theorem mon_packet (w : List ι) :
    ∃ Q : (Pulse.family k l g r).poly,
      Duhamel.mon (E:=Space k l g r n) (gen k l n p) w =
      replicateOp (Fin n) (Pulse.W k l g r) ((Pulse.family k l g r).lift Q) := by sorry

theorem smooth_packet (Q : (Pulse.family k l g r).poly) (i : ι)
    (x : Space k l g r n) (s : ℝ) :
    Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) •
      (diag (Fin n) ((Pulse.family k l g r).lift Q) (unitary k l n p i (s+t) x) -
       diag (Fin n) ((Pulse.family k l g r).lift Q) (unitary k l n p i s x)))
      (𝓝[≠] 0)
      (𝓝 (diag (Fin n) ((Pulse.family k l g r).lift Q)
        (gen k l n p i (unitary k l n p i s x)))) := by sorry

def flow : Duhamel.Flow (E:=Space k l g r n) (gen k l n p) :=
  ampFlow (E:=Pulse.W k l g r) n (Pulse.family k l g r).lift (fun i => (p i).hOp k l)
    (fun i => (p i).groupH k l) (fun i => (p i).groupH_post k l)

theorem flow_apply (i : ι) (s : ℝ) (x : Space k l g r n) (z : Fin n) :
    (flow k l n p).P i s x z = ((p i).groupH k l).U s (x z) := by sorry

theorem gen_eq (i : ι) : gen k l n p i = (-Complex.I) •
    replicateOp (Fin n) (Pulse.W k l g r) (HaarExpand.hamiltonian k l (p i)) := by sorry

theorem bracket_scale {R : Type} [Ring R] [Algebra ℂ R] (a b : ℂ) (X Y : R) :
    FourierSchur.Pulse.bracket (a • X) (b • Y) = (a*b) • Collective.bracket X Y := by sorry

theorem map_nest {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (X : ι → R) (Y : ι → S)
    (h : ∀ i, Y i = (-Complex.I) • φ (X i)) (w : List ι) (j : ι) :
    Duhamel.nest Y w j = (-Complex.I)^(w.length+1) • φ (Duhamel.nest X w j) := by sorry

theorem nest_hamiltonian (w : List ι) (j : ι) :
    Duhamel.nest (fun i => HaarExpand.hamiltonian k l (p i)) w j =
      HaarExpand.bracketList k l (w.map p) (p j) := by sorry

theorem nest_eq (w : List ι) (j : ι) :
    Duhamel.nest (gen k l n p) w j = (-Complex.I)^(w.length+1) •
      replicateOp (Fin n) (Pulse.W k l g r)
        (HaarExpand.bracketList k l (w.map p) (p j)) := by sorry

theorem nest_norm (w : List ι) (j : ι) (x : Space k l g r n) :
    ‖Duhamel.nest (gen k l n p) w j x‖ =
      ‖diag (Fin n) (HaarExpand.bracketList k l (w.map p) (p j)) x‖ := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Interaction Layer Next Band Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact row witnesses remain attached through time discretization,
padding, and alignment across lengths. No stage is reclassified from
the weaker ancestry-only predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree rotations turnAt rotateArm)
open QueryNarrow
open QueryCapacity QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites TransportLevel
open QuerySegmentsRotation (source)
open QuerySegmentsLayer QuerySegmentsRows

variable {k d w L p r : ℕ} {D C A h : ℝ}

def Chosen (D : ℝ) (s : Stage k d) : Prop :=
  (∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k,
    z.Valid (zone k z.b) ∧ s = turnAt D d z hl ∧
    ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (zone k z.b) Prod.fst (D:ℂ)⁻¹ ((turnAt D d z hl).H j)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧
    ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Complete (tree k) (Nat.clog 2 d) i xs

theorem rotate (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (QueryCapacity.Row (Sites k)))
    (hZ : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧
      (∀ s ∈ ss, Chosen D s ∧ IsTurn s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ} {ls : List (List (O k d))},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls →
        ∃ Ws, List.Forall₂ (fun s W => Works w L p r A C s W ∧ Keeps w W) ss Ws ∧
          Ws.reverse.prod = ls.flatten.reverse.prod := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by sorry

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, InteractionLayerLedger.Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by sorry

theorem tick_script (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    InteractionLayerLedger.Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by sorry

theorem actual_row (s : Stage k d) (hs : Chosen D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

omit [Fintype J] [Nonempty J] in
theorem chosen_rows {I : Type} {m : ℕ} (stage : I → Stage k d) (extra : I → O k d → Prop)
    {xs : List I} {ys : List (Layer J k d w m)}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Chosen D (stage i)) :
    ∀ y ∈ ys, Chosen D y.s := by sorry

omit [Fintype J] in
theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Chosen D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    InteractionLayerLedger.Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by sorry

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  InteractionLayerLedger.Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger (digits cycles err evolveAll)
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  InteractionLayerLedger.Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel View
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Observations of two cells at different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open InteractionLayerShare (Clock grow addSites ordering)
open PrefixCoordinates (Sites)
open InteractionLayerRoute (Instruction)
open InteractionLayerNext.BandTree (Sibling)
open QuerySegmentsAncestry (support)
variable {M e i : ℕ} {b : Bool} {k l : Clock M} {a : Sites M}
  {s t : Site (Sites k.val)} {u w : Site (Sites l.val)}

def View (k : Clock M) (a : Sites M) (s : Site (Sites k.val))
    (n : ℕ) (v : Instruction (2*M)) :=
  ∃ A B, Sibling s n A B ∧ A.Nonempty ∧ B.Nonempty ∧
    a ∈ addSites k (A ∪ B) ∧ v = value k a A B

def Match (k l : Clock M) (a : Sites M) (s : Site (Sites k.val)) (u : Site (Sites l.val)) :=
  ∀ n v, View k a s n v ↔ View l a u n v

theorem View.supported {n : ℕ} {v : Instruction (2*M)} (h : View k a s n v) :
    a ∈ addSites k s.support := by sorry

theorem absent (hs : a ∉ addSites k s.support) (hu : a ∉ addSites l u.support) :
    Match k l a s u := by sorry

theorem view_zero (k : Clock M) (a : Sites M) (s t : Site (Sites k.val))
    (v : Instruction (2*M)) :
    View k a (.node s t) 0 v ↔ s.support.Nonempty ∧ t.support.Nonempty ∧
      (a ∈ addSites k s.support ∨ a ∈ addSites k t.support) ∧
        v = value k a s.support t.support := by sorry

theorem view_next (k : Clock M) (a : Sites M) (s t : Site (Sites k.val))
    (n : ℕ) (v : Instruction (2*M)) :
    View k a (.node s t) (n+1) v ↔ View k a s n v ∨ View k a t n v := by sorry

theorem Match.node (hs : Match k l a s u) (ht : Match k l a t w)
    (es : s.support.Nonempty ↔ u.support.Nonempty)
    (et : t.support.Nonempty ↔ w.support.Nonempty)
    (ms : a ∈ addSites k s.support ↔ a ∈ addSites l u.support)
    (mt : a ∈ addSites k t.support ↔ a ∈ addSites l w.support)
    (hev : s.support.Nonempty → t.support.Nonempty →
      value k a s.support t.support = value l a u.support w.support) :
    Match k l a (.node s t) (.node u w) := by sorry

theorem cell_ne (hs : Cell b e i s) (hk : i*2^e < k.val) :
    s.support.Nonempty := by sorry

theorem Match.glue (hs : Match k l a s u) (ht : Match k l a t w)
    (cs : Cell b e (2*i) s) (ct : Cell b e (2*i+1) t)
    (cu : Cell b e (2*i) u) (cw : Cell b e (2*i+1) w)
    (hk : (2*i+1)*2^e < k.val) (hl : (2*i+1)*2^e < l.val)
    (ha : a.2.val < k.val ↔ a.2.val < l.val) :
    Match k l a (joinSide b s t) (joinSide b u w) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Canonical control word, its padded scan keys, and the two retractions
through the actual tag bits of the full-capacity record. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open Model RoutingCircuit BitCircuit PrefixCoordinates
open NandCompiler (join ket)
open InteractionLayerEvolve (Copies)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (rows fullBits fullFrame table span)
open InteractionLayerShare (Clock ordering)
open InteractionLayerAddress (readKeys read_cost size keyFee)
open ElementaryFixed (quant W)
open QueryScan (Input)
variable {M d n p : ℕ} {X : Type}
  (t : ℕ) (b : Bool) (i : Fin (n+1)) (en : Clock M → Bool)
  (f : Clock M → ℝ) (k : X → Clock M) (u : X → Sites M → Fin d)

abbrev Panel (M p : ℕ) := Clock M × W p × Bool

def dial (en : Clock M → Bool) (f : Clock M → ℝ) (p : ℕ) (a : Clock M) :=
  (quant p (f a), en a)

def input (p : ℕ) (x : X) :=
  ((k x,dial en f p (k x)),u x ∘ ordering M)

def keys (x : X) := readKeys (ordering M) t b i (en (k x)) (k x)

def stamp (p : ℕ) (x : X) :=
  join (code (k x,dial en f p (k x))) (code (keys t b i en k x))

def data (p : ℕ) (hd : 1 ≤ d) (x : X) :=
  fullBits p (fun _ => f (k x)) (keys t b i en k x) (ordering M) ⟨0,hd⟩ (fun _ => false) (u x)

def output (p : ℕ) (hd : 1 ≤ d) (x : X) :=
  Reg.mk (rows p (data t b i en f k u p hd x) (stamp t b i en f k p x) (table M {d}))

def R (M n : ℕ) := keyFee M (2*M) (size M n)

theorem keys_from (p : ℕ) : From (input en f k u p) (keys t b i en k) (R M n) := by sorry

theorem tag_from (p : ℕ) :
    From (input en f k u p) (fun x => Reg.mk (stamp t b i en f k p x)) (0 + R M n) := by sorry

theorem untag (p : ℕ) (hd : 1 ≤ d) :
    From (output t b i en f k u p hd) (keys t b i en k) (2 + 0) := by sorry

theorem restore (p : ℕ) (hd : 1 ≤ d) {c : ℕ}
    (h : From (output t b i en f k u p hd) (fun x => u x ∘ ordering M) c) :
    From (output t b i en f k u p hd) (fun x => Reg.mk (code (input en f k u p x))) (2+c+0) := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load one pair of signed clocks per length. The input word and
length label suffice to erase all workspace after the query sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit RoutingRecord BitCircuit
open InteractionLayerShare (Clock Positive)
open InteractionLayerRoute (digit_cost digit_eq digitFee code_bijective)
open InteractionLayerEvolve (clocks Copies)
open InteractionLayerEvolve.Copies (Reg)
open ElementaryFixed (W quant)
variable {X B : Type} [Encoding B] {M p : ℕ}

theorem fst_clock (k : X → Clock M) (b : X → B) :
    From (fun x => Reg.mk (code (k x,b x))) k (digitFee (M+1)) := by sorry

abbrev Dial (p : ℕ) := Bool → W p

def dial (p : ℕ) (t : Positive M → ℝ) (k : Clock M) : Dial p :=
  if h : 0 < k.val then fun c => quant p (clocks (t ⟨k,h⟩) c) else fun _ => 0

def stamp (p : ℕ) (t : Positive M → ℝ) (k : Positive M) :=
  code (k.val,dial p t k.val)

theorem stamp_clock (p : ℕ) (t : Positive M → ℝ) (k : X → Positive M) :
    From (fun a => Reg.mk (stamp p t (k a))) (fun a => (k a).val) (digitFee (M+1)) := by sorry

theorem stamp_read (p : ℕ) (t : Positive M → ℝ) (k : X → Positive M) (c : Bool) :
    Copies (fun a => stamp p t (k a)) (fun a => code (quant p (clocks (t (k a)) c))) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract a common conjugated middle evolution from the signed
sector pulse. The phase needed on the output is exactly the same as
the phase on the input, including inactive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open QueryKey (Layer)
open QueryCutLevelRows (Cuts)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (cut)
open QuerySegmentsTemplate (sector)
open QuerySegmentsLayer (Full)
open PrefixCoordinates (Sites)
open InteractionLayerWire (field hamiltonian)
open InteractionLayerLedger.Comb (Run)
open ModeDecomposition (rotation)
open QueryPrecision (evolution)
open ElementaryFixed (val)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X : Type} {k d D w m : ℕ} {j : Fin 3} {rs : Layer (Sites k) d}
  {x y : X → Full k d}

def applyPhase (rs : Layer (Sites k) d) (j : Fin 3) (x : Full k d) :=
  rotation (field rs) (-QuerySegments.sample j) x

structure Branch (D w : ℕ) (j : Fin 3) (rs : Layer (Sites k) d) (t : ℝ)
    (x y : X → Full k d) : Prop where
  valid : Cuts rs
  clock : |t| ≤ 1
  initial : ∀ a, ∃ u : QueryFlow.Sector (sector (source k) rs w),
    QueryFlow.embed (source k) _ u = applyPhase rs j (x a)
  result : ∀ a, evolution (hamiltonian rs) D t (applyPhase rs j (x a)) = applyPhase rs j (y a)

theorem quiet (D w : ℕ) (j : Fin 3) (x : X → Full k d) :
    Branch D w j [] 0 x x := by sorry

theorem active (D : ℕ) (hr : Cuts rs) (h : Run w m (cut D rs) j x y) :
    ∃ t, Branch D w j rs t x y := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A script-independent encoding for any family of controlled layers,
with a single overall price. Only the current pair of rounded clocks is
materialized, even during a long digital script. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (Allowed)
open QueryCapacityPack (embed)
open QueryPulseThreshold (threshold base callBits)
open QuerySegmentsSession (Layers Priced)
variable {J X : Type} [Fintype J] {M d w D n p k b L t r a : ℕ}
  {A : ℝ} {τ : J → Bits n}

def standard (p M d a n b : ℕ) :=
  currentFee M d a n p + bill p M d (tagBits n p 1) b

theorem wired (p b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) :
    Wired (embed d (source M) hτ) X p M D b (standard p M d (Fintype.card J) n b) y := by sorry

theorem total_price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ L^t) (ha : a ≤ M*L^t) :
    standard p M d a n 0 ≤ M * L^(4*t+52) := by sorry

theorem priced (hτ : Function.Injective τ) (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (hn : n ≤ L^t) (ha : Fintype.card J ≤ M*L^t)
    (ys : Layers J M d w L r A) (hy : ∀ y ∈ ys, Allowed D y.s) :
    Priced (embed d (source M) hτ) X M D L r (4*t+52) A ys := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Connect every length sector of the common data register to
the corresponding fixed-size transform, on arbitrary input arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler BitCircuit
open Tableaux hiding width
open GateBounds hiding bits
open RectWire (Packet)
open SmallCycleControl (Digit)
open SchurSlice (W)
open scoped Classical
variable {n : ℕ}

def changeFee (n : ℕ) := 192*(route n+route n)+3*(width (Packet n)+width (Packet n))

theorem route_le {k : ℕ} (h : k ≤ n) : route k ≤ route n := by sorry

theorem packet_le {k : ℕ} (h : k ≤ n) : width (Packet k) ≤ width (Packet n) := by sorry

theorem convert (a : Digit n) :
    Reach (fun r => ket (symbol a r))
      (fun r => ket (symbol (Fin.last a.val) r)) (changeFee n) := by sorry

def slice (a : Digit n) (x : Images n → ℂ) (g : Perm a.val) := x ⟨a,g⟩

theorem before (a : Digit n) :
    Reach (fun x => src x a) (fun x => Krovi.source (slice a x)) (changeFee n) := by sorry

theorem after (a : Digit n) :
    Reach (fun x => Krovi.target (slice a x)) (fun x => dst x a) (changeFee n) := by sorry

abbrev Inputs (n : ℕ) := {x : Images n → ℂ // ‖load (FourierCode.code n).input x‖ = 1}

theorem bound (a : Digit n) (x : Inputs n) : ‖Krovi.source (slice a x.val)‖ ≤ 1 := by sorry

theorem block (a : Digit n) {δ G : ℝ} (hd : 0 ≤ δ)
    (h : ∃ z, ∃ c : Circuit (W a.val+z), Krovi.Fourier a.val z c δ ∧ (c.length:ℝ) ≤ G) :
    Approx (fun x : Inputs n => src x.val a) (fun x => dst x.val a)
      (changeFee n+G+changeFee n) δ := by sorry

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Main Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! End-to-end amplification of a binary threshold family on the signed grid.
The input program and its reversible predicate, not projected maps, are
physical lists. Every operation here, including the inverse and all scratch
tests, is generated from those lists. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4100
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (ket zeros)
open EffectiveLibraryBits
open DiscreteGaussianError (signedState)
open Grid (spacing)
open GridGaussian (tolerance)
variable {n t a p c : ℕ}

def scratch (n t a : ℕ) := t+a+1 + (1+(n+(t+a+1)))

theorem space (n t a : ℕ) : testWidth (n+(t+a)) ≤ n+scratch n t a := by sorry

def prepareSigned (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :=
  widen (space n t a) (amplify (n:=n) (t:=t+a) (prepare C D) p)

theorem cost (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :
    (prepareSigned C D p).length ≤ (2*p+1)*(C.length+2*(t^2+t)+(2*D.length+1)) +
      p*(28*(n+(t+a+1))+6) := by sorry

theorem prepareSigned_error (C : Circuit n) {f : Bits (n+t) → Bool}
    {D : Circuit (n+t+(1+a))} (hd : Sets f D)
    {z v : Space n} {δ : ℝ} (hp : 1 ≤ p)
    (hm : ∀ x, run C (ket (zeros n)) x * average f x =
      (Real.sin (GridAmplification.angle p) : ℂ) * v x)
    (hv : ‖v-z‖ ≤ δ) :
    ‖run (prepareSigned C D p) (ket (zeros (n+scratch n t a))) -
      clean n (scratch n t a) z‖ ≤ (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

theorem signed_error (hc : 3 ≤ c) (C : Circuit (2*c))
    {f : Bits (2*c+t) → Bool} {D : Circuit (2*c+t+(1+a))} (hd : Sets f D)
    {v : Space (2*c)} (hp : 1 ≤ p)
    (hm : ∀ x, run C (ket (zeros (2*c))) x * average f x =
      (Real.sin (GridAmplification.angle p) : ℂ) * v x)
    (hv : ‖v-signedState (2*c)‖ ≤ tolerance (c+3)) :
    ‖run (prepareSigned C D p) (ket (zeros (2*c+scratch (2*c) t a))) -
      clean (2*c) (scratch (2*c) t a) (signedState (2*c))‖ ≤
        5 * spacing (2^(2*c)) := by sorry

variable {u v w r : ℕ → ℕ}

theorem scratch_fast (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    Fast (fun q => scratch (u q) (v q) (w q)) := by sorry

theorem generated {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (u q+v q+(1+w q))}
    (hu : Fast u) (hv : Fast v) (hw : Fast w) (hr : Fast r) (hp : ∀ q, 1 ≤ r q)
    (hc : Uniform parameters u C) (hd : Uniform parameters (fun q => u q+v q+(1+w q)) D) :
    Uniform parameters (fun q => u q + scratch (u q) (v q) (w q))
      (fun q => prepareSigned (C q) (D q) (r q)) ∧
    Uniform parameters (fun q => u q + scratch (u q) (v q) (w q))
      (fun q => dagger (prepareSigned (C q) (D q) (r q))) := by sorry

end FourierSchur.DiscreteGaussianMain

end
end

-- Discrete Gaussian Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed Fourier window without an extra wire. On a short window this
extends the sign into every high wire. In the full-width case the copy loop
is empty. The off-loop addresses remain legitimate for the binary printer. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.DiscreteGaussianWindow
open Model Model.Generation SmallUniform Toffoli
open SmallEraseTM (parameters)
open NandCompiler (ket join left right zeros bits_ext join_left join_right right_inj separate)
open EffectiveLibraryBits
open DiscreteGaussianError (signExtend)
open DiscreteGaussianMain (plus_fast flat_run)
variable {w l j : ℕ}

def src (w l : ℕ) := left (w+2) l (Fin.last (w+1))

def dst (w l j : ℕ) : Fin (w+2+l) :=
  ⟨if j < l then w+2+j else 0, by split <;> omega⟩

theorem apart (w l j : ℕ) : src w l ≠ dst w l j := by sorry

def row (w l j : ℕ) : Circuit (w+2+l) := [controlNot (src w l) (dst w l j) (apart w l j)]

def block (w l j : ℕ) := (List.range j).flatMap (row w l)

theorem count (w l j : ℕ) : (block w l j).length = j := by sorry

def copying (x : Bits (w+2)) (l j : ℕ) :=
  join x (fun i : Fin l => if i.val < j then x (Fin.last (w+1)) else false)

theorem step (x : Bits (w+2)) (hj : j < l) :
    run (row w l j) (ket (copying x l j)) = ket (copying x l (j+1)) := by sorry

theorem block_run (x : Bits (w+2)) (h : j ≤ l) :
    run (block w l j) (clean (w+2) l (ket x)) = ket (copying x l j) := by sorry

theorem copy_sign (x : Bits (w+2)) (l : ℕ) :
    run (block w l l) (clean (w+2) l (ket x)) = ket (signExtend x l) := by sorry

def window (w l : ℕ) :=
  Control.place (Control.flat (w+2) l) (BinaryQFT.transform (w+2)) ++ block w l l

theorem cost (w l : ℕ) : (window w l).length ≤ (w+2)^2+(w+2)+l := by sorry

theorem block_uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+2+v q) (fun q => block (u q) (v q) (v q)) := by sorry

theorem uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+2+v q) (fun q => window (u q) (v q)) := by sorry

theorem superposition (w l : ℕ) :
    run (window w l) (ket (zeros (w+2+l))) =
      ∑ x : Bits (w+2), FlagFourier.coeff (w+2) • ket (signExtend x l) := by sorry

theorem injective (w l : ℕ) :
    Function.Injective (fun x : Bits (w+2) => signExtend x l) := by sorry

open scoped Classical in
theorem amplitude (w l : ℕ) (y : Bits (w+2+l)) :
    run (window w l) (ket (zeros (w+2+l))) y =
      if ∃ x : Bits (w+2), signExtend x l = y then FlagFourier.coeff (w+2) else 0 := by sorry

open DiscreteGaussianError (extra width width_le)
open EffectiveLibraryBinary (nat_sub nat_mul)

/-- The caller uses parameter q for precision q+2. -/
def low (q : ℕ) := width (q+2) - 2

def high (q : ℕ) := 2*(q+2) - width (q+2)

theorem width_fast : Fast width := by sorry

theorem shift_fast (f : ℕ → ℕ) (hf : Fast f) :
    Fast (fun q : ℕ => f (q+2) - 2) ∧ Fast (fun q : ℕ => 2*(q+2) - f (q+2)) := by sorry

theorem low_fast : Fast low := by sorry

theorem high_fast : Fast high := by sorry

theorem low_width (q : ℕ) : width (q+2) = low q+2 := by sorry

theorem size (q : ℕ) : low q + 2 + high q = 2*(q+2) := by sorry

def actual (q : ℕ) : Circuit (2*(q+2)) :=
  FlagFourier.castCircuit (size q) (window (low q) (high q))

theorem transfer {u v : ℕ → ℕ} {C : ∀ q, Circuit (u q)}
    (hu : Uniform parameters u C) (e : ∀ q, u q = v q) :
    Uniform parameters v (fun q => FlagFourier.castCircuit (e q) (C q)) := by sorry

theorem actual_uniform : Uniform parameters (fun q => 2*(q+2)) actual := by sorry

theorem actual_cost (q : ℕ) : (actual q).length ≤ (2*(q+2))^2+2*(q+2) := by sorry

theorem character_transport (c w l N : ℕ) (hw : width c = w+2) (h : w+2+l = N)
    (x : Bits N) :
    run (FlagFourier.castCircuit h (window w l)) (ket (zeros N)) x =
      DiscreteGaussianMatch.character c N x := by sorry

theorem actual_amplitude (q : ℕ) (x : Bits (2*(q+2))) :
    run (actual q) (ket (zeros (2*(q+2)))) x =
      DiscreteGaussianMatch.character (q+2) (2*(q+2)) x := by sorry

end FourierSchur.DiscreteGaussianWindow

end
end

-- Interaction Layer Flag Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three interpolation phases, on one specified wire. The same gate
is used in the action and in the TM description. The phase for sample
two is evaluated by reflection about 2π, keeping the trigonometric
printer inside its certified interval. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM SmallUniform
open NandCompiler (ket)
open BinaryQFT (localGate oneWire diag diag_apply layout_active)
open QuerySegments (sample)
open Transport (cis angle)
open scoped Classical

variable {n : ℕ}

def sampleAngle (p : Fin 3) (neg : Bool) (x : Bits 1) : ℝ :=
  if x 0 then (if neg then -sample p else sample p) else 0

def sampleGate (i : Fin n) (p : Fin 3) (neg : Bool) : Gate n :=
  localGate (oneWire i) (.inl rfl) (diag (sampleAngle p neg))

theorem sample_value (p : Fin 3) (neg : Bool) (x : Bits 1) :
    Complex.exp (sampleAngle p neg x * Complex.I) =
      if x 0 then cis (if neg then -sample p else sample p) else 1 := by sorry

theorem sample_on (i : Fin n) (p : Fin 3) (neg : Bool) (x : Bits n) :
    (sampleGate i p neg).act (ket x) =
      (if x i then cis (if neg then -sample p else sample p) else 1) • ket x := by sorry

theorem sample_trig (p : Fin 3) :
    Printable (fun _ : Ix => Real.cos (sample p)) ∧
      Printable (fun _ : Ix => Real.sin (sample p)) := by sorry

theorem sample_printed (p : Fin 3) (neg : Bool) : Printed (diag (sampleAngle p neg)) := by sorry

theorem sample_describe (i : Fin n) (p : Fin 3) (neg : Bool) (A : Numerators 1)
    {m : ℕ} (h : Accurate (diag (sampleAngle p neg)) A m) :
    Describes m (sampleGate i p neg) (recordOne i.val A) := by sorry

variable {N : ℕ → ℕ} {i : ∀ q, Fin (N q)} {neg : ℕ → Bool}

theorem sample_fixed (hN : Fast N) (hi : Fast (fun q => (i q).val))
    (p : Fin 3) (s : Bool) :
    Uniform parameters N (fun q => [sampleGate (i q) p s]) := by sorry

theorem sample_uniform (hN : Fast N) (hi : Fast (fun q => (i q).val))
    (p : Fin 3) (hneg : Fast neg) :
    Uniform parameters N (fun q => [sampleGate (i q) p (neg q)]) := by sorry

theorem sample_uniform_var (hN : Fast N) (hi : Fast (fun q => (i q).val))
    {p : ℕ → Fin 3} (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters N (fun q => [sampleGate (i q) (p q) (neg q)]) := by sorry

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Borrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A reversible comparison with a binary constant

Every row reads one bit, the previous borrow and a new scratch bit.  The
most significant row targets the existing digit flag, so its prefix can
then be inverted without copying the answer to another bank.
-/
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

open NandCompiler (separate right_inj)
open SmallReflectionTM (wire)
open SmallCycleControl (bits registers)
variable {j : ℕ}

def borrow (x y : BitVec n) (j : ℕ) := !BitVec.carry j x (~~~y) true
def nextBorrow (x y v : Bool) : Bool :=
  if y then !((!v) && x) else (!x && v)

theorem borrow_succ (x y : BitVec n) (hj : j < n) :
    borrow x y (j+1) = nextBorrow (x.getLsbD j) (y.getLsbD j) (borrow x y j) := by sorry

theorem borrow_ult (x y : BitVec n) : borrow x y n = x.ult y := by sorry

theorem acc_ne_read (n j : ℕ) : accAt n j ≠ readAt n j := by sorry

theorem read_ne_dest (n j : ℕ) : readAt n j ≠ destAt n j := by sorry

def oneBorrow (n j : ℕ) : Circuit (testWidth n) :=
  negativeAnd (accAt n j) (readAt n j) (destAt n j)
    (acc_ne_read n j) (acc_ne_dest n j) (read_ne_dest n j) ++ [bitNot (destAt n j)]

def borrowRow (n d j : ℕ) : Circuit (testWidth n) :=
  if d.testBit j then oneBorrow n j else testRow n j

theorem borrowRow_bounds (n d j : ℕ) :
    7 ≤ (borrowRow n d j).length ∧ (borrowRow n d j).length ≤ 8 := by sorry

theorem borrowRow_run (n d j : ℕ) (y : Bits (testWidth n)) :
    run (borrowRow n d j) (ket y) = ket (Function.update y (destAt n j)
      (y (destAt n j) ^^ nextBorrow (y (readAt n j)) (d.testBit j) (y (accAt n j)))) := by sorry

def cmpPrefix (n d j : ℕ) := (List.range j).flatMap (borrowRow n d)
def cmpWire (n : ℕ) := wire (n+1) (n+1)

theorem cmpWire_eq (n : ℕ) : cmpWire n = right (n+1) (1+(n+1)) (current n (n+1)) := by sorry

theorem borrowRow_untouched (hj : j < n) (d : ℕ) (y : Bits (testWidth n)) (b : Bool) :
    ∃ z, run (borrowRow n d j) (ket y) = ket z ∧
      run (borrowRow n d j) (ket (Function.update y (cmpWire n) b)) =
        ket (Function.update z (cmpWire n) b) := by sorry

theorem cmpPrefix_untouched (hj : j ≤ n) (d : ℕ) (v : Bits (testWidth n)) (b : Bool) :
    ∃ y, run (cmpPrefix n d j) (ket v) = ket y ∧
      run (cmpPrefix n d j) (ket (Function.update v (cmpWire n) b)) =
        ket (Function.update y (cmpWire n) b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One address and loop machine, for both directions and all sizes

This is the composition theorem for an arbitrary stage family. Only the
generation statement depends on the local stage generator. The physical
error and resources below are proved independently for the circuit assembled
from the actual growth theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

def GeneratedStages (C : Stages) : Prop :=
  Uniform parameters (fun z : ℕ => stageSize z.unpair.1 z.unpair.2)
    (fun z => C z.unpair.1 z.unpair.2)

theorem uniform_cell {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters (fun z => work z.unpair.1) (indexed (cell C)) := by sorry

theorem cell_pos (C : Stages) (q j : ℕ) : 0 < (cell C q j).length := by sorry

theorem uniform_assemble {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters work (assemble C) := by sorry

theorem uniform_inverse {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters work (fun q => dagger (assemble C q)) := by sorry

def request (n D : ℕ) := Nat.pair (n-2) D

theorem decode (hn : 2 ≤ n) (D : ℕ) :
    degree (request n D) = n ∧ (request n D).unpair.2 = D := by sorry

theorem request_fast : Fast (fun a : ℕ × ℕ => request a.1 a.2) := by sorry

theorem dyadic {C : Stages} (h : Correct C) (hn : 2 ≤ n) (D : ℕ) :
    let q := request n D
    work q = allot n D ∧
    ((assemble C q).length:ℝ) ≤ SmallCost.gates n (precision n D) ∧
    SmallQFT.Action n (work q) (assemble C q) (((2:ℝ)^D)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Logs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological slot claims for physically generated timing tables at
an arbitrary positive word length k ≤ M. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer
open QuerySegmentsFlags QuerySegmentsBank QuerySegmentsSession
open QuerySegmentsTargets (Coeff energy data_norm)
open QueryPhysical (TwoWay Proposition71)
open QueryPulseThreshold (callExponent pulseDegree)
open QueryPulse PhaseLogCalls
open RowRecursionPrice (Table TableOK RowOK Covers layerDegree)
open InitCapacity (factor)
open InitSchedule (size)
variable {M r v L J k b n u G R t : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}
  {I X : Type} [Fintype I] [Nonempty I]

def Logged (X : Type) (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (A C : ℝ) (L M t : ℕ) (l : List Query) (c : Call) (zt : Table) : Prop :=
    let P := QueryCapacityPack.embed c.change.alphabet e hτ
    let N := scale A C L
    let z : I → ℝ := fun _ => c.z
    ∃ (ys : Query → Layers I k c.change.alphabet c.change.limit N 10 (alpha A+4))
      (rows : Query → Table),
      (∀ q ∈ l, WellFormed P X c.D N 10 (alpha A+4) (ys q)) ∧
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers c.D y.s a ∧ RowOK c.change a)
        (ys q) (rows q)) ∧
      (∃ j : I, zt =
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten)) ∧
      ((∀ q ∈ l, Priced P X M c.D N 10 t (alpha A+4) (ys q)) →
        ∀ x : X → Coeff I k c.change.alphabet, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, c.change.limit < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => pack P (QuerySegmentsTargets.data (fun _ => 0) (x i)))
          (fun i => pack P (QuerySegmentsTargets.data z (x i)))
          (M * N^(pulseDegree (power A) 1 10 + 4*t + 21)) (Real.exp (-(alpha A)*N)))

theorem ticket_run (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b)
    (hk : 0 < k) (hkm : k ≤ M)
    (X : Type) (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (l : List Query) (hl : Common (scale A C L) (alpha A+1) l)
    (hp : ∀ c ∈ calls L M r v J, Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : QueryPhysical.Priced lib R) (hδ : 0 ≤ δ)
    (hd : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L))
    (ht : 2 ≤ t) (hG : G ≤ (scale A C L)^t) (hR : R ≤ (scale A C L)^t) :
    ∃ ts : List Table,
      List.Forall₂ (Logged X e hτ A C L M t l) (calls L M r v J) ts ∧
      List.Forall₂ (fun c z => TableOK ((scale A C L)^degree A) c.change z) (calls L M r v J) ts ∧
      ∃ tickets : List (Item lib (digits A C L) G δ),
        tickets.map key = keys (calls L M r v J) ts := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Square sums, maximum dimension and actual gate counts for both
directions, audited against the physical circuit of the loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical
open InitCapacity (factor)
variable {M b J r L Q T : ℕ} {A C H : ℝ} {U V : ℕ → List ℕ} {l : List ℕ}

def Bounded (Q : ℕ) (H : ℝ) (s : List ℕ) : Prop :=
  squares s ≤ Q ∧ ∀ x ∈ s, (x:ℝ) ≤ H

theorem Bounded.flip (h : Bounded Q H l) : Bounded Q H l.reverse := by sorry

theorem Bounded.join {s : List ℕ} (h : Bounded Q H l) (a : Bounded T H s) :
    Bounded (Q+T) H (l++s) := by sorry

theorem history_charge (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) :
    Bounded (J*(Q+Q)) H (history U V J) := by sorry

theorem audit {X : Type} {n m : ℕ} {lib : Library} {x : X → Space n} {y : X → Space m}
    {δ B : ℝ} (h : Trace lib x y B δ (history U V J ++ l.reverse))
    (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) (ht : Bounded T H l) :
    let w := history U V J ++ l.reverse
    let q := J*(Q+Q)+T
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g w ∧ Billed (Extended lib) (dagger c) g w.reverse ∧
      Bounded q H w ∧ Bounded q H w.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+q*R ∧ (dagger c).length ≤ g+q*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ := by sorry

theorem amortized {e f : ℕ} (hL : 4 ≤ L)
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (hQ : Q ≤ M*(scale A C L)^e) (hT : T ≤ M*(scale A C L)^e)
    (hH : H ≤ ((M:ℝ)/r)*(scale A C L:ℝ)^f)
    (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) (ht : Bounded T H l) :
    let N := scale A C L
    Bounded (M*N^(e+2)) (((M:ℝ)/r)*(N:ℝ)^f) (history U V J ++ l.reverse) := by sorry

end FourierSchur.RowHalvingScale

/-! A charged physical basis change on the unit sphere of coefficients is enough
for each halving, even though it contains arbitrary superpositions of
word lengths. The maximum call dimension retains the actual denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical InteractionLayerPrice
open CutWidthProjection (Inputs)
open AppendPort (column)
open InitSchedule (size)
open InitDecay (parameter)
open RowHalving (base_le loss)
variable {M v d B J Q F : ℕ} {H t δ A L : ℝ} {lib : Library}

def Sector (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (Q F : ℕ) (H δ : ℝ) : Prop :=
  Paid lib (fun a : RectShift.UnitVec (Inputs M d v) => vec (column hd 1) a.val)
    (fun a => vec (column hd t) a.val) Q F H δ

theorem shift (hd : 2 ≤ d) (ht : 0 < t) (hc : Sector lib M d v (by omega) t Q F H δ) :
    ∃ l, Bounded F H l ∧ Shift lib M d v (by omega) t Q δ l := by sorry

def Series (lib : Library) (M v B d : ℕ) (A L : ℝ) (G K : ℕ → ℕ)
    (F : ℕ) (H : ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    Sector lib M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) F H (loss A L) ∧
    Sector lib M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (K i) F H (loss A L)

theorem choose_series (hd : 2 ≤ d) {G K : ℕ → ℕ}
    (h : Series lib M v B d A L G K F H J hd) :
    ∃ U V, Receipts lib U V M v B d A L (fun i => G i) (fun i => K i) J hd ∧
      ∀ i < J, Bounded F H (U i) ∧ Bounded F H (V i) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Padded Physical Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed chronological schedules for the inverse words in G.4. Pulling
back a word acts first by its last pulse, with the negative duration.
All seed components use the same indices, also at zero time. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics
open HaarPulse.Pulse
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {ι : Type} {k l g r n : ℕ} {dual : Bool}

def backwards (j : ι) : Word ι → ℕ → ι × ℝ
  | [], _ => (j,0)
  | a::w, i => if i < w.length then backwards j w i else a

theorem backwards_bound (j : ι) (w : Word ι) (i : ℕ) :
    |(backwards j w i).2| ≤ charge id w := by sorry

def labels (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (i : ℕ) :=
  p (backwards j w i).1

def times (j : ι) (w : Word ι) (u : ℝ) (i : ℕ) := -((backwards j w i).2 * u)

theorem times_bound (j : ι) (w : Word ι) (u : ℝ) (i : ℕ) :
    |times j w u i| ≤ |u| * charge id w := by sorry

theorem run_congr (p q : ℕ → HaarPulse.Pulse g r) (t s : ℕ → ℝ)
    (x : W k l g r) (h : ℕ) (hp : ∀ i < h, p i = q i) (ht : ∀ i < h, t i = s i) :
    HaarPulse.Pulse.run p t x h = HaarPulse.Pulse.run q s x h := by sorry

theorem pull_entry (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ)
    (x : Space k l g r n) (z : Fin n) :
    Duhamel.pull (E:=Space k l g r n) (flow k l n p) w u x z =
      HaarPulse.Pulse.run (labels p j w) (times j w u) (x z) w.length := by sorry

theorem reverse_evolution (p : ι → HaarPulse.Pulse g r) (w : Word ι) (u : ℝ) :
    Duhamel.evolve (E:=Space k l g r n) (flow k l n p) (reverseWord w) u = Duhamel.pull (E:=Space k l g r n) (flow k l n p) w u := by sorry

theorem evolve_entry (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ)
    (x : Space k l g r n) (z : Fin n) :
    Duhamel.evolve (E:=Space k l g r n) (flow k l n p) w u x z =
      HaarPulse.Pulse.run (labels p j (reverseWord w)) (times j (reverseWord w) u)
        (x z) w.length := by sorry

end FourierSchur.PaddedPhysical

end
end
