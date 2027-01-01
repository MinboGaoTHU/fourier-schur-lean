import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.SchurTransform.RefinementCircuit
import Reference.Interactions.NextBandFinish
import Reference.RowOperations.RowRecursionSplitLength
import Reference.HarmonicAnalysis.GroupPulseProduct
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.Recursion.RecursionNodeBatch
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.PulseGeneration.Flag

-- Recursion Node Tree Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Control charges across the entire tree. Charge each occurrence
separately even when two calls have the same dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (tolerance)
variable {L m W d : ℕ} {A B : ℝ} {p : Deck}

theorem controlled_mass (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    44 * ((fourierChildren L m W).map Prod.fst).sum ≤ m := by sorry

theorem sum_cost {xs : List (ℕ × ℕ)} (g : ℕ × ℕ → ℝ)
    (hg : ∀ i ∈ xs, g i ≤ 2*B*i.1) :
    (xs.map g).sum ≤ 2*B*((xs.map Prod.fst).sum:ℕ) := by sorry

theorem tree_cost (hL : 1000 ≤ L) (hB : 0 ≤ B) (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (G : Request → ℝ)
    (hs : p.supplied G) (local_bound : ∀ e ∈ p.ledger G, e.2 ≤ B*e.1) :
    p.fee G ≤ 2*B*m := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary instruction format for the four sites in Algorithm 5.1.
A separate flag marks an unexpanded oriented rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

abbrev Fields := ℕ × ℕ × ℕ × ℕ × Bool
def fields : Site → Fields
  | .small => (0,0,0,0,false)
  | .leaf s v => (1,s,v,0,false)
  | .extend u s v => (2,u,s,v,false)
  | .perm r v b => (3,r,v,0,b)

instance : Data Site := ⟨fun q => code (fields q)⟩

theorem fields_injective : Function.Injective fields := by sorry

abbrev Mark := Site × Bool
def pending (s v : ℕ) : Mark := (.leaf s v,true)
def done (q : Site) : Mark := (q,false)
def pair (s v : ℕ) := (convertPair s v).map done

def fork (u s v p w : ℕ) :=
  [pending (max u v) (min u v)] ++ pair u v ++ [done (.extend u s v)] ++
    ([pending (max p w) (min p w)] ++ pair p w)

def splitAt (L m s v : ℕ) : List Mark :=
  if s ≤ (L^5)^2 then [done (.leaf s v)]
  else
    let u := Encoding.up s 2
    let p := s-u+2*Encoding.up u (L^5)
    let w := min v (Encoding.up (2*min m (s*v)) u)
    fork u s v p w

def visit (L m : ℕ) (r : Mark) :=
  if r.2 then splitAt L m (fields r.1).2.1 (fields r.1).2.2.1 else [r]

section
variable {α β : Type} [Data α] [Data β] {s v p w u L m : α → ℕ}

theorem least_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun x => min (s x) (v x)) := by sorry

theorem up_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun x => Encoding.up (s x) (v x)) := by sorry

theorem single_fast {f : α → β} (hf : Fast f) :
    Fast (fun a => Rows.mk [f a]) := by sorry

theorem append_fast {f g : α → List β} (hf : Fast (fun a => Rows.mk (f a)))
    (hg : Fast (fun a => Rows.mk (g a))) :
    Fast (fun a => Rows.mk (f a ++ g a)) := by sorry

theorem fields_fast {f : α → Site} (hf : Fast f) : Fast (fun a => fields (f a)) := by sorry

theorem leaf_fast (hs : Fast s) (hv : Fast v) : Fast (fun a => Site.leaf (s a) (v a)) := by sorry

theorem perm_fast (hs : Fast s) (hv : Fast v) {b : α → Bool} (hb : Fast b) :
    Fast (fun a => Site.perm (s a) (v a) (b a)) := by sorry

theorem extend_fast (hu : Fast u) (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Site.extend (u a) (s a) (v a)) := by sorry

theorem pending_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun a => pending (s a) (v a)) := by sorry

theorem done_fast {f : α → Site} (hf : Fast f) :
    Fast (fun a => done (f a)) := by sorry

theorem pair_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Rows.mk (pair (s a) (v a))) := by sorry

theorem fork_fast (hu : Fast u) (hs : Fast s) (hv : Fast v) (hp : Fast p) (hw : Fast w) :
    Fast (fun a => Rows.mk (fork (u a) (s a) (v a) (p a) (w a))) := by sorry

theorem split_fast (hL : Fast L) (hm : Fast m) (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Rows.mk (splitAt (L a) (m a) (s a) (v a))) := by sorry

theorem visit_fast (hL : Fast L) (hm : Fast m) {r : α → Mark} (hr : Fast r) :
    Fast (fun a => Rows.mk (visit (L a) (m a) (r a))) := by sorry

end
end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Ratio Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary computation of the register bounds in the Young column construction -/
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

open ElementaryRatio
variable {α : Type} [Data α] {x y z : α → ℕ}

theorem search_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => ElementarySearch.charge (x q) (y q)) := by sorry

theorem compare_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => cmpCost (x q) (y q)) := by sorry

theorem division_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => divCharge (x q) (y q)) := by sorry

theorem sqrt_cost_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => sqrtCharge (x q) (y q) (z q)) := by sorry

theorem ratio_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => COneRotation.ratioFee (x q) (y q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Stage Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Full padded predicates for both ends of a physical induction stage -/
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallLayer (isWord firstCost goalCost before firstRoom goalRoom)
open SmallCycleControl (wires)

theorem first_room (k N : ℕ) : 3+firstAux k ≤ testAux k N := by sorry

theorem goal_room (k N : ℕ) : 3+goalAux k ≤ testAux k N := by sorry

theorem end_room (k N : ℕ) : 16*(2*N+2)+3 ≤ testAux k N := by sorry

def sourceCheck (h : before k < N) (P : PathTest k) : Circuit (N+(1+testAux k N)) :=
  paddedTest h (first_room k N) (end_room k N) (firstInner k P)

def destCheck (h : wires k < N) (Q : PathTest (k+1)) : Circuit (N+(1+testAux k N)) :=
  paddedTest h (goal_room k N) (end_room k N) (goalInner k Q)

theorem source_valid (h : before k < N) {P : PathTest k} (hp : PathValid k P) :
    (sourceCheck h P).length ≤ firstCost k N ∧
    Sets (isWord (SmallLayer.extend h.le ∘ SmallLayer.pair)) (sourceCheck h P) := by sorry

theorem dest_valid (h : wires k < N) {P : PathTest (k+1)} (hp : PathValid (k+1) P) :
    (destCheck h P).length ≤ goalCost k N ∧
    Sets (isWord (SmallLayer.extend h.le ∘ SmallLayer.destination)) (destCheck h P) := by sorry

variable {u w : ℕ → ℕ}

theorem uniform_sourceCheck (hu : Fast u) (hw : Fast w) (hx : ∀ q, before (u q) < w q)
    {P : ∀ q, PathTest (u q)} (hp : PathMachine u P) :
    Uniform parameters (fun q => w q+(1+testAux (u q) (w q)))
      (fun q => sourceCheck (hx q) (P q)) := by sorry

theorem uniform_destCheck (hu : Fast u) (hw : Fast w) (hy : ∀ q, wires (u q) < w q)
    {Q : ∀ q, PathTest (u q+1)} (hq : PathMachine (fun q => u q+1) Q) :
    Uniform parameters (fun q => w q+(1+testAux (u q) (w q)))
      (fun q => destCheck (hy q) (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Coordinate Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Coordinate formula for the entire guarded group loop
An overlong group bypasses its exponential. All amplitudes, including
those of other groups, are retained in the same readout.
-/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r k l : ℕ}

def branch (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (u : Point g r)
    (v : States k l g r) : States k l g r :=
  let z := routeFlag k l p b a v
  orbit (blockAction k l p a u) t (v-z) + z

theorem branch_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (guardedBlock k l p b t a v) u =
      branch (k:=k) (l:=l) p b t a u (T v u) := by sorry

def ordered (p : Pulse g r) (b : ℕ) (t : ℝ) (u : Point g r) (as : List (Fin g))
    (v : States k l g r) : States k l g r :=
  as.foldr (fun a => branch (k:=k) (l:=l) p b t a u) v

theorem ordered_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (as : List (Fin g)) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (groupProduct (guardedBlock k l p b t) as v) u =
      ordered (k:=k) (l:=l) p b t u as (T v u) := by sorry

theorem grouped_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (groupedPulse k l p b t v) u =
      ordered (k:=k) (l:=l) p b t u Finset.univ.toList (T v u) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Pulse Grid Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A linear number of grid bits for the coordinate changes in H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PulseGrid
open PulseCoordinate HaarLoops HaarFinalParam
open scoped Real
variable {g r h L c B : ℕ} {a A T : ℝ}

theorem axes (g r : ℕ) : Fintype.card (Axis g r) = 4 * (g*r) * r := by sorry

theorem spacing_bits (κ : ℕ) : Grid.spacing (2^(2*κ)) ≤ 3 / (2:ℝ)^κ := by sorry

theorem loss_polynomial [NeZero g] [NeZero r] (κ : ℕ) (hT : (h:ℝ)*T ≤ 1) :
    basisLoss (2^(2*κ)) g r h T ≤ 3024 * ((g*r:ℕ):ℝ)^4 / (2:ℝ)^κ := by sorry

def precision (L B : ℕ) := 2*(B*L)

theorem loss_exponential [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hB : A + 4*a + 1 ≤ B) :
    basisLoss (2^(2 * precision L B)) g r h (duration L c) ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The coherent seed and an arbitrary reference in either direction -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset
set_option synthInstance.maxSize 900
set_option maxHeartbeats 650000

def switch {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) : B ≃ₗᵢ[ℂ] B :=
  if q = q' then LinearIsometryEquiv.refl _ _ else if q' then U else U.symm

def direct {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (e : B) :=
  if q = q' then (0 : B) else if q' then e else -U.symm e

theorem direct_eq {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (x : Bool → B) :
    direct U q q' (U (x false) - x true) = switch U q q' (x q) - x q' := by sorry

theorem direct_norm {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (e : B) : ‖direct U q q' e‖ ≤ ‖e‖ := by sorry

def rotated (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :=
  HaarPair.basisChange k l dual (D.U z) (retained D ψ z)

theorem rotated_sq (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖rotated dual D ψ z‖^2) = ‖ψ‖^2 := by sorry

def coordDiff {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x y : SamplesOn M N V) :=
  direct (gridDFTList N V ms) q q' (gridDFTList N V ms x - y)

theorem coordDiff_le {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x y : SamplesOn M N V) :
    ‖coordDiff N ms q q' x y‖ ≤ ‖gridDFTList N V ms x - y‖ := by sorry

def changeDefect (N : ℕ) [NeZero N] (ms : List (Axis g r)) (q q' : Bool)
    (v : W k l g r) : Digital N k l g r :=
  coordDiff (M:=Axis g r) (V:=States k l g r) N ms q q'
    (encodeBasis N k l g r false v) (encodeBasis N k l g r true v)

theorem pulseState_z (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (z : Fin D.n) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z =
      run p t ((family k l g r).incl (initial g r (rotated dual D ψ z))) h := by sorry

variable [NeZero g] [NeZero r]

theorem seed_sq (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z)‖^2) ≤
      (basisLoss N g r h T)^2 * ‖ψ‖^2 := by sorry

theorem reference_error {I : Type*} (κ : ℕ) (hκ : 2 ≤ κ)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : HasSum (fun i => ‖ψ i‖^2) 1) :
    let N := 2^(2*κ)
    let err := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i) p t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ basisLoss N g r h T := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Hybrid fields for joint reconstruction

A subset of the axes have been replaced by their one-dimensional
piecewise constant reconstructions. All other axes remain continuous.
-/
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

def modeFun (n : ℕ) (t : ℝ) : ℂ := wave n t

theorem mode_level (n : ℕ) : modeFun n = (level n (1:ℂ) : ℝ → ℂ) := by sorry

def profile (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) : ℝ → ℂ :=
  if b then Grid.projected N (modeFun n) else modeFun n

theorem profile_measurable (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) :
    Measurable (profile N b n) := by sorry

theorem profile_lp (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) :
    MemLp (profile N b n) 2 volume := by sorry

def row (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r) :
    domain (HaarLoops.Joint g r) →ₗ[ℂ] ℂ :=
  (Finsupp.lift ℂ ℂ (HaarLoops.Joint g r)
    (fun z => ∏ i, profile N (i ∈ s) (z.2 i) (u i))).comp (ontoDomain _).symm.toLinearMap

def hybrid (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r) :
    Domain V g r →ₗ[ℂ] V :=
  TensorProduct.lift
    { toFun := fun x : V => (row N s u).smulRight x
      map_add' := by intros;ext;simp [smul_add]
      map_smul' := by
        intro z x
        apply LinearMap.ext
        intro v
        exact smul_comm (row N s u v) z x }

theorem hybrid_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r)
    (v : V) (n : Axis g r → ℕ) :
    hybrid N s u (atom v n) = (∏ i, profile N (i ∈ s) (n i) (u i)) • v := by sorry

theorem hybrid_empty (N : ℕ) [NeZero N] (u : Point g r) (v : Domain V g r) :
    hybrid N ∅ u v = read false u v := by sorry

theorem hybrid_mem (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :
    MemLp (fun u => hybrid N s u v) 2 volume := by sorry

def hybridField (N : ℕ) [NeZero N] (s : Finset (Axis g r)) :
    Domain V g r →ₗ[ℂ] Waves V g r where
  toFun v := (hybrid_mem N s v).toLp _
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add (hybrid_mem N s v) (hybrid_mem N s w)
  map_smul' c v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul c (hybrid_mem N s v)

theorem hybrid_ae (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :
    ⇑(hybridField N s v) =ᵐ[volume] fun u => hybrid N s u v := by sorry

theorem hybrid_zero (N : ℕ) [NeZero N] (v : Domain V g r) :
    hybridField N ∅ v = measureBasis (H:=V) (g:=g) (r:=r) false v := by sorry

end FourierSchur.PulseGrid

end
end

-- Exterior Power Wire Divide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact equal-time subdivisions for a retained swap call with denominator b.
One more than the integer quotient suffices and is bounded by 2b/r. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open QueryPrecision NormedSpace ModeDecomposition
variable {r b : ℕ} {t : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]

def calls (b r : ℕ) := b / r + 1
def short (b r : ℕ) (t : ℝ) := t * b / ((calls b r:ℝ) * r)

theorem call_budget (hr : 0 < r) (hb : r ≤ b) :
    b ≤ calls b r * r ∧ calls b r * r ≤ 2*b := by sorry

theorem short_bound (hr : 0 < r) (hb : r ≤ b) (ht : |t| ≤ 1) :
    |short b r t| ≤ 1 := by sorry

theorem iterate (B : E →L[ℂ] E) (z : ℂ) (n : ℕ) (x : E) :
    (fun y => exp (z • B) y)^[n] x = exp (((n:ℂ)*z) • B) x := by sorry

theorem subdivide (hr : 0 < r) (hb : r ≤ b) (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    (fun y => evolution B b (short b r t) y)^[calls b r] x = evolution B r t x := by sorry

/-- Rounding the alphabet up to a multiple of r avoids any clock division. -/
theorem same_time {n : ℕ} (hr : 0 < r) (hn : 0 < n) (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    (fun y => evolution B (n*r:ℕ) t y)^[n] x = evolution B r t x := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Original Alphabet Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact restriction of the swap and contraction sums of (2.9)

The input is supported on the first j letters of set zero. In a swap
both source letters must be present. In a contraction only one source
letter is needed. The two summands in the parity average cancel when
the common destination lies outside the original alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir Collective HaarPair HaarTrace PaddedPhysical Finset
open scoped Classical
variable {k l j w s : ℕ}

def inside (h : j ≤ s) : Fin j ↪ Fin (2*s) :=
  ⟨fun i => zeroLetter (Fin.castLE h i),fun _ _ he =>
    Fin.castLE_injective h (congrArg Prod.snd (finProdFinEquiv.injective he))⟩

theorem zero_outside (h : j ≤ s) (a : Fin s) (ha : a ∉ Set.range (Fin.castLE h)) :
    zeroLetter a ∉ Set.range (inside h) := by sorry

theorem inside_ne_one (h : j ≤ s) (a : Fin j) (b : Fin s) :
    inside h a ≠ oneLetter b := by sorry

theorem pad_setZero (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    SetZero (pad k l (inside h) hw x) := by sorry

theorem pad_absent {d : ℕ} (e : Fin j ↪ Fin d) (hw : w ≤ s)
    (u : Bool) (i b : Fin d) (hb : b ∉ Set.range e) (x : Space k l j w) :
    ops k l d s u i b (pad k l e hw x) = 0 := by sorry

theorem absent (h : j ≤ s) (hw : w ≤ s) (u : Bool) (i b : Fin s)
    (hb : b ∉ Set.range (Fin.castLE h)) (x : Space k l j w) :
    blockEntry k l s u i b (pad k l (inside h) hw x) = 0 := by sorry

theorem entry_pad (h : j ≤ s) (hw : w ≤ s) (u : Bool) (i b : Fin j)
    (x : Space k l j w) :
    blockEntry k l s u (Fin.castLE h i) (Fin.castLE h b) (pad k l (inside h) hw x) =
      pad k l (inside h) hw (ops k l j w u i b x) := by sorry

def interaction (k l j w : ℕ) (dual : Bool) : Op (Space k l j w) :=
  if dual then contractSum (ops k l j w false) (ops k l j w true)
  else swapSum (ops k l j w false) (ops k l j w true)

theorem interaction_self (k l j w : ℕ) (dual : Bool) :
    star (interaction k l j w dual) = interaction k l j w dual := by sorry

theorem swap_pad (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    blockHamiltonian k l s false (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w false x) := by sorry

theorem outside_flip (h : j ≤ s) (hw : w ≤ s) (i : Fin j) (b : Fin s)
    (hb : b ∉ Set.range (Fin.castLE h)) (x : Space k l j w) :
    let U := parity k l s (inside h)
    let z := pad k l (inside h) hw x
    let C := blockEntry k l s false b (Fin.castLE h i)
    let B := blockEntry k l s true b (Fin.castLE h i)
    U (C (B z)) = -(C (B z)) := by sorry

def averaged (k l : ℕ) (h : j ≤ s) : Op (PairSpace k l s) :=
  let U := parity k l s (inside h)
  let H := blockHamiltonian k l s true
  (2:ℂ)⁻¹ • (H + U * H * U)

theorem half_sum_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (H U : R) (hH : star H = H) (hU : star U = U) :
    star ((2:ℂ)⁻¹ • (H + U * H * U)) = (2:ℂ)⁻¹ • (H + U * H * U) := by sorry

theorem averaged_self (k l : ℕ) (h : j ≤ s) :
    star (averaged k l h) = averaged k l h := by sorry

theorem contract_pad (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    averaged k l h (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w true x) := by sorry

def restricted (k l : ℕ) (h : j ≤ s) (dual : Bool) : Op (PairSpace k l s) :=
  if dual then averaged k l h else blockHamiltonian k l s false

theorem restricted_self (k l : ℕ) (h : j ≤ s) (dual : Bool) :
    star (restricted k l h dual) = restricted k l h dual := by sorry

theorem restricted_pad (h : j ≤ s) (hw : w ≤ s) (dual : Bool) (x : Space k l j w) :
    restricted k l h dual (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w dual x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Schedule Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarDynamics Fock FockWords FockCoupling Collective Finset GridSymbol
open scoped TensorProduct
variable {k l g r : ℕ}

theorem act_tree {I R : Type} (X : I → Op R) (t : FourierSchur.Pulse.Tree I) :
    act (treeEval X t) = treeEval (fun i => act (X i)) t := by sorry

theorem act_quartic {I R : Type} (X : I → Op R) (v : List (ℝ × FourierSchur.Pulse.Tree I)) :
    act (quarticEval v X) = quarticEval v (fun i => act (X i)) := by sorry

theorem merge_quartic (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Terms)
    (x : Pulse.D k l g r) :
    merge k l g r (quarticEval v (fun i => (-Complex.I) • (chosen r hg d i).H k l) x) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (merge k l g r x) := by sorry

theorem inject_skew (d : Bool) (y : ℝ) (ψ : States k l g r)
    (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r ψ = embed (0 : Occupation g r) v) :
    injectData k l g r (skewBlock k l (g*r) d y ψ) = embed (0 : Occupation g r)
      (((-Complex.I)*polarity y) • paddedTarget (sitesL k l) (sitesR k l) d v) := by sorry

theorem prepare_quartic (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Terms)
    (x : States k l g r) (w : WordSpace (Sites k l) (Letters g r))
    (hw : injectData k l g r x = embed (0 : Occupation g r) w) :
    merge k l g r (quarticEval v (fun i => (-Complex.I) • (chosen r hg d i).H k l)
      (HaarLoops.initial g r x)) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (embed (0 : Occupation g r) w) := by sorry

theorem physical_schedule_vacuum (hg : ∃ b : ℕ, g = 2^b) (hr : r ≠ 0)
    (dual : Bool) (y : ℝ) (x : States k l g r) (hx : SetZero x) :
    quarticEval (terms (invert dual y)) (fun i => (-Complex.I) • (chosen r hg dual i).H k l)
      (HaarLoops.initial g r x) = HaarLoops.initial g r (skewBlock k l (g*r) dual y x) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Batch Copies
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Make control costs explicit in the two lists of children. The gate
compiler has factor 22. A tensor device also occurs under a length flag,
hence 22^2. The stronger mass bound for Algorithm 5.1 makes room for
22 copies of every direct request without changing the contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
variable {L m W P : ℕ} {B : ℝ} {xs : List Chunk}

def copies {α : Type} (n : ℕ) (t : List α) := (List.replicate n t).flatten

theorem copies_mem {α : Type} {n : ℕ} {t : List α} {a : α} (h : a ∈ copies n t) :
    a ∈ t := by sorry

theorem copies_sum {α : Type} [AddCommMonoid α] (n : ℕ) (t : List α) :
    (copies n t).sum = n • t.sum := by sorry

theorem copies_map {α β : Type} (n : ℕ) (t : List α) (f : α → β) :
    (copies n t).map f = copies n (t.map f) := by sorry

theorem copies_flat {α β : Type} (n : ℕ) (t : List α) (f : α → List β) :
    (copies n t).flatMap f = copies n (t.flatMap f) := by sorry

def controlledBudget (L P : ℕ) : ℝ := 484*multiplier L P

theorem controlled_node (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (h : List.Forall₂ (Receipt m P) (program L m W) xs)
    (hb : controlledBudget L P ≤ B) :
    ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 484 (xs.flatMap Chunk.tensors) ∧
      ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An explicit choice of internal precision and depth. The transformed
problem now has only requests for change-of-basis circuits. The last
bound charges all local gates and children using the recorded ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
variable {n W t : ℕ} {ε : ℝ}

theorem internal_precision (ht : 2 ≤ t) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ t) :
    let L := 2000*t
    1000 ≤ L ∧ 1000+64*(1+7*((2*t+1:ℕ):ℝ)) ≤ (L:ℝ) ∧
    n < 2^(2*t+1) ∧ n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧ Real.exp (-(1:ℝ)*L) ≤ ε := by sorry

theorem at_precision (ht : 2 ≤ t) (hw : 1 ≤ W) (hw' : W ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hl : Real.log (2*n/ε) ≤ t) :
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      (∀ G, p.supplied G → (narrow Main.data n W).both (p.fee G) ε) ∧
      ∀ G, p.supplied G → ∀ B : ℝ, 0 ≤ B →
        (∀ e ∈ p.ledger G, e.2 ≤ B*e.1) → p.fee G ≤ 2*B*n := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accuracy and logarithmic size of the binary precision counter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

def bits (n r : ℕ) := Nat.clog 2 (2*n*r)+2

theorem logarithm (N : ℕ) (h : 1 < N) :
    Real.log N ≤ Nat.clog 2 N ∧ (Nat.clog 2 N : ℝ) ≤ 2*Real.log N + 1 := by sorry

theorem bits_bounds {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    let t := bits n ⌈1/ε⌉₊
    2 ≤ t ∧ Real.log (2*n/ε) ≤ t ∧ (t:ℝ) ≤ 8*Real.log (2*n/ε) := by sorry

end FourierSchur.RecursionNodePrint

end
end

-- Recursion Node Print Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Iterate a finite row substitution while keeping the original header.
The running-time certificate bounds the actual intermediate tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat)
variable {α β : Type}
section
variable [Data β]

def mass (xs : List β) := size (Rows.mk xs)

theorem mass_nil : mass ([] : List β) = 0 := by sorry

theorem mass_single (b : β) : mass [b] = 2*size b+1 := by sorry

theorem mass_append (u v : List β) : mass (u ++ v) = mass u + mass v := by sorry

end

def sweep (g : β → List β) (k : ℕ) (xs : List β) :=
  (fun ys : List β => ys.flatMap g)^[k] xs

theorem first (g : β → List β) (k : ℕ) (x : β) :
    sweep g (k+1) [x] = sweep g k (g x) := by sorry

theorem spread (g : β → List β) (k : ℕ) (u v : List β) :
    sweep g k (u ++ v) = sweep g k u ++ sweep g k v := by sorry

theorem freeze {g : β → List β} {x : β} (h : g x = [x]) (k : ℕ) :
    sweep g k [x] = [x] := by sorry

theorem empty (g : β → List β) (k : ℕ) : sweep g k [] = [] := by sorry

def advance (g : α → β → List β) (z : α × Rows β) :=
  (z.1, Rows.mk (z.2.vals.flatMap (g z.1)))

theorem advance_iter (g : α → β → List β) (a : α) (xs : List β) (k : ℕ) :
    (advance g)^[k] (a,Rows.mk xs) = (a,Rows.mk (sweep (g a) k xs)) := by sorry

theorem sweep_fast [Data α] [Data β] {d : α → ℕ} {start : α → List β} {g : α → β → List β}
    (hd : Small d) (hs : Fast (fun a => Rows.mk (start a)))
    (hg : Fast (fun z : α × β => Rows.mk (g z.1 z.2)))
    (P : Polynomial ℕ)
    (hb : ∀ a k, k ≤ d a → mass (sweep (g a) k (start a)) ≤ P.eval (size a)) :
    Fast (fun a => Rows.mk (sweep (g a) (d a) (start a))) := by sorry

end FourierSchur.RecursionNodePrint

/-! The parallel substitution visits the exact ordered program. Each
unfinished rectangle costs at most one of its eventual output slots.
This avoids any allocation proportional to the complete binary tree. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

variable {L m W d s v a : ℕ}

def slot (m : ℕ) := 64*(m+1)

theorem tag_charge {t i j k : ℕ} {y : Bool} {q : Site} (b : Bool)
    (ht : t ≤ 3) (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (hq : fields q = (t,i,j,k,y)) :
    mass [(q,b)] ≤ slot m := by sorry

theorem leaf_charge (hs : s ≤ m) (hv : v ≤ m) (b : Bool) :
    mass [(Site.leaf s v,b)] ≤ slot m := by sorry

theorem perm_charge (hs : s ≤ m) (hv : v ≤ m) (b : Bool) :
    mass [done (.perm s v b)] ≤ slot m := by sorry

theorem pair_charge (hs : s ≤ m) (hv : v ≤ m) :
    mass (pair s v) ≤ (convertPair s v).length*slot m := by sorry

theorem stay (L m k : ℕ) (q : Site) :
    sweep (visit L m) k [done q] = [done q] := by sorry

theorem frozen (L m k s v : ℕ) :
    sweep (visit L m) k (pair s v) = pair s v := by sorry

theorem sweep_plan (pl : Encoding.Plan (L^5) m W d s v a) :
    sweep (visit L m) d [pending s v] = (sites L m d s v).map done ∧
    ∀ k ≤ d, mass (sweep (visit L m) k [pending s v]) ≤ (sites L m d s v).length * slot m := by sorry

end FourierSchur.RecursionNodePrint

/-! The full list of sites on one Fourier node, printed in chronological
order using only the dimensions and the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat eval_pow)
abbrev Header := Ix × Ix × Ix

def usable (L m W : ℕ) :=
  decide (100 ≤ L) && decide (1 ≤ W) && decide (W ≤ m) && decide (m ≤ 4^L)

theorem usable_iff (L m W : ℕ) :
    usable L m W ↔ 100 ≤ L ∧ 1 ≤ W ∧ W ≤ m ∧ m ≤ 4^L := by sorry

def seed (L m W : ℕ) : List Mark :=
  if usable L m W then
    if m ≤ (L^5)^4 then [done .small]
    else [pending m W] ++ [done (.perm m W true)]
  else []

def planList (L m W : ℕ) := if usable L m W then program L m W else []

theorem seed_formula (L m W : ℕ) :
    sweep (visit L m) (12*L) (seed L m W) = (planList L m W).map done ∧
    ∀ j ≤ 12*L, mass (sweep (visit L m) j (seed L m W)) ≤ factor L * m * slot m := by sorry

section
variable {α : Type} [Data α] {L m W : α → ℕ}

theorem usable_fast (hl : Small L) (hm : Fast m) (hw : Fast W) :
    Fast (fun a => usable (L a) (m a) (W a)) := by sorry

theorem seed_fast (hl : Small L) (hm : Fast m) (hw : Fast W) :
    Fast (fun a => Rows.mk (seed (L a) (m a) (W a))) := by sorry

end

def asHeader (L m W : ℕ) : Header := (⟨L⟩,⟨m⟩,⟨W⟩)

theorem header_fast :
    Fast (fun x : Header => Rows.mk (planList x.1.val x.2.1.val x.2.2.val)) := by sorry

theorem plan_fast {α : Type} [Data α] {L m W : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (planList (L a) (m a) (W a))) := by sorry

end FourierSchur.RecursionNodePrint

end
end
end
end

-- Recursion Node Print Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each Fourier child is generated as a separate row. Inverse conversion
sites emit the boundary calls before the rectangle calls. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (delta_fast width_fast)

section
variable {α β : Type} [Data α] [Data β] {L m W r v : α → ℕ} {q : α → Site}

theorem select_site (hq : Fast q) (f : α → Site → β)
    (hz : Fast (fun a => f a .small))
    (hl : ∀ {s v : α → ℕ}, Fast s → Fast v → Fast (fun a => f a (.leaf (s a) (v a))))
    (he : ∀ {u s v : α → ℕ}, Fast u → Fast s → Fast v →
      Fast (fun a => f a (.extend (u a) (s a) (v a))))
    (hp : ∀ {r v : α → ℕ} {b : α → Bool}, Fast r → Fast v → Fast b →
      Fast (fun a => f a (.perm (r a) (v a) (b a)))) :
    Fast (fun a => f a (q a)) := by sorry

theorem three_fast {x : α → β} (hx : Fast x) :
    Fast (fun a => Rows.mk [x a,x a,x a]) := by sorry

theorem request_fast (hl : Fast L) (hm : Fast m) (hq : Fast q) :
    Fast (fun a => Rows.mk ((q a).requests (L a) (m a))) := by sorry

end

open RowHalvingPrint (Token Code rowToken rowToken_fast decode_row callCode callCode_eq
  callCode_fast explicitJ explicitJ_eq)
open RowRecursionPrice (changes)

def tickets (L m A : ℕ) : Site → List Token
  | .small | .leaf _ _ => []
  | .extend u s v => (changes L (min m (s*v)) u s v).map
      (fun a => rowToken L u s v (RowHalvingPrint.pack a))
  | .perm r v _ => callCode L (min m (r*v)) r v (explicitJ L (min m (r*v)) r A)

theorem tickets_eq {L m W A J b : ℕ} {q : Site} (hq : q.Valid L m W)
    (ht : timed L m (A:ℝ) J b q) :
    (tickets L m A q).map RowHalvingPrint.decode = batch L m J q := by sorry

section
variable {α : Type} [Data α] {L m M A u s v : α → ℕ} {q : α → Site}

theorem quad_fast {β : Type} [Data β] {a b c d : α → β}
    (ha : Fast a) (hb : Fast b) (hc : Fast c) (hd : Fast d) :
    Fast (fun i => Rows.mk [a i,b i,c i,d i]) := by sorry

theorem row_fast (hl : Fast L) (hm : Fast M) (hu : Fast u) (hs : Fast s) (hv : Fast v) :
    Fast (fun i => Rows.mk ((changes (L i) (M i) (u i) (s i) (v i)).map
      (fun a => rowToken (L i) (u i) (s i) (v i) (RowHalvingPrint.pack a)))) := by sorry

theorem tickets_fast (hl : Small L) (hm : Fast m) (ha : Small A) (hq : Fast q) :
    Fast (fun i => Rows.mk (tickets (L i) (m i) (A i) (q i))) := by sorry

end
end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Angle Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform bit widths of the controlled angle and dyadic score circuits -/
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

variable {α : Type} [Data α] {x y z r d e : α → ℕ}

theorem bounded_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) (hr : Fast r)
    (hd : Fast d) (he : Fast e) :
    Fast (fun i => ElementaryFunctions.boundedCost (x i) (y i) (z i) (r i) (d i) (e i)) := by sorry

theorem angle_cost_fast : Fast COneRotation.angleFee := by sorry

theorem rotation_budget_fast : Fast COneRotation.budget := by sorry

theorem address_precision_fast : Fast SmallPrepare.precision := by sorry

theorem ratioPrice_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallPrepare.ratioPrice (x q) (y q)) := by sorry

theorem prepare_price_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallPrepare.price (x q) (y q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical growth map followed by the printed descending loop and the digit erasure -/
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (Amps wires budget bits joint partial_norm finish_action energy_eq)
open SmallFourier SmallYoung Tableaux
open SmallLayer (Vec before src dst branched err erase erase_cost)

theorem physical_cycle {U : ℕ → Circuit (cycleWidth k p)} (h : Cores k p U)
    (x : Vec (k+1)) :
    ‖run (cycleList k p U) (clean (wires k) (budget k p) (branched x)) -
      clean _ _ (joint (prepare x))‖ ≤ err k p * ‖x‖ := by sorry

def cascade {m n t : ℕ} (hy : m ≤ n) (hc : m+t ≤ n)
    (b : Circuit n) (a : Circuit (m+t)) (e : Circuit m) : Circuit n :=
  b ++ widen hc a ++ widen hy e

theorem cascade_run {m n t : ℕ} {δ ε : ℝ} {b : Circuit n} {a : Circuit (m+t)}
    (hy : m ≤ n) (hc : m+t ≤ n) (e : Circuit m)
    {x : Space n} {z y : Space m}
    (hb : ‖run b x - ReachPad hy z‖ ≤ δ)
    (ha : ‖run a (clean m t z) - clean m t y‖ ≤ ε) :
    ‖run (cascade hy hc b a e) x - ReachPad hy (run e y)‖ ≤ δ + ε := by sorry

def sweep (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) (b : Circuit N)
    (U : ℕ → Circuit (cycleWidth k p)) :=
  cascade hy hc b (cycleList k p U) (erase k)

theorem sweep_length (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) (b : Circuit N)
    {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U) :
    (sweep hy hc b U).length ≤ b.length + k*budget k p + (1+(bits k ^ 2 + bits k)) := by sorry

theorem sweep_accuracy {δ : ℝ} (hx : before k ≤ N)
    (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) {b : Circuit N}
    {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    SmallAmplify.Accuracy (run (sweep hy hc b U)) (src hx) (dst hy)
      (SmallLayer.calls k) (δ + err k p) := by sorry

theorem uniform_sweep {u v w : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hy : ∀ q, wires (u q) ≤ w q) (hc : ∀ q, cycleWidth (u q) (v q) ≤ w q)
    {B : ∀ q, Circuit (w q)} (hb : Uniform parameters w B)
    {U : ∀ q, ℕ → Circuit (cycleWidth (u q) (v q))}
    (hU : Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1)) (indexed U)) :
    Uniform parameters w (fun q => sweep (hy q) (hc q) (B q) (U q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical routing of all matrix units, including off-diagonal ones -/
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

theorem route_unit (p : Pulse g r) (i j : Letter g r) (x : States k l g r) :
    collective k l g r p.dual p.which i j (routeBasis k l p x) =
      routeBasis k l p (p.inBasis k l i j x) := by sorry

def letters (r : ℕ) (a : Fin g) : Fin (2*r) ↪ Letter g r :=
  (PulseCoordinate.letter r a).trans (HaarExpand.alphabet g r).toEmbedding

theorem range_letters (a : Fin g) (i : Letter g r) :
    i ∈ Set.range (letters r a) ↔ ((HaarExpand.alphabet g r).symm i).2.1 = a := by sorry

theorem length_insert (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (z : Word s.card (2*r)) :
    groupCountWord a (insert (letters r a) s x z) = s.card := by sorry

def takeLeft (p : Pulse g r) (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) : States k l g r →ₗ[ℂ] (Word s.card (2*r) → ℂ) :=
  (view (letters r a) s x).comp ((first y).comp
    ((HaarPair.space k l (2*(g*r)) (g*r)).subtype.comp (routeBasis k l p).toLinearMap))

theorem takeLeft_apply (p : Pulse g r) (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) (v : States k l g r) (z : Word s.card (2*r)) :
    takeLeft p a s x y v z = (routeBasis k l p v).val (insert (letters r a) s x z,y) := by sorry

def takeRight (p : Pulse g r) (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) : States k l g r →ₗ[ℂ] (Word s.card (2*r) → ℂ) :=
  (view (letters r a) s x).comp ((second y).comp
    ((HaarPair.space k l (2*(g*r)) (g*r)).subtype.comp (routeBasis k l p).toLinearMap))

theorem takeRight_apply (p : Pulse g r) (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) (v : States k l g r) (z : Word s.card (2*r)) :
    takeRight p a s x y v z = (routeBasis k l p v).val (y,insert (letters r a) s x z) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Grid Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The H.1 estimate with the actual rounded dimensions and Walsh pulses

The positive integer multiplying L is selected independently of the word,
the design, the data state and the reference. The physical estimate does
not require moment matching of the design.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset HaarFinalParam
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1000000
variable {K D L c : ℕ} {a A : ℝ}

def bitFactor (a A : ℝ) : ℕ := ⌈max 1 (A + 4*(a+1) + 1)⌉₊

theorem bits_enough (a A : ℝ) :
    1 ≤ bitFactor a A ∧ A + 4*(a+1) + 1 ≤ bitFactor a A := by sorry

theorem schedule_change {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (A : ℝ) :
    let N := 2^(2 * precision L (bitFactor a A))
    let op := chosen r (chosen_count hg) dual
    let err := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N (univ : Finset (Axis g r)).toList q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Each partial reconstruction acts on an entire real line -/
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
theorem projection_add (N : ℕ) [NeZero N] {f g : ℝ → V} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (t : ℝ) :
    Grid.projected N (fun x => f x + g x) t = Grid.projected N f t + Grid.projected N g t := by sorry

theorem projection_coeff (N : ℕ) [NeZero N] (f : ℝ → ℂ) (x : V) (t : ℝ) :
    Grid.projected N (fun u => f u • x) t = Grid.projected N f t • x := by sorry

omit [CompleteSpace V] in
def restValue (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) :=
  (∏ i : Off m, profile N (i.val ∈ s) (n i) (y i)) • x

omit [CompleteSpace V] in
theorem atom_slice (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) (t : ℝ) :
    hybrid N s (join m t y) (atom x n) =
      profile N (m ∈ s) (n m) t • restValue N s m y x n := by sorry

omit [CompleteSpace V] in
theorem rest_insert (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) :
    restValue N (insert m s) m y x n = restValue N s m y x n := by sorry

omit [CompleteSpace V] in
theorem along_mem (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (v : Domain V g r) :
    MemLp (fun t => hybrid N s (join m t y) v) 2 volume := by sorry

theorem along_insert (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (y : Off m → ℝ) (v : Domain V g r) (t : ℝ) :
    hybrid N (insert m s) (join m t y) v =
      Grid.projected N (fun x => hybrid N s (join m x y) v) t := by sorry

theorem line_contraction (N : ℕ) [NeZero N] {f g : ℝ → V}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, ‖Grid.projected N f x - Grid.projected N g x‖^2) ≤
      ∫ x, ‖f x - g x‖^2 := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Proposition 7.1. The original word-pair Hamiltonian and time scaling

The unrestricted action is on the full Hilbert space of the two words.
Its evolution preserves the simultaneous Schur-width bounds. The actual
padded evolution on the image returns this same state at every real time.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth Collective HaarPair HaarTrace PaddedPhysical Finset
open scoped Classical
variable {k l j w s : ℕ}

theorem length_of_support {v : V k j} (hv : Width w v)
    (x : Word k j) (hx : vec k j v x ≠ 0) : k ≤ j*w := by sorry

theorem lengths (v : Space k l j w) (hv : v ≠ 0) : k ≤ j*w ∧ l ≤ j*w := by sorry

def fullEntries (k l j : ℕ) : Bool → Fin j → Fin j → Op (Joint k l j)
  | false, i, b => LinearMap.toContinuousLinearMap (left i b)
  | true, i, b => LinearMap.toContinuousLinearMap (right i b)

def fullHamiltonian (k l j : ℕ) (dual : Bool) : Op (Joint k l j) :=
  if dual then contractSum (fullEntries k l j false) (fullEntries k l j true)
  else swapSum (fullEntries k l j false) (fullEntries k l j true)

theorem full_entry (u : Bool) (i b : Fin j) (v : Space k l j w) :
    fullEntries k l j u i b v.val = (ops k l j w u i b v).val := by sorry

theorem full_action (dual : Bool) (v : Space k l j w) :
    fullHamiltonian k l j dual v.val = (interaction k l j w dual v).val := by sorry

theorem full_evolution (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    QueryPrecision.evolution (fullHamiltonian k l j dual) D x v.val =
      (QueryPrecision.evolution (interaction k l j w dual) D x v).val := by sorry

theorem full_width (dual : Bool) (D x : ℝ) {v : Joint k l j} (hv : v ∈ space k l j w) :
    QueryPrecision.evolution (fullHamiltonian k l j dual) D x v ∈ space k l j w := by sorry

theorem exact_evolution (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    QueryPrecision.evolution (restricted k l h dual) s (x*s/D) (pad k l (inside h) hw v) =
      pad k l (inside h) hw (QueryPrecision.evolution (interaction k l j w dual) D x v) := by sorry

theorem original_evolution (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (x : ℝ) (v : Space k l j w) :
    (QueryPrecision.evolution (restricted k l h dual) s (x*s/w)
      (pad k l (inside h) hw v)).val =
    padJoint k l (inside h) (QueryPrecision.evolution (fullHamiltonian k l j dual) w x v.val) := by sorry

theorem evolved_setZero (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    SetZero (QueryPrecision.evolution (restricted k l h dual) s (x*s/D)
      (pad k l (inside h) hw v)) := by sorry

theorem parity_zero (h : j ≤ s) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (parity k l s (inside h) v) := by sorry

def conjugated (k l : ℕ) (h : j ≤ s) : Op (PairSpace k l s) :=
  let U := parity k l s (inside h)
  U * blockHamiltonian k l s true * U

theorem conjugated_evolution (h : j ≤ s) (D y : ℝ) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    QueryPrecision.evolution (conjugated k l h) D y v =
      U (QueryPrecision.evolution (blockHamiltonian k l s true) D y (U v)) := by sorry

theorem conjugated_setZero (h : j ≤ s) (y : ℝ) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (QueryPrecision.evolution (conjugated k l h) s y v) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Padded Continuous
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The continuous product formula on the padded alphabet

One common seed register suffices for the calculation. In the ideal
comparison state each new pulse word starts in the prepared vacuum.
Unitarity propagates the previous error without imposing a moment
condition on the accumulated error vector. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam GridSymbol
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L K d : ℕ} {C a A σ : ℝ}

theorem iterate_bound {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (P : E → Prop) (f : E → E) (e : E → W) (T : Module.End ℂ W) (ε : ℝ)
    (ht : ∀ w, ‖T w‖ = ‖w‖) (hf : ∀ x, P x → P (f x))
    (he : ∀ x, P x → ‖T (e x) - e (f x)‖ ≤ ε) (x : E) (hx : P x) (n : ℕ) :
    ‖(T^n) (e x) - e (f^[n] x)‖ ≤ n*ε := by sorry

variable [NeZero r]

theorem prepared_quartic (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x) :
    quarticEval (terms (invert dual y)) (gen k l D.n (chosen r hg dual))
        (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) =
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (skewBlock k l (g*r) dual y x) := by sorry

variable [NeZero g]

theorem continuous_step (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖x‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    ‖Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) (schedule L dual y) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (orbit dual y x (σ^4))‖ ≤
      Real.exp (-A*L) := by sorry

theorem continuous_loop
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n
    let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r (chosen_count hg) dual))
      (schedule L dual y) σ
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Admissible
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every item of the expanded list satisfies the size, width, time
and denominator restrictions for the upper layers of Lemma 6.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance Valid scale)
open RowRecursionPrice (changes)
variable {L m W d J b : ℕ} {A : ℝ} {p : Deck}

theorem batch_valid (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    {q : Site} (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (a : Call) (ha : a ∈ batch L m J q) :
    Valid (q.cap m) (q.divisor m) (4*L + scale A 2 L) a := by sorry

theorem all_valid (hL : 100 ≤ L) (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) :
    ∀ r ∈ p.requests, r.1.change.cap ≤ m ∧
    ∃ i : ℕ, i < d ∧ r.2 = tolerance (A+7*i+4) L ∧
      Valid r.1.change.cap 1 (4*L + scale (A+7*i+4) 2 L) r.1 := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expand repeated child calls in the precise order of Deck.merge.
A processed node remains in the list before all of its descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

section
variable {α : Type} [Data α] {L m W : α → ℕ}

def edges (L m W : ℕ) :=
  ((planList L m W).flatMap (Site.requests L m)).map (fun i => (i.1,min W i.1))

theorem edges_eq {L m W : ℕ} (h : usable L m W) :
    edges L m W = fourierChildren L m W := by sorry

theorem edges_fast (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (edges (L a) (m a) (W a))) := by sorry

end

abbrev Job := Ix × Ix × Ix × Bool

def job (m W A : ℕ) (b : Bool) : Job := (⟨m⟩,⟨W⟩,⟨A⟩,b)
def descend (m W A : ℕ) (r : ℕ × ℕ) :=
  job (min m r.1) (min W r.2) (A+7) true

def grow (L : ℕ) (x : Job) : List Job :=
  if x.2.2.2 then
    let m := x.1.val
    let W := x.2.1.val
    let A := x.2.2.1.val
    [job m W A false] ++ (edges L m W).map (descend m W A)
  else [x]

def forest (L d m W A : ℕ) := sweep (grow L) d [job m W A true]

section
variable {α : Type} [Data α] {L m W A : α → ℕ}

theorem job_fast (hm : Small m) (hw : Small W) (ha : Small A) (b : Bool) :
    Fast (fun q => job (m q) (W q) (A q) b) := by sorry

theorem descend_fast (hm : Small m) (hw : Small W) (ha : Small A)
    {r : α → ℕ × ℕ} (hr : Fast r) :
    Fast (fun q => descend (m q) (W q) (A q) (r q)) := by sorry

theorem grow_fast (hl : Small L) {j : α → Job} (hj : Fast j) :
    Fast (fun q => Rows.mk (grow (L q) (j q))) := by sorry

end

variable {L m W A d : ℕ}

theorem spread_map {α β : Type} (g : β → List β) (d : ℕ) (xs : List α) (f : α → β) :
    sweep g d (xs.map f) = xs.flatMap (fun i => sweep g d [f i]) := by sorry

theorem forest_next (h : usable L m W) (d A : ℕ) :
    forest L (d+1) m W A = [job m W A false] ++
      (fourierChildren L m W).flatMap (fun i => forest L d i.1 i.2 (A+7)) := by sorry

theorem child_usable (h : usable L m W) {i : ℕ × ℕ}
    (hi : i ∈ fourierChildren L m W) : usable L i.1 i.2 ∧ i.1 < m ∧ i.2 ≤ W := by sorry

def allowance (d m W A : ℕ) := 32*(m+W+A+7*d+1)

theorem job_mass (m W A d : ℕ) (b : Bool) :
    mass [job m W A b] ≤ allowance d m W A := by sorry

theorem mass_sum (xs : List (ℕ × ℕ)) (f : ℕ × ℕ → List Job) (B : ℕ)
    (h : ∀ i ∈ xs, mass (f i) ≤ 2*i.1*B) :
    mass (xs.flatMap f) ≤ 2*(xs.map Prod.fst).sum*B := by sorry

theorem forest_mass (h : usable L m W) (d A : ℕ) :
    mass (forest L d m W A) ≤ 2*m*allowance d m W A := by sorry

abbrev Key := Ix × Ix × Ix × Ix × Ix

def initial (m W A L : ℕ) := if usable L m W then [job m W A true] else []
abbrev line (L d m W A : ℕ) := sweep (grow L) d (initial m W A L)

theorem line_valid (h : usable L m W) (d A : ℕ) :
    line L d m W A = forest L d m W A := by sorry

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat)

def runFee : Polynomial ℕ := 2*X*(32*(10*X+1))

theorem transition_bound (x : Key) (k : ℕ) (hk : k ≤ x.2.1.val) :
    mass (sweep (grow x.1.val) k
      (initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val)) ≤ runFee.eval (size x) := by sorry

theorem line_machine :
    Fast (fun x : Key => Rows.mk
      (sweep (grow x.1.val) x.2.1.val (initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val))) := by sorry

theorem reindex_five (f : ℕ → ℕ → ℕ → ℕ → ℕ → List Job)
    (hf : Fast (fun x : Key => Rows.mk
      (f x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val)))
    {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (f (L q) (d q) (m q) (W q) (A q))) := by sorry

theorem line_fast {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (line (L q) (d q) (m q) (W q) (A q))) := by sorry

end FourierSchur.RecursionNodePrint

/-! The complete recursive call table. Every row includes the promise width,
the node precision, the chronological sites with their exact shift fractions,
and the ordered list of Fourier children. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)

abbrev Statement := Site × Rows Token
abbrev Record := ℕ × ℕ × ℕ × Rows Statement × Rows (ℕ × ℕ)

def statement (L m A : ℕ) (q : Site) : Statement := (q,⟨tickets L m (A+4) q⟩)
def record (L m W A : ℕ) : Record :=
  (m,W,A,⟨(planList L m W).map (statement L m A)⟩,⟨edges L m W⟩)

def emit (L : ℕ) (x : Job) := record L x.1.val x.2.1.val x.2.2.1.val
def table (L d m W A : ℕ) := (line L d m W A).map (emit L)

def read (L : ℕ) (r : Record) : List RecursionNode.Request :=
  r.2.2.2.1.vals.flatMap (fun s => s.2.vals.map (fun t =>
    (decode t,tolerance ((r.2.2.1:ℝ)+4) L)))

theorem record_fast {α : Type} [Data α] {L m W A : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => record (L q) (m q) (W q) (A q)) := by sorry

theorem table_fast {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (table (L q) (d q) (m q) (W q) (A q))) := by sorry

variable {L m W d a : ℕ}

theorem record_eq (h : usable L m W) {J b : Site → ℕ}
    (hs : ∀ q ∈ program L m W, timed L m ((a:ℝ)+4) (J q) (b q) q) :
    read L (record L m W a) = (program L m W).flatMap (fun q =>
      (batch L m (J q) q).map (fun t => (t,tolerance ((a:ℝ)+4) L))) := by sorry

theorem table_next (h : usable L m W) (d a : ℕ) :
    table L (d+1) m W a = [record L m W a] ++
      (fourierChildren L m W).flatMap (fun i => table L d i.1 i.2 (a+7)) := by sorry

theorem table_reads {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) :
    (table L d m W a).flatMap (read L) = p.requests := by sorry

def top (t n W : ℕ) := table (2000*t) (2*t+1) n W 1

theorem top_fast {α : Type} [Data α] {t n W : α → ℕ}
    (ht : Small t) (hn : Small n) (hw : Small W) :
    Fast (fun q => Rows.mk (top (t q) (n q) (W q))) := by sorry

end FourierSchur.RecursionNodePrint

/-! Binary arity and precision requests on the Definition 2.1 encoding.
The charge is linear in the capacities and the requested precision.
The last theorem identifies every request, including repeats and all shifts. -/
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
open GateBounds (narrow)

def index (t n W : ℕ) := Nat.pair t (Nat.pair n W)
def argT (k : ℕ) := k.unpair.1
def argN (k : ℕ) := k.unpair.2.unpair.1
def argW (k : ℕ) := k.unpair.2.unpair.2

theorem argT_fast : Fast argT := by sorry

theorem argN_fast : Fast argN := by sorry

theorem argW_fast : Fast argW := by sorry

def volume (k : ℕ) := argT k + argN k + argW k
def time (q : ℕ × ℕ) := volume q.1 + q.2 + (parameters.encode q.1).length
def output (k : ℕ) := Rows.mk (top (argT k) (argN k) (argW k))

theorem counter {f : ℕ → ℕ} (hf : Fast f) (h : ∀ k, f k ≤ volume k) :
    Writes time (query parameters) (fun q => code (Ix.mk (f q.1))) := by sorry

theorem binary : Writes time (query parameters) (fun q => code (output q.1)) := by sorry

theorem time_index (t n W p : ℕ) : time (index t n W,p) =
    t+n+W+p+(parameters.encode (index t n W)).length := by sorry

theorem output_index (t n W : ℕ) : (output (index t n W)).vals = top t n W := by sorry

theorem binary_charged {w : ℕ → ℕ} (C : ∀ k, Model.Circuit (w k))
    (h : ∀ k, volume k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (output q.1)) := by sorry

theorem recursive_output {t n W : ℕ} {ε : ℝ} (ht : 2 ≤ t)
    (hw : 1 ≤ W) (hw' : W ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ t) :
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      (output (index t n W)).vals.flatMap (read (2000*t)) = p.requests ∧
      (∀ G, p.supplied G → (narrow Main.data n W).both (p.fee G) ε) ∧
      ∀ G, p.supplied G → ∀ B : ℝ, 0 ≤ B →
        (∀ e ∈ p.ledger G, e.2 ≤ B*e.1) → p.fee G ≤ 2*B*n := by sorry

end FourierSchur.RecursionNodePrint

end
end
end
end

-- Small Uniform Row Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the common profile, table and score widths on binary inputs -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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
open SmallValid (spanSize blocks)
open SmallRows
open LabelConversion (digits)
open BitCircuit (width)
open SparseLookup (Arr Table)

theorem cap_fast : Fast cap := by sorry

theorem blocks_fast : Fast blocks := by sorry

theorem span_fast : Fast spanSize := by sorry

theorem scratch_fast {f : ℕ → ℕ} (h : Fast f) :
    Fast (fun k => SmallRows.scratch k (digits k) (f k)) := by sorry

theorem row_room_fast : Fast rowRoom := by sorry

theorem field_room_fast : Fast fieldRoom := by sorry

theorem diagram_room_fast : Fast diagramRoom := by sorry

end FourierSchur.SmallUniform

end
end
