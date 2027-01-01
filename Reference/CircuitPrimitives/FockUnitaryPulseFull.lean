import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.Uniformity.GeneratedCircuits
import Reference.Gaussian.StatePreparation
import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryKeyCost
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Synthesis.UniformSynthesis
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.CapacityInput
import Reference.TensorPowers.ControlledTransform
import Reference.CircuitPrimitives.DyadicFlag

-- Fock Unitary Pulse Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Strongly continuous two-sided groups for the actual pulses of (7.4). -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 165000
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace FourierSchur.HaarPulse
open FockUnitary HaarLoops HaarQuadrature HaarTrace Finset
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ}

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

abbrev Hilbert (k l g r : ℕ) := UniformSpace.Completion (D k l g r)

def evolution : ℝ → Hilbert k l g r ≃ₗᵢ[ℂ] Hilbert k l g r :=
  (family k l g r).extension (p.groupH k l)

theorem evolution_zero (x : Hilbert k l g r) : p.evolution k l 0 x = x := by sorry

theorem evolution_add (s t : ℝ) (x : Hilbert k l g r) :
    p.evolution k l (s+t) x = p.evolution k l s (p.evolution k l t x) := by sorry

theorem evolution_continuous (x : Hilbert k l g r) : Continuous (fun t => p.evolution k l t x) := by sorry

theorem evolution_domain (t : ℝ) (x : W k l g r) :
    p.evolution k l t x.val = ((p.groupH k l).U t x).val := by sorry

theorem evolution_deriv (x : W k l g r) (t : ℝ) :
    HasDerivAt (fun s => p.evolution k l s x.val)
      (p.physicalH k l ((p.groupH k l).U t x)).val t := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Query Narrow Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Common physical query budget for an entire retained phase script

The only timing tables required are those actually constructed for each
position in the script. Inverse and conjugate positions use the same
slot budget as forward positions.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      ((∀ q ∈ l, Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (QueryNarrow.domain w) l v →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)))
            (l.length * Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Share Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assemble independently computed bucket registers. Projection to
all repeated slot wires costs only one pair of shared constants. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.InteractionLayerShare
open Model BitCircuit RoutingCircuit
open InteractionLayerEvolve (Copies)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (Slot SlotBits rows table table_mem)
open QueryCapacity (buckets)
open NandCompiler (join)
variable {X A : Type} [Encoding A] {n p M s t u : ℕ} {input : X → A}

theorem wrap {C : Type} [Encoding C] {z : X → C} (h : From input z s) :
    From input (fun x => Reg.mk (code (z x))) s := by sorry

theorem merge {y : X → Bits n} {z : X → Bits t}
    (hy : From input (fun x => Reg.mk (y x)) s) (hz : From input (fun x => Reg.mk (z x)) u) :
    From input (fun x => Reg.mk (join (y x) (z x))) (s+u) := by sorry

theorem gather_tables {G : Type} {l : G → ℕ} (f : ∀ g, X → Bits (l g))
    (P : ℕ → G → Prop) (c : ℕ → ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, ∃ n, ∃ v : X → Bits n, From input (fun x => Reg.mk (v x)) (c i) ∧
      ∀ g, P i g → Copies v (f g)) :
    ∃ n, ∃ v : X → Bits n, From input (fun x => Reg.mk (v x)) (∑ i ∈ S, c i) ∧
      ∀ i ∈ S, ∀ g, P i g → Copies v (f g) := by sorry

theorem gather {sizes : Finset ℕ} {tag : X → Bits n} {v : X → SlotBits p} {B : ℕ → ℕ → ℕ}
    (htag : From input (fun x => Reg.mk (tag x)) s)
    (h : ∀ K ∈ buckets M, ∀ j ∈ sizes, ∃ t, ∃ w : X → Bits t,
      From input (fun x => Reg.mk (w x)) (B K j) ∧
      ∀ i, i < 4*M/K → Copies w (fun x => v x ⟨K,j,i⟩)) :
    From input (fun x => Reg.mk (rows p (v x) (tag x) (table M sizes)))
      (s + (∑ j ∈ sizes, ∑ K ∈ buckets M, B K j) + 2) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Unpack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode any surjectively coded type from wired registers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerEvolve.Copies
open Model BitCircuit RoutingCircuit
variable {X : Type} {n : ℕ} {A : Type} [Encoding A] {x : X → Bits n} {y : X → A}

theorem decode (h : Copies x (fun a => code (y a))) (hs : Function.Surjective (code (A:=A))) :
    From (fun a => Reg.mk (x a)) y 2 := by sorry

end FourierSchur.InteractionLayerEvolve.Copies

end
end

-- Interaction Layer Evolve Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The variable-alphabet slot layout. Every active group receives the
dictionary of its own interval, in increasing order. Empty slots share
the ordinary clock and use empty masks. The retained key and idle letters
are unchanged throughout the sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate QuerySegmentsParents
open InteractionLayerRoute (Slot SlotBits mask)
open QueryScan (Input len)
open Model (Bits)
open NandCompiler (join zeros)
open ElementaryFixed (quant)
open BitCircuit (code)
variable {M m j d n p : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)}

def dictionary (I : Finset (Fin d)) (h : j = I.card) :=
  (I.orderEmbOfFin h.symm).toEmbedding

theorem dictionary_map (I : Finset (Fin d)) (h : j = I.card) :
    univ.map (dictionary I h) = I := by sorry

omit [Fintype S] in
theorem dictionary_value {r : Item S d} (hl : Level m rs) (hr : r ∈ rs)
    (l : Fin d) (hl' : l ∈ r.1.I) (hc : j = r.1.I.card) (a : Fin j) :
    (dictionary r.1.I hc a).val = (window m l).1 + a.val := by sorry

def signBit (o : S → Bool) (rs : Layer S d) (a : Fin rs.length) :=
  tone (lhs rs) (rhs rs) o (left _ _ a) ^^ tone (lhs rs) (rhs rs) o (right _ _ a)

def idleLetter (e : Fin (2*M) ≃ S) (z : Input (2*M) (keyBits (2*M) d)) (x : S → Fin d)
    (i : Fin (2*M)) : Fin (d+1) :=
  if (z i).1 = QueryKey.idle d i then (x (e i)).castSucc else Fin.last d

def cutTag (e : Fin (2*M) ≃ S) (z : Input (2*M) (keyBits (2*M) d))
    (x : S → Fin d) (t : Bits n) := join t (code (z,idleLetter e z x))

def slotChart (e : Fin (2*M) ≃ S) (z : Input (2*M) (keyBits (2*M) d))
    (g : Slot) (hj : 0 < g.j) (i : Fin (2*M)) (I : Finset (Fin d)) (hi : g.j = I.card)
    (x : S → Fin d) := chart z i e g.K (dictionary I hi) x ⟨0,hj⟩

def cutBits (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (o : S → Bool)
    (rs : Layer S d) (m : ℕ) (z : Input (2*M) (keyBits (2*M) d))
    (x : S → Fin d) : SlotBits p := fun g =>
  if hj : 0 < g.j then
    if h : ∃ a, assigned e rs m z g a then
      let i := h.choose_spec.2.choose
      let b := signBit o rs h.choose
      let c := slotChart e z g hj i (item rs h.choose).I h.choose_spec.1 x
      code (control z i g.K (quant p (s b)) b,c.take x)
    else
      code (((quant p (s false),false,zeros g.K,zeros g.K) : QueryPhysical.Controls p g.K),
        (fun _ : Fin (g.K+g.K) => (⟨0,hj⟩ : Fin g.j)))
  else zeros _

variable (p : ℕ) (s : Bool → ℝ) (x : S → Fin d)
  (hz : ∀ k, len z k ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)

include hz hl hs hr in
theorem cutBits_hit (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
    (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card) :
    cutBits p s e o rs m z x g =
      code (control z i g.K (quant p (s (signBit o rs a))) (signBit o rs a),
        (slotChart e z g hj i (item rs a).I hc x).take x) := by sorry

omit [Fintype S] in
theorem cutBits_empty (e : Fin (2*M) ≃ S) (o : S → Bool) (hj : 0 < g.j)
    (h : ¬∃ a, assigned e rs m z g a) :
    cutBits p s e o rs m z x g =
      code (((quant p (s false),false,zeros g.K,zeros g.K) : QueryPhysical.Controls p g.K),
        (fun _ : Fin (g.K+g.K) => (⟨0,hj⟩ : Fin g.j))) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Reach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical loading of every dyadic rotation slot, using the same wires
for all coherent branches. Each clock digit is a tag digit or a shared
constant. All unused slots are initialized and uncomputed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Model BitCircuit
open NandCompiler (join ket)
open InteractionLayerRoute
open QueryScan (Input len pair pair_mem)
open QueryCapacityPack (Sector)
open ElementaryFixed (quant)
open Tableaux (Word)
variable {S X : Type} {n d w M K : ℕ}
  (p : ℕ) (s : X → Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
  (blank : Fin d) (neg : Fin (2*M) → Bool) (hz : ∀ i, len z i ≤ M)
  (tag : X → Bits n) (x : X → S → Fin d)

theorem load_word (i : Fin (2*M)) (K : ℕ) :
    Copies (fun a => code (x a ∘ e)) (fun a => code (word z i e K blank (x a))) := by sorry

include hz in
theorem load_slots (encoded : ∀ b, Copies tag (fun a => code (quant p (s a b)))) :
    Copies (fun a => join (tag a) (code (x a ∘ e)))
      (fun a => rows p (fullBits p (s a) z e blank neg (x a)) (tag a) (table M {d})) := by sorry

include hz in
theorem unload_slots :
    Copies (fun a => rows p (fullBits p (s a) z e blank neg (x a)) (tag a) (table M {d}))
      (fun a => join (tag a) (code (x a ∘ e))) := by sorry

variable [Fintype S] [DecidableEq S]

include hz in
theorem frame_reach_clock (v : X → Sector S d)
    (encoded : ∀ b, Copies tag (fun a => code (quant p (s a b)))) :
    Reach (fun a => ∑ i, v a i • ket (join (tag a) (code (i ∘ e))))
      (fun a => fullFrame p (s a) z e blank neg (tag a) (v a))
      (768 + 3 * (n + width (Word (2*M) d) + span p n (table M {d}))) := by sorry

theorem frame_reach (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (hz : ∀ i, len z i ≤ M)
    (tag : X → Bits n) (v : X → Sector S d) :
    Reach (fun a => ∑ i, v a i • ket (join (tag a) (code (i ∘ e))))
      (fun a => fullFrame p s z e blank neg (tag a) (v a))
      (768 + 3 * (n + width (Word (2*M) d) + span p n (table M {d}))) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact physical fibers of an entangled state. For each selected group
the held registers distinguish all other words and the reference tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1280000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical
open QueryScan (Input len)
open NandCompiler (ket zeros)
open QueryCapacityPack (Sector)
open InteractionLayerEvolve (full Outside fixed_expand)
open InteractionLayerLayout (sectionAt section_state idle_ideal)
open ElementaryFixed (quant)
open BitCircuit (code)
variable {S : Type} [Fintype S] [DecidableEq S]
  {n M w d K p j a D : ℕ} {i : Fin (2*M)} {z : Input (2*M) w}

def indicator (k u : Bits a) : ℂ := if k = u then 1 else 0

theorem split_sum {I : Type} [Fintype I] (f : Model.Layout n K a)
    (x : I → Space n) (k : Bits a) :
    split f (∑ i, x i) k = ∑ i, split f (x i) k := by sorry

theorem split_weight (f : Model.Layout n K a) (x : Space n) (k : Bits a) (c : ℂ) :
    split f (c • x) k = c • split f x k := by sorry

theorem split_packed (f : Model.Layout n K a) (z k : Bits a) (x : Bits K) :
    split f (ket (pack f z x)) k = indicator k z • ket x := by sorry

def selectWord (z : Input (2*M) w) (i : Fin (2*M)) (K : ℕ) (neg : Fin (2*M) → Bool)
    (v : Words K d) : Packet K d := ⟨neg i,mask z i K false,mask z i K true,v⟩

variable (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (tag : Bits n)
    (f : Model.Layout (span p n (table M {d})) (wiresCount p K d) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u t, rows p u t (table M {d}) = pack f (rest u t) (u ⟨K,d,j⟩))
    (hr : ∀ u v t, (∀ h ∈ table M {d}, h ≠ ⟨K,d,j⟩ → u h = v h) → rest u t = rest v t)

include hm hr in
theorem full_fiber (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i)
    (v : Sector S d) (k : Bits a) :
    split f (fullFrame p s z e blank neg tag v) k =
      ∑ y : Outside z i e K blank,
        indicator k (rest (fullBits p s z e blank neg y.val) tag) •
          (selectWord z i K neg ((full z i e K blank y.val).slice v)).before p s := by sorry

variable {X : Type} (clock : X → Bool → ℝ)

theorem full_step (hs : ∀ x b, |clock x b| ≤ 1)
    (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i) (hg : (⟨K,d,j⟩ : Slot) ∈ table M {d})
    {v v' : X → Sector S d} (tag : X → Bits n)
    (hw : ∀ x y, (selectWord z i K neg ((full z i e K blank y).slice (v x))).good D)
    (hv : ∀ x y, (full z i e K blank y).slice (v' x) =
      InteractionLayerLayout.act D (timeCtrl p (clock x) z i K neg) (clock x (neg i))
        ((full z i e K blank y).slice (v x))) :
    Step p K d D (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x))
      (fun x => fullFrame p (clock x) z e blank neg (tag x) (v' x)) := by sorry

theorem full_empty (D : ℕ) (hg : (⟨K,d,j⟩ : Slot) ∈ table M {d})
    (ho : ¬ ∃ i, owner z ⟨K,d,j⟩ i) (tag : X → Bits n) (v : X → Sector S d) :
    Step p K d D (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x))
      (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x)) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fetch a whole bucket of row headers in one sorted join. A missing
rank returns the zero payload and its own absence bit. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ} {z : Input (2*M) w}

abbrev HeaderKey (M : ℕ) := Bool × Index (2*M)

def directory (z : Input (2*M) w) (K N : ℕ) (x : Letters (2*M) b) :
    Source (width (HeaderKey M)) b (2*M) N :=
  (fun i => (addr (ticket z K i),x i),fun a => addr (true,idx (2*M) a.val))

def search (z : Input (2*M) w) (K N : ℕ) (x : Letters (2*M) b) :=
  lookup (directory z K N x)

theorem search_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (x : Letters (2*M) b) (a : Fin N) (ha : a.val < 4*M/K)
    {j : ℕ} {i : Fin (2*M)} (hi : owner z ⟨K,j,a.val⟩ i) :
    search z K N x a = (true,x i) := by sorry

theorem search_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (x : Letters (2*M) b) (a : Fin N) (ha : a.val < 4*M/K)
    {j : ℕ} (hn : ¬ ∃ i, owner z ⟨K,j,a.val⟩ i) :
    search z K N x a = (false,0) := by sorry

def directoryFee (M w : ℕ) := rankFee (2*M) w + 2

def searchFee (M w N b : ℕ) :=
  directoryFee M w + LabelRankJoin.cost (width (HeaderKey M)) b (2*M) N

abbrev Base (M w b : ℕ) := Input (2*M) w × Letters (2*M) b

theorem directory_from (M w K b N : ℕ) :
    From (fun a : Base M w b => a) (fun a => directory a.1 K N a.2) (directoryFee M w) := by sorry

theorem search_from (M w K b N : ℕ) :
    From (fun a : Base M w b => a) (fun a => search a.1 K N a.2) (searchFee M w N b) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete dyadic schedule evaluates the simultaneous rotation,
including rows that contain only padding or idle sites. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector)
open InteractionLayerRoute (Slot table)
variable {M n d : ℕ} {e : Fin (2*M) ≃ Sites M}
    {P Q : Fin n → Finset (Sites M)} {b : Bool} {g : Slot} {l : Fin n}

theorem chosen_none (hg : group e P Q g = none) (L : List Slot) :
    chosen e P Q (g::L) = chosen e P Q L := by sorry

theorem chosen_some (hg : group e P Q g = some l) (L : List Slot) :
    chosen e P Q (g::L) = insert l (chosen e P Q L) := by sorry

def rota (e : Fin (2*M) ≃ Sites M) (P Q : Fin n → Finset (Sites M))
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) (L : List Slot) :=
  L.foldl (fun w g => rotStep e P Q g D s w) v

theorem run_last {ι : Type} [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] {p : ι → Rect S (Fin d)}
    (o : S → Bool) (h : Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = run o p D t U * QueryPrecision.evolution (H o p i) D t := by sorry

theorem partial_run (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d)
    {L : List Slot} (hd : L.Nodup) (hj : ∀ g ∈ L, g.j = d) :
    rota e P Q D s v L = run Prod.fst (rects P Q d) D s (chosen e P Q L) v := by sorry

theorem rotation_run (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (blank : Fin d) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rota e P Q D s v (table M {d}) =
      QueryPrecision.evolution
        (∑ l, MixedConnection.coupling Prod.fst (P l) (Q l) (univ : Finset (Fin d))) D s v := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The real prephase of a split acts inside the width sector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset InteractionLayerRoute QuerySegmentsTemplate QuerySegmentsParents
open QuerySegmentsStatic QueryFlow TransportBlocks QueryCutLevelRows
open PrefixCoordinates (Sites)
open InteractionLayerWire (field raw mid hamiltonian)
open ModeDecomposition (rotation)
variable {M K d w D m : ℕ} {rs : List (Strip M d)} {e : Fin (2*M) ≃ Sites M}

theorem phase_stable (hr : Cuts rs) (t : ℝ)
    (u : Sector (sector e rs w)) : ∃ v : Sector (sector e rs w),
    rotation (field rs) t (embed e _ u) = embed e _ v := by sorry

theorem split_packet (hr : Cuts rs) (hl : QueryCutLevel.Level m rs)
    (x : Sites M → Fin d) (i : Fin (2*M)) (a : Fin rs.length)
    (hi : QueryKey.Hit e (x ∘ e) i (rs.get a))
    (hK : QueryScan.len (QueryKey.encode e rs m (x ∘ e)) i ≤ K)
    (neg : Bool) (hw : w ≤ D) (l : Fin 3) (t : ℝ)
    (U : Finset (Fin rs.length)) (u : Sector (sector e rs w)) :
    let z := QueryKey.encode e rs m (x ∘ e)
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (cutChart e rs m x i K).slice (run Prod.fst (item rs) D (-t) U
        (rotation (field rs) (-QuerySegments.sample l) (embed e _ u)))⟩ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the active width before adding the two phase predicates. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits blocks)
open SmallGrowth (widthLayer bankSize)
open SmallCycleControl (budget registers wires)
open LabelConversion (digits)
variable {k n L : ℕ}

theorem core_arith {a b c d e f g s w r j m v x : ℕ}
    (hs : s ≤ 6*m) (hw : w ≤ v) (hr : r ≤ m) (hx : x ≤ v)
    (ha : a ≤ 5*s) (hb : b ≤ 4*s)
    (hc : c ≤ 12000000000*s + r) (hd : d ≤ 14000000000*s)
    (he : e ≤ 9000000000000*w+4*x) (hf : f ≤ 60000000000000*w)
    (hg : g ≤ m) (hj : j ≤ m) :
    g+max (max (a+c) d) (b+j) ≤ 100000000000*m ∧
      e+f ≤ 70000000000000*v ∧ g+b ≤ 25*m := by sorry

theorem core (hk : k+1 ≤ n) (h : bits n ≤ L) :
    widthLayer k L L ≤ 100000000000*memory n L ∧
      SmallGrowth.cost k L ≤ 70000000000000*work n L ∧
      wires k ≤ 25*memory n L := by sorry

theorem pulse_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    k * budget k L ≤ work n L := by sorry

theorem digit_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    SmallCycleControl.bits k ^ 2 + SmallCycleControl.bits k ≤ 2 * work n L := by sorry

end FourierSchur.SmallCost

end
end

-- Small Uniform Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A physical clean-zero predicate for every nonempty register

The data bits are restored after every test. Intermediate conjunctions can
remain in the work bank because the reflection reverses the same circuit.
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
open SmallReflectionTM (Sets wire)
open SmallLayer (isWord)

def negativeAnd (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
  [bitNot i] ++ triple i j k hij hik hjk ++ [bitNot i]

theorem not_run (i : Fin n) (b : Bits n) : run [bitNot i] (ket b) = ket (flipAt i b) := by sorry

theorem negativeAnd_run (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bits n) :
    run (negativeAnd i j k hij hik hjk) (ket b) =
      ket (Function.update b k (b k ^^ ((!b i) && b j))) := by sorry

abbrev testWidth (n : ℕ) := (n+1)+(1+(n+1))
def current (n j : ℕ) : Fin (1+(n+1)) := ⟨n+1-j,by omega⟩
def item (n j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
def readAt (n j : ℕ) : Fin (testWidth n) := left _ _ (item n j)
def accAt (n j : ℕ) : Fin (testWidth n) := right _ _ (current n (min j n))
def destAt (n j : ℕ) : Fin (testWidth n) := right _ _ (current n (min j n+1))

theorem acc_ne_dest (n j : ℕ) : accAt n j ≠ destAt n j := by sorry

def testRow (n j : ℕ) : Circuit (testWidth n) :=
  negativeAnd (readAt n j) (accAt n j) (destAt n j)
    (separate _ _ _ _) (separate _ _ _ _) (acc_ne_dest n j)

def beginTest (n : ℕ) : Circuit (testWidth n) :=
  [bitNot (right (n+1) (1+(n+1)) (current n 0))]

def testPrefix (n j : ℕ) := beginTest n ++ (List.range j).flatMap (testRow n)
def blankTest (n : ℕ) := testPrefix n (n+1)

def CorrectFlag (x : Bits (n+1)) (j : ℕ) (y : Bits (testWidth n)) : Prop :=
  (∀ i : Fin (n+1), y (left _ _ i) = x i) ∧
  (∀ i : Fin (1+(n+1)), i.val < n+1-j → y (right _ _ i) = false) ∧
  (y (right _ _ (current n j)) = true ↔ ∀ i : Fin (n+1), i.val < j → x i = false)

theorem begin_flag (x : Bits (n+1)) :
    ∃ y, run (beginTest n) (ket (join x (zeros (1+(n+1))))) = ket y ∧ CorrectFlag x 0 y := by sorry

theorem advance_flag {j : ℕ} (hj : j < n+1) (x : Bits (n+1)) (y : Bits (testWidth n))
    (h : CorrectFlag x j y) :
    ∃ z, run (testRow n j) (ket y) = ket z ∧ CorrectFlag x (j+1) z := by sorry

theorem testPrefix_flag {j : ℕ} (hj : j ≤ n+1) (x : Bits (n+1)) :
    ∃ y, run (testPrefix n j) (ket (join x (zeros (1+(n+1))))) = ket y ∧ CorrectFlag x j y := by sorry

theorem blank_flag (n : ℕ) :
    Sets (isWord (fun _ : Unit => zeros (n+1))) (blankTest n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Connect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the zero-controlled physical decoder to the output of the
computed flag. Reposition the existing bit with at most one SWAP.
Only the comparison vector is projected in tableau coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler Control ShuffleLift BitCircuit
open RowRecursionBoundary (branches packed decoded Controlled)
open RowCut (Words)
open AppendInsert (Source)
open RectRegisters (A)
variable {M r d h w v N m : ℕ} {t G δ : ℝ}

abbrev region (M d : ℕ) := width (TagReg M) + (A M d + A M d)
abbrev flagged (M d : ℕ) := width (TagReg M) + (A M d + A M d + 1)

theorem flag_order (hd : 1 ≤ d) (i : Upper M r d) (b : Bool) :
    ReachPad (show flagged M d ≤ region M d + 1 by unfold flagged region; omega)
        (ket (branchBits hd i b)) =
      slot (flat (region M d) 1) (fun _ => b) (ket (rawBits hd i)) := by sorry

theorem positioned (hd : 1 ≤ d) (hp : region M d ≤ N) (r : ℕ) :
    ∃ s : Circuit (N+1), s.length ≤ 1 ∧
      ∀ b : Bool, ∀ ψ : Words (Upper M r d),
        run s (ReachPad (show flagged M d ≤ N+1 by unfold flagged; unfold region at hp; omega)
          (liftWords (fun i => branchBits hd i b) ψ)) =
        slot (flat N 1) (fun _ => b) (ReachPad hp (liftWords (rawBits hd) ψ)) := by sorry

theorem decode_step (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t)
    (hδ : 0 ≤ δ)
    (hc : Controlled (packed (M:=M) (r:=r) (h:=h) (w:=w) (by omega : 1 ≤ d) t v)
      (decoded t v) G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖)
      (ideal (by omega) t v) (decoded t v) (1+G) δ := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, steps 6–7. Match the tagged columns of the child
encoder with the physical basis of the two retained masks and the two
residual words. The projection only occurs in the mathematical state. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler RectShift CutWidthProjection AppendInsert
open RowRecursionBoundary (price block_column)
open RowRecursionTail (bits)
open RowRecursion (liftWords)
open AppendPort (Change column)
open RowCut (Words)
open CutLaw (act act_apply)
variable {M r c v d h w : ℕ} {g G δ ε t : ℝ}

theorem live_column (hc : 1 ≤ c) (i : Live M r c v) :
    ∑ j, encoder M r c t j i.val • ket (bits hc j) = output hc t i := by sorry

def finish (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (bits hc) (act (encoder M r (d+h) t) (postGood M w r d h v t ψ))

theorem finish_eq (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    finish hc t v ψ = encoded hc t v ψ := by sorry

theorem projected (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    Move (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (finish hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) := by sorry

theorem controlled (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    RowRecursionBoundary.Controlled
      (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (finish hc t v)
      (22*(g + price M (cap M (d+h) v) (d+h) + G)) (δ+ε) := by sorry

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Tail Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 7. Reassemble both split words without a lower
clock or lower path bus. The inverse circuit uses one copy of the retained
length, and each of the two masks is used on its own arm. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionTail
open Model NandCompiler BitCircuit RoutingCircuit AlphabetMask AppendRoute
open AppendInsert (Slots Bus)
open RowRecursion (liftWords)
open RowRecursionSplit (Input source forward backward forwardPrice inversePrice source_code bill)
variable {M r c : ℕ}

def left (i : Slots M r c) : Input M r c :=
  ⟨i.1,i.2.1.1,i.2.1.2.1,i.2.2.1⟩

def right (i : Slots M r c) : Input M r c :=
  ⟨i.1,i.2.1.1,i.2.1.2.2,i.2.2.2⟩

def plain (hc : 2 ≤ c) (i : Slots M r c) :=
  (source hc (left i),source hc (right i))

def paired (hc : 2 ≤ c) (i : Slots M r c) :=
  (clock i,(RowRecursionSplit.target hc (left i)).2,(RowRecursionSplit.target hc (right i)).2)

def merged (hs : 1 ≤ r+c) (i : Slots M r c) :=
  let z := mergePair (low r c) i.2
  join (RectOne.variableWord hs i.1 z.1) (RectOne.variableWord hs i.1 z.2)

theorem plain_code (hc : 2 ≤ c) (i : Slots M r c) :
    code (plain hc i) = merged (by omega) i := by sorry

theorem paired_code (hc : 2 ≤ c) (i : Slots M r c) :
    code (paired hc i) = bits (by omega) i := by sorry

variable (hc : 2 ≤ c) (hs : r+c ≤ 2*M)
include hc hs in
theorem forward_pair :
    From (plain (M:=M) (r:=r) hc) (paired hc) (forwardPrice M + forwardPrice M) := by sorry

include hc hs in
theorem backward_pair :
    From (paired (M:=M) (r:=r) hc) (plain hc) (inversePrice M + inversePrice M) := by sorry

include hc hs in
theorem merge_pair :
    Reach (fun i : Slots M r c => ket (bits (by omega) i))
      (fun i => ket (merged (by omega) i)) (2 * fee M) := by sorry

include hc hs in
theorem merge_superposition :
    Reach (liftWords (bits (M:=M) (r:=r) (c:=c) (by omega)))
      (liftWords (merged (by omega))) (2 * fee M) := by sorry

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Trans
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, lines 11–12. Signed and unsigned transpose on the
actual rectangular labels, with the full clock and both padded tableaux.
The separate permutation phase has the same capacity and no label data. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift GateBounds
open RectEncoder (Label input)
open SignPostSwap (flip)
open FourierCode (code)
variable {M d v : ℕ}

def swap (q : Label M d v) : Label M v d :=
  ⟨flip q.val,by
    change Tableaux.height (Transpose.shape q.val.2.1) ≤ v ∧
      Tableaux.width (Transpose.shape q.val.2.1) ≤ d
    rw [Transpose.height_eq,Transpose.width_eq]
    exact ⟨q.property.2,q.property.1⟩⟩

theorem swap_twice (q : Label M d v) : swap (swap q) = q := by sorry

def sign (q : Label M d v) := SignPost.coeff q.val

theorem sign_swap (q : Label M d v) : sign (swap q) = sign q := by sorry

theorem sign_mul (q : Label M d v) : sign q * sign q = 1 := by sorry

theorem unsigned (M d v : ℕ) :
    Reach (fun q : Label M d v => ket (input q))
      (fun q => ket (input (swap q))) (4*(code M).wires) := by sorry

theorem signed (M d v : ℕ) :
    Reach (fun q : Label M d v => ket (input q))
      (fun q => sign q • ket (input (swap q))) (SignPost.cost M) := by sorry

theorem phase (M : ℕ) :
    Reach (fun x : Images M → ℂ => load (code M).input x)
      (fun x => load (code M).input (SignReduction.pre x)) (SignSort.preCost M) := by sorry

theorem charge (M : ℕ) :
    SignPost.cost M + SignSort.preCost M ≤
      200000000 * (M+1) * (Nat.clog 2 (M+1)+1)^3 := by sorry

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical composition for Algorithm 5.3. Only the two families of
Hecke moves and the final extension are external circuit inputs. This
result records their uses, and does not assert their existence or their
uniform generation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalving
open InitLaunch (Domain)
open InitSchedule (size precision fits)
open InitCapacity (factor)
open HalfPhysical (state)
variable {M v u r d B h : ℕ} {A C L g δ : ℝ}

theorem terminal (hu : 2 ≤ u) (e : u = r+d)
    (ext : AppendPort.Extension M r d h v (by omega) (by omega) g δ) :
    Routed (fun x : Domain M u v => state (by omega : 2 ≤ u+h) (by omega) 1 x)
      (permutation hu) (g + prefixPrice M u) δ := by sorry

def charge (M b J u : ℕ) (A C L : ℝ) (G H : ℕ → ℝ) (g : ℝ) :=
  (2*10^53*M*(factor A C * L)^20 + price M b G H J) + (g + prefixPrice M u)

/-- The loop runs exactly J times. For each iteration G and H price
the two different alphabet sizes. The terminal extension is used once. -/
theorem assembly (hu : 2 ≤ u) (hm : u ≤ M) (hb : 16 ≤ B) (hbu : B ≤ u)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 16*(factor A C+1) ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let Δ := Encoding.up u B
    let a := u + Δ
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size a j)) ∧ fits M q (size a J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size a J + M ≤ 2^b ∧
      ∃ hcut : u = (u-2*Δ) + 2*Δ,
      ∀ (G H : ℕ → ℝ) (g : ℝ),
      Calls M v B a (A+1) L G H J (by unfold a; omega) →
      AppendPort.Extension M (u-2*Δ) (2*Δ) Δ v (by omega) (by omega)
        g (loss (A+1) L) →
      RoutedBoth (fun x : Domain M u v => InitWires.src x.val) (permutation hu)
        (charge M b J u A C L G H g) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowHalving

end
end

-- Query Narrow Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.1 at the digital pulse interface

The phase script, the rows of every query and the digital angle tables
are all fixed before the coefficient vectors are supplied. The retained
index ranges over a finite control and any finite reference system.
-/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_basis (hP : RealEncoding P) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {M D G R t : ℕ} {δ : ℝ} {lib : Library},
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r (A+4)),
      l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ l, Priced P X M D L r t (A+4) (ys q)) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Evolve Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decoding the flag, interval endpoints and static sign of a scanned
row. Active digits use the selected site's value minus the left endpoint
of the interval, including intervals that do not start at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot)
open QueryScan (Input len)
variable {M m d n : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}

def decodeKey (n d : ℕ) : RoutingRecord.Word (keyBits n d) → Raw n d :=
  Function.extend (RectMark.addr (B:=Raw n d)) id (fun _ => ((false,Fin.last n),0,0))

theorem decode_addr (r : Raw n d) : decodeKey n d (RectMark.addr r) = r := by sorry

theorem decode_idle (d : ℕ) (i : Fin n) :
    decodeKey n d (idle d i) = ((false,i.castSucc),0,0) := by sorry

omit [Fintype S] in
theorem decode_hit {r : Item S d} (hl : Level m rs) (hr : r ∈ rs) (l : Fin d)
    (h : l ∈ r.1.I) (e : Fin n ≃ S) :
    decodeKey n d (key e m r) = ((true,index e r.1.sites),payload d (window m l)) := by sorry

def signAt (o : S → Bool) (rs : Layer S d) (s : S) :=
  if h : ∃ a, s ∈ (item rs a).sites then signBit o rs h.choose else false

omit [Fintype S] in
theorem signAt_eq (hr : Regular o rs) {s : S} (ha : s ∈ (item rs a).sites) :
    signAt o rs s = signBit o rs a := by sorry

variable (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
  (hk : (z i).1 = key e m (rs.get a))

include hx in
theorem decode_site (i : Fin (2*M)) :
    RectMark.addr (decodeKey (2*M) d (z i).1) = (z i).1 := by sorry

include hl hs hx in
theorem decoded_idle (i : Fin (2*M)) :
    (decodeKey (2*M) d (z i).1).1.1 = false ↔ (z i).1 = idle d i := by sorry

include hl hs hx hk
theorem signAt_key (hr : Regular o rs) :
    signAt o rs (e i) = signBit o rs a := by sorry

theorem decode_owner :
    let r := decodeKey (2*M) d (z i).1
    r.1.1 = true ∧ r.2.1.toNat = (window m (x (e i))).1 ∧
      r.2.2.toNat = (window m (x (e i))).2 ∧ r.2.2.toNat - r.2.1.toNat = (item rs a).I.card := by sorry

theorem slot_digit (hj : 0 < g.j) (hc : g.j = (item rs a).I.card)
    (u : ↥(active z i g.K)) :
    ((slotChart e z g hj i (item rs a).I hc x).take x u.val).val =
      (x (e (address z i u))).val - (decodeKey (2*M) d (z i).1).2.1.toNat := by sorry

omit hk in
theorem assigned_iff (hz : ∀ i, len z i ≤ M) (hi : InteractionLayerRoute.owner z g i) :
    (∃ a, assigned e rs m z g a) ↔
      (decodeKey (2*M) d (z i).1).1.1 = true ∧
        (decodeKey (2*M) d (z i).1).2.2.toNat -
        (decodeKey (2*M) d (z i).1).2.1.toNat = g.j := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Same
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Spectator invariance and exact replacement of the padded word. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot SlotBits mask)
open QueryScan (Input len)
open ElementaryFixed (quant)
open BitCircuit (code)
open Tableaux (Word)
variable {M m j d n p : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g q : Slot} {a b : Fin rs.length}
  {i l : Fin (2*M)} (p : ℕ) (s : Bool → ℝ) (x : S → Fin d)
  (hz : ∀ k, len z k ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)

omit [Fintype S] [DecidableEq S] in
theorem slot_away (hj : 0 < g.j) {I : Finset (Fin d)} (hc : g.j = I.card)
    (w : Word (g.K+g.K) g.j) (h : (z l).1 ≠ (z i).1) :
    (slotChart e z g hj i I hc x).restore w (e l) = x (e l) := by sorry

omit [Fintype S] in
theorem tag_unchanged (hj : 0 < g.j) (hk : (z i).1 = key e m (rs.get a))
    (hc : g.j = (item rs a).I.card) (w : Word (g.K+g.K) g.j) (t : Model.Bits n) :
    cutTag e z ((slotChart e z g hj i (item rs a).I hc x).restore w) t = cutTag e z x t := by sorry

omit [Fintype S] [DecidableEq S] in
theorem word_unchanged (hj : 0 < g.j) {I : Finset (Fin d)} (hc : g.j = I.card)
    (w : Word (g.K+g.K) g.j) (h : (z l).1 ≠ (z i).1)
    (hq : 0 < q.j) {J : Finset (Fin d)} (hc' : q.j = J.card) :
    let y := (slotChart e z g hj i I hc x).restore w
    (slotChart e z q hq l J hc' y).take y = (slotChart e z q hq l J hc' x).take x := by sorry

include hz hl hs hr
theorem cut_replaced (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
    (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)
    (w : Word (g.K+g.K) g.j) (hw : (slotChart e z g hj i (item rs a).I hc x).Padded w) :
    cutBits p s e o rs m z ((slotChart e z g hj i (item rs a).I hc x).restore w) g =
      code (control z i g.K (quant p (s (signBit o rs a))) (signBit o rs a),w) := by sorry

theorem cut_unchanged (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
    (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)
    (w : Word (g.K+g.K) g.j) (hq : 0 < q.j) (hne : q ≠ g) :
    cutBits p s e o rs m z ((slotChart e z g hj i (item rs a).I hc x).restore w) q =
      cutBits p s e o rs m z x q := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Lane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A second batch of sorted queries retrieves all letters at one scale.
Every query carries the presence flag of its row. A spare row therefore
cannot capture a letter of the first live row. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ} {z : Input (2*M) w}

abbrev Head (M : ℕ) := Bool × Word (width (Index (2*M)))
abbrev Pick (M : ℕ) := Head M × Index (2*M) × Bool

def serial (M : ℕ) (i : Fin (2*M)) := addr (idx (2*M) i.val)

def heads (z : Input (2*M) w) (K N : ℕ) : Fin N → Head M :=
  search z K N (serial M)

def pick (h : Head M) (p : ℕ) (c : Bool) := addr (h,idx (2*M) p,c)

def sourceTag (m : Marks (2*M)) (k : Fin (2*M)) :=
  addr (((true,addr (row m k)) : Head M),pos m k,face m k)

def roster (m : Marks (2*M)) (h : Fin N → Head M) (K : ℕ) (c : Bool)
    (x : Letters (2*M) b) : Source (width (Pick M)) b (2*M) (N*K) :=
  (fun k => (sourceTag m k,x k),fun u =>
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm u
    pick (h a.1) a.2.val c)

def readRows (z : Input (2*M) w) (K N : ℕ) (c : Bool) (x : Letters (2*M) b) :=
  lookup (roster (marks z) (heads z K N) K c x)

theorem heads_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) {j : ℕ} {i : Fin (2*M)} (hi : owner z ⟨K,j,a.val⟩ i) :
    heads z K N a = (true,addr (row (marks z) i)) := by sorry

theorem readRows_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) {j : ℕ} {i : Fin (2*M)} (hi : owner z ⟨K,j,a.val⟩ i)
    (p : Fin K) (c : Bool) (x : Letters (2*M) b) :
    readRows z K N c x (finProdFinEquiv (a,p)) = entry z x i c p.val := by sorry

theorem readRows_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) {j : ℕ} (hn : ¬ ∃ i, owner z ⟨K,j,a.val⟩ i)
    (p : Fin K) (c : Bool) (x : Letters (2*M) b) :
    readRows z K N c x (finProdFinEquiv (a,p)) = (false,0) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical steps for an entire full-alphabet rotation. Each local
factor is extracted from the current entangled state. Width follows
from the ambient zone subspace, including at all intermediate steps. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model QueryPhysical QueryCapacity
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rotationKey rects chosen run rotStep full rotation_bound
  idle_arms turn_fits rotStep_hit rotation_pulse separated rotStep_idle rotStep_empty
  partial_run rotation_run rota zoneSpace)
variable {M d q n D w r b : ℕ} {X : Type}
  {P Q : Fin q → Finset (Sites M)} {c : Bool}
  (e : Fin (2*M) ≃ Sites M) (p : ℕ) (blank : Fin d) (t : X → ℝ)

def rotating (p : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (P Q : Fin q → Finset (Sites M)) (blank : Fin d) (tag : Bits n)
    (v : QueryCapacityPack.Sector (Sites M) d) :=
  fullFrame p (fun _ => t) (rotationKey e P Q) e blank (fun _ => false) tag v

theorem turn_step (ht : ∀ x, |t x| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (tag : X → Bits n) (U : Finset (Fin q))
    (u : X → QueryFlow.Sector (zoneSpace e (zone M c) d w)) {g : Slot}
    (hg : g ∈ table M {d}) :
    let v x := run Prod.fst (rects P Q d) D (t x) U (QueryFlow.embed e _ (u x))
    Step p g.K g.j D (fun x => rotating p (t x) e P Q blank (tag x) (v x))
      (fun x => rotating p (t x) e P Q blank (tag x) (rotStep e P Q g D (t x) (v x))) := by sorry

theorem sweep {p : ℕ} (l : List Slot) (v : List Slot → X → Space n)
    (h : ∀ a g r, a ++ g :: r = l → Step p g.K g.j D (v a) (v (a++[g]))) :
    Schedule p D (l.map Slot.key) (v []) (v l) := by sorry

def total (P Q : Fin q → Finset (Sites M)) (d D : ℕ) (t : ℝ) :=
  QueryPrecision.evolution
    (∑ l, MixedConnection.coupling Prod.fst (P l) (Q l) (Finset.univ : Finset (Fin d))) D t

theorem turn_schedule (ht : ∀ x, |t x| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (tag : X → Bits n)
    (u : X → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    Schedule p D (requests M {d})
      (fun x => rotating p (t x) e P Q blank (tag x) (QueryFlow.embed e _ (u x)))
      (fun x => rotating p (t x) e P Q blank (tag x) (total P Q d D (t x) (QueryFlow.embed e _ (u x)))) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Live
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At every prefix of the physical sweep, each word fiber satisfies both
width promises and evolves at its own signed time. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate QuerySegmentsParents
open InteractionLayerRoute (Slot Packet mask)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
open ElementaryFixed (quant)
variable {M m d w D : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d} (hz : ∀ k, len z k ≤ M)
  (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)
  (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
  (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)
  (hx : fiber e rs m z x)

def clocks (t : ℝ) (b : Bool) := if b then -t else t

include hz hl hs hr hi hk hx
theorem cut_step_live {L : List Slot} (hn : g ∉ L) (D p : ℕ) (t : ℝ) (v : Sector S d) :
    let c := slotChart e z g hj i (item rs a).I hc x
    let b := signBit o rs a
    c.slice (run o (item rs) D t (prior e rs m z (L ++ [g])) v) =
      InteractionLayerLayout.act D (control z i g.K (quant p (clocks t b)) b) (clocks t b)
        (c.slice (run o (item rs) D t (prior e rs m z L) v)) := by sorry

theorem cut_step_good (L : List Slot) (t : ℝ) (hw : w ≤ D)
    (u : QueryFlow.Sector (sector e rs w)) :
    Packet.good D ⟨signBit o rs a,mask z i g.K false,mask z i g.K true,
      (slotChart e z g hj i (item rs a).I hc x).slice
        (run o (item rs) D t (prior e rs m z L) (QueryFlow.embed e _ u))⟩ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Reflect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Account for both tests on the true physical width of the layer.
The predicates run on the same ancilla bank at each iteration. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits blocks)
open SmallLayer (pathRoom pathCost aux firstCost goalCost)
open SmallBatch (room price)
open SmallGrowth (widthLayer spaceLayer)
open LabelConversion (digits)
variable {k n L : ℕ}

theorem predicate {i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (h : bits n ≤ L) :
    pathRoom i ≤ 8000000000*memory n L ∧ pathCost i ≤ 2000000000000*work n L := by sorry

theorem spaces_arith {t m d a b : ℕ}
    (ht : t ≤ 100000000000*m) (hm : 1 ≤ m) (hd : d+1 ≤ m)
    (ha : a ≤ 8000000000*m) (hb : b ≤ 8000000000*m) :
    t+(1+max (room (room (room (16*(4*d+10)) 64) a) (16*(2*t+2)))
      (room (room (16*(2*(d+1)+2)) b) (16*(2*t+2)))) ≤ 4000000000000*m := by sorry

theorem gates_arith {t w d a b : ℕ}
    (ht : t ≤ 200000000000*w) (hw : 1 ≤ w) (hd : d+1 ≤ w)
    (ha : a ≤ 2000000000000*w) (hb : b ≤ 2000000000000*w) :
    (2*price (price (192*(2*(d+1)+2)+1) b) (192*(2*t+2)+1)+1)+
    (2*price (price (price (192*(4*d+10)+1) 769) a) (192*(2*t+2)+1)+1) ≤
      2000000000000000*w := by sorry

theorem stage_space (hk : k+1 ≤ n) (h : bits n ≤ L) :
    spaceLayer k L L ≤ 4000000000000*memory n L := by sorry

theorem reflection_gates (hk : k+1 ≤ n) (h : bits n ≤ L) :
    (2*goalCost k (widthLayer k L L)+1)+(2*firstCost k (widthLayer k L L)+1) ≤
      2000000000000000*work n L := by sorry

end FourierSchur.SmallCost

end
end

-- Row Recursion Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2 up to and including the controlled inverse Rect call.
The hypotheses charge two actual parameter changes and the width-w
Fourier primitive. No residual insertion or final cleanup is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model RectShift AppendInsert
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (decoded controlled_wide)
open RowRecursionLength (extension_entry)
open GateBounds (narrow)
variable {M r d h w v Δ : ℕ} {t G H δ ε A C L : ℝ}

def entry (hu : 1 ≤ r+d) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • front (AppendPort.lower r d h x)
    (RectEncoder.output hu (AppendPort.label (restrict r d h x)))

theorem four_errors (hL : 3 ≤ L) (hd : δ ≤ Real.exp (-((A+1)*L)))
    (he : ε ≤ Real.exp (-((A+1)*L))) :
    δ + Real.exp (-(A+1)*L) + (ε + Real.exp (-((A+1)*L))) ≤ Real.exp (-A*L) := by sorry

def frontPrice (M d v : ℕ) (G H g C L : ℝ) (c : ℕ) :=
  (RowRecursionLength.cost M : ℝ) + G + splitPrice M +
    (1 + 22*(H + (RowRecursionBoundary.price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c))))

theorem front_end (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M r Δ h w : ℕ} {L g G H δ ε : ℝ},
    3 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840 + 5*B + (A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    0 ≤ δ → δ ≤ Real.exp (-((A+1)*L)) → 0 ≤ ε → ε ≤ Real.exp (-((A+1)*L)) →
    AppendPort.Change M (r+2*Δ) w (by omega) t G δ →
    AppendPort.Change M (2*Δ) v (by omega) t H ε →
    (narrow Main.data (2*Δ*v) w).has g (Real.exp (-((A+1)*L))/80) →
    Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖)
      (entry (by omega)) (decoded t v) (frontPrice M (2*Δ) v G H g C L c)
      (Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ideal projected output is compared to the full physical state
required by step 7. The discarded part is charged for arbitrary inputs.
The suffix control can be applied to the composed circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler RectShift AppendInsert
open RowRecursion (Step lift_norm lift_distance)
open RowRecursionBoundary (price)
open RowRecursionTail (state bits_inj)
open AppendPort (Change)
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
variable {M r v d h w Δ : ℕ} {g G δ ε t A C L : ℝ}

theorem finish_norm (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖finish (by omega) t v ψ‖ = ‖postGood M w r d h v t ψ‖ := by sorry

theorem finish_le (hd : 0 < d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 1 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖finish (by omega) t v ψ‖ ≤ ‖ψ‖ := by sorry

theorem finish_distance (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ =
      ‖CutLaw.full M w r d h t ψ - postGood M w r d h v t ψ‖ := by sorry

theorem finish_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

theorem weighted {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    {weight : X → ℝ} (a : Move x y g δ) (hδ : 0 ≤ δ) (hy : ∀ i, ‖y i‖ ≤ weight i) :
    Step weight x y g δ := by sorry

theorem child_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    0 ≤ δ+ε → Encoder M (2*Δ+h) v (by omega) g δ →
    Change M (2*Δ+h) v (by omega) t G ε →
    Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start t v) (state (by omega) t)
      (g + price M (cap M (2*Δ+h) v) (2*Δ+h) + G) (δ+ε+Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Tail Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 7. Match the recombined physical words with the
deformed columns, then apply the inverse alphabet change. The same circuit
handles arbitrary superpositions of all widths and allowed lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionTail
open Model NandCompiler RectShift AppendInsert
open AlphabetMask (low mergePair pair_injective Pair)
open CutWidthProjection (Inputs)
open RowRecursion (liftWords Step)
open RowRecursionBoundary (block_column)
open CutLaw (act act_apply)
open RowCut (Words)
variable {M r c d h w : ℕ} {t G δ : ℝ}

theorem column (hs : 1 ≤ r+c) (ht : 0 < t) (q : Inputs M (r+c) w) :
    (∑ i, splitWords M w r c t i q • ket (merged hs i)) =
      AppendPort.column hs t q := by sorry

def output (hs : 1 ≤ r+(d+h)) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • AppendPort.column hs t x

theorem merged_eq (hs : 1 ≤ r+(d+h)) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    liftWords (merged hs) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ)) =
      output hs t ψ := by sorry

theorem unsplit (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t) (w : ℕ) :
    Reach (state (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (output (by omega) t) (2*AppendRoute.fee M) := by sorry

theorem tail_move (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : AppendPort.Change M (r+(d+h)) w (by omega) t G δ) :
    Move (state (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ := by sorry

theorem tail_step (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : AppendPort.Change M (r+(d+h)) w (by omega) t G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (state (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ := by sorry

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Trans Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent rectangular supports. Every valid input for V has a
transposed partner obtained by the permutation sign. The signed tableau
circuit maps the corresponding Fourier states exactly. -/
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift GateBounds
open RectEncoder (Label input output)
open InitLaunch (Domain)
open YoungForm (young)
open FourierCode (code)
open RowHalving (amplitude permutation)
variable {M d v : ℕ} {g δ : ℝ}

def twist (x : Domain M d v) : Domain M v d := by
  let y := SignReduction.pre x.val.val
  have hn : ‖WithLp.toLp 2 y‖ = 1 := by
    obtain ⟨u,_,c,_,he⟩ := SignSort.pre M
    have h := congrArg norm (he x.val.val)
    rw [(run c).norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,
      Coherent.load_norm,Coherent.load_norm,x.val.property] at h
    exact h.symm
  refine ⟨⟨y,hn⟩,?_⟩
  intro p hp
  change qft young (SignReduction.pre x.val.val) p = 0
  rw [SignReduction.identity young (SignReduction.pre x.val.val),SignReduction.twice]
  apply mul_eq_zero_of_right
  exact x.property (SignPostSwap.flip p)
    (by simp only [SignPostSwap.flip,Transpose.height_eq,Transpose.width_eq]; exact hp.symm)

def fourier (x : Domain M d v) :=
  load (code M).output (qft young x.val.val)

def coeff (x : Domain M d v) (q : Label M d v) :=
  qft young x.val.val q.val

theorem fourier_eq (x : Domain M d v) :
    fourier x = ∑ q, coeff x q • ket (input q) := by sorry

theorem fourier_norm (x : Domain M d v) : ‖fourier x‖ = 1 := by sorry

theorem permutation_eq (hd : 2 ≤ d) (x : Domain M d v) :
    permutation hd x = ∑ q, coeff x q • output (by omega : 1 ≤ d) q := by sorry

theorem child (hd : 2 ≤ d)
    (h : Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ) :
    Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ := by sorry

theorem on_fourier (M d v : ℕ) :
    Reach (fourier (M:=M) (d:=d) (v:=v))
      (fun x => fourier (twist x)) (SignPost.cost M) := by sorry

theorem on_images (M d v : ℕ) :
    Reach (fun x : Domain M d v => InitWires.src (twist x).val)
      (fun x => InitWires.src x.val) (SignSort.preCost M) := by sorry

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct charges and admissibility of the two calls at each halving.
The retained-width and terminal-prefix terms are physical wire costs.
No gate assumptions are needed for these bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalving
open InitSchedule (size)
open InitCapacity (factor)
variable {M b J u v r L : ℕ} {A C : ℝ}

theorem prefix_le (hm : 1 ≤ M) (hu : u ≤ M) :
    prefixPrice M u ≤ 6 * M * (Nat.clog 2 (M+1)+1) := by sorry

theorem price_eq (M b J : ℕ) (G H : ℕ → ℝ) :
    price M b G H J = (∑ i ∈ Finset.range J, (G i + H i)) +
      J * (200000 * (M:ℝ) * (b+1)) := by sorry

/-- All non-oracle costs, separated from the extension and both change lists.
The result is linear in M and polynomial in the common scale X. -/
theorem extra (hm : 1 ≤ M) (hu : u ≤ M)
    (hb : M+1 ≤ 2^b) (hj : J ≤ b)
    {L : ℝ} (hw : (b:ℝ)+1 ≤ factor A C * L)
    (G H : ℕ → ℝ) (g : ℝ) :
    charge M b J u A C L G H g ≤
      g + (∑ i ∈ Finset.range J, (G i + H i)) + 3*10^53*M*(factor A C*L)^20 := by sorry

/-- The same D=3s and deformation parameter are valid for both directions
even at the last iteration. The D bound is uniform in the schedule index. -/
theorem parameters (hL : 4 ≤ L) (hr : (L^5)^2 ≤ 4*r)
    (hv : v ≤ 3*r) (hm : M ≤ r*v) (i : ℕ) (hi : i < J)
    (hw : size (r + Encoding.up r (L^5)) J + M ≤ 2^b) :
    let j := size (r + Encoding.up r (L^5)) i
    let D := 3*(2*j)
    let z := HalfParams.shift (L^5) j L
    z ∈ Set.Icc (-1:ℝ) 0 ∧
    Real.exp (-Real.pi*z) = InitDecay.parameter (L^5) j L ∧
    j ≤ D ∧ 2*j ≤ D ∧ v ≤ D ∧ M ≤ D^2 ∧
    (D:ℝ)*|z| ≤ (L:ℝ)^10 ∧ D ≤ 3*2^b := by sorry

/-- The call dimension is at most exponential in L with a constant
independent of the initial letters, M, and the iteration index. -/
theorem dimension {D : ℕ} {L : ℝ} (hd : D ≤ 3 * 2^b) (hw : (b:ℝ)+1 ≤ factor A C*L) :
    (D:ℝ) ≤ Real.exp ((2 * factor A C)*L) := by sorry

end FourierSchur.RowHalving

end
end
