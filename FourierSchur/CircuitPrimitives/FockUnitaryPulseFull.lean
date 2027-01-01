import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.CircuitPrimitives.DyadicFlag

-- Fock Unitary Pulse Full
section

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

theorem evolution_zero (x : Hilbert k l g r) : p.evolution k l 0 x = x :=
  (family k l g r).extension_zero (p.groupH k l) x

theorem evolution_add (s t : ℝ) (x : Hilbert k l g r) :
    p.evolution k l (s+t) x = p.evolution k l s (p.evolution k l t x) :=
  (family k l g r).extension_add (p.groupH k l) s t x

theorem evolution_continuous (x : Hilbert k l g r) : Continuous (fun t => p.evolution k l t x) :=
  (family k l g r).extension_continuous (p.groupH k l) x

theorem evolution_domain (t : ℝ) (x : W k l g r) :
    p.evolution k l t x.val = ((p.groupH k l).U t x).val :=
  (family k l g r).extension_domain (p.groupH k l) t x

theorem evolution_deriv (x : W k l g r) (t : ℝ) :
    HasDerivAt (fun s => p.evolution k l s x.val)
      (p.physicalH k l ((p.groupH k l).U t x)).val t := by
  exact (family k l g r).extension_deriv (p.groupH k l) x t

end Pulse
end FourierSchur.HaarPulse

end
end

-- Query Narrow Session
section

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
            (l.length * Real.exp (-A*L))) := by
  have build (q : Query) (hq : q ∈ l) :
      ∃ zs : Layers J k d w L r A, WellFormed P X D L r A zs ∧
        (Priced P X M D L r t A zs → ∀ v : X → J → Full k d, normalized P v →
        QueryNarrow.domain w q v →
        TwoWay (fun x => pack P (v x)) (fun x => pack P
          (fun j => op k d (family k d (branch h q j).parameter) (v x j)))
          (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)) (Real.exp (-A*L))) := by
    obtain ⟨zs,hn,ha,hv,_,hw'⟩ := narrow_query (X := X) P hA le_rfl hL hk hkM
      (by simpa using hM) hMD hw (by simpa using hD)
      (fun j => (branch h q j).parameter) (scaled hh (hl q hq)) hB hδ ht hG hR
    refine ⟨zs,⟨hn,ha,hv⟩,?_⟩
    rintro ⟨b,f,hb,hf,hi⟩ v hv hw
    exact hw' hb hf hi v hv hw
  choose! ys hy using build
  refine ⟨ys,fun q hq => (hy q hq).1,?_⟩
  intro hp v hv hd
  exact QuerySegmentsFlags.program h (family k d) P hP l
    (domain := fun q x => normalized P x ∧ QueryNarrow.domain w q x)
    (fun _ _ _ => family_unitary k d _)
    (fun q hq v hv' => (hy q hq).2 (hp q hq) v hv'.1 hv'.2)
    v (ready_norm P h (fun q hq j => (scaled hh (hl q hq) j).2.1) hv hd)

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Share Gather
section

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
    From input (fun x => Reg.mk (code (z x))) s :=
  h.map (g:=fun a => Reg.mk (code a)) (t:=0)
    (HasCost.rewire (fun i => i) (fun _ => rfl))

theorem merge {y : X → Bits n} {z : X → Bits t}
    (hy : From input (fun x => Reg.mk (y x)) s) (hz : From input (fun x => Reg.mk (z x)) u) :
    From input (fun x => Reg.mk (join (y x) (z x))) (s+u) := by
  have h := wrap (hy.pair hz)
  simp only [HodgeLift.code_prod] at h
  exact h

theorem gather_tables {G : Type} {l : G → ℕ} (f : ∀ g, X → Bits (l g))
    (P : ℕ → G → Prop) (c : ℕ → ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, ∃ n, ∃ v : X → Bits n, From input (fun x => Reg.mk (v x)) (c i) ∧
      ∀ g, P i g → Copies v (f g)) :
    ∃ n, ∃ v : X → Bits n, From input (fun x => Reg.mk (v x)) (∑ i ∈ S, c i) ∧
      ∀ i ∈ S, ∀ g, P i g → Copies v (f g) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨_,_,wrap (From.self input),fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S hi ih =>
    obtain ⟨m,a,ha,ca⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨n,b,hb,cb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    refine ⟨m+n,fun x => join (a x) (b x),merge ha hb,?_⟩
    intro j hj g hg
    rcases Finset.mem_insert.mp hj with rfl|hk
    · exact (Copies.fst a b).trans (ca g hg)
    · exact (Copies.snd a b).trans (cb j hk g hg)

theorem gather {sizes : Finset ℕ} {tag : X → Bits n} {v : X → SlotBits p} {B : ℕ → ℕ → ℕ}
    (htag : From input (fun x => Reg.mk (tag x)) s)
    (h : ∀ K ∈ buckets M, ∀ j ∈ sizes, ∃ t, ∃ w : X → Bits t,
      From input (fun x => Reg.mk (w x)) (B K j) ∧
      ∀ i, i < 4*M/K → Copies w (fun x => v x ⟨K,j,i⟩)) :
    From input (fun x => Reg.mk (rows p (v x) (tag x) (table M sizes)))
      (s + (∑ j ∈ sizes, ∑ K ∈ buckets M, B K j) + 2) := by
  let f := fun g : InteractionLayerRoute.Slot => fun x => v x g
  let P := fun j (g : InteractionLayerRoute.Slot) => g.K ∈ buckets M ∧ g.j = j ∧ g.index < 4*M/g.K
  have hh (j) (hj : j ∈ sizes) : ∃ t, ∃ w : X → Bits t,
      From input (fun x => Reg.mk (w x)) (∑ K ∈ buckets M, B K j) ∧
      ∀ g, P j g → Copies w (f g) := by
    let Q := fun K (g : InteractionLayerRoute.Slot) => g.K = K ∧ g.j = j ∧ g.index < 4*M/g.K
    have hk (K) (hK : K ∈ buckets M) : ∃ t, ∃ w : X → Bits t,
        From input (fun x => Reg.mk (w x)) (B K j) ∧ ∀ g, Q K g → Copies w (f g) := by
      obtain ⟨t,w,hw,hc⟩ := h K hK j hj
      refine ⟨t,w,hw,?_⟩
      rintro ⟨K',j',i⟩ hq
      change K' = K ∧ j' = j ∧ i < 4*M/K' at hq
      obtain ⟨rfl,rfl,hi⟩ := hq
      exact hc i hi
    obtain ⟨t,w,hw,hc⟩ := gather_tables f Q (fun K => B K j) (buckets M) hk
    exact ⟨t,w,hw,fun g hg => hc g.K hg.1 g ⟨rfl,hg.2⟩⟩
  obtain ⟨t,w,hw,hc⟩ := gather_tables f P (fun j => ∑ K ∈ buckets M, B K j) sizes hh
  refine (merge htag hw).trans (Copies.assemble (Copies.rows_build
    (u:=v) (tag:=tag) (table M sizes) (Copies.fst tag w) ?_))
  intro g hg
  obtain ⟨hK,hj,hi⟩ := table_mem.mp hg
  exact (Copies.snd tag w).trans (hc g.j hj g ⟨hK,rfl,hi⟩)

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Unpack
section

/-! Decode any surjectively coded type from wired registers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerEvolve.Copies
open Model BitCircuit RoutingCircuit
variable {X : Type} {n : ℕ} {A : Type} [Encoding A] {x : X → Bits n} {y : X → A}

theorem decode (h : Copies x (fun a => code (y a))) (hs : Function.Surjective (code (A:=A))) :
    From (fun a => Reg.mk (x a)) y 2 := by
  choose f hf using hs
  let g : Reg (width A) → A := fun u => f u.bits
  have hg : HasCost g 0 :=
    HasCost.rewire (fun i => i) (fun u => (hf u.bits).symm)
  have he : (fun a => g (Reg.mk (code (y a)))) = y := by
    funext a
    exact Encoding.inj (hf _)
  have hr := h.assemble.map hg
  rw [he] at hr
  exact hr

end FourierSchur.InteractionLayerEvolve.Copies

end
end

-- Interaction Layer Evolve Bits
section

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
    univ.map (dictionary I h) = I := I.map_orderEmbOfFin_univ h.symm

omit [Fintype S] in
theorem dictionary_value {r : Item S d} (hl : Level m rs) (hr : r ∈ rs)
    (l : Fin d) (hl' : l ∈ r.1.I) (hc : j = r.1.I.card) (a : Fin j) :
    (dictionary r.1.I hc a).val = (window m l).1 + a.val := by
  have hI := (hl.cells _ hr).2 _ hl'
  let f := fun b : Fin j => offset m l (Fin.cast (hc.trans (congrArg Finset.card hI)) b)
  have hf : f = r.1.I.orderEmbOfFin hc.symm := by
    refine Finset.orderEmbOfFin_unique hc.symm ?_ ?_
    · intro b
      rw [hI,← map_offset]
      exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
    · intro b c h
      exact Nat.add_lt_add_left h _
  change (r.1.I.orderEmbOfFin hc.symm a).val = _
  rw [← hf]
  rfl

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
        (slotChart e z g hj i (item rs a).I hc x).take x) := by
  have ha : assigned e rs m z g a := ⟨hc,i,hi,hk⟩
  have h : ∃ a, assigned e rs m z g a := ⟨a,ha⟩
  have he := assigned_index hz hl hs hr h.choose_spec ha
  have hf := InteractionLayerRoute.unique_owner hz h.choose_spec.2.choose_spec.1 hi
  subst a
  subst i
  rw [cutBits,dif_pos hj,dif_pos h]

omit [Fintype S] in
theorem cutBits_empty (e : Fin (2*M) ≃ S) (o : S → Bool) (hj : 0 < g.j)
    (h : ¬∃ a, assigned e rs m z g a) :
    cutBits p s e o rs m z x g =
      code (((quant p (s false),false,zeros g.K,zeros g.K) : QueryPhysical.Controls p g.K),
        (fun _ : Fin (g.K+g.K) => (⟨0,hj⟩ : Fin g.j))) := by
  rw [cutBits,dif_pos hj,dif_neg h]

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Reach
section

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
    Copies (fun a => code (x a ∘ e)) (fun a => code (word z i e K blank (x a))) := by
  refine Copies.tab _ fun j => ?_
  by_cases h : j ∈ active z i K
  · simp_rw [full_word,dif_pos h]
    exact Copies.get (fun a => x a ∘ e) (InteractionLayerEvolve.address z i ⟨j,h⟩)
  · simp_rw [full_word,dif_neg h]
    exact Copies.const _ _

include hz in
theorem load_slots (encoded : ∀ b, Copies tag (fun a => code (quant p (s a b)))) :
    Copies (fun a => join (tag a) (code (x a ∘ e)))
      (fun a => rows p (fullBits p (s a) z e blank neg (x a)) (tag a) (table M {d})) := by
  let u := fun a => fullBits p (s a) z e blank neg (x a)
  let letters := fun a => code (x a ∘ e)
  refine Copies.rows_build (u:=u) (tag:=tag) (table M {d}) (Copies.fst tag letters) ?_
  rintro ⟨K,d',j⟩ hg
  have hd : d' = d := Finset.mem_singleton.mp (table_mem.mp hg).2.1
  subst d'
  dsimp only [u]
  by_cases h : ∃ i, InteractionLayerRoute.owner z ⟨K,d,j⟩ i
  · obtain ⟨i,hi⟩ := h
    simp_rw [fullBits_hit p _ e blank neg _ hz hi]
    refine Copies.prod ?_ ((Copies.snd tag letters).trans (load_word z e blank x i K))
    exact Copies.prod ((Copies.fst tag letters).trans (encoded (neg i)))
      (Copies.const _ (code (neg i,mask z i K false,mask z i K true)))
  · simp_rw [fullBits,dif_neg h]
    exact Copies.const _ _

include hz in
theorem unload_slots :
    Copies (fun a => rows p (fullBits p (s a) z e blank neg (x a)) (tag a) (table M {d}))
      (fun a => join (tag a) (code (x a ∘ e))) := by
  let u := fun a => fullBits p (s a) z e blank neg (x a)
  refine (Copies.rows_tag u tag (table M {d})).pair (Copies.tab (fun a => x a ∘ e) ?_)
  intro l
  let α := fun _ : Fin (2*M) => d
  let K := box z l
  let j := placeAt z l K
  let i := QueryScan.pair z l
  have hi : InteractionLayerRoute.owner z ⟨K,d,j⟩ i := (get_owner hz α l).1
  have hg : (⟨K,d,j⟩ : Slot) ∈ table M {d} :=
    belongs (α:=α) hz (fun _ => Finset.mem_singleton_self d) l
  have hk : len z i ≤ K := (owner_size hz hi).2.1
  obtain ⟨b,hb⟩ := covered z i hk l (pair_mem z l).symm
  refine (Copies.rows_get u tag hg).trans ?_
  dsimp only [u]
  simp_rw [fullBits_hit p _ e blank neg _ hz hi]
  have h := Copies.get (fun a => word z i e K blank (x a)) b.val
  have key : ∀ a, word z i e K blank (x a) b.val = (x a ∘ e) l := by
    intro a
    rw [full_word,dif_pos b.property]
    exact congrArg (x a ∘ e) hb
  simp_rw [key] at h
  exact (Copies.back (fun a => timeCtrl p (s a) z i K neg)
    (fun a => word z i e K blank (x a))).trans h

variable [Fintype S] [DecidableEq S]

include hz in
theorem frame_reach_clock (v : X → Sector S d)
    (encoded : ∀ b, Copies tag (fun a => code (quant p (s a b)))) :
    Reach (fun a => ∑ i, v a i • ket (join (tag a) (code (i ∘ e))))
      (fun a => fullFrame p (s a) z e blank neg (tag a) (v a))
      (768 + 3 * (n + width (Word (2*M) d) + span p n (table M {d}))) := by
  let Y := Σ _ : X, S → Fin d
  let f := fun a : Y => a.1
  let w := fun a : Y => a.2
  have h := load_slots p (s ∘ f) z e blank neg hz (tag ∘ f) w
    (fun b => (encoded b).restrict f)
  have k := unload_slots p (s ∘ f) z e blank neg hz (tag ∘ f) w
  exact Reach.sum (J:=fun _ : X => S → Fin d) (h.reach k) (fun a i => v a i)

theorem frame_reach (p : ℕ) (s : Bool → ℝ) (z : Input (2*M) w) (e : Fin (2*M) ≃ S)
    (blank : Fin d) (neg : Fin (2*M) → Bool) (hz : ∀ i, len z i ≤ M)
    (tag : X → Bits n) (v : X → Sector S d) :
    Reach (fun a => ∑ i, v a i • ket (join (tag a) (code (i ∘ e))))
      (fun a => fullFrame p s z e blank neg (tag a) (v a))
      (768 + 3 * (n + width (Word (2*M) d) + span p n (table M {d}))) :=
  frame_reach_clock p (fun _ => s) z e blank neg hz tag v (fun _ => Copies.const _ _)

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Fiber
section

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
    split f (∑ i, x i) k = ∑ i, split f (x i) k := by
  rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]

theorem split_weight (f : Model.Layout n K a) (x : Space n) (k : Bits a) (c : ℂ) :
    split f (c • x) k = c • split f x k := by
  rw [map_smul,PiLp.smul_apply]

theorem split_packed (f : Model.Layout n K a) (z k : Bits a) (x : Bits K) :
    split f (ket (pack f z x)) k = indicator k z • ket x := by
  rw [GridFlagAux.split_ket,indicator]
  split <;> simp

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
          (selectWord z i K neg ((full z i e K blank y.val).slice v)).before p s := by
  rw [fullFrame,fixed_expand z i e K blank v,split_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [split_sum,Packet.before,section_state,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : (full z i e K blank y.val).Padded u
  · have he := fullBits_same p s e blank neg y.val hz hi u
    rw [split_weight,hm,hr _ (fullBits p s z e blank neg y.val) tag (fun g _ => he g),
      fullBits_replace p s e blank neg y.val hz hi u hu,split_packed,smul_comm]
    rfl
  · have hzero : (full z i e K blank y.val).slice v u = 0 := by
      rw [InteractionLayerEvolve.Chart.slice_apply,if_neg hu]
    simp only [selectWord,hzero,zero_smul,map_zero,PiLp.zero_apply,smul_zero]

variable {X : Type} (clock : X → Bool → ℝ)

theorem full_step (hs : ∀ x b, |clock x b| ≤ 1)
    (hz : ∀ m, len z m ≤ M) (hi : owner z ⟨K,d,j⟩ i) (hg : (⟨K,d,j⟩ : Slot) ∈ table M {d})
    {v v' : X → Sector S d} (tag : X → Bits n)
    (hw : ∀ x y, (selectWord z i K neg ((full z i e K blank y).slice (v x))).good D)
    (hv : ∀ x y, (full z i e K blank y).slice (v' x) =
      InteractionLayerLayout.act D (timeCtrl p (clock x) z i K neg) (clock x (neg i))
        ((full z i e K blank y).slice (v x))) :
    Step p K d D (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x))
      (fun x => fullFrame p (clock x) z e blank neg (tag x) (v' x)) := by
  obtain ⟨a,f,rest,hm,hr⟩ := lens p n (table_nodup M {d}) hg
  refine ⟨a,f,?_⟩
  intro x k
  rw [full_fiber p (clock x) e blank neg (tag x) f rest hm hr hz hi,full_fiber p (clock x) e blank neg
    (tag x) f rest hm hr hz hi]
  simp only [hv]
  exact Packet.ideal p (clock x) (hs x)
    (fun y : Outside z i e K blank => selectWord z i K neg ((full z i e K blank y.val).slice (v x)))
    (fun y => hw x y.val) (fun y => indicator k (rest (fullBits p (clock x) z e blank neg y.val) (tag x)))

theorem full_empty (D : ℕ) (hg : (⟨K,d,j⟩ : Slot) ∈ table M {d})
    (ho : ¬ ∃ i, owner z ⟨K,d,j⟩ i) (tag : X → Bits n) (v : X → Sector S d) :
    Step p K d D (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x))
      (fun x => fullFrame p (clock x) z e blank neg (tag x) (v x)) := by
  obtain ⟨a,f,rest,hm,_⟩ := lens p n (table_nodup M {d}) hg
  refine ⟨a,f,?_⟩
  intro x k
  let u y := fullBits p (clock x) z e blank neg y
  have he (y : S → Fin d) : u y ⟨K,d,j⟩ = zeros (wiresCount p K d) := by
    rw [show u y = fullBits p (clock x) z e blank neg y from rfl,fullBits,dif_neg ho]
  have ht : split f (fullFrame p (clock x) z e blank neg (tag x) (v x)) k =
      (∑ y, v x y * indicator k (rest (u y) (tag x))) • ket (zeros (wiresCount p K d)) := by
    rw [fullFrame,split_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [split_weight,hm,split_packed,smul_smul]
    exact congrArg (fun bits => (v x y * indicator k (rest (u y) (tag x))) • ket bits) (he y)
  rw [ht]
  exact idle_ideal _ _ _ (Nat.zero_lt_of_lt blank.isLt) _

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lookup
section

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
    search z K N x a = (true,x i) := by
  have hm (l : Fin (2*M)) : ((directory z K N x).1 l).1 = (directory z K N x).2 a ↔
      owner z ⟨K,j,a.val⟩ l :=
    addr_inj.eq_iff.trans (ticket_owner (g:=⟨K,j,a.val⟩) hz hk ha)
  rcases spec (directory z K N x) a with ⟨_,hn⟩|⟨l,hl,he⟩
  · exact (hn i ((hm i).mpr hi)).elim
  rw [unique_owner hz ((hm l).mp hl) hi] at he
  exact he

theorem search_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (x : Letters (2*M) b) (a : Fin N) (ha : a.val < 4*M/K)
    {j : ℕ} (hn : ¬ ∃ i, owner z ⟨K,j,a.val⟩ i) :
    search z K N x a = (false,0) := by
  rcases spec (directory z K N x) a with ⟨h,_⟩|⟨l,hl,_⟩
  · exact h
  exact (hn ⟨l,(ticket_owner (g:=⟨K,j,a.val⟩) hz hk ha).mp (addr_inj hl)⟩).elim

def directoryFee (M w : ℕ) := rankFee (2*M) w + 2

def searchFee (M w N b : ℕ) :=
  directoryFee M w + LabelRankJoin.cost (width (HeaderKey M)) b (2*M) N

abbrev Base (M w b : ℕ) := Input (2*M) w × Letters (2*M) b

theorem directory_from (M w K b N : ℕ) :
    From (fun a : Base M w b => a) (fun a => directory a.1 K N a.2) (directoryFee M w) := by
  let u := fun a : Base M w b => (ticket a.1 K,a.2)
  let ha := From.self (fun a : Base M w b => a)
  have hu : From (fun a => a) u (rankFee (2*M) w) :=
    ((ha.fst.trans ((ticket_from M w K).restrict Prod.fst)).pair ha.snd).weaken (by omega)
  unfold directoryFee
  refine hu.trans (t:=2) ?_
  refine From.pair (s:=0) (t:=2) ?_ (LabelRankBits.const u (fun a : Fin N => addr (true,idx (2*M) a.val)))
  apply From.wires
  intro i
  let h := From.self u
  exact ((h.fst.get i).map (addr_cost _)).pair (h.snd.get i)

theorem search_from (M w K b N : ℕ) :
    From (fun a : Base M w b => a) (fun a => search a.1 K N a.2) (searchFee M w N b) :=
  (directory_from M w K b N).trans ((lookup_cost _ _ _ _).restrict
    (fun a : Base M w b => directory a.1 K N a.2))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Fold
section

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
    chosen e P Q (g::L) = chosen e P Q L := by
  ext i
  simp [chosen,hg]

theorem chosen_some (hg : group e P Q g = some l) (L : List Slot) :
    chosen e P Q (g::L) = insert l (chosen e P Q L) := by
  ext i
  simp [chosen,hg,eq_comm]

def rota (e : Fin (2*M) ≃ Sites M) (P Q : Fin n → Finset (Sites M))
    (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) (L : List Slot) :=
  L.foldl (fun w g => rotStep e P Q g D s w) v

theorem run_last {ι : Type} [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] {p : ι → Rect S (Fin d)}
    (o : S → Bool) (h : Pulse p) (D t : ℝ) {U : Finset ι} {i : ι} (hi : i ∉ U) :
    run o p D t (insert i U) = run o p D t U * QueryPrecision.evolution (H o p i) D t := by
  rw [run,Finset.sum_insert hi,add_comm,QueryPrecision.evolution]
  exact TwistSites.rot_sum (Commute.sum_left _ _ _ fun l hl =>
    separate o h (i:=l) (l:=i) (fun e => hi (e ▸ hl))) _

theorem partial_run (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d)
    {L : List Slot} (hd : L.Nodup) (hj : ∀ g ∈ L, g.j = d) :
    rota e P Q D s v L = run Prod.fst (rects P Q d) D s (chosen e P Q L) v := by
  induction L generalizing v with
  | nil =>
    have h0 : chosen e P Q [] = ∅ := by simp [chosen]
    rw [h0,run_empty]
    rfl
  | cons g L ih =>
    obtain ⟨ng,hl⟩ := List.nodup_cons.mp hd
    change rota e P Q D s (rotStep e P Q g D s v) L = _
    rw [ih _ hl (fun q hq => hj q (List.mem_cons_of_mem _ hq))]
    cases hg : group e P Q g with
    | none => rw [chosen_none hg,rotStep,hg]
    | some l =>
      have hn : l ∉ chosen e P Q L := by
        intro hmem
        obtain ⟨q,hq,heq⟩ := (mem_filter.mp hmem).2
        have hq' := group_unique he hg heq ((hj g List.mem_cons_self).trans
          (hj q (List.mem_cons_of_mem _ hq)).symm)
        exact ng (hq'.symm ▸ hq)
      rw [chosen_some hg,run_last Prod.fst h D s hn,rotStep,hg]
      rfl

theorem rotation_run (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M b)
    (e : Fin (2*M) ≃ Sites M) (blank : Fin d) (D : ℕ) (s : ℝ) (v : Sector (Sites M) d) :
    rota e P Q D s v (table M {d}) =
      QueryPrecision.evolution
        (∑ l, MixedConnection.coupling Prod.fst (P l) (Q l) (univ : Finset (Fin d))) D s v := by
  rw [partial_run h he e D s v (InteractionLayerRoute.table_nodup M {d})
    (fun _ hg => mem_singleton.mp (InteractionLayerRoute.table_mem.mp hg).2.1)]
  apply PiLp.ext
  intro x
  symm
  apply omit_vacant Prod.fst h
  intro i hi s hs
  exact (hi (mem_filter.mpr ⟨mem_univ _,group_all (separated h blank) he e d i s hs⟩)).elim

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Phase
section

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
    rotation (field rs) t (embed e _ u) = embed e _ v := by
  let A := lhs rs
  let B := rhs rs
  let F := parts (d := d) (blocks A B e) (tone A B Prod.fst)
  have hT := QuerySegmentsParents.unique A B e hr.1.pulse.1 hr.1.aligned
  have hp (a : Parent A B) (l r : Fin d) :
      QueryFlow.global e (F a l r) = MixedConnection.block Prod.fst a.val l r :=
    part_action A B e Prod.fst (fun j => (hr.1.solid j).1) (fun j => (hr.1.solid j).2) a l r
  let G := ∑ i, ∑ l ∈ child rs i, F (right A B i) l l
  have hg : field rs = QueryFlow.global e G := by
    simp only [G,map_sum,hp]
    rfl

  have hG : Preserves (sector e rs w) G := by
    intro v hv
    unfold G
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun l _ =>
      preserve (b := tone A B Prod.fst) hT hv (right A B i) l l
  rw [hg]
  simpa only [QueryPrecision.evolution,neg_neg,div_one] using keep e _ G hG 1 (-t) u

theorem split_packet (hr : Cuts rs) (hl : QueryCutLevel.Level m rs)
    (x : Sites M → Fin d) (i : Fin (2*M)) (a : Fin rs.length)
    (hi : QueryKey.Hit e (x ∘ e) i (rs.get a))
    (hK : QueryScan.len (QueryKey.encode e rs m (x ∘ e)) i ≤ K)
    (neg : Bool) (hw : w ≤ D) (l : Fin 3) (t : ℝ)
    (U : Finset (Fin rs.length)) (u : Sector (sector e rs w)) :
    let z := QueryKey.encode e rs m (x ∘ e)
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (cutChart e rs m x i K).slice (run Prod.fst (item rs) D (-t) U
        (rotation (field rs) (-QuerySegments.sample l) (embed e _ u)))⟩ := by
  obtain ⟨v,hv⟩ := phase_stable hr (-QuerySegments.sample l) u
  obtain ⟨_,_,_,hm,hb⟩ := hr.2.2
  rw [hv]
  exact cut_fits hr.1 (QueryKey.of_batch hm hb) hl x i a hi hK neg hw (-t) U v

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Core
section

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
      e+f ≤ 70000000000000*v ∧ g+b ≤ 25*m := by omega

theorem core (hk : k+1 ≤ n) (h : bits n ≤ L) :
    widthLayer k L L ≤ 100000000000*memory n L ∧
      SmallGrowth.cost k L ≤ 70000000000000*work n L ∧
      wires k ≤ 25*memory n L := by
  have hn : 1 ≤ n := by omega
  have hi : k ≤ n := by omega
  have hd : digits k ≤ L := (bits_le hk).trans h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := covered L
  have hm := (basics hn h).2.1
  have hs := (store_bound hn hi h).1
  have hw := op_bound hn hi h
  have hx : (k+1)*columns L ≤ work n L := Nat.mul_le_mul hk h₆
  have hg : registers k ≤ memory n L :=
    (Nat.add_le_add_right hd 1).trans (h₁.trans hm)
  have hj := (pulse_bound hd).trans (h₇.trans hm)
  obtain ⟨a,b⟩ := SmallGrowth.map_bounds k
  have e := label_cost_le hd
  rw [Nat.mul_assoc 4] at e
  have he := core_arith hs hw (h₅.trans hm) hx (SmallGrowth.io_width k).1
    (SmallGrowth.pair_width k).2 (label_space_le hd) a e b hg hj
  exact he

theorem pulse_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    k * budget k L ≤ work n L := by
  have hd : digits k ≤ L := (bits_le hk).trans h
  have hu := (pulse_bound hd).trans (covered L).2.2.2.2.2.2
  exact Nat.mul_le_mul (by omega) hu

theorem digit_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    SmallCycleControl.bits k ^ 2 + SmallCycleControl.bits k ≤ 2 * work n L := by
  have hd : digits k ≤ L := (bits_le hk).trans h
  have h₁ : L+1 ≤ block L := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _
  have h₂ : (L+1)^2 ≤ block L :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have hm := (covered L).2.1.trans (basics (n:=n) (by omega) h).2.2.2.1
  have hc := Nat.pow_le_pow_left (hd.trans (show L ≤ L+1 by omega)) 2
  change digits k ^ 2 + digits k ≤ _
  omega

end FourierSchur.SmallCost

end
end

-- Small Uniform Blank
section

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

theorem not_run (i : Fin n) (b : Bits n) : run [bitNot i] (ket b) = ket (flipAt i b) :=
  bitNot_action _ _

theorem negativeAnd_run (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bits n) :
    run (negativeAnd i j k hij hik hjk) (ket b) =
      ket (Function.update b k (b k ^^ ((!b i) && b j))) := by
  rw [negativeAnd,run_append,run_append,not_run,triple_action,not_run,flip_other hik.symm,
    flip_same,flip_other hij.symm]
  apply congrArg ket
  funext z
  by_cases h : z = i
  · subst z
    rw [flip_same,Function.update_of_ne hik,flip_same,Function.update_of_ne hik,Bool.not_not]
  · rw [flip_other h]
    by_cases g : z = k
    · subst z
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne g,flip_other h,Function.update_of_ne g]

abbrev testWidth (n : ℕ) := (n+1)+(1+(n+1))
def current (n j : ℕ) : Fin (1+(n+1)) := ⟨n+1-j,by omega⟩
def item (n j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
def readAt (n j : ℕ) : Fin (testWidth n) := left _ _ (item n j)
def accAt (n j : ℕ) : Fin (testWidth n) := right _ _ (current n (min j n))
def destAt (n j : ℕ) : Fin (testWidth n) := right _ _ (current n (min j n+1))

theorem acc_ne_dest (n j : ℕ) : accAt n j ≠ destAt n j := by
  apply (right_inj _ _).ne
  intro h
  have hh := congrArg Fin.val h
  simp only [current] at hh
  omega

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
    ∃ y, run (beginTest n) (ket (join x (zeros (1+(n+1))))) = ket y ∧ CorrectFlag x 0 y := by
  refine ⟨_,not_run _ _,?_,?_,?_⟩
  · intro i
    rw [flip_other (separate _ _ _ _),join_left]
  · intro i hi
    have h : i ≠ current n 0 := fun e => by
      subst i
      exact (Nat.lt_irrefl _ hi)
    rw [flip_other ((right_inj _ _).ne h),join_right]
    rfl
  · rw [flip_same,join_right]
    simp [zeros]

theorem advance_flag {j : ℕ} (hj : j < n+1) (x : Bits (n+1)) (y : Bits (testWidth n))
    (h : CorrectFlag x j y) :
    ∃ z, run (testRow n j) (ket y) = ket z ∧ CorrectFlag x (j+1) z := by
  obtain ⟨hi,hz,ha⟩ := h
  have he : min j n = j := min_eq_left (by omega)
  have ht : y (destAt n j) = false := by
    apply hz
    simp only [current]
    omega
  refine ⟨_,negativeAnd_run _ _ _ _ _ _ _,?_,?_,?_⟩
  · intro i
    rw [destAt,Function.update_of_ne (separate _ _ _ _)]
    exact hi _
  · intro i h
    have hn : i ≠ current n (min j n+1) := by
      intro e
      subst i
      simp only [current] at h
      omega
    rw [destAt,Function.update_of_ne ((right_inj _ _).ne hn)]
    exact hz _ (by omega)
  · have hd : right (n+1) (1+(n+1)) (current n (j+1)) = destAt n j := by
      rw [destAt,he]
    have hnot (a : Bool) : (!a) = true ↔ a = false := by cases a <;> simp
    rw [hd,Function.update_self,ht,Bool.false_xor,Bool.and_eq_true,hnot,
      readAt,hi,accAt,he,ha]
    constructor
    · rintro ⟨h,h'⟩ i hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hh|hh
      · exact h' _ hh
      · have e : i = item n j := Fin.ext (hh.trans he.symm)
        exact e.symm ▸ h
    · intro h
      exact ⟨h _ (by unfold item; simp only; omega),fun i hi' => h i (by omega)⟩

theorem testPrefix_flag {j : ℕ} (hj : j ≤ n+1) (x : Bits (n+1)) :
    ∃ y, run (testPrefix n j) (ket (join x (zeros (1+(n+1))))) = ket y ∧ CorrectFlag x j y := by
  induction j with
  | zero => simpa only [testPrefix,List.range_zero,List.flatMap_nil,List.append_nil] using begin_flag x
  | succ j ih =>
    obtain ⟨y,hy,ey⟩ := ih (by omega)
    obtain ⟨z,hz,ez⟩ := advance_flag (by omega : j < n+1) x y ey
    refine ⟨z,?_,ez⟩
    rw [testPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      ← List.append_assoc,run_append,← testPrefix,hy,hz]

theorem blank_flag (n : ℕ) :
    Sets (isWord (fun _ : Unit => zeros (n+1))) (blankTest n) := by
  intro x
  obtain ⟨y,hy,_,_,h⟩ := testPrefix_flag le_rfl x
  refine ⟨y,hy,?_⟩
  have he : wire (n+1) (n+1) = right (n+1) (1+(n+1)) (current n (n+1)) := by
    apply congrArg (right _ _)
    apply Fin.ext
    change 0 = n+1-(n+1)
    omega
  apply Bool.eq_iff_iff.mpr
  rw [he,h,SmallBatch.word_iff]
  constructor
  · intro hu
    exact ⟨(),funext (fun i => (hu i i.isLt).symm)⟩
  · rintro ⟨_,rfl⟩ i _
    rfl

end FourierSchur.SmallUniform

end
end

-- Row Recursion Connect
section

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
      slot (flat (region M d) 1) (fun _ => b) (ket (rawBits hd i)) :=
  assoc_bit (code (clocks i)) (wires hd (contents i)) (code b)

theorem positioned (hd : 1 ≤ d) (hp : region M d ≤ N) (r : ℕ) :
    ∃ s : Circuit (N+1), s.length ≤ 1 ∧
      ∀ b : Bool, ∀ ψ : Words (Upper M r d),
        run s (ReachPad (show flagged M d ≤ N+1 by unfold flagged; unfold region at hp; omega)
          (liftWords (fun i => branchBits hd i b) ψ)) =
        slot (flat N 1) (fun _ => b) (ReachPad hp (liftWords (rawBits hd) ψ)) := by
  obtain ⟨s,hc,he⟩ := route_last hp
  have ht : flagged M d ≤ region M d + 1 := by unfold flagged region; omega
  refine ⟨s,hc,?_⟩
  intro b ψ
  rw [← ReachPad_comp ht (Nat.add_le_add_right hp 1)]
  have hz : ReachPad ht (liftWords (fun i => branchBits hd i b) ψ) =
      slot (flat (region M d) 1) (fun _ => b) (liftWords (rawBits hd) ψ) := by
    simp only [liftWords,map_sum,map_smul,flag_order]
  rw [hz,he]

theorem decode_step (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t)
    (hδ : 0 ≤ δ)
    (hc : Controlled (packed (M:=M) (r:=r) (h:=h) (w:=w) (by omega : 1 ≤ d) t v)
      (decoded t v) G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖)
      (ideal (by omega) t v) (decoded t v) (1+G) δ := by
  obtain ⟨N,hp,hy,c,hc,_,he⟩ := hc
  obtain ⟨s,hc',hs'⟩ := positioned (by omega : 1 ≤ d) hp r
  have hn : flagged M d ≤ N+1 := by
    have h' : region M d ≤ N := hp
    unfold flagged
    unfold region at h'
    omega
  refine ⟨N+1,?_⟩
  refine ⟨hn,hy.trans (Nat.le_add_right N 1),s++c,?_,?_⟩
  · rw [append_cost,Nat.cast_add]
    exact add_le_add (by exact_mod_cast hc') hc
  intro ψ
  have hq := (he (fun _ : Unit => ψ) (fun _ => 1) 0).1
  simp only [Fintype.sum_unique,one_smul] at hq
  rw [run_append,ideal,hs',← ReachPad_comp hy (Nat.le_add_right N 1),← empty_last]
  have ht' (x : Space N) : slot (flat N 1) (fun _ => false) x = branches x 0 :=
    by rw [branches,map_zero,add_zero]
  rw [ht']
  exact hq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hs ht v ψ) hδ)

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Tail
section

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
    ∑ j, encoder M r c t j i.val • ket (bits hc j) = output hc t i := by
  rcases i with ⟨⟨k,z,p⟩,hp⟩
  unfold encoder HeckeFactor.residual
  rw [block_column,block_column,Fintype.sum_prod_type]
  simp only [output,column,front,map_sum,map_smul]
  have hk := @front_ket
  unfold front at hk
  simp only [hk]
  rfl

def finish (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (bits hc) (act (encoder M r (d+h) t) (postGood M w r d h v t ψ))

theorem finish_eq (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    finish hc t v ψ = encoded hc t v ψ := by
  simp only [finish,liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => postWidth i ≤ v)]
  have hz (i : Outputs M r (d+h)) (hi : ¬postWidth i ≤ v) : postGood M w r d h v t ψ i = 0 := by
    rw [postGood,project_at,if_neg hi]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Outputs M r (d+h) // ¬postWidth i ≤ v})),
    add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← live_column,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (encoder M r (d+h) t j i.val),mul_smul]
  · intro i _
    simp only [hz _ i.property,mul_zero,zero_smul,Finset.sum_const_zero]

theorem projected (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    Move (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (finish hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) := by
  rw [show finish (M:=M) (r:=r) (w:=w) hc t v = _ from funext (finish_eq hc t v)]
  exact superpose hc hδ he ht

theorem controlled (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder M (d+h) v hc g δ) (ht : Change M (d+h) v hc t G ε) :
    RowRecursionBoundary.Controlled
      (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v) (finish hc t v)
      (22*(g + price M (cap M (d+h) v) (d+h) + G)) (δ+ε) :=
  RowRecursionBoundary.controlled (projected hc hδ he ht)

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Tail Split
section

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
    code (plain hc i) = merged (by omega) i := by
  rw [plain,HodgeLift.code_prod,source_code,source_code]
  rfl

theorem paired_code (hc : 2 ≤ c) (i : Slots M r c) :
    code (paired hc i) = bits (by omega) i := by
  simp only [paired,bits,RectOne.variableWord,dif_pos hc,
    RowRecursionSplit.target,HodgeLift.code_prod,SchurFront.variableWord]
  rfl

variable (hc : 2 ≤ c) (hs : r+c ≤ 2*M)
include hc hs in
theorem forward_pair :
    From (plain (M:=M) (r:=r) hc) (paired hc) (forwardPrice M + forwardPrice M) := by
  have s := From.self (plain (M:=M) (r:=r) hc)
  have a := s.fst.trans ((forward hc hs).restrict left)
  have b := s.snd.trans ((forward hc hs).restrict right)
  let mid := fun i : Slots M r c =>
    (RowRecursionSplit.target hc (left i),RowRecursionSplit.target hc (right i))
  have p : From (plain (M:=M) (r:=r) hc) mid (forwardPrice M + forwardPrice M) := by
    simpa only [Nat.zero_add] using! a.pair b
  have t := From.self mid
  have q := t.fst.fst.fst.pair (t.fst.fst.snd.pair t.snd.fst.snd)
  have u : From mid (paired hc) 0 := q.pair (t.fst.snd.pair t.snd.snd)
  exact p.trans u

include hc hs in
theorem backward_pair :
    From (paired (M:=M) (r:=r) hc) (plain hc) (inversePrice M + inversePrice M) := by
  have s := From.self (paired (M:=M) (r:=r) hc)
  have u := (s.fst.fst.pair s.fst.snd.fst).pair s.snd.fst
  have v := (s.fst.fst.pair s.fst.snd.snd).pair s.snd.snd
  have f := u.trans ((backward hc hs).restrict left)
  have g := v.trans ((backward hc hs).restrict right)
  simpa only [Nat.zero_add] using! f.pair g

include hc hs in
theorem merge_pair :
    Reach (fun i : Slots M r c => ket (bits (by omega) i))
      (fun i => ket (merged (by omega) i)) (2 * fee M) := by
  have p := Reach.of_from (forward_pair hc hs) (backward_pair hc hs)
  simp only [plain_code,paired_code] at p
  refine p.symm.mono ?_
  have h := bill (by omega) hs
  simp only [TagReg,Bus,Reg,Tableaux.Word,width_product,width_function,Fintype.card_fin]
  change 192 * _ + 3 * (((Nat.clog 2 (M+1) + M*Nat.clog 2 (r+c)) +
      (Nat.clog 2 (M+1) + M*Nat.clog 2 (r+c))) +
    ((Nat.clog 2 (M+1) + (M*size M + M*size M)) +
    ((Nat.clog 2 (M+1) + M*Nat.clog 2 c) + (Nat.clog 2 (M+1) + M*Nat.clog 2 c)))) ≤ _
  omega

include hc hs in
theorem merge_superposition :
    Reach (liftWords (bits (M:=M) (r:=r) (c:=c) (by omega)))
      (liftWords (merged (by omega))) (2 * fee M) := by
  obtain ⟨N,hx,hy,hw,hw',g,hg,he⟩ := merge_pair hc hs
  refine ⟨N,hx,hy,hw,hw',g,hg,?_⟩
  intro ψ
  simp only [liftWords,map_sum,map_smul,he]

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Trans
section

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

theorem swap_twice (q : Label M d v) : swap (swap q) = q :=
  Subtype.ext (SignPostSwap.flip_twice M q.val)

def sign (q : Label M d v) := SignPost.coeff q.val

theorem sign_swap (q : Label M d v) : sign (swap q) = sign q :=
  SignPost.coeff_flip q.val

theorem sign_mul (q : Label M d v) : sign q * sign q = 1 := by
  rw [← sq,sign,SignPost.coeff,← Complex.ofReal_pow,mul_pow,
    Transpose.sigma_sq,Transpose.sigma_sq,one_mul,Complex.ofReal_one]

theorem unsigned (M d v : ℕ) :
    Reach (fun q : Label M d v => ket (input q))
      (fun q => ket (input (swap q))) (4*(code M).wires) := by
  obtain ⟨c,hc,he⟩ := SignPostSwap.swap (n:=M) le_rfl
  refine ⟨_,Nat.le_add_right _ _,Nat.le_add_right _ _,?_,?_,c,hc,?_⟩
  · unfold RectRegisters.W; omega
  · unfold RectRegisters.W; omega
  intro q
  rw [ReachPad_add]
  exact he q.val

theorem signed (M d v : ℕ) :
    Reach (fun q : Label M d v => ket (input q))
      (fun q => sign q • ket (input (swap q))) (SignPost.cost M) := by
  obtain ⟨c,hc,he⟩ := SignPost.basis M _ le_rfl
  refine ⟨_,Nat.le_add_right _ _,Nat.le_add_right _ _,le_rfl,le_rfl,c,hc,?_⟩
  intro q
  rw [ReachPad_add,map_smul,← sign_swap q]
  exact he q.val

theorem phase (M : ℕ) :
    Reach (fun x : Images M → ℂ => load (code M).input x)
      (fun x => load (code M).input (SignReduction.pre x)) (SignSort.preCost M) := by
  obtain ⟨c,hc,he⟩ := SignSort.pre_with_room M _ le_rfl
  refine ⟨_,Nat.le_add_right _ _,Nat.le_add_right _ _,le_rfl,le_rfl,c,hc,?_⟩
  intro x
  rw [ReachPad_add]
  exact he x

theorem charge (M : ℕ) :
    SignPost.cost M + SignSort.preCost M ≤
      200000000 * (M+1) * (Nat.clog 2 (M+1)+1)^3 := by
  refine (Nat.add_le_add_right (SignPost.cost_le M) _).trans ?_
  unfold SignSort.preCost
  exact le_of_eq (by ring)

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Assembly
section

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
      (permutation hu) (g + prefixPrice M u) δ := by
  subst u
  obtain ⟨N,hn,hm,c,hc,he⟩ := readout hu (by omega) ext
  exact cast_alphabet (hd':=(by omega : 2 ≤ r+(d+h)))
    (hr':=(by omega : r+d ≤ r+(d+h))) (Nat.add_assoc r d h)
    ⟨N,hn,hm,c,hc,fun x => (he x).1⟩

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
        (charge M b J u A C L G H g) (Real.exp (-A*L)) := by
  intro Δ a q
  have hL : 1 ≤ L := by unfold factor at hl; linarith
  have h' : A+1+C+2 ≤ L := by unfold factor at hl; linarith
  have hΔ : 8*Δ ≤ u := (Encoding.boundary (v:=v) hb hbu hm).1
  have hcut : u = (u-2*Δ) + 2*Δ := by omega
  obtain ⟨J,b,hj,hf,hb',hw,hm',hd,start⟩ :=
    HalfPhysical.launch (hu.trans hm) (by omega : 0 < u) hm (by omega : 0 < B)
      hL ha hc hM v
  refine ⟨J,b,hj,hf,hb',hw,hm',hcut,?_⟩
  intro G H g calls ext
  have hloop := halving_loop (hu.trans hm) (by unfold a; omega : 2 ≤ a) (by omega)
    (le_refl a : u + Encoding.up u B ≤ a) hm' (by linarith : 0 ≤ A+1) hc h' hM G H calls
  have endStep := terminal hu hcut ext
  have hj' : (J:ℝ) ≤ factor A C * L :=
    le_trans (by exact_mod_cast hb' : (J:ℝ) ≤ b) (by linarith)
  exact ((((start.trans hloop).trans endStep).mono le_rfl (HalfParams.total ha hc hl hj'))).both

end FourierSchur.RowHalving

end
end

-- Query Narrow Theorem
section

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
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hc⟩ := QuerySegmentsTargets.realize_program
    (J := J) (X := X) (k := k) (d := d) (n := n) (A := A+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L hL hl M D G R t δ lib hk hkM hM hMD hw hD h hh hb hδ ht hG hR
  have h4 := (QueryPulseThreshold.base hL).1
  obtain ⟨l,hlp,hi,hn,hacc⟩ := hc L (by omega)
  have hn' : l.length ≤ L^3 := by
    have h₁ := hn.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at h₁
    exact_mod_cast h₁
  obtain ⟨ys,hy,hr⟩ := QuerySegmentsSession.narrow_run (X := X) P
    (by linarith : 0 ≤ A+4) hL hk hkM hM hMD hw hD h hh hb hδ ht hG hR hP l hi
  refine ⟨l,ys,hn',hi,hy,?_⟩
  intro hp x hx hd
  have hv : normalized P (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  have hready : Ready h (family k d) (QueryNarrow.domain w) l (fun i => data (fun _ => 0) (x i)) := by
    obtain ⟨u,p,rfl⟩ := hlp
    exact QueryNarrow.all_queries h (fun j => ⟨(hh j).1,(hh j).2.1⟩) u p x hd
  have h₁ := QuerySegmentsBank.two_way (hr hp _ hv hready)
  have h₂ := hacc ((Nat.cast_le.mpr hkM).trans hM) ((Nat.cast_le.mpr hb.scale).trans hD)
    h (fun j => ⟨(hh j).1,(hh j).2.1⟩) P x hx
  refine both ((h₁.trans h₂).mono ?_ ?_)
  · rw [add_zero]
    refine (Nat.mul_le_mul_right _ hn').trans ?_
    rw [show pulseDegree (A+4+6) 1 r + 4*t + 21 = (pulseDegree (A+4+6) 1 r + 4*t + 18)+3
      by omega,pow_add]
    exact le_of_eq (by ring)
  · have hu := QueryPulse.call_tolerance hn' (A+1)
    rw [show A+1+((3:ℕ):ℝ) = A+4 by norm_num; ring] at hu
    linarith [QueryPulse.three_errors h4 A, Real.exp_pos (-(A+1)*(L:ℝ))]

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Evolve Digits
section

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

theorem decode_addr (r : Raw n d) : decodeKey n d (RectMark.addr r) = r :=
  (RectMark.addr_inj (B:=Raw n d)).extend_apply _ _ _

theorem decode_idle (d : ℕ) (i : Fin n) :
    decodeKey n d (idle d i) = ((false,i.castSucc),0,0) := decode_addr _

omit [Fintype S] in
theorem decode_hit {r : Item S d} (hl : Level m rs) (hr : r ∈ rs) (l : Fin d)
    (h : l ∈ r.1.I) (e : Fin n ≃ S) :
    decodeKey n d (key e m r) = ((true,index e r.1.sites),payload d (window m l)) := by
  rw [key,decode_addr,cell_eq hl hr h]

def signAt (o : S → Bool) (rs : Layer S d) (s : S) :=
  if h : ∃ a, s ∈ (item rs a).sites then signBit o rs h.choose else false

omit [Fintype S] in
theorem signAt_eq (hr : Regular o rs) {s : S} (ha : s ∈ (item rs a).sites) :
    signAt o rs s = signBit o rs a := by
  have h : ∃ b, s ∈ (item rs b).sites := ⟨a,ha⟩
  rw [signAt,dif_pos h]
  rcases hr.aligned h.choose a with hn|⟨hA,hB⟩
  · exact (disjoint_left.mp hn h.choose_spec ha).elim
  have hL : QuerySegmentsParents.left (QuerySegmentsTemplate.lhs rs) (QuerySegmentsTemplate.rhs rs)
      h.choose = QuerySegmentsParents.left _ _ a := Subtype.ext hA
  have hR : QuerySegmentsParents.right (QuerySegmentsTemplate.lhs rs) (QuerySegmentsTemplate.rhs rs)
      h.choose = QuerySegmentsParents.right _ _ a := Subtype.ext hB
  rw [signBit,signBit,hL,hR]

variable (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
  (hk : (z i).1 = key e m (rs.get a))

include hx in
theorem decode_site (i : Fin (2*M)) :
    RectMark.addr (decodeKey (2*M) d (z i).1) = (z i).1 := by
  rw [← show encode e rs m (x ∘ e) = z from hx]
  simp only [encode,decode_addr]

include hl hs hx in
theorem decoded_idle (i : Fin (2*M)) :
    (decodeKey (2*M) d (z i).1).1.1 = false ↔ (z i).1 = idle d i := by
  constructor
  · intro h
    by_cases h' : ∃ r ∈ rs, Hit e (x ∘ e) i r
    · obtain ⟨r,hr,hh⟩ := h'
      have he := encode_live e _ i hl hs hr hh
      rw [show encode e rs m (x ∘ e) = z from hx] at he
      rw [he,key,decode_addr] at h
      contradiction
    · rw [← show encode e rs m (x ∘ e) = z from hx]
      exact encode_idle e _ i hl h'
  · intro h
    rw [h,decode_idle]

include hl hs hx hk
theorem signAt_key (hr : Regular o rs) :
    signAt o rs (e i) = signBit o rs a :=
  signAt_eq hr (fiber_hit hl hs (List.get_mem _ _) hk hx rfl).1

theorem decode_owner :
    let r := decodeKey (2*M) d (z i).1
    r.1.1 = true ∧ r.2.1.toNat = (window m (x (e i))).1 ∧
      r.2.2.toNat = (window m (x (e i))).2 ∧ r.2.2.toNat - r.2.1.toNat = (item rs a).I.card := by
  have h := (fiber_hit hl hs (List.get_mem _ _) hk hx rfl).2
  have hi := (hl.cells _ (List.get_mem rs a)).2 _ h
  intro r
  have he : r = ((true,index e (item rs a).sites),payload d (window m (x (e i)))) := by
    dsimp only [r]
    rw [hk]
    exact decode_hit hl (List.get_mem _ _) _ h e
  have hw := unpayload m (x (e i))
  have h₁ : r.2.1.toNat = (window m (x (e i))).1 := by rw [he]; exact congrArg Prod.fst hw
  have h₂ : r.2.2.toNat = (window m (x (e i))).2 := by rw [he]; exact congrArg Prod.snd hw
  refine ⟨by rw [he],h₁,h₂,?_⟩
  rw [h₁,h₂,item,hi]
  exact (interval_card m (x (e i))).symm

theorem slot_digit (hj : 0 < g.j) (hc : g.j = (item rs a).I.card)
    (u : ↥(active z i g.K)) :
    ((slotChart e z g hj i (item rs a).I hc x).take x u.val).val =
      (x (e (address z i u))).val - (decodeKey (2*M) d (z i).1).2.1.toNat := by
  have h := (fiber_hit hl hs (List.get_mem _ _) hk hx rfl).2
  let c := slotChart e z g hj i (item rs a).I hc x
  have hR : c.Ready x := fiber_ready ⟨0,hj⟩ hl hs (List.get_mem _ _) hk
    (dictionary_map _ hc) x hx x g.K
  obtain ⟨b,hb⟩ := hR u
  have hd := dictionary_value hl (List.get_mem rs a) (x (e i)) h hc b
  have he : dictionary (item rs a).I hc b = x (e (address z i u)) := hb
  change (c.take x u.val).val = _
  rw [c.take_at x u b hb.symm,← he,(decode_owner hl hs hx hk).2.1]
  exact (Nat.add_sub_cancel_left _ _).symm.trans
    (congrArg (fun k => k - (window m (x (e i))).1) hd.symm)

omit hk in
theorem assigned_iff (hz : ∀ i, len z i ≤ M) (hi : InteractionLayerRoute.owner z g i) :
    (∃ a, assigned e rs m z g a) ↔
      (decodeKey (2*M) d (z i).1).1.1 = true ∧
        (decodeKey (2*M) d (z i).1).2.2.toNat -
        (decodeKey (2*M) d (z i).1).2.1.toNat = g.j := by
  constructor
  · rintro ⟨a,hc,l,hl',hk⟩
    obtain rfl := InteractionLayerRoute.unique_owner hz hi hl'
    have h := decode_owner hl hs hx hk
    exact ⟨h.1,h.2.2.2.trans hc.symm⟩
  · rintro ⟨hflag,hc⟩
    by_cases h : ∃ r ∈ rs, Hit e (x ∘ e) i r
    · obtain ⟨r,hr,hh⟩ := h
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hr
      have hk := encode_live e _ i hl hs hr hh
      rw [show encode e rs m (x ∘ e) = z from hx] at hk
      exact ⟨a,hc.symm.trans (decode_owner hl hs hx hk).2.2.2,i,hi,hk⟩
    · have hi' := encode_idle e _ i hl h
      rw [show encode e rs m (x ∘ e) = z from hx] at hi'
      rw [hi',decode_idle] at hflag
      contradiction

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Same
section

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
    (slotChart e z g hj i I hc x).restore w (e l) = x (e l) := by
  refine (slotChart e z g hj i I hc x).away w ?_
  rintro ⟨u,hu⟩
  have he : address z i (K:=g.K) u = l := e.injective hu
  exact h (he ▸ (address_spec z i (K:=g.K) u).1)

omit [Fintype S] in
theorem tag_unchanged (hj : 0 < g.j) (hk : (z i).1 = key e m (rs.get a))
    (hc : g.j = (item rs a).I.card) (w : Word (g.K+g.K) g.j) (t : Model.Bits n) :
    cutTag e z ((slotChart e z g hj i (item rs a).I hc x).restore w) t = cutTag e z x t := by
  have he : idleLetter e z ((slotChart e z g hj i (item rs a).I hc x).restore w) =
      idleLetter e z x := by
    funext l
    rw [idleLetter,idleLetter]
    split
    · rename_i h
      rw [slot_away x hj hc w (fun hv => idle_ne e m _ _ (h.symm.trans (hv.trans hk)))]
    · rfl
  rw [cutTag,cutTag,he]

omit [Fintype S] [DecidableEq S] in
theorem word_unchanged (hj : 0 < g.j) {I : Finset (Fin d)} (hc : g.j = I.card)
    (w : Word (g.K+g.K) g.j) (h : (z l).1 ≠ (z i).1)
    (hq : 0 < q.j) {J : Finset (Fin d)} (hc' : q.j = J.card) :
    let y := (slotChart e z g hj i I hc x).restore w
    (slotChart e z q hq l J hc' y).take y = (slotChart e z q hq l J hc' x).take x := by
  intro y
  funext u
  by_cases hu : u ∈ active z l q.K
  · let b : ↥(active z l q.K) := ⟨u,hu⟩
    have hn := (address_spec z l (K:=q.K) b).1
    have he : y (e (address z l b)) = x (e (address z l b)) :=
      slot_away x hj hc w (fun hv => h (hn.symm.trans hv))
    change y ((slotChart e z q hq l J hc' y).axis ⟨u,hu⟩) =
      x ((slotChart e z q hq l J hc' y).axis ⟨u,hu⟩) at he
    have hy : u ∈ (slotChart e z q hq l J hc' y).active := hu
    have hx : u ∈ (slotChart e z q hq l J hc' x).active := hu
    rw [Chart.take,Chart.take,dif_pos hy,dif_pos hx,he]
    rfl
  · exact ((slotChart e z q hq l J hc' y).take_pad _ _ hu).trans
      ((slotChart e z q hq l J hc' x).take_pad _ _ hu).symm

include hz hl hs hr
theorem cut_replaced (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
    (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)
    (w : Word (g.K+g.K) g.j) (hw : (slotChart e z g hj i (item rs a).I hc x).Padded w) :
    cutBits p s e o rs m z ((slotChart e z g hj i (item rs a).I hc x).restore w) g =
      code (control z i g.K (quant p (s (signBit o rs a))) (signBit o rs a),w) := by
  rw [cutBits_hit _ _ _ hz hl hs hr hj hi hk hc]
  exact congrArg (fun y => code (control z i g.K (quant p (s (signBit o rs a))) (signBit o rs a),y))
    ((slotChart e z g hj i (item rs a).I hc x).take_restore x hw)

theorem cut_unchanged (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
    (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)
    (w : Word (g.K+g.K) g.j) (hq : 0 < q.j) (hne : q ≠ g) :
    cutBits p s e o rs m z ((slotChart e z g hj i (item rs a).I hc x).restore w) q =
      cutBits p s e o rs m z x q := by
  by_cases h : ∃ b, assigned e rs m z q b
  · obtain ⟨b,hc',l,hl',hk'⟩ := h
    have hn : (z l).1 ≠ (z i).1 := by
      intro he
      have hEq := key_injective e hl hs (List.get_mem rs b) (List.get_mem rs a)
        (hk'.symm.trans (he.trans hk))
      have hj' : q.j = (item rs a).I.card := hc'.trans (congrArg (fun r => r.1.I.card) hEq)
      exact hne (assigned_slot hz (a:=a) (e:=e) (m:=m) (rs:=rs) (g:=q) (q:=g) ⟨hj',l,hl',he.trans hk⟩ ⟨hc,i,hi,hk⟩)
    rw [cutBits_hit _ _ _ hz hl hs hr hq hl' hk' hc',
      cutBits_hit _ _ _ hz hl hs hr hq hl' hk' hc',
      word_unchanged x hj hc w hn hq hc']
  · rw [cutBits_empty _ _ _ _ _ hq h,cutBits_empty _ _ _ _ _ hq h]

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Lane
section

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
    heads z K N a = (true,addr (row (marks z) i)) := by
  have he : row (marks z) i = idx (2*M) i.val := by
    apply Fin.ext
    rw [row_val,hi.1,idx_val _ (by omega)]
  rw [heads,search_hit hz hk _ _ ha hi,he]
  rfl

theorem readRows_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) {j : ℕ} {i : Fin (2*M)} (hi : owner z ⟨K,j,a.val⟩ i)
    (p : Fin K) (c : Bool) (x : Letters (2*M) b) :
    readRows z K N c x (finProdFinEquiv (a,p)) = entry z x i c p.val := by
  let r := roster (marks z) (heads z K N) K c x
  have hp : p.val ≤ 2*(2*M) := by have := (bucket_spec hk).1; omega
  have hm (k : Fin (2*M)) : (r.1 k).1 = r.2 (finProdFinEquiv (a,p)) ↔
      (z k).1 = (z i).1 ∧ QueryScan.pos z k = p.val ∧ (z k).2 = c := by
    simp only [r,roster,Equiv.symm_apply_apply,heads_hit hz hk _ ha hi,sourceTag,pick,
      addr_inj.eq_iff,Prod.mk.injEq,true_and,row_iff]
    rw [show pos (marks z) k = idx (2*M) p.val ↔ QueryScan.pos z k = p.val from
      (by rw [Fin.ext_iff,pos_val,idx_val _ hp])]
    rfl
  change lookup r _ = _
  rcases spec r (finProdFinEquiv (a,p)) with ⟨he,hn⟩|⟨k,hk',he⟩
  · have h : ¬ p.val < QueryScan.freq z i c := by
      intro hp'
      obtain ⟨h₁,h₂,h₃⟩ := nth_spec z i c p.val hp'
      exact hn _ ((hm _).mpr ⟨h₁,h₃,h₂⟩)
    rw [he,QueryCapacityPack.entry,dif_neg h]
  obtain ⟨h₁,h₂,h₃⟩ := (hm k).mp hk'
  have hf := (mem_strand z i k c).mpr ⟨h₁,h₃⟩
  have hu : p.val < QueryScan.freq z i c := by
    rw [← h₂,← strand_rank z hf]
    exact rank_bound hf
  obtain ⟨h₄,h₅,h₆⟩ := nth_spec z i c p.val hu
  have hv := (mem_strand z i _ c).mpr ⟨h₄,h₅⟩
  have hq : k = nth z i c p.val hu :=
    rank_inj hf hv (by rw [strand_rank z hf,strand_rank z hv,h₂,h₆])
  rw [he,QueryCapacityPack.entry,dif_pos hu,hq]
  rfl

theorem readRows_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) {j : ℕ} (hn : ¬ ∃ i, owner z ⟨K,j,a.val⟩ i)
    (p : Fin K) (c : Bool) (x : Letters (2*M) b) :
    readRows z K N c x (finProdFinEquiv (a,p)) = (false,0) := by
  let r := roster (marks z) (heads z K N) K c x
  rcases spec r (finProdFinEquiv (a,p)) with ⟨he,_⟩|⟨k,hk',_⟩
  · exact he
  have he : heads z K N a = (false,0) := search_miss hz hk _ _ ha hn
  simp only [r,roster,Equiv.symm_apply_apply,he,sourceTag,pick,addr_inj.eq_iff,
    Prod.mk.injEq,Bool.true_eq_false,false_and] at hk'

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Turn
section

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
      (fun x => rotating p (t x) e P Q blank (tag x) (rotStep e P Q g D (t x) (v x))) := by
  rcases g with ⟨K,j,l⟩
  have hj : j = d := Finset.mem_singleton.mp (table_mem.mp hg).2.1
  subst j
  let z := rotationKey e P Q
  let v x := run Prod.fst (rects P Q d) D (t x) U (QueryFlow.embed e _ (u x))
  let g : Slot := ⟨K,d,l⟩
  by_cases ho : ∃ i, owner z g i
  · obtain ⟨i,hi⟩ := ho
    have hk : QueryScan.len z i ≤ K := (owner_size (rotation_bound e he) hi).2.1
    refine full_step p e blank (fun _ => false) (fun x _ => t x) (fun x _ => ht x) (rotation_bound e he)
      hi hg (v:=v) (v':=fun x => rotStep e P Q g D (t x) (v x)) tag ?_ ?_
    · intro x y
      by_cases hl : ∃ a, e i ∈ P a ∪ Q a
      · obtain ⟨a,ha⟩ := hl
        exact turn_fits h he ha hk blank y hw (t x) U (u x)
      exact idle_good hD (freq_idle (idle_arms hl y)) _
    · intro x y
      by_cases hl : ∃ a, e i ∈ P a ∪ Q a
      · obtain ⟨a,ha⟩ := hl
        rw [rotStep_hit (separated h blank) he hi ha]
        exact rotation_pulse h he ha hk blank y (ElementaryFixed.quant p (t x)) D (t x) (v x)
      rw [rotStep_idle he hi hl]
      exact (idle_act (D:=D) (freq_idle (idle_arms hl y)).2 (ElementaryFixed.quant p (t x))
        (t x) ((full z i e K blank y).slice (v x))).symm
  · have hz : ∀ x, rotStep e P Q g D (t x) (v x) = v x := fun x => rotStep_empty ho _ _ _
    change Step p K d D (fun x => rotating p (t x) e P Q blank (tag x) (v x))
      (fun x => rotating p (t x) e P Q blank (tag x) (rotStep e P Q g D (t x) (v x)))
    simp only [hz]
    exact full_empty p e blank (fun _ => false) (fun x _ => t x) D hg ho tag v

theorem sweep {p : ℕ} (l : List Slot) (v : List Slot → X → Space n)
    (h : ∀ a g r, a ++ g :: r = l → Step p g.K g.j D (v a) (v (a++[g]))) :
    Schedule p D (l.map Slot.key) (v []) (v l) := by
  suffices ∀ a r, a ++ r = l → Schedule p D (r.map Slot.key) (v a) (v l) from this [] l rfl
  intro a r
  induction r generalizing a with
  | nil =>
    intro ha
    rw [List.append_nil] at ha
    subst a
    rfl
  | cons g r ih =>
    intro ha
    exact ⟨_,h a g r ha,ih (a++[g]) (by simpa using ha)⟩

def total (P Q : Fin q → Finset (Sites M)) (d D : ℕ) (t : ℝ) :=
  QueryPrecision.evolution
    (∑ l, MixedConnection.coupling Prod.fst (P l) (Q l) (Finset.univ : Finset (Fin d))) D t

theorem turn_schedule (ht : ∀ x, |t x| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (tag : X → Bits n)
    (u : X → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    Schedule p D (requests M {d})
      (fun x => rotating p (t x) e P Q blank (tag x) (QueryFlow.embed e _ (u x)))
      (fun x => rotating p (t x) e P Q blank (tag x) (total P Q d D (t x) (QueryFlow.embed e _ (u x)))) := by
  let v (x : X) := QueryFlow.embed e _ (u x)
  let out (l : List Slot) (x : X) :=
    rotating p (t x) e P Q blank (tag x) (rota e P Q D (t x) (v x) l)
  have hend : out (table M {d}) =
      (fun x => rotating p (t x) e P Q blank (tag x) (total P Q d D (t x) (QueryFlow.embed e _ (u x)))) := by
    funext x
    exact congrArg (rotating p (t x) e P Q blank (tag x)) (rotation_run h he e blank D (t x) (v x))
  rw [← hend,← table_map]
  refine sweep (table M {d}) out ?_
  intro a g r ha
  have hg : g ∈ table M {d} := ha ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hn : a.Nodup := (List.nodup_append.mp (ha.symm ▸ table_nodup M {d})).1
  have hj (k : Slot) (hk : k ∈ a) : k.j = d :=
    Finset.mem_singleton.mp (table_mem.mp (show k ∈ table M {d} by
      rw [← ha]
      exact List.mem_append.mpr (Or.inl hk))).2.1
  have hp (x : X) : rota e P Q D (t x) (v x) (a++[g]) =
      rotStep e P Q g D (t x) (rota e P Q D (t x) (v x) a) := by
    rw [rota,List.foldl_append]
    rfl
  have hpartial (x : X) := partial_run h he e D (t x) (v x) hn hj
  simp only [out,hp,hpartial]
  exact turn_step e p blank t ht hD h he hw tag (chosen e P Q a) u hg

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Live
section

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
        (c.slice (run o (item rs) D t (prior e rs m z L) v)) := by
  intro c b
  rw [prior_step hz hl hs hr hn (a:=a) ⟨hc,i,hi,hk⟩]
  have h := fiber_arms hl hs (List.get_mem _ _) hk hx
  have ht := tone_eq (lhs rs) (rhs rs) o (fun l => (hr.solid l).1) (fun l => (hr.solid l).2)
  exact h.pulse (dictionary_map _ hc) (InteractionLayerRoute.owner_size hz hi).2.1
    (hs.sep _ (List.get_mem _ _)) ⟨0,hj⟩ (quant p (clocks t b))
    (ht (left _ _ a)) (ht (right _ _ a)) D t _

theorem cut_step_good (L : List Slot) (t : ℝ) (hw : w ≤ D)
    (u : QueryFlow.Sector (sector e rs w)) :
    Packet.good D ⟨signBit o rs a,mask z i g.K false,mask z i g.K true,
      (slotChart e z g hj i (item rs a).I hc x).slice
        (run o (item rs) D t (prior e rs m z L) (QueryFlow.embed e _ u))⟩ := by
  obtain ⟨v,hv⟩ := run_cut hr D t (prior e rs m z L) u
  rw [hv,QueryFlow.embed_eq]
  have ha := fiber_arms hl hs (List.get_mem _ _) hk hx
  have bound := (TransportBlocks.mem_family (T := blocks (lhs rs) (rhs rs) e)).mp
    (QueryFlow.coord_mem v)
  exact ha.good (dictionary_map _ hc) (InteractionLayerRoute.owner_size hz hi).2.1
    (hs.sep _ (List.get_mem _ _)) ⟨0,hj⟩ _ hw
    (bound (left _ _ a)) (bound (right _ _ a))

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Reflect
section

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
    pathRoom i ≤ 8000000000*memory n L ∧ pathCost i ≤ 2000000000000*work n L := by
  obtain ⟨a,b⟩ := test_base hn hi h
  rw [pathRoom,pathCost,Nat.mul_assoc]
  exact ⟨(Nat.mul_le_mul_left _ a).trans_eq (Nat.mul_assoc 4000000000 2 _).symm,
    Nat.mul_le_mul_left _ b⟩

theorem spaces_arith {t m d a b : ℕ}
    (ht : t ≤ 100000000000*m) (hm : 1 ≤ m) (hd : d+1 ≤ m)
    (ha : a ≤ 8000000000*m) (hb : b ≤ 8000000000*m) :
    t+(1+max (room (room (room (16*(4*d+10)) 64) a) (16*(2*t+2)))
      (room (room (16*(2*(d+1)+2)) b) (16*(2*t+2)))) ≤ 4000000000000*m := by
  unfold room
  omega

theorem gates_arith {t w d a b : ℕ}
    (ht : t ≤ 200000000000*w) (hw : 1 ≤ w) (hd : d+1 ≤ w)
    (ha : a ≤ 2000000000000*w) (hb : b ≤ 2000000000000*w) :
    (2*price (price (192*(2*(d+1)+2)+1) b) (192*(2*t+2)+1)+1)+
    (2*price (price (price (192*(4*d+10)+1) 769) a) (192*(2*t+2)+1)+1) ≤
      2000000000000000*w := by
  unfold price
  omega

theorem stage_space (hk : k+1 ≤ n) (h : bits n ≤ L) :
    spaceLayer k L L ≤ 4000000000000*memory n L := by
  have hn : 1 ≤ n := by omega
  have hm := basics hn h
  have hh : digits k ≤ L := (bits_le hk).trans h
  have hd := (Nat.add_le_add_right hh 1).trans ((covered L).1.trans hm.2.1)
  have he := spaces_arith (core hk h).1 (hn.trans hm.1) hd
    (predicate hn (show k ≤ n by omega) h).1 (predicate hn hk h).1
  exact he

theorem reflection_gates (hk : k+1 ≤ n) (h : bits n ≤ L) :
    (2*goalCost k (widthLayer k L L)+1)+(2*firstCost k (widthLayer k L L)+1) ≤
      2000000000000000*work n L := by
  have hn : 1 ≤ n := by omega
  have hm := basics hn h
  have hh : digits k ≤ L := (bits_le hk).trans h
  have hd := (Nat.add_le_add_right hh 1).trans ((covered L).1.trans hm.2.2.2.1)
  have ht : widthLayer k L L ≤ 200000000000*work n L :=
    ((core hk h).1.trans (Nat.mul_le_mul_left _ hm.2.2.1)).trans_eq
      (Nat.mul_assoc 100000000000 2 _).symm
  have he := gates_arith ht (hn.trans hm.2.2.2.2) hd
    (predicate hn (show k ≤ n by omega) h).2 (predicate hn hk h).2
  exact he

end FourierSchur.SmallCost

end
end

-- Row Recursion Front
section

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
    δ + Real.exp (-(A+1)*L) + (ε + Real.exp (-((A+1)*L))) ≤ Real.exp (-A*L) := by
  have hp : 4 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 4 * Real.exp (-((A+1)*L)) := by rw [neg_mul (A+1)]; linarith
    _ ≤ Real.exp L * Real.exp (-((A+1)*L)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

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
      (Real.exp (-A*L)) := by
  obtain ⟨C,c,hc⟩ := controlled_wide (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro M r Δ h w L g G H δ ε hL hb ha hΔ hu hs t v hv hvw hcap hδ hd hε he hx hy hf
  have hl : 1 ≤ L := by linarith
  have ht : 0 < t := lt_trans zero_lt_one (parameter_gt hl hΔ)
  have hu' : r+2*Δ ≤ 2*M := by omega
  have hn : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hcap).trans hb
  have a := Step.of_reach (weight:=fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖)
    (extension_entry (by omega) hu' h w)
  have b := shift (by omega) (by omega) hu' h hδ hx
  have e := prefix_step hl hb ha hΔ hu hs w
  have f := decode_step (r:=r) (h:=h) (w:=w) (by omega) hu' ht
    (add_nonneg hε (Real.exp_pos _).le) (hc (by omega) hv hvw hl hn hε hy hf)
  have q := ((a.trans b).trans e).trans f
  rw [zero_add] at q
  obtain ⟨N,hn,hm,u,hg,heq⟩ := q
  exact ⟨N,hn,hm,u,hg,fun ψ => (heq ψ).trans
    (mul_le_mul_of_nonneg_right (four_errors hL hd he) (norm_nonneg _))⟩

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Step
section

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
    ‖finish (by omega) t v ψ‖ = ‖postGood M w r d h v t ψ‖ := by
  rw [finish,lift_norm _ (bits_inj hc hs),iso_norm _ (encoder_iso ht ..)]

theorem finish_le (hd : 0 < d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 1 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖finish (by omega) t v ψ‖ ≤ ‖ψ‖ := by
  have htrue : project (fun _ => True) (before M w r d h t) = before M w r d h t := by
    ext i j
    simp [project]
  have hz := project_mono (fun i => preWidth i ≤ v) (fun _ => True)
    (fun _ _ => trivial) (before M w r d h t) ψ
  rw [htrue,before_norm (zero_lt_one.trans ht)] at hz
  rw [finish_norm hc hs (zero_lt_one.trans ht),postGood,matched_norm ht hd (fun j => j ≤ v)]
  exact hz

theorem finish_distance (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ =
      ‖CutLaw.full M w r d h t ψ - postGood M w r d h v t ψ‖ := by
  rw [norm_sub_rev,finish,state,lift_distance _ (bits_inj hc hs),
    ← map_sub,iso_norm _ (encoder_iso ht ..)]

theorem finish_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  have ht := parameter_gt hL hΔ
  dsimp only
  rw [finish_distance (by omega) hs (zero_lt_one.trans ht)]
  exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (source_error ht hΔ hu hs ψ)).trans
    (mul_le_mul_of_nonneg_right
      ((accuracy hL hΔ (by omega : Δ ≤ M)).trans (exponential hL hC hA)) (norm_nonneg _))

theorem weighted {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    {weight : X → ℝ} (a : Move x y g δ) (hδ : 0 ≤ δ) (hy : ∀ i, ‖y i‖ ≤ weight i) :
    Step weight x y g δ := by
  obtain ⟨N,hx,hz,c,hc,he⟩ := a.circuit
  refine ⟨N,hx,hz,c,hc,?_⟩
  intro i
  have hi := he (fun _ : Unit => i) (fun _ => 1)
  have hnorm := a.iso (fun _ : Unit => i) (fun _ => 1)
  simp only [Fintype.sum_unique,one_smul] at hi hnorm
  exact hi.trans (mul_le_mul_of_nonneg_left (hnorm.trans_le (hy i)) hδ)

theorem child_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    0 ≤ δ+ε → Encoder M (2*Δ+h) v (by omega) g δ →
    Change M (2*Δ+h) v (by omega) t G ε →
    Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start t v) (state (by omega) t)
      (g + price M (cap M (2*Δ+h) v) (2*Δ+h) + G) (δ+ε+Real.exp (-A*L)) := by
  intro t v hδ he ht
  have a := projected (r:=r) (d:=2*Δ) (h:=h) (w:=w) (by omega) hδ he ht
  have b := weighted (weight:=fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) a hδ
    (finish_le (by omega) (by omega) hs (parameter_gt hL hΔ) v)
  have e := b.trans (Step.of_norm (finish_error hL hC hA hΔ hu hs))
  rw [add_zero] at e
  exact e

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Tail Step
section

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
      AppendPort.column hs t q := by
  rcases q with ⟨k,p⟩
  unfold splitWords
  rw [block_column]
  have eq : AppendPort.column hs t (M:=M) (v:=w) ⟨k,p⟩ =
      ∑ z : Pair k.val (r+c), HeckeFactor.encode k.val (r+c) t z p.val •
        ket (NandCompiler.join (RectOne.variableWord hs k z.1) (RectOne.variableWord hs k z.2)) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [eq]
  refine Fintype.sum_of_injective (mergePair (k:=k.val) (low r c))
    (pair_injective _) _ _ ?_ ?_
  · intro z hz
    have hzero : HeckeFactor.encode k.val (r+c) t z p.val = 0 :=
      HeckeSplit.unsupported_zero _ (HeckeCharacter.realization _ _) ht _ z hz p.val
    rw [hzero,zero_smul]
  · intro y
    rfl

def output (hs : 1 ≤ r+(d+h)) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • AppendPort.column hs t x

theorem merged_eq (hs : 1 ≤ r+(d+h)) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    liftWords (merged hs) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ)) =
      output hs t ψ := by
  rw [post_words ht]
  simp only [liftWords,output,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← column hs ht x,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (splitWords M w r (d+h) t i x) (ψ x),mul_smul]

theorem unsplit (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t) (w : ℕ) :
    Reach (state (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (output (by omega) t) (2*AppendRoute.fee M) := by
  have hz := (merge_superposition hc hs).reindex (fun ψ : Words (Source M r d h w) =>
    act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ))
  simp only [merged_eq _ ht] at hz
  exact hz

theorem tail_move (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : AppendPort.Change M (r+(d+h)) w (by omega) t G δ) :
    Move (state (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ := by
  unfold AppendPort.Change at chg
  have u : Move (output (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (target (by omega)) G δ :=
    chg.symm.superpose (J:=fun _ : Words (Source M r d h w) => Source M r d h w)
      (fun _ x => x) (fun ψ x => ψ x)
  have p := (exact_move (unsplit hc hs ht w)).trans u
  rw [zero_add] at p
  exact p

theorem tail_step (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : AppendPort.Change M (r+(d+h)) w (by omega) t G δ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (state (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ :=
  Step.of_move (tail_move hc hs ht chg) (state_norm hc hs ht)

end FourierSchur.RowRecursionTail

end
end

-- Recursion Node Trans Domain
section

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
    fourier x = ∑ q, coeff x q • ket (input q) := by
  rw [fourier,SignPost.load_eq]
  symm
  refine Fintype.sum_of_injective (fun q : Label M d v => q.val)
    Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro p hp
  have h : d < Tableaux.height p.2.1 ∨ v < Tableaux.width p.2.1 := by
    by_contra! hh
    exact hp ⟨⟨p,hh⟩,rfl⟩
  rw [x.property p h,zero_smul]

theorem fourier_norm (x : Domain M d v) : ‖fourier x‖ = 1 := by
  rw [fourier,Coherent.load_norm,Coherent.qft_norm,x.val.property]

theorem permutation_eq (hd : 2 ≤ d) (x : Domain M d v) :
    permutation hd x = ∑ q, coeff x q • output (by omega : 1 ≤ d) q := by
  rw [← RowHalving.target,RowHalving.state_one]
  rw [← Equiv.sum_comp (RecursionNodeResize.labels M d v)
    (fun q => coeff x q • output (by omega : 1 ≤ d) q)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [amplitude,InitPromise.value]
  rfl

theorem child (hd : 2 ≤ d)
    (h : Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ) :
    Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h.circuit
  refine ⟨N,hx,hy,c,hc,?_⟩
  intro x
  have e := he id (coeff x)
  simp only [id_eq,← fourier_eq,← permutation_eq hd,fourier_norm,mul_one] at e
  exact e

theorem on_fourier (M d v : ℕ) :
    Reach (fourier (M:=M) (d:=d) (v:=v))
      (fun x => fourier (twist x)) (SignPost.cost M) := by
  obtain ⟨c,hc,he⟩ := SignPost.post_with_room M _ le_rfl
  refine ⟨_,Nat.le_add_right _ _,Nat.le_add_right _ _,le_rfl,le_rfl,c,hc,?_⟩
  intro x
  rw [ReachPad_add,fourier,he]
  change _ = clean (code M).wires (SignPost.cost M) (load (code M).output (qft young (SignReduction.pre x.val.val)))
  rw [SignReduction.identity young (SignReduction.pre x.val.val),SignReduction.twice]

theorem on_images (M d v : ℕ) :
    Reach (fun x : Domain M d v => InitWires.src (twist x).val)
      (fun x => InitWires.src x.val) (SignSort.preCost M) :=
  ((phase M).reindex (fun x : Domain M d v => x.val.val)).symm

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Budget
section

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
    prefixPrice M u ≤ 6 * M * (Nat.clog 2 (M+1)+1) := by
  let a := Nat.clog 2 (M+1)
  let d := Nat.clog 2 u
  let w := Nat.clog 2 (2*M+1)
  change a + Fintype.card (Fin M) * d + (a + Fintype.card (Fin M)*d) +
      (Fintype.card (Fin M)*w + Fintype.card (Fin M)*w) ≤ 6 * M * (a+1)
  rw [Fintype.card_fin,Nat.mul_assoc 6]
  have ha := Nat.le_mul_of_pos_left (a+1) hm
  have hd : d ≤ a := Nat.clog_mono_right 2 (by omega : u ≤ M+1)
  have hw : w ≤ a+1 := AppendRoute.size_le M
  have h₁ : M*d ≤ M*(a+1) := Nat.mul_le_mul_left M (hd.trans (Nat.le_succ a))
  have h₂ := Nat.mul_le_mul_left M hw
  omega

theorem price_eq (M b J : ℕ) (G H : ℕ → ℝ) :
    price M b G H J = (∑ i ∈ Finset.range J, (G i + H i)) +
      J * (200000 * (M:ℝ) * (b+1)) := by
  unfold price stepFee
  push_cast
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- All non-oracle costs, separated from the extension and both change lists.
The result is linear in M and polynomial in the common scale X. -/
theorem extra (hm : 1 ≤ M) (hu : u ≤ M)
    (hb : M+1 ≤ 2^b) (hj : J ≤ b)
    {L : ℝ} (hw : (b:ℝ)+1 ≤ factor A C * L)
    (G H : ℕ → ℝ) (g : ℝ) :
    charge M b J u A C L G H g ≤
      g + (∑ i ∈ Finset.range J, (G i + H i)) + 3*10^53*M*(factor A C*L)^20 := by
  have hz : 1 ≤ factor A C*L := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have hp : (prefixPrice M u : ℝ) ≤ 6*M*(factor A C*L) := by
    have h := prefix_le hm hu
    have hc : Nat.clog 2 (M+1) ≤ b := Nat.clog_le_of_le_pow hb
    have h' : (Nat.clog 2 (M+1):ℝ)+1 ≤ factor A C*L :=
      le_trans (by exact_mod_cast Nat.add_le_add_right hc 1 : (Nat.clog 2 (M+1):ℝ)+1 ≤ b+1) hw
    exact (show (prefixPrice M u:ℝ) ≤ 6*M*((Nat.clog 2 (M+1):ℝ)+1) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left h' (by positivity))
  have he : (J:ℝ) ≤ factor A C*L :=
    (by exact_mod_cast hj : (J:ℝ) ≤ b).trans (by linarith)
  have hq : J * (200000 * (M:ℝ) * (b+1)) ≤ 200000 * (M:ℝ) * (factor A C*L)^2 := by
    calc
      _ ≤ (factor A C*L) * (200000*(M:ℝ)*(factor A C*L)) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) (by linarith)
      _ = _ := by ring
  have h₁ : 6*M*(factor A C*L) ≤ 6*(M:ℝ)*(factor A C*L)^20 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide : 20 ≠ 0)) (by positivity)
  have h₂ : 200000*(M:ℝ)*(factor A C*L)^2 ≤ 200000*(M:ℝ)*(factor A C*L)^20 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide : 2 ≤ 20)) (by positivity)
  unfold charge
  rw [price_eq]
  linarith only [hq.trans h₂,hp.trans h₁,show 0 ≤ (M:ℝ)*(factor A C*L)^20 by positivity]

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
    (D:ℝ)*|z| ≤ (L:ℝ)^10 ∧ D ≤ 3*2^b := by
  intro j D z
  have hj : r ≤ j := (Nat.le_add_right ..).trans (base_le _ _)
  have hd : 2*j ≤ size (r + Encoding.up r (L^5)) J := by
    unfold j
    rw [← size_next]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  obtain ⟨hs,he,_,hv',ht,hM⟩ := HalfParams.parameter hL hr hv hm hj
  exact ⟨hs,he,by unfold D; omega,by unfold D; omega,hv',hM,by simpa [D] using ht,
    Nat.mul_le_mul_left 3 (hd.trans ((Nat.le_add_right _ _).trans hw))⟩

/-- The call dimension is at most exponential in L with a constant
independent of the initial letters, M, and the iteration index. -/
theorem dimension {D : ℕ} {L : ℝ} (hd : D ≤ 3 * 2^b) (hw : (b:ℝ)+1 ≤ factor A C*L) :
    (D:ℝ) ≤ Real.exp ((2 * factor A C)*L) := by
  calc
    _ ≤ (3:ℝ)*2^b := by exact_mod_cast hd
    _ ≤ Real.exp 2*(Real.exp 1)^b := by
      have h₁ : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
      have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      linarith [Nat.cast_nonneg (α:=ℝ) b]

end FourierSchur.RowHalving

end
end
