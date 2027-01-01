import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Recursion.RecursionNodeBatch

-- Interaction Layer Next Trace Plan
section

/-! Exact routing around the charged schedule of a batched pulse.
The forward and adjoint estimates use one fixed workspace, and all
relative errors include that workspace. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open SmallUniform (widen widen_run widen_length)
open InteractionLayerPrice (Plan)
variable {X : Type} {A U S f : ℕ} {x y : X → Space n} {u v : X → Space m}
    {ε : ℝ}

namespace RouteBill

theorem exact_pad {n m S : ℕ} {x : X → Space n} {u : X → Space m}
    {c : Circuit U} (hx : n ≤ U) (hu : m ≤ U)
    (hc : ∀ i, run c (ReachPad hx (x i)) = ReachPad hu (u i))
    (hS : U ≤ S) (i : X) :
    run (widen hS c) (ReachPad (hx.trans hS) (x i)) =
      ReachPad (hu.trans hS) (u i) := by
  rw [← ReachPad_comp hx hS,widen_run,hc,ReachPad_comp]

theorem norm_eq {n m S : ℕ} {x : X → Space n} {u : X → Space m}
    {c : Circuit S} (hx : n ≤ S) (hu : m ≤ S)
    (hc : ∀ i, run c (ReachPad hx (x i)) = ReachPad hu (u i))
    (i : X) : ‖x i‖ = ‖u i‖ := by
  rw [← (ReachPad hx).norm_map,← (run c).norm_map,hc,(ReachPad hu).norm_map]

theorem pulse {a b : Circuit S} {c : Circuit (m+A)}
    (hn : n ≤ S) (hm : m ≤ S) (hw : m+A ≤ S)
    (ha : ∀ i, run a (ReachPad hn (x i)) = ReachPad hm (u i))
    (hb : ∀ i, run b (ReachPad hn (y i)) = ReachPad hm (v i))
    (hc : Slot.correct A c u v ε) :
    ∀ i, ‖x i‖ = ‖y i‖ ∧
      ‖run (a ++ widen hw c ++ dagger b) (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε*‖x i‖ ∧
      ‖run (dagger (a ++ widen hw c ++ dagger b)) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤
        ε*‖y i‖ := by
  intro i
  have hx := norm_eq hn hm ha i
  have hy := norm_eq hn hm hb i
  have hi := hx.trans ((hc i).1.trans hy.symm)
  refine ⟨hi,?_⟩
  rw [Slot.reverse_error,← hi,and_self]
  have hk : ∀ z, ReachPad hm z = ReachPad hw (clean m A z) := fun z => by
    rw [← ReachPad_add,ReachPad_comp]
  rw [run_append,run_append,ha,Slot.reverse_error,norm_sub_rev,hb,hk,hk,widen_run,
    ← map_sub,LinearIsometry.norm_map,hx]
  exact (hc i).2.1

end RouteBill

def routedBudget (n f A M G : ℕ) := max (n+f+A) (f + capBill M*(2+G) + f)

theorem Installed.plan (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (p : Plan (slotBits N) M d D f x y) :
    let width := n+f+A
    let budget := routedBudget n f A M G
    let err := accuracy (slotBits N) M d D δ
    ∃ c : Circuit width, ∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨width,c⟩ l ∧ c.length ≤ 2*f + capBill M*(2+G*(1+R)) ∧
      ∀ i, ‖x i‖ = ‖y i‖ ∧
        ‖run c (ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (x i)) -
          ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (y i)‖ ≤ err*‖x i‖ ∧
        ‖run (dagger c) (ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (y i)) -
          ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (x i)‖ ≤ err*‖y i‖ := by
  obtain ⟨m,sizes,u,v,hsz,hj,hx,hy,hs⟩ := p
  obtain ⟨U,hx,hu,hU,_,a,ha,ea⟩ := hx
  obtain ⟨W,hy,hv,hW,_,b,hb,eb⟩ := hy
  have hk := h.2.2.1 d hd hD
  have hg := h.charge_positive hd hD
  have hM := hk.sites
  have hp : 0 < m+A := by
    have : 0 < M*G := Nat.mul_pos hM hg
    omega
  obtain ⟨s,he,_,hl,hr⟩ := h.printed_requests hA hd hD hp hsz hj hs
  have hq : Suitable M d (s.map Slot.Job.tag) := by
    rw [he]
    exact h.requests_suitable hd hD hj
  have hcap : work (s.map Slot.Job.tag) ≤ capBill M := by
    rw [he]
    exact QueryCapacity.requests_bill M hsz
  have hsLen := count_le _ hq
  rw [List.length_map] at hsLen
  have hw : m+A ≤ n+f+A := Nat.add_le_add_right (hu.trans hU) _
  have h₁ : U ≤ n+f+A := by omega
  have h₂ : W ≤ n+f+A := by omega
  have hh := h.padded_outer hA hD hp s hq
  have ha' := Billed.gates (lib:=Extended (slotLibrary V N M d D)) (widen h₁ a)
  have hb' := Billed.gates (lib:=Extended (slotLibrary V N M d D)) (widen h₂ b)
  have hc := (ha'.seq (hh.place (SmallUniform.widenLayout hw))).seq hb'.dagger
  have hbudget : (widen h₁ a).length + 2*s.length + (widen h₂ b).length +
      (([] ++ s.map Slot.Job.K) ++ ([] : List ℕ).reverse).sum*G ≤ routedBudget n f A M G := by
    rw [widen_length,widen_length,List.nil_append,List.reverse_nil,List.append_nil]
    have he' : (s.map Slot.Job.K).sum ≤ capBill M := by
      rw [work,List.map_map] at hcap
      exact hcap
    have hc' := Nat.mul_le_mul_right G he'
    apply le_trans _ (le_max_right _ _)
    rw [mul_add (capBill M)]
    omega
  obtain ⟨⟨l,ht⟩,_⟩ := h.outer_trace (B:=routedBudget n f A M G) hd hD hc (le_max_left (n+f+A) _) hbudget le_rfl
  refine ⟨widen h₁ a ++ widen hw (Slot.paddedProgram V N D A hp s) ++ dagger (widen h₂ b),
    l,ht,?_,?_⟩
  · rw [List.length_append,List.length_append,dagger_cost,widen_length,widen_length,widen_length]
    omega
  · exact RouteBill.pulse (hx.trans h₁) (hu.trans h₁) hw
      (RouteBill.exact_pad hx hu ea h₁) (RouteBill.exact_pad hy hv eb h₂) hr

theorem Installed.plan_port [Fintype X] (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : Plan (slotBits N) M d D f
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • x i)
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • y i)) :
    ∃ c : Circuit (n+f+A), ∃ l, Trace V lib N M d D (routedBudget n f A M G)
      (max 1 ((M:ℝ)/D)*G) ⟨_,c⟩ l ∧
      c.length ≤ 2*f + capBill M*(2+G*(1+R)) ∧
      PortAction c x y (accuracy (slotBits N) M d D δ) := by
  obtain ⟨c,l,ht,hl,hc⟩ := h.plan hA hd hD p
  refine ⟨c,l,ht,hl,PortAction.normalized (by omega) (by omega) hx hy ?_⟩
  intro a
  have hu : ‖∑ i, a.val i • x i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hx,a.property,one_pow]
  simpa only [hu,mul_one] using (hc a).2.1

/-- A routed coherent pulse at a common physical budget. Both directions
share the same wires and the second device ledger is exactly reversed. -/
theorem Installed.precise_plan [Fintype X] {t : ℕ} (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hg : G ≤ N^t) (hn : n ≤ M*N^t) (hf : f ≤ M*N^t)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : Plan (slotBits N) M d D f
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • x i)
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • y i)) :
    let B := M*N^(t+6)
    let H := max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)
    let ε := Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)
    ∃ c : Circuit (n+f+M*N^t), ∃ l,
      Trace V lib N M d D B H ⟨_,c⟩ l ∧ Trace V lib N M d D B H ⟨_,dagger c⟩ l.reverse ∧
      c.length ≤ B*(1+R) ∧ PortAction c x y ε ∧ PortAction (dagger c) y x ε := by
  intro B H ε
  have hN := (QueryPulseThreshold.base h.1).1
  have hm' : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hm
  have he' : (d:ℝ) ≤ Real.exp (1*N) := by simpa using he
  have hb := padded_budget hN (QueryPulseThreshold.digits h.1 hm').1 hg hn
  have hB : routedBudget n f (M*N^t) M G ≤ B := by
    calc
      _ ≤ M*N^(t+5)*3 := by unfold routedBudget; omega
      _ ≤ M*N^(t+5)*N := Nat.mul_le_mul_left _ (by omega)
      _ = B := by unfold B; rw [mul_assoc,pow_succ N (t+5)]
  have hu : G ≤ N^(t+6) := hg.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hH : max 1 ((M:ℝ)/D)*G ≤ H :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  obtain ⟨c,l,ht,_,ha⟩ := h.plan_port (Nat.mul_le_mul_left M hg) hd hD hx hy p
  have ht' := ht.mono hB hH
  have hε := QueryPulseThreshold.precision h.1 hm' he' (hd.trans_le hD) h.2.1
  have ha' : PortAction c x y ε := by
    obtain ⟨h₁,h₂,ha⟩ := ha
    refine ⟨h₁,h₂,?_⟩
    intro I inst z a
    exact ⟨(ha I z a).1,(ha I z a).2.trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩
  exact ⟨c,l,ht',ht'.dagger,ht'.length (h.2.2.1 d hd hD).prices,ha',ha'.symm⟩

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Sort TM
section

/-! # A single gate printer on binary dimensions for stable sorting and its inverse -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {l z e d : ℕ → ℕ} {A B : ℕ → DataBank}

theorem stableCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => stableCost (z q) (e q) (d q)) :=
  nplus (fast_const 2) (sortSteps_fast hz (succ_fast.comp (packedSize_fast he hd hz)))

theorem stableRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    TableRows (fun q => stableRows (l q) (z q) (e q) (d q) (A q) (B q)) := by
  intro i hi
  have hf : TableRows (fun q => sortRows (l q+2) (z q) (packedSize (e q) (d q) (z q)+1)
      (tagWires (l q) (z q) (e q) (d q) (A q) (B q))) :=
    sortRows_fast (nplus hl (fast_const 2)) hz (succ_fast.comp (packedSize_fast he hd hz))
    (tagWires_fast hl hz he hd ha hb)
  exact concat_fast (fast_const 2) firstPair_fast hf hi

theorem stableBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => stableBank (l q) (z q) (e q) (d q) (A q) (B q)) :=
  fun {_} hi => sortedBank_fast (nplus hl (fast_const 2)) hz (succ_fast.comp (packedSize_fast he hd hz))
    (tagWires_fast hl hz he hd ha hb) hi

theorem firstPort_fast (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => firstPort (e q) (d q)) :=
  fun {_} hi {_} hj => nplus (nprod (nplus he hd) hi) hj

theorem secondPort_fast (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => secondPort (e q) (d q)) :=
  fun {_} hi {_} hj => nplus (nprod (nplus he hd) hi) (nplus he hj)

theorem firstFree_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => firstFree (z q) (e q) (d q)) := nprod (nplus he hd) hz

theorem visible_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => visible (z q) (e q) (d q)) :=
  nprod (succ_fast.comp (packedSize_fast he hd hz)) hz

theorem outputPort_fast (hz : Fast z) (he : Fast e) (hl : Fast l) (ha : BinaryBank A) :
    TableBits (fun q => outputPort (z q) (e q) (l q) (A q)) := by
  intro i hi
  exact A2TM.choose (p:=fun q => i q < e q*z q) (nat_lt.comp (hi.pair (nprod he hz)))
    (ha (TMDiv.nat_div.comp (hi.pair he)) (TMDiv.nat_mod.comp (hi.pair he))) hl

theorem sortedRows_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableRows (fun q => sortedRows (z q) (e q) (d q)) :=
  fun {_} hi => stableRows_fast (firstFree_fast hz he hd) hz he hd
    (firstPort_fast he hd) (secondPort_fast he hd) hi

theorem sortedOutputs_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => sortedOutputs (z q) (e q) (d q)) :=
  fun {_} hi => outputPort_fast hz (succ_fast.comp (packedSize_fast he hd hz))
    (firstFree_fast hz he hd) (stableBank_fast (firstFree_fast hz he hd) hz he hd
      (firstPort_fast he hd) (secondPort_fast he hd)) hi

theorem sortPhysical_uniform (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Uniform parameters (fun q => sortWidth (z q) (e q) (d q))
      (fun q => sortPhysical (z q) (e q) (d q)) := by
  have hu := hz.comp TMPair.unpair.fst
  have hx := he.comp TMPair.unpair.fst
  have hy := hd.comp TMPair.unpair.fst
  have hv := visible_fast hz he hd
  unfold sortWidth sortPhysical
  exact flat_print (R:=fun q => sortedRows (z q) (e q) (d q))
    (O:=fun q => sortedOutputs (z q) (e q) (d q))
    (l:=fun q => firstFree (z q) (e q) (d q))
    (e:=fun q => visible (z q) (e q) (d q))
    (h:=fun q => stableCost (z q) (e q) (d q))
    (firstFree_fast hz he hd) hv (stableCost_fast hz he hd)
    (sortedRows_fast hu hx hy TMPair.unpair.snd)
    (sortedOutputs_fast hu hx hy (min_binary TMPair.unpair.snd (hv.comp TMPair.unpair.fst)))
    (fun q => sortedRows_safe (z q) (e q) (d q)) (fun q => sortedOutputs_safe (z q) (e q) (d q))

def sortFamily (q : ℕ) := sortPhysical q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
def sortSpace (q : ℕ) := sortWidth q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem sortFamily_tm : Uniform parameters sortSpace sortFamily ∧
    Uniform parameters sortSpace (fun q => dagger (sortFamily q)) := by
  have h := sortPhysical_uniform TMPair.unpair.fst (TMPair.unpair.fst.comp TMPair.unpair.snd)
    (TMPair.unpair.snd.comp TMPair.unpair.snd)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Menu
section

/-! The outer loop may have any polynomially bounded binary-indexed
alphabet list. It does not depend on occupancies of the quantum data. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

def menu (c : ℕ) (j : ℕ → ℕ) := (List.range c).map j

abbrev menuBlock (M c : ℕ) (j : ℕ → ℕ) := orderedTable M (menu c j)

theorem menuBlock_eq (M c : ℕ) (j : ℕ → ℕ) :
    menuBlock M c j = (List.range c).flatMap (fun k => perAlphabet M (j k)) := by
  simp only [menuBlock,orderedTable,menu,List.flatMap_map]

theorem menuBlock_space (p M c : ℕ) (j : ℕ → ℕ) :
    footprint p (menuBlock M c j) = ((List.range c).map (fun k => used p M (j k))).sum := by
  induction c with
  | zero => simp [menuBlock_eq,footprint]
  | succ c ih =>
    rw [menuBlock_eq] at ih ⊢
    rw [List.range_succ,List.flatMap_append,footprint_append,ih,List.flatMap_singleton,
      footprint_perAlphabet,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

def ixMenu (c k : ℕ) := min k (c-1)

theorem ixMenu_eq {c k : ℕ} (h : k < c) : ixMenu c k = k :=
  min_eq_left (by omega)

theorem ixMenu_lt {c : ℕ} (h : 0 < c) (k : ℕ) : ixMenu c k < c := by
  unfold ixMenu
  omega

section
variable {c M : ℕ}

def menuSegment (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ) (k : ℕ) :
    Segment (menuBlock M c j) M (j (ixMenu c k)) where
  left := menuBlock M (ixMenu c k) j
  right := (range_split (ixMenu_lt hc k)).choose.flatMap (fun k => perAlphabet M (j k))
  positive := hM
  split := by
    rw [menuBlock_eq,menuBlock_eq]
    conv_lhs => rw [(range_split (ixMenu_lt hc k)).choose_spec]
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem menu_sites (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ) :
    (List.range c).flatMap (fun k => (menuSegment hM hc j k).sites) =
      (menuBlock M c j).attach := by
  apply (List.map_injective_iff.mpr (Subtype.val_injective))
  rw [List.map_flatMap,List.attach_map_subtype_val]
  change (List.range c).flatMap _ = menuBlock M c j
  conv_rhs => rw [menuBlock_eq]
  apply List.flatMap_congr
  intro k hk
  rw [Segment.sites_val,ixMenu_eq (List.mem_range.mp hk)]

theorem menu_jobs (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ)
    (p n : ℕ) (hl : (menuBlock M c j).Nodup) :
    tableJobs p n hl = (List.range c).flatMap
      (fun k => (menuSegment hM hc j k).all p n hl) := by
  rw [tableJobs,← menu_sites hM hc,List.map_flatMap]
  rfl

end

section
variable {α : Type} [Data α] {c p M k : α → ℕ} {j : α → ℕ → ℕ}

theorem menuBlock_fast (hp : Fast p) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun q : α × ℕ => j q.1 q.2)) :
    Fast (fun q => footprint (p q) (menuBlock (M q) (c q) (j q))) := by
  simp only [menuBlock_space]
  have hz := fast_id (α:=α × Ix)
  have ht := hj.comp (hz.fst.pair (Small.of_fast hz.snd).binary)
  exact fast_sum (f:=fun q k => used (p q) (M q) (j q k)) hc
    (used_fast (hp.comp hz.fst) (hm.comp hz.fst) ht)

theorem ixMenu_small (hc : Small c) (hk : Fast k) :
    Small (fun q => ixMenu (c q) (k q)) := by
  obtain ⟨P,hP⟩ := hc.bound
  exact EffectiveLibraryArithmetic.decode
    (n:=fun q => ixMenu (c q) (k q))
    (EffectiveLibraryInteger.unsigned_iff.mpr (bandMin_fast hk (hc.sub (Small.const 1)).binary))
    P (fun q => (min_le_right _ _).trans ((Nat.sub_le _ _).trans (hP q)))

end

section
variable {c M p N D A n m : ℕ → ℕ} {j : ℕ → ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem menuSegment_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p)
    (ha : Fast A) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun z : ℕ × ℕ => j z.1 z.2)) (hM : ∀ q, 0 < M q) (hC : ∀ q, 0 < c q)
    (hl : ∀ q, (menuBlock (M q) (c q) (j q)).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (menuBlock (M q) (c q) (j q))) (p q) (m q))
    (hn : Fast m) (ht' : Fast (fun q => (L q).shift))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun z : ℕ => m z.unpair.1+A z.unpair.1)
      (fun z => let q := z.unpair.1
        paddedProgram V (N q) (D q) (A q) (h q)
          (((menuSegment (hM q) (hC q) (j q) z.unpair.2).all (p q) (n q) (hl q)).map (L q).send)) := by
  have hq := TMPair.unpair.fst
  have hz := fast_id (α:=ℕ × ℕ)
  have hi := ixMenu_small (hc.comp hq) TMPair.unpair.snd
  have hk := hj.comp (hq.pair hi.binary)
  have ht := menuBlock_fast (j:=fun z : ℕ => j z.unpair.1) (hp.comp hq) (hm.comp hq) hi
    (hj.comp ((hq.comp hz.fst).pair hz.snd))

  exact Segment.all_uniform (n:=fun z : ℕ => n z.unpair.1) hv
    (hN.comp hq) (hD.comp hq) (hp.comp hq) (ha.comp hq) (hm.comp hq) hk
    (fun z => menuSegment (hM z.unpair.1) (hC z.unpair.1) (j z.unpair.1) z.unpair.2)
    (fun z => hl z.unpair.1) (fun z => L z.unpair.1) (hn.comp hq) (ht'.comp hq) ht (fun z => h z.unpair.1)

theorem menu_printed (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p)
    (hn : Fast m) (ha : Fast A) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun z : ℕ × ℕ => j z.1 z.2)) (hM : ∀ q, 0 < M q) (hC : ∀ q, 0 < c q)
    (hl : ∀ q, (menu (c q) (j q)).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (menuBlock (M q) (c q) (j q))) (p q) (m q))
    (ht : Fast (fun q => (L q).shift))
    (h : ∀ q, 0 < m q+A q) :
    Printed (fun q => ⟨m q+A q,
      paddedProgram V (N q) (D q) (A q) (h q)
        ((tableJobs (p q) (n q) (orderedNodup (M q) (hl q))).map (L q).send)⟩) := by
  let hd : ∀ q, (menuBlock (M q) (c q) (j q)).Nodup := fun q => orderedNodup (M q) (hl q)
  let f := fun q k => paddedProgram V (N q) (D q) (A q) (h q)
    (((menuSegment (hM q) (hC q) (j q) k).all (p q) (n q) (hd q)).map (L q).send)
  have hf (q k : ℕ) : 1 ≤ (f q k).length := by
    have ht := (menuSegment (hM q) (hC q) (j q) k).all_pos (p q) (n q) (hd q)
    unfold f
    rw [paddedProgram_length,List.length_map]
    omega
  have hi := menuSegment_uniform (n:=n) (j:=j) hv hN hD hp ha hm hc hj hM hC hd L hn ht h
  have hu := uniform_range f (nplus hn ha) hc.binary
    (fun q => tabulate_length (f q) (hf q) _) hi
  have he (q : ℕ) : paddedProgram V (N q) (D q) (A q) (h q)
      ((tableJobs (p q) (n q) (hd q)).map (L q).send) = rows f c q := by
    rw [menu_jobs (hM q) (hC q) (j q)]
    simp only [rows,f,paddedProgram,List.map_flatMap,List.flatMap_assoc]
  have hv' := (congrArg (Uniform parameters (fun q => m q+A q)) (funext he)).mpr hu
  exact ⟨nplus hn ha,hv',TMAdjoint.uniform_dagger hv'⟩

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Band
section

/-! Keep the installed gates during every signed query of the phase script. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model (Circuit)
open InteractionLayerLedger (digits cycles err evolveAll priceBound Forward wide_price wide_precision script)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

open InteractionLayerNext (Installed)
open InteractionLayerNext.BandTree (BandRoute align table_depth)
variable {M d D N G R t g w : ℕ} {h δ : ℝ} {lib : Library} {X : Type}
    {V : ℕ → Σ n, Circuit n} [Nonempty (Fin d)]

theorem forward (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hV : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : BandRoute M d w D N 10 g (1+4) (by omega) X) :
    Forward (book V N M d D G) M d w N 10 D (priceBound M N 10 t (1+4))
      (priceBound M N 10 t (1+4)) (cap M G) (Real.exp (-(1+4)*N)) (by omega) X := by
  have hb := hV.2.2.1 d (by omega) hj
  have hL : threshold ((1:ℝ)+4+6) 1 10 ≤ N := hV.1
  intro z hz v a hv hx
  have hs := align (by norm_num : (0:ℝ) ≤ 1+4) hL hb.letters hb.scale hMD hw hm hD hz v hv
  have he : 0 ≤ err N (1+4) := by unfold err; positivity
  have hp := table_depth (n:=cycles N 10 (1+4)) (b:=N^6) (x:=v) (y:=evolveAll z v)
    hd hb.sites he hr hs
  have hpay := path hp hV hb.letters hj a hx
  have hbnd := band_price hL hm ((Nat.cast_le.mpr hb.scale).trans hD)
  have hg' := wide_price hL hm ht hG hg hbnd
  have ht' := wide_precision hL hm ((Nat.cast_le.mpr hb.scale).trans hD)
    (hb.letters.trans_le hb.scale) hbnd hV.2.1
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Sorted Run
section

/-! # The single generated gate family copies the stable key, input index and payload then clears every temporary bit -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open RoutingRecord (padded)
open NandCompiler (ket)
variable {a b : ℕ} {x : RoutingRecord.Data a b m}

def initialValue (m a b : ℕ) (s : Bits (sortWidth m a b)) (i : ℕ) :=
  if h : i < firstFree m a b then
    s ((straightBank (firstFree m a b) (visible m a b) (stableCost m a b)).input ⟨i,h⟩) else false

def outputWire (m a b : ℕ) := flatOut (firstFree m a b) (visible m a b) (stableCost m a b)
def sortTemp (m a b : ℕ) := flatTemp (firstFree m a b) (visible m a b) (stableCost m a b)
def stableBit (a b : ℕ) (i : Fin m) (j : Fin (packedSize a b m+1)) : Fin (visible m a b+1) :=
  ⟨rowAddress (packedSize a b m+1) i.val j.val,Nat.lt_succ_of_lt (rowAddress_lt i.isLt j.isLt)⟩

def SortedInputs (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b)) :=
  RecordInputs (initialValue m a b s) x (firstPort a b) (secondPort a b) ∧ ZeroOn (sortTemp m a b) s

def SortedOutput (x : RoutingRecord.Data a b m) (s y : Bits (sortWidth m a b)) (σ : Equiv.Perm (Fin m)) :=
  Frame (outputWire m a b) s y ∧ y (outputWire m a b (Fin.last _)) = s (outputWire m a b (Fin.last _)) ∧
    ∀ i j,
      let w := outputWire m a b (stableBit a b i j)
      y w = (s w ^^ (packedCell (RoutingRecord.tag x (σ i).val)).testBit j.val)

theorem restrict_record {v z : ℕ → Bool} {X Y : DataBank} (h : ReadyRows n a b m X Y)
    (hx : RecordInputs v x X Y) (hz : ∀ i < n, z i = v i) :
    RecordInputs z x X Y := by
  intro i
  constructor
  · intro j hj
    rw [hz _ (h.1 _ i.isLt _ hj)]
    exact (hx i).1 _ hj
  · intro j hj
    rw [hz _ (h.2 _ i.isLt _ hj)]
    exact (hx i).2 _ hj

theorem sort_tape (s : Bits (sortWidth m a b)) (hs : SortedInputs x s) :
    ∃ v, (∀ i < firstFree m a b, v i = initialValue m a b s i) ∧
      Runs (firstFree m a b) (stableCost m a b) (sortedRows m a b) v ∧
      v (firstFree m a b) = false ∧
      ∀ σ, SortedBy x σ → ∀ i j,
        v (sortedOutputs m a b (stableBit a b i j).val) =
          (packedCell (RoutingRecord.tag x (σ i).val)).testBit j.val := by
  obtain ⟨v,hv,he⟩ := execute (sortedRows_safe m a b) (initialValue m a b s)
  have hr := restrict_record (ports_ready m a b) hs.1 hv
  obtain ⟨hz,hh⟩ := concat_run he
  have h := sort_action (tagWires_read hr (firstPair_run hz)) hh
  rw [CapacityPayload.map_run _ _ tagged_order] at h
  refine ⟨v,hv,he,(firstPair_run hz).1,?_⟩
  intro σ hσ i j
  have ht : (StableRouting.network m).run (padded x) i.val = ↑(RoutingRecord.tag x (σ i).val) := hσ i
  have hb := (h i.val (i.isLt.trans_le (Primitives.width_clog m))).2 j.val j.isLt
  dsimp only at hb
  rw [ht] at hb
  rw [sortedOutputs,stableBit]
  dsimp only
  rw [outputPort_result i.isLt j.isLt]
  exact hb

theorem reverse_exact {C : Circuit n} {v w : Space n} (h : run C v = w) : run (dagger C) w = v := by
  rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]

theorem sort_run (s : Bits (sortWidth m a b)) (hs : SortedInputs x s)
    (σ : Equiv.Perm (Fin m)) (hσ : SortedBy x σ) :
    ∃ y, SortedOutput x s y σ ∧ run (sortPhysical m a b) (ket s) = ket y ∧
      run (dagger (sortPhysical m a b)) (ket y) = ket s := by
  obtain ⟨v,hv,he,h₀,hh⟩ := sort_tape s hs
  obtain ⟨y,hy,ho,hf⟩ := flat_run (sortedRows_safe m a b) (sortedOutputs_safe m a b)
    s v (fun i => by rw [hv _ i.isLt,initialValue,dif_pos i.isLt]) hs.2 he
  have hrun : run (sortPhysical m a b) (ket s) = ket y := hy
  refine ⟨y,⟨hf,?_,?_⟩,hrun,reverse_exact hrun⟩
  · have h := ho (Fin.last _)
    have hz : sortedOutputs m a b (Fin.last (visible m a b)).val = firstFree m a b :=
      if_neg (Nat.lt_irrefl _)
    rw [hz,h₀,Bool.xor_false] at h
    exact h
  · intro i j w
    have h := ho (stableBit a b i j)
    rw [hh σ hσ i j] at h
    exact h

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Two
section

/-! Enumerate the actual widths at a depth once each, merging equal
widths while preserving a nonempty list for every binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

def twoCount (f g : ℕ) := if f = g then 1 else 2
def twoEntry (f g k : ℕ) := if k = 0 then f else g
def two (f g : ℕ) := menu (twoCount f g) (twoEntry f g)

theorem twoCount_pos (f g : ℕ) : 0 < twoCount f g := by
  unfold twoCount
  split <;> decide

theorem two_eq (f g : ℕ) : two f g = if f = g then [f] else [f,g] := by
  by_cases h : f = g
  · rw [if_pos h,two,twoCount,if_pos h]
    rfl
  · rw [if_neg h,two,twoCount,if_neg h]
    rfl

theorem two_nodup (f g : ℕ) : (two f g).Nodup := by
  rw [two_eq]
  split <;> simp_all

theorem two_length (f g : ℕ) : (two f g).length ≤ 2 := by
  rw [two_eq]
  split <;> simp

theorem two_finset (f g : ℕ) : (two f g).toFinset = {f,g} := by
  rw [two_eq]
  split <;> simp_all

section
variable {f g M p n : ℕ → ℕ}

theorem twoCount_small (hf : Fast f) (hg : Fast g) :
    Small (fun q => twoCount (f q) (g q)) := by
  have h := A2TM.choose (p:=fun q => f q = g q)
    (EffectiveLibraryBinary.nat_eq.comp (hf.pair hg))
    (fast_const (Ix.mk 1)) (fast_const (Ix.mk 2))
  change Fast (fun q => Ix.mk (twoCount (f q) (g q)))
  simpa only [twoCount,apply_ite Ix.mk] using h

theorem twoEntry_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun z : ℕ × ℕ => twoEntry (f z.1) (g z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (p:=fun z : ℕ × ℕ => z.2 = 0)
    (EffectiveLibraryBinary.nat_eq.comp (h.snd.pair (fast_const 0)))
    (hf.comp h.fst) (hg.comp h.fst)

theorem two_span_fast (hp : Fast p) (hn : Fast n) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))) := by
  simp only [span_sum]
  exact nplus (menuBlock_fast (j:=fun q => twoEntry (f q) (g q))
    hp hm (twoCount_small hf hg) (twoEntry_fast hf hg)) hn

variable {V : ℕ → Σ n, Circuit n} {N D A : ℕ → ℕ}

theorem two_printed (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p) (hn : Fast n)
    (ha : Fast A) (hm : Fast M) (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0 < M q)
    (h : ∀ q, 0 < span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))+A q) :
    Printed (fun q =>
      ⟨span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))+A q,
       paddedProgram V (N q) (D q) (A q) (h q)
         (tableJobs (p q) (n q) (orderedNodup (M q) (two_nodup (f q) (g q))))⟩) := by

  have hw := two_span_fast hp hn hm hf hg
  have ht := menu_printed (n:=n) (j:=fun q => twoEntry (f q) (g q))
    hv hN hD hp hw ha hm (twoCount_small hf hg) (twoEntry_fast hf hg) hM
    (fun _ => twoCount_pos _ _) (fun _ => two_nodup _ _) (fun _ => JobMap.same _ _)
    (fast_const 0) h
  let w := fun q => span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))
  let z := fun q => tableJobs (p q) (n q) (orderedNodup (M q) (two_nodup (f q) (g q)))
  let result := fun (l : ∀ q, List (Job (w q) (p q))) =>
    Printed (fun q => ⟨w q+A q, paddedProgram V (N q) (D q) (A q) (h q) (l q)⟩)
  have hx : result (fun q => (z q).map id) := ht
  have he : (fun q => (z q).map id) = z := funext (fun q => List.map_id _)
  exact (congrArg result he).mp hx

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Script
section

/-! All capacities share one bank plan. No bound on device latency is
needed for the charged circuit or the sum of squared dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open InteractionLayerPanel (common_installed control_price)
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerLedger (priceBound)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (collect live weight initial finalAmp)
open QueryPulseThreshold (callBits)
open InteractionLayerPrice (Paid peak)
open PhaseLogRetained (scale)
open PhaseLogResult (program)

variable {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Installed V lib N M D G R δ) :
    Paid (book V N M d D G) (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (cap M G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by
  rcases hc with ⟨_,hM,hm,_,hMD,_,hw,_,hs,hD,hh⟩
  have hl := (QueryPulseThreshold.base hV.1).1
  have hg := hG.trans (Nat.pow_le_pow_right (by omega : 0 < N) (by omega : t ≤ 4*t+51))
  exact InteractionLayerLedger.script hd
    (forward hd hm hMD hw hs hD hV (by omega) hg (control_price hV.1 hM hm t)
      (common_installed hV ht hG hM hm (by omega) hs hD hw)) hh
    (PhaseLogResult.parameters (by norm_num) n p)

open RowHalvingPaid (rank shared_finish)

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ N → ∀ hd : 2 ≤ d, RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ →
    2 ≤ t → G ≤ N^t → Installed V lib N M D G R δ →
    RowHalvingScale.Sector (book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*N^rank 1 10 (4*t+51)) (M*N^rank 1 10 (4*t+51))
      (peak M M (M*G)) (Real.exp (-(N:ℝ))) := by
  obtain ⟨B,hB,hf⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro M d D w N G R t h δ lib V hN hd hc ht hG hV
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨n,p,_,_,_,hs⟩ := hf N 10 hV.1 hN
  have hrun := shared n p hd hc ht hG hV
  obtain ⟨_,hM,hm,_,_,_,_,_,hj,hD,h₁,h₂,_⟩ := hc
  have hdone := hs (D:=M) (G:=M*G) hd hM hm ((Nat.cast_le.mpr hj).trans hD) h ⟨h₁,h₂⟩ hrun
  simpa only [neg_mul,one_mul] using hdone

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Stable Query
section

/-! # Stable sorting at every binary parameter, in both directions on simultaneous inputs -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket)
variable {a b : ℕ}

def Ordered (x : RoutingRecord.Data a b m) (σ : Equiv.Perm (Fin m)) :=
  SortedBy x σ ∧ (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
    (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j)

theorem stable_branch (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b))
    (hs : SortedInputs x s) :
    ∃ σ y, Ordered x σ ∧ SortedOutput x s y σ ∧ run (sortPhysical m a b) (ket s) = ket y := by
  obtain ⟨σ,hσ,ho,hj⟩ := SortedJoin.stable_all x
  obtain ⟨y,hy,hr,_⟩ := sort_run s hs σ hσ
  exact ⟨σ,y,⟨hσ,ho,hj⟩,hy,hr⟩

theorem stable_superposition {I : Type*} [Fintype I] (x : I → RoutingRecord.Data a b m)
    (s : I → Bits (sortWidth m a b)) (hs : ∀ i, SortedInputs (x i) (s i)) :
    ∃ σ : I → Equiv.Perm (Fin m), ∃ y : I → Bits (sortWidth m a b), (∀ i, Ordered (x i) (σ i) ∧ SortedOutput (x i) (s i) (y i) (σ i)) ∧
      ∀ μ : I → ℂ, run (sortPhysical m a b) (∑ i, μ i • ket (s i)) = ∑ i, μ i • ket (y i) ∧
        run (dagger (sortPhysical m a b)) (∑ i, μ i • ket (y i)) = ∑ i, μ i • ket (s i) := by
  choose σ y hσ hy he using fun i => stable_branch (x i) (s i) (hs i)
  refine ⟨σ,y,fun i => ⟨hσ i,hy i⟩,fun μ => ?_⟩
  have h : run (sortPhysical m a b) (∑ i, μ i • ket (s i)) = ∑ i, μ i • ket (y i) := by
    simp only [map_sum,map_smul,he]
  exact ⟨h,reverse_exact h⟩

def fullDescriptor (m a b : ℕ) : Σ n, Circuit n := ⟨sortWidth m a b,sortPhysical m a b⟩
theorem readDescriptor (m a b : ℕ) :
    let q := Nat.pair m (Nat.pair a b)
    (⟨sortSpace q,sortFamily q⟩ : Σ n, Circuit n) = fullDescriptor m a b := by
  intro q
  change fullDescriptor q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2 = _
  simp only [q,Nat.unpair_pair]

theorem binary_sort :
    Uniform parameters sortSpace sortFamily ∧
    Uniform parameters sortSpace (fun q => dagger (sortFamily q)) ∧
    ∀ m a b,
      let q := Nat.pair m (Nat.pair a b)
      let w := packedSize a b m+1
      (⟨sortSpace q,sortFamily q⟩ : Σ n, Circuit n) = fullDescriptor m a b ∧
      (1 < m → (sortFamily q).length ≤ 25 + m * (w+24*(1+11*w)*SmallValid.bits m^2)) ∧
      (dagger (sortFamily q)).length = (sortFamily q).length ∧
      ∀ (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b)), SortedInputs x s →
        ∃ σ y, Ordered x σ ∧ SortedOutput x s y σ ∧
          run (sortPhysical m a b) (ket s) = ket y ∧
          run (dagger (sortPhysical m a b)) (ket y) = ket s := by
  refine ⟨sortFamily_tm.1,sortFamily_tm.2,?_⟩
  intro m a b q w
  refine ⟨readDescriptor m a b,?_,dagger_cost _,?_⟩
  · intro hm
    have he : (sortFamily q).length = (sortPhysical m a b).length :=
      congrArg (fun c : Σ n, Circuit n => c.2.length) (readDescriptor m a b)
    rw [he]
    exact physical_sort_bound hm a b
  intro x s hs
  obtain ⟨σ,y,hσ,hy,h⟩ := stable_branch x s hs
  exact ⟨σ,y,hσ,hy,h,reverse_exact h⟩

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Shift
section

/-! The unchanged length label is a true physical prefix. Every
active address is shifted by its width, including the all-zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open SmallCycleControl (registers)

def JobMap.prefixed (n p t : ℕ) : JobMap n p (t+n) :=
  ⟨t,Job.shift t,fun _ => rfl,fun _ => rfl,fun u z => ⟨z,rfl,Job.shift_val t u z⟩⟩

theorem bits_linear (N : ℕ) : bits N = bits 1 * N := by
  simp [bits,QueryPulseThreshold.callBits,QueryPulseThreshold.bits,QueryPrecision.bits]

theorem bits_fast {N : ℕ → ℕ} (hN : Fast N) : Fast (fun q => bits (N q)) := by
  have h : (fun q => bits (N q)) = (fun q => bits 1 * N q) := funext fun _ => bits_linear _
  rw [h]
  exact nprod (fast_const _) hN

theorem shift_room (M u A : ℕ) : 0 < registers M + u + A :=
  Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _

def pairJobs (M p n f g : ℕ) :=
  (tableJobs p n (orderedNodup M (two_nodup f g))).map (Job.shift (registers M))

def sharedPair (V : ℕ → Σ n, Circuit n) (N D A M n f g : ℕ) : Σ n, Circuit n :=
  ⟨registers M + span (bits N) n (orderedTable M (two f g))+A,
   paddedProgram V N D A (shift_room M _ A) (pairJobs M (bits N) n f g)⟩

variable {V : ℕ → Σ n, Circuit n} {N D A M n f g : ℕ → ℕ}

theorem sharedPair_printed (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (ha : Fast A) (hm : Fast M) (hn : Fast n) (hf : Fast f) (hg : Fast g)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => sharedPair V (N q) (D q) (A q) (M q) (n q) (f q) (g q)) := by
  have hp := bits_fast hN
  have htag := registers_fast.comp hm
  have hw := nplus htag (two_span_fast hp hn hm hf hg)
  exact menu_printed (n:=n) (j:=fun q => twoEntry (f q) (g q))
    hv hN hD hp hw ha hm (twoCount_small hf hg) (twoEntry_fast hf hg) hM
    (fun _ => twoCount_pos _ _) (fun _ => two_nodup _ _)
    (fun q => JobMap.prefixed _ _ (registers (M q))) htag
    (fun q => shift_room (M q) _ _)

theorem sharedPair_run (V : ℕ → Σ n, Circuit n) (N D A M n f g : ℕ)
    (x : Space (sharedPair V N D A M n f g).1) :
    run (sharedPair V N D A M n f g).2 x =
      run (program V N D A (pairJobs M (bits N) n f g)) x :=
  paddedProgram_run V N D A (shift_room M _ _) _ _

theorem pairJobs_tags (M p n f g : ℕ) :
    (pairJobs M p n f g).map Job.tag =
      (orderedTable M (two f g)).map InteractionLayerRoute.Slot.key := by
  rw [pairJobs,shift_tags,tableJobs_tag]

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Layer
section

/-! A circuit family indexed only by public parameters. Both bills,
length, and coherent action are for the same family at all rates.
Classical selection here establishes existence and has no printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model (Circuit)
open InteractionLayerNext
open QueryPulseThreshold (base digits)

theorem points (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ExistsAt V t N₀ (degree t) := by
  obtain ⟨B,_,hs⟩ := sector
  refine ⟨⌈B⌉₊,?_⟩
  intro N hn M d w D a b lib G R δ h c hc _ _ hG hV
  have hN := (base hV.1).1
  have hB : B ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hc' : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,hd,hj,hD,_⟩ := hc
  change 0 < d at hd
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  have hw : Nat.clog 2 d ≤ N^2 := Nat.le_of_succ_le (digits hV.1 (by
    rw [one_mul]
    exact (Nat.cast_le.mpr hj).trans hD : (d:ℝ) ≤ Real.exp (1*N))).1
  by_cases hd₁ : d = 1
  · have hu := idle_layer V lib N M d w D a b R (degree t) (degree_ge t).1 hN hw
      (.inr (.inl hd₁))
    exact ⟨idle M d,[],hu.1,fun hi => (hu.2.2 hi).1⟩
  have hd₂ : 2 ≤ d := by omega
  have hu := hs hB hd₂ hc' ht hG hV
  obtain ⟨v,l,htr,_,ha⟩ := close hV hd₂ hj (Real.exp_pos _) hu
  have hh : G ≤ N^degree t := hG.trans (Nat.pow_le_pow_right (by omega) (degree_ge t).2)
  have hj' : (G:ℝ) ≤ (N:ℝ)^degree t := by exact_mod_cast hh
  exact ⟨v,l,htr.mono (price hN hw M t)
    (mul_le_mul_of_nonneg_left hj' (by positivity)),fun _ => ha⟩

theorem layer (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ∃ T, Layer61 V T t N₀ (degree t+t+1) ∧ Rows52 V T t N₀ (degree t+t+1) := by
  obtain ⟨N₀,h⟩ := points V ht
  exact ⟨N₀,choose_layer (degree_ge t).1 ht h⟩

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Prefix
section

/-! # An addressed forward scan writing the last non-query record at every position -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {w : ℕ} {A : DataBank} {f : ℕ → ℕ} {v : ℕ → Bool}

def scanAddr (n w i : ℕ) := n+2+4*w*i
def scanBank (n w i : ℕ) := moved (scanAddr n w i)
def scanPrev (n w i : ℕ) :=
  if i = 0 then fixedWord n 0 else scanBank n w (i-1)
def scanRows (n w : ℕ) (f : ℕ → ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (4*w) (fun i => moveRows (scanAddr n w i) (f i) (scanPrev n w i) (A i)))
def scanCost (m w : ℕ) := 2+4*w*m

theorem scanAddr_step (n w i : ℕ) : scanAddr n w (i+1) = scanAddr n w i+4*w := by
  simp only [scanAddr,Nat.mul_succ,Nat.add_assoc]

theorem prev_safe (n w i : ℕ) : Accepts (scanAddr n w i) w (scanPrev n w i) := by
  cases i with
  | zero => simpa only [scanAddr,Nat.mul_zero,Nat.add_zero,scanPrev,if_true] using fixedWord_safe n 0 w
  | succ i =>
    rw [scanAddr_step,scanPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact moved_before _ _

theorem scan_safe (hA : Available (n+2) m w A) (hf : Accepts (n+2) m f) :
    Live n (scanCost m w) (scanRows n w f A) := by
  apply concat_safe (firstPair_safe n)
  apply tile_safe
  intro i hi
  exact move_safe (prev_safe n w i) ((hA i hi).weaken (Nat.le_add_right _ _))
    ((hf i hi).trans_le (Nat.le_add_right _ _))

theorem scan_before (n m w : ℕ) : Available (n+scanCost m w) m w (scanBank n w) := by
  intro i hi
  refine (moved_before _ _).weaken ?_
  rw [scanAddr,scanCost,← Nat.add_assoc n 2,Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem scan_row (h : Runs n (scanCost m w) (scanRows n w f A) v) (i : ℕ) (hi : i < m) :
    Runs (scanAddr n w i) (4*w) (moveRows (scanAddr n w i) (f i) (scanPrev n w i) (A i)) v :=
  tile_run (concat_run h).2 i hi

theorem scan_action {x : ℕ → ℕ} (h : Runs n (scanCost m w) (scanRows n w f A) v)
    (ht : ∀ i < m, v (f i) = true → x (i+1) = x i)
    (hf : ∀ i < m, v (f i) = false → Encodes v w (A i) (x (i+1))) (hz : x 0 = 0)
    (i : ℕ) (hi : i < m) : Encodes v w (scanBank n w i) (x (i+1)) := by
  induction i with
  | zero =>
    intro j hj
    rw [scanBank,move_action (scan_row h _ hi) j hj]
    cases he : v (f 0) with
    | false => exact hf 0 hi he _ hj
    | true =>
      rw [ht 0 hi he,hz]
      exact fixedWord_run (firstPair_run (concat_run h).1) 0 w _ hj
  | succ i ih =>
    intro j hj
    rw [scanBank,move_action (scan_row h _ hi) j hj]
    cases he : v (f i.succ) with
    | false => exact hf _ hi he _ hj
    | true =>
      rw [ht _ hi he,scanPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
      exact ih (by omega) _ hj

variable {l d z : ℕ → ℕ}
theorem scanCost_fast (hz : Fast z) (hd : Fast d) :
    Fast (fun q => scanCost (z q) (d q)) :=
  nplus (fast_const 2) (nprod (nprod (fast_const 4) hd) hz)

theorem scanAddr_fast (hl : Fast l) (hd : Fast d) (hz : Fast z) :
    Fast (fun q => scanAddr (l q) (d q) (z q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (nprod (fast_const 4) hd) hz)

theorem scanBank_fast (hl : Fast l) (hd : Fast d) :
    BinaryBank (fun q => scanBank (l q) (d q)) :=
  fun {_} hi {_} hj => moved_fast (scanAddr_fast hl hd hi) hj

theorem scanPrev_fast (hl : Fast l) (hd : Fast d) :
    BinaryBank (fun q => scanPrev (l q) (d q)) := by
  intro i hi j hj
  simp only [scanPrev,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hl (fast_const 0) hj)
    (scanBank_fast hl hd (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem scanRows_fast {B : ℕ → DataBank} {F : ℕ → ℕ → ℕ}
    (hl : Fast l) (hd : Fast d) (hf : TableBits F) (hB : BinaryBank B) :
    TableRows (fun q => scanRows (l q) (d q) (F q) (B q)) := by
  intro i hi
  let body := fun q j => moveRows (scanAddr (l q) (d q) j) (F q j) (scanPrev (l q) (d q) j) (B q j)
  apply concat_fast (g:=fun q => tile (4*d q) (body q)) (fast_const 2) firstPair_fast _ hi
  intro u hu
  apply tile_fast (f:=body) (nprod (fast_const 4) hd) hu
  intro j k hj hk
  exact move_fast (scanAddr_fast hl hd hj) (hf hj) (scanPrev_fast hl hd hj) (hB hj) hk

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Depth
section

/-! Print the shared physical pulse for one bisection depth, including
the unchanged length register. Depth zero covers a single alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open SmallCycleControl (registers)
open InteractionLayerShare (sizes)

def widthsAt (d e : ℕ) := two (lowerSize d e) (upperSize d e)

theorem widthsAt_perm {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (widthsAt d e).Perm (sizes d e).toList := by
  rw [sizes_exact hd he,← two_finset]
  exact (List.toFinset_toList (two_nodup _ _)).symm

theorem widthsAt_root {d : ℕ} (hd : 0 < d) : widthsAt d 0 = [d] := by
  simp [widthsAt,two_eq,lowerSize,upperSize,max_eq_right (show 1 ≤ d from hd),Nat.sub_add_cancel hd]

theorem widthsAt_valid {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (widthsAt d e).Nodup ∧ (widthsAt d e).length ≤ 2 ∧
      ∀ j ∈ widthsAt d e, 0 < j ∧ j ≤ d :=
  ⟨two_nodup _ _,two_length _ _,fun j hj =>
    InteractionLayerShare.sizes_bound d e j (Finset.mem_toList.mp ((widthsAt_perm hd he).mem_iff.mp hj))⟩

theorem tags_exact (M p n : ℕ) {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    ((pairJobs M p n (lowerSize d e) (upperSize d e)).map Job.tag).Perm
      (QueryCapacity.requests M (sizes d e)) := by
  rw [pairJobs_tags,← InteractionLayerRoute.table_map]
  exact (ordered_perm M (widthsAt_perm hd he)).map _

def depthGrid (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ) : Σ n, Circuit n :=
  sharedPair V N D (M*N^t) M n (lowerSize d e) (upperSize d e)

theorem depthGrid_run (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ)
    (x : Space (depthGrid V t N D M d e n).1) :
    run (depthGrid V t N D M d e n).2 x =
      run (program V N D (M*N^t)
        (pairJobs M (bits N) n (lowerSize d e) (upperSize d e))) x :=
  sharedPair_run _ _ _ _ _ _ _ _ _

theorem depthGrid_printed {V : ℕ → Σ n, Circuit n} {N D M d e n : ℕ → ℕ}
    (hv : Printed V) (t : ℕ) (hN : Fast N) (hD : Fast D)
    (hm : Fast M) (hd : Fast d) (he : Fast e) (hn : Fast n)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => depthGrid V t (N q) (D q) (M q) (d q) (e q) (n q)) :=
  sharedPair_printed hv hN hD (nprod hm (npow hN t)) hm hn
    (lowerSize_fast hd he) (upperSize_fast hd he) hM

def pulseKey (q e n : ℕ) := Nat.pair q (Nat.pair e n)

theorem pulseKey_fast {q e n : ℕ → ℕ} (hq : Fast q) (he : Fast e) (hn : Fast n) :
    Fast (fun z => pulseKey (q z) (e z) (n z)) :=
  OriginalAlphabet.Hot.Actual.pair_nat hq (OriginalAlphabet.Hot.Actual.pair_nat he hn)

def pulsePrinter (V : ℕ → Σ n, Circuit n) (t z : ℕ) : Σ n, Circuit n :=
  let q := z.unpair.1
  depthGrid V t (reqN q) (reqD q) (reqM q - 1 + 1) (reqd q)
    z.unpair.2.unpair.1 z.unpair.2.unpair.2

theorem pulsePrinter_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (pulsePrinter V t) := by
  have hq := TMPair.unpair.fst
  have hz := TMPair.unpair.snd
  have hm := nat_sub.comp (reqM_fast.pair (fast_const 1))
  have hc : Fast (fun q => reqM q - 1 + 1) := nplus hm (fast_const 1)
  have ht := depthGrid_printed (N:=fun z => reqN z.unpair.1) (D:=fun z => reqD z.unpair.1)
    (M:=fun z => reqM z.unpair.1 - 1 + 1) (d:=fun z => reqd z.unpair.1)
    (e:=fun z => z.unpair.2.unpair.1) (n:=fun z => z.unpair.2.unpair.2)
    hv t (reqN_fast.comp hq) (reqD_fast.comp hq) (hc.comp hq)
    (reqd_fast.comp hq) (hq.comp hz) (hz.comp hz) (fun _ => Nat.succ_pos _)
  exact ht

theorem pulsePrinter_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b e n : ℕ)
    (hM : 0 < M) :
    pulsePrinter V t (pulseKey (request N M d w D a b) e n) =
      depthGrid V t N D M d e n := by
  simp [pulsePrinter,pulseKey,Nat.sub_add_cancel hM]

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Delivery
section

/-! Three concrete banks, each shared over all positive lengths and the
    vacuum. The machine sees only the ordered list and public dimensions. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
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

theorem ordered_one (M d : ℕ) : (orderedTable M (two d d)).Perm (table M {d}) :=
  ordered_perm M (by simp [two_eq])

theorem shared_turns (hi : Installed V lib N M D G R δ) (hA : M*G ≤ A)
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
    delivered V lib N M d D G R A δ (sharedPair V N D A M n d d).2
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by
  intro hjs enc
  exact padded_shared_error hi hA hd hD (by simp)
    (by intro j hj; obtain rfl := Finset.mem_singleton.mp hj; exact ⟨hd,le_rfl⟩)
    (orderedNodup M hjs) (ordered_one M d)
    (turns (bits N) (ordered_one M d) e blank τ ht (hd.trans_le hD) h he hw tag v hv) (shift_room M _ _) a

open QueryKey QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {f g : ℕ} {rs : QueryKey.Layer (Sites M) d}
  (hi : Installed V lib N M D G R δ) (hA : M*G ≤ A)
  (hd : 0 < d) (hD : d ≤ D)
  (hsize : ∀ j ∈ ({f,g} : Finset ℕ), 0 < j ∧ j ≤ d)
  (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hr : Cuts rs)
  (hj : ∀ r ∈ rs, r.1.I.card ∈ ({f,g} : Finset ℕ))
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n) (u : X × Positive M → QueryFlow.Sector (sector e rs w))
  (a : X → ℂ)

theorem ordered_pair (M f g : ℕ) : (orderedTable M (two f g)).Perm (table M {f,g}) := by
  apply ordered_perm
  rw [← two_finset f g]
  exact (List.toFinset_toList (two_nodup f g)).symm

theorem two_card (f g : ℕ) : ({f,g} : Finset ℕ).card ≤ 2 := by
  rw [← two_finset f g]
  exact (List.toFinset_card_le _).trans (two_length f g)

include hi hA hd hD hsize hl hr hj hw ht

theorem shared_cuts :
    let enc := realize (bits N) (cutWidth n M d) (orderedNodup M (two_nodup f g))
      (ordered_pair M f g)
    delivered V lib N M d D G R A δ (sharedPair V N D A M (cutWidth n M d) f g).2
      (collect a fun x => enc (cutFrame (bits N) (clocks (τ x)) e rs m {f,g}
        (tag x) (QueryFlow.embed e _ (u x))))
      (collect a fun x => enc (cutFrame (bits N) (clocks (τ x)) e rs m {f,g}
        (tag x) (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by
  exact padded_shared_error hi hA hd hD (two_card f g)
    hsize (orderedNodup M (two_nodup f g)) (ordered_pair M f g)
    (cuts (bits N) e hl hr (fun j h => (hsize j h).1) hj hw τ ht tag u (ordered_pair M f g))
    (shift_room M _ _) a

theorem shared_middle (i : Fin 3) :
    let enc := realize (bits N) (cutWidth n M d) (orderedNodup M (two_nodup f g))
      (ordered_pair M f g)
    let v (x : X × Positive M) := rotation (field rs) (-QuerySegments.sample i)
      (QueryFlow.embed e _ (u x))
    delivered V lib N M d D G R A δ (sharedPair V N D A M (cutWidth n M d) f g).2
      (collect a fun x => enc (cutFrame (bits N) (clocks (-τ x)) e rs m {f,g} (tag x) (v x)))
      (collect a fun x => enc (cutFrame (bits N) (clocks (-τ x)) e rs m {f,g}
        (tag x) (QueryPrecision.evolution (hamiltonian rs) D (-τ x) (v x)))) := by
  exact padded_shared_error hi hA hd hD (two_card f g)
    hsize (orderedNodup M (two_nodup f g)) (ordered_pair M f g)
    (middle (bits N) e hl hr (fun j h => (hsize j h).1) hj hw τ ht tag u (ordered_pair M f g) i)
    (shift_room M _ _) a

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Voucher Width
section

/-! The actual circuit admits a binary-computable width on every key.
No additional slot or ordinary gate is introduced. This establishes the
width field of Printed independently of gate-list enumeration. -/
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model Model.Generation EffectiveLibraryBits
open InteractionLayerNext SmallUniform
open scoped Classical

def room (e q : ℕ) := reqM q * reqN q ^ e

def fit (v : Σ n, Circuit n) (B : ℕ) : Circuit B :=
  if h : v.1 ≤ B then widen h v.2 else []

def fixed (T : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  ⟨room e q, fit (T q) (room e q)⟩

theorem room_fast (e : ℕ) : Fast (room e) :=
  nprod reqM_fast (npow reqN_fast e)

theorem room_at (e N M d w D a b : ℕ) :
    room e (request N M d w D a b) = M*N^e := by
  rw [room,reqM_request,reqN_request]

theorem fit_exact (v : Σ n, Circuit n) {B : ℕ} (h : v.1 ≤ B) :
    (⟨B,fit v B⟩ : Σ n, Circuit n) = ⟨B,widen h v.2⟩ ∧
    (fit v B).length = v.2.length := by
  rw [fit,dif_pos h]
  exact ⟨rfl,widen_length h _⟩

theorem fixed_exact (T : ℕ → Σ n, Circuit n) {e N M d w D a b : ℕ}
    (h : (T (request N M d w D a b)).1 ≤ M*N^e) :
    let q := request N M d w D a b
    fixed T e q = ⟨M*N^e,widen h (T q).2⟩ ∧ (fixed T e q).2.length = (T q).2.length := by
  dsimp only [fixed]
  rw [room_at]
  exact fit_exact _ h

theorem fixed_layer {V T : ℕ → Σ n, Circuit n} {t N₀ e : ℕ}
    (ht : Layer61 V T t N₀ e) : Layer61 V (fixed T e) t N₀ e := by
  intro N hn M d w D a b lib G R δ h c hv hb hB hg hi
  obtain ⟨⟨l,tr⟩,hl,ha⟩ := ht N hn M d w D a b lib G R δ hv hb hB hg hi
  have hw : (T (request N M d w D a b)).1 ≤ M*N^e := tr.1
  have he := (fixed_exact T hw).1
  unfold InteractionLayerNext.request at he hw
  dsimp only
  rw [he]
  have hp := tr.pad hw le_rfl
  refine ⟨⟨l,hp⟩,?_,?_⟩
  · dsimp only
    rw [widen_length]
    exact hl
  intro hd
  have hx := (ha hd).1.pad hw
  exact ⟨hx,(billed_change hp hi hv.2.2.2.2.2.2.2.2.1 hx).2⟩

theorem binary_width (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
      Layer61 V T t N₀ e ∧ Rows52 V T t N₀ e := by
  obtain ⟨N₀,T,h,_⟩ := layer V ht
  have hf := fixed_layer h
  exact ⟨N₀,_,_,room_fast _,fun _ => rfl,hf,hf.rows52⟩

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Recent
section

/-! # The scan selects exactly the last update in SortedJoin's sorted prefix at every record -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input Found Row stream key row updateBit scanAt)
open PrefixCircuit (recent accumulated update)
variable {a b : ℕ} {A : DataBank} {v : ℕ → Bool} {x : Input a b m} {σ : Equiv.Perm (Fin m)}

def reportWidth (a b : ℕ) := b+(a+1)
def reportNumber (y : Found a b) := field b (field a y.1.toNat y.2.1.val) y.2.2.val
def recentNumber (x : Input a b m) (i : ℕ) :=
  reportNumber (recent (SortedJoin.empty a b) (stream x) i)

theorem report_bound (y : Found a b) : reportNumber y < 2^reportWidth a b :=
  field_bound (field_bound (by cases y.1 <;> decide : y.1.toNat < 2^1) y.2.1.isLt) y.2.2.isLt

theorem last_number (x : Input a b m) (i : ℕ) :
    recentNumber x (i+1) = reportNumber (scanAt x i) := rfl

theorem origin_zero (x : Input a b m) : recentNumber x 0 = 0 := by
  simp [recentNumber,recent,accumulated,reportNumber,SortedJoin.empty,field]

def recordFlag (b m : ℕ) (A : DataBank) (i : ℕ) := keyBank b m A i 0
def writeReport (n m a b : ℕ) (A : DataBank) (i : ℕ) :=
  joinAt b (A i) (joinAt a (beyond 1 (keyBank b m A i)) (fixedWord n 1))

theorem plainKey {B : ℕ → ℕ} {u : RoutingRecord.Word (a+1)}
    (h : Encodes v (a+1) B u.val) : Encodes v a (beyond 1 B) (key u).val := by
  intro i hi
  rw [beyond,h _ (by omega)]
  change u.val.testBit (1+i) = (u.val / 2^1).testBit i
  rw [Nat.testBit_div_two_pow,Nat.add_comm 1 i]

theorem flag_value (h : StableValues v x σ A) (i : Fin m) :
    v (recordFlag b m A i.val) = (x (σ i)).1.val.testBit 0 :=
  (h i).2.2 _ (Nat.succ_pos _)

theorem scan_skip (hs : SortedBy x σ) (h : StableValues v x σ A) (i : Fin m)
    (hu : v (recordFlag b m A i.val) = true) :
    recentNumber x (i.val+1) = recentNumber x i.val := by
  rw [flag_value h i] at hu
  rw [recentNumber,recent,accumulated,SortedJoin.stream_tag x i (σ i) (hs i),PrefixCircuit.update]
  simp only [updateBit,hu,Bool.not_true,Bool.false_eq_true,if_false]
  rfl

theorem scan_new (hs : SortedBy x σ) (h : StableValues v x σ A) (hz : FixedPair v n)
    (i : Fin m) (hu : v (recordFlag b m A i.val) = false) :
    Encodes v (reportWidth a b) (writeReport n m a b A i.val) (recentNumber x (i.val+1)) := by
  rw [flag_value h i] at hu
  rw [recentNumber,recent,accumulated,SortedJoin.stream_tag x i (σ i) (hs i),PrefixCircuit.update]
  simp only [row,reportNumber,updateBit,hu,Bool.not_false,if_true,Bool.toNat_true]
  exact join_value (x (σ i)).2.isLt (h i).1
    (join_value (key (x (σ i)).1).isLt (plainKey (u:=(x (σ i)).1) (h i).2.2)
      (fixedWord_run hz 1 1))

def recentRows (n m a b : ℕ) (A : DataBank) :=
  scanRows n (reportWidth a b) (recordFlag b m A) (writeReport n m a b A)
def recentCost (m a b : ℕ) := scanCost m (reportWidth a b)
def recentBank (n a b : ℕ) := scanBank n (reportWidth a b)

theorem recent_action (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v) (i : Fin m) :
    Encodes v (reportWidth a b) (recentBank n a b i.val) (reportNumber (scanAt x i.val)) :=
  scan_action (x:=recentNumber x) he (fun j hj => scan_skip hs h ⟨j,hj⟩)
    (fun j hj => scan_new hs h (firstPair_run (concat_run he).1) ⟨j,hj⟩)
    (origin_zero x) _ i.isLt

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Direction
section

/-! A single binary input selects forward, inverse, conjugate, or
inverse conjugate, with the same physical depth and scratch bank. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open OriginalAlphabet.Hot.Actual (pair_nat bool_nat)

def reflectCall (v : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩

def undoCall (v : Σ n, Circuit n) : Σ n, Circuit n := ⟨v.1,dagger v.2⟩

def selectCall (v : Σ n, Circuit n) (c b : Bool) : Σ n, Circuit n :=
  let w := if c then reflectCall v else v
  if b then undoCall w else w

theorem selectCall_width (v : Σ n, Circuit n) (c b : Bool) :
    (selectCall v c b).1 = v.1 := by
  cases c <;> cases b <;> rfl

theorem selectCall_length (v : Σ n, Circuit n) (c b : Bool) :
    (selectCall v c b).2.length = v.2.length := by
  cases c <;> cases b <;> simp [selectCall,undoCall,reflectCall,dagger_cost]

theorem undoCall_printed {U : ℕ → Σ n, Circuit n} (hu : Printed U) :
    Printed (fun q => undoCall (U q)) :=
  ⟨hu.1,hu.2.2,TMAdjoint.uniform_dagger hu.2.2⟩

theorem selectCall_printed {U : ℕ → Σ n, Circuit n} {c b : ℕ → Bool}
    (hu : Printed U) (hc : Fast c) (hb : Fast b) :
    Printed (fun q => selectCall (U q) (c q) (b q)) := by
  have h := pick_printed hc (star_printed hu) hu
  exact pick_printed hb (undoCall_printed h) h

def selectKey (q : ℕ) (c b : Bool) := Nat.pair q (Nat.pair c.toNat b.toNat)

theorem selectKey_fast {q : ℕ → ℕ} {c b : ℕ → Bool}
    (hq : Fast q) (hc : Fast c) (hb : Fast b) :
    Fast (fun z => selectKey (q z) (c z) (b z)) :=
  pair_nat hq (pair_nat (bool_nat.comp hc) (bool_nat.comp hb))

def selectPrinter (V : ℕ → Σ n, Circuit n) (t z : ℕ) : Σ n, Circuit n :=
  selectCall (pulsePrinter V t z.unpair.1)
    (decide (z.unpair.2.unpair.1 = 1)) (decide (z.unpair.2.unpair.2 = 1))

theorem selectPrinter_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (selectPrinter V t) := by
  have h := TMPair.unpair.snd
  exact selectCall_printed ((pulsePrinter_printed hv t).reindex TMPair.unpair.fst)
    (EffectiveLibraryBinary.nat_eq.comp ((TMPair.unpair.fst.comp h).pair (fast_const 1)))
    (EffectiveLibraryBinary.nat_eq.comp ((h.comp h).pair (fast_const 1)))

theorem selectPrinter_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b e n : ℕ)
    (c inv : Bool) (hM : 0 < M) :
    selectPrinter V t (selectKey (pulseKey (request N M d w D a b) e n) c inv) =
      selectCall (depthGrid V t N D M d e n) c inv := by
  rw [selectPrinter,selectKey,Nat.unpair_pair]
  simp only [Nat.unpair_pair,pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ hM]
  cases c <;> cases inv <;> rfl

/-- The outer input remains exactly the seven-field request. Any local
indices computed from it are paired only internally. -/
def onRequest (V : ℕ → Σ n, Circuit n) (t : ℕ) (e n : ℕ → ℕ) (c b : ℕ → Bool) (q : ℕ) :=
  selectPrinter V t (selectKey (pulseKey q (e q) (n q)) (c q) (b q))

theorem onRequest_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ)
    {e n : ℕ → ℕ} {c b : ℕ → Bool} (he : Fast e) (hn : Fast n) (hc : Fast c) (hb : Fast b) :
    Printed (onRequest V t e n c b) := by
  have hq := pulseKey_fast (fast_id (α:=ℕ)) he hn
  exact (selectPrinter_printed hv t).reindex (selectKey_fast hq hc hb)

theorem onRequest_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b : ℕ)
    (e n : ℕ → ℕ) (c inv : ℕ → Bool) (hM : 0 < M) :
    let q := request N M d w D a b
    onRequest V t e n c inv q = selectCall (depthGrid V t N D M d (e q) (n q)) (c q) (inv q) := by
  intro q
  exact selectPrinter_eq V t N M d w D a b (e q) (n q) (c q) (inv q) hM

theorem constant_request_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V)
    (t e n : ℕ) (c inv : Bool) :
    Printed (onRequest V t (fun _ => e) (fun _ => n) (fun _ => c) (fun _ => inv)) :=
  onRequest_printed hv t (fast_const e) (fast_const n) (fast_const c) (fast_const inv)

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Depth
section

/-! One printed depth of the bisection, with a separate rectangle list,
    parent sector, orientation and pulse time on each input branch. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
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

theorem Runs.pointwise {l : List (Job n p)} {x y : X → Space n}
    (h : ∀ i, Runs D l (fun _ : Unit => x i) (fun _ => y i)) :
    Runs D l x y := by
  induction l generalizing x with
  | nil =>
    change x = y
    funext i
    exact congrFun (show (fun _ : Unit => x i) = fun _ => y i from h i) ()
  | cons u l ih =>
    simp only [Runs] at h
    choose z hz hs using h
    refine ⟨fun i => z i (),fun i => hz i (),ih ?_⟩
    intro i
    have he : (fun _ : Unit => z i ()) = z i := by funext j; cases j; rfl
    rw [he]
    exact hs i

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem depth_cut :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by
  intro ho enc
  refine padded_shared_error hi (Nat.mul_le_mul_left M hg) hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  exact cuts (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho

theorem depth_middle (k : Fin 3) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    let v (i : X × Positive M) := rotation (field (rs i)) (-QuerySegments.sample k)
      (QueryFlow.embed (e i) _ (u i))
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (v i)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (-τ i) (v i)))) := by
  intro ho enc v
  refine padded_shared_error hi (Nat.mul_le_mul_left M hg) hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  exact middle (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho k

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Depth
section

/-! The printed depth schedule carries the length register unchanged.
Its two possible alphabet sizes share each query slot across all lengths. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open SmallCycleControl (registers)
open Slot (pairJobs sharedPair depthGrid pulseKey pulsePrinter)
variable {t e f A : ℕ}

namespace Installed

theorem shared_pair (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hj : ∀ j ∈ Slot.two f g, 0 < j ∧ j ≤ d) (n : ℕ) (hA : M*G ≤ A) :
    let u := sharedPair V N D A M n f g
    let B := registers M+n+A+capBill M*(2+G)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*G) u l) ∧
      u.2.length ≤ capBill M*(2+G*(1+R)) := by
  obtain ⟨hq,hw,hm⟩ :=
    h.table_terms hd hD (Slot.two_nodup f g) (Slot.two_length f g) hj n
  rw [Slot.tableJobs_tag] at hq hw
  have ha : Suitable M d ((pairJobs M (slotBits N) n f g).map Slot.Job.tag) := by
    rw [Slot.pairJobs_tags]
    exact hq
  obtain ⟨⟨l,ht⟩,hl⟩ := h.padded_trace hA hd hD (Slot.shift_room M _ A) _ ha
  rw [Slot.pairJobs_tags] at ht hl
  refine ⟨⟨l,ht.mono (max_le ?_ ?_) le_rfl⟩,hl.trans (Nat.mul_le_mul_right _ hw)⟩
  · rw [mul_add (capBill M)]
    omega
  · exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_add_left _ _)

theorem depth_trace (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (he : e ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    let u := depthGrid V t N D M d e n
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
      u.2.length ≤ B*(1+R) := by
  have hk := h.2.2.1 d hd hD
  have hM := hk.sites
  have hN := (QueryPulseThreshold.base h.1).1
  have he' : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hm
  have hb := padded_budget hN (QueryPulseThreshold.digits h.1 he').1 hg hn
  have hu : G ≤ N^(t+6) := hg.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : registers M + n + M*N^t + capBill M*(2+G) ≤ M*N^(t+6) := by
    have hr : registers M ≤ 2*M := by
      change Nat.clog 2 (M+1)+1 ≤ _
      have hcl : Nat.clog 2 (M+1) ≤ M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
      omega
    have hp : M ≤ M*N^(t+5) := Nat.le_mul_of_pos_right _ (by
      have : 0 < N := by omega
      positivity)
    calc
      _ ≤ M*N^(t+5)*4 := by omega
      _ ≤ M*N^(t+5)*N := Nat.mul_le_mul_left _ hN
      _ = M*N^(t+6) := by rw [mul_assoc,pow_succ N (t+5)]
  obtain ⟨⟨l,ht⟩,_⟩ := h.shared_pair (f:=lowerSize d e) (g:=upperSize d e)
    hd hD (Slot.widthsAt_valid hd he).2.2 n (Nat.mul_le_mul_left M hg)
  have hh : max 1 ((M:ℝ)/D)*G ≤ max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have ht' := ht.mono hc hh
  exact ⟨⟨l,ht'⟩,ht'.length hk.prices⟩

end Installed

/-- The very same two-sided binary printer meets all budgets throughout
the shared pulse at any legal depth and any spectator width in range. -/
theorem pulse_printer_trace (hV : Printed V) (t : ℕ) :
    Printed (pulsePrinter V t) ∧
      ∀ N M d w D a b e n : ℕ, ∀ lib G R δ,
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n ≤ M*N^t →
      let u := pulsePrinter V t (pulseKey (request N M d w D a b) e n)
      let B := M*N^(t+6)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
        u.2.length ≤ B*(1+R) := by
  refine ⟨Slot.pulsePrinter_printed hV t,?_⟩
  intro N M d w D a b e n lib G R δ h hd hD he hm hg hn
  rw [Slot.pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ (h.2.2.1 d hd hD).sites]
  exact h.depth_trace hd hD he hm hg hn

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Recent TM
section

/-! # All fields of the prefix scan are safe and computable on their binary indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
variable {a b : ℕ} {A : DataBank}

def BookReady (n a b m : ℕ) (A : DataBank) := Available n m (packedSize a b m+1) A

theorem fields_ready (h : BookReady n a b m A) (i : ℕ) (hi : i < m) :
    Accepts n b (A i) ∧ Accepts n (bits (m+1)) (placeBank b A i) ∧
      Accepts n a (keyBank b m A i) := by
  have he := h i hi
  unfold packedSize at he
  have hf := split_safe (split_safe he).1
  exact ⟨hf.1,split_safe hf.2⟩

theorem recent_safe (h : BookReady n (a+1) b m A) :
    Live n (recentCost m a b) (recentRows n m a b A) := by
  apply scan_safe
  · intro i hi
    obtain ⟨hy,_,hk⟩ := fields_ready h i hi
    have hb : Accepts n (1+a) (keyBank b m A i) := Nat.add_comm a 1 ▸ hk
    exact join_safe (hy.weaken (Nat.le_add_right _ _))
      (join_safe ((split_safe hb).2.weaken (Nat.le_add_right _ _)) (fixedWord_safe n 1 1))
  · intro i hi
    exact ((fields_ready h i hi).2.2 0 (Nat.succ_pos _)).trans_le (Nat.le_add_right _ _)

theorem recent_before (n a b m : ℕ) :
    Available (n+recentCost m a b) m (reportWidth a b) (recentBank n a b) :=
  scan_before _ _ _

variable {l z e d : ℕ → ℕ} {B : ℕ → DataBank}

theorem placeBank_fast (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => placeBank (d q) (B q)) :=
  fun {_} hi => beyond_fast hd (hb hi)
theorem keyBank_fast (hd : Fast d) (hz : Fast z) (hb : BinaryBank B) :
    BinaryBank (fun q => keyBank (d q) (z q) (B q)) :=
  fun {_} hi => beyond_fast (index_fast.comp (succ_fast.comp hz)) (placeBank_fast hd hb hi)
theorem recordFlag_fast (hd : Fast d) (hz : Fast z) (hb : BinaryBank B) :
    TableBits (fun q => recordFlag (d q) (z q) (B q)) :=
  fun {_} hi => keyBank_fast hd hz hb hi (fast_const 0)
theorem reportWidth_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => reportWidth (e q) (d q)) := nplus hd (succ_fast.comp he)
theorem writeReport_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => writeReport (l q) (z q) (e q) (d q) (B q)) :=
  fun {_} hi => joinAt_fast hd (hb hi)
    (joinAt_fast he (beyond_fast (fast_const 1) (keyBank_fast hd hz hb hi)) (fixedWord_fast hl (fast_const 1)))
theorem recentRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => recentRows (l q) (z q) (e q) (d q) (B q)) :=
  fun {_} hi => scanRows_fast hl (reportWidth_fast he hd) (recordFlag_fast hd hz hb)
    (writeReport_fast hl hz he hd hb) hi
theorem recentBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => recentBank (l q) (e q) (d q)) :=
  fun {_} hi => scanBank_fast hl (reportWidth_fast he hd) hi
theorem recentCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => recentCost (z q) (e q) (d q)) := scanCost_fast hz (reportWidth_fast he hd)

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Slot Precision
section

/-! The public query key, price and norm guarantee of a printed depth.
    Its power of N covers the length label and the entire compact bank,
    including work wires, all slots, and all copies of physical calls. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open SmallCycleControl (registers)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

def tolerance (N : ℕ) :=
  Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)

def certifies (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D R t : ℕ)
    (u : Σ n, Circuit n) (x y : X → Space n) : Prop :=
  let B := M*N^(t+6)
  (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
  u.2.length ≤ B*(1+R) ∧
  ∃ hn : n ≤ u.1, ∀ i, ‖x i‖ = ‖y i‖ ∧
    ‖run u.2 (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ tolerance N * ‖x i‖ ∧
    ‖run (dagger u.2) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ tolerance N * ‖y i‖

theorem delivered_certifies (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    {x y : X → Space n} {c : Circuit (n + M*N^t)}
    (ht : ∃ l, Trace V lib N M d D (M*N^(t+6)) (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6))
      ⟨n + M*N^t, c⟩ l)
    (h : delivered V lib N M d D G R (M*N^t) δ c x y) :
    certifies V lib N M d D R t ⟨n+M*N^t, c⟩ x y := by
  have hm' : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hm
  have he' : (d:ℝ) ≤ Real.exp (1*N) := by simpa using he
  obtain ⟨l,ht'⟩ := ht
  refine ⟨⟨l,ht'⟩,ht'.length (hi.2.2.1 d hd hD).prices,Nat.le_add_right _ (M*N^t),?_⟩
  rw [ReachPad_add]
  exact correct_mono h.2.2 (QueryPulseThreshold.precision hi.1 hm' he' (hd.trans_le hD) hi.2.1)

theorem depth_precision (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N) (hn : n ≤ M*N^t)
    {x y : X → Space (registers M + span (bits N) n (orderedTable M (widthsAt d b)))}
    (h : delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b n).2 x y) :
    certifies V lib N M d D R t (depthGrid V t N D M d b n) x y := by
  exact delivered_certifies hi hd hD hm he (hi.depth_trace hd hD hb hm hg hn).1 h

theorem printed_cut (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hn : cutWidth n M d ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    {rs : X × Positive M → QueryKey.Layer (Sites M) d}
    (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
    (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
    (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    (tag : X × Positive M → Bits n)
    (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
    (num den : ℕ) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t
      (pulsePrinter V t (pulseKey (request N M d w D num den) b (cutWidth n M d)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by
  intro ho enc
  refine ⟨pulsePrinter_printed hv t,?_⟩
  rw [pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ (hi.2.2.1 d hd hD).sites]
  exact depth_precision hi hg hd hD hb hm he hn (depth_cut hi hg hd hD hb e hl hr hj hw τ ht tag u a)

theorem printed_middle (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hn : cutWidth n M d ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    {rs : X × Positive M → QueryKey.Layer (Sites M) d}
    (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
    (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
    (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    (tag : X × Positive M → Bits n)
    (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
    (num den : ℕ) (k : Fin 3) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    let v (i : X × Positive M) := ModeDecomposition.rotation (InteractionLayerWire.field (rs i))
      (-QuerySegments.sample k) (QueryFlow.embed (e i) _ (u i))
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t
      (pulsePrinter V t (pulseKey (request N M d w D num den) b (cutWidth n M d)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (v i)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (-τ i)
          (v i)))) := by
  intro ho enc v
  refine ⟨pulsePrinter_printed hv t,?_⟩
  rw [pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ (hi.2.2.1 d hd hD).sites]
  exact depth_precision hi hg hd hD hb hm he hn (depth_middle hi hg hd hD hb e hl hr hj hw τ ht tag u a k)

open InteractionLayerRoute (rotating total)
open InteractionLayerEvolve (rects)
open InteractionLayerShare (guarded)
open QuerySegmentsLayer (Full)
open QueryCapacity (Pulse zone)

theorem depthGrid_root (V : ℕ → Σ n, Circuit n) (t N D M n : ℕ) (hd : 0 < d) :
    depthGrid V t N D M d 0 n = sharedPair V N D (M*N^t) M n d d := by
  simp [depthGrid,lowerSize,upperSize,max_eq_right (show 1 ≤ d from hd),Nat.sub_add_cancel hd]

theorem printed_turns (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N) (hn : n ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    {q w : X × Positive M → ℕ} {c : X × Positive M → Bool}
    {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (hef : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X × Positive M → Bits n)
    (v : X × Positive M → Full M d)
    (hvf : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) (a : X → ℂ) (W num den : ℕ) :
    let hjs := two_nodup d d
    let enc := realize (bits N) n (orderedNodup M hjs) (ordered_one M d)
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t (pulsePrinter V t (pulseKey (request N M d W D num den) 0 n))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by
  intro hjs enc
  refine ⟨pulsePrinter_printed hv t,?_⟩
  rw [pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ (hi.2.2.1 d hd hD).sites,depthGrid_root _ _ _ _ _ _ hd]
  have hq := (hi.depth_trace hd hD (Nat.zero_le (Nat.clog 2 d)) hm hg hn).1
  rw [depthGrid_root _ _ _ _ _ _ hd] at hq
  exact delivered_certifies hi hd hD hm he hq
    (shared_turns hi (Nat.mul_le_mul_left M hg) hd hD e blank τ ht h hef hw tag v hvf a)

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Direction
section

/-! Four binary choices on a shared gate list, accounted for in execution order. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (selectCall selectPrinter selectKey pulseKey)

theorem Trace.selectCall {v : Σ n, Circuit n} (h : Trace V lib N M d D B H v l)
    (c inv : Bool) :
    Trace V lib N M d D B H (Slot.selectCall v c inv) (if inv then l.reverse else l) := by
  cases c <;> cases inv
  · exact h
  · exact h.dagger
  · exact h.conjugate
  · exact h.conjugate.dagger

/-- The bill for a base pulse is shared among all four choices. Reversing
the circuit also reverses the physical order of device calls. -/
theorem select_printer_trace (hV : Printed V) (t : ℕ) :
    Printed (selectPrinter V t) ∧
      ∀ N M d w D a b e n : ℕ, ∀ lib G R δ,
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n ≤ M*N^t →
      ∃ l : List ℕ, ∀ c inv : Bool,
      let u := selectPrinter V t (selectKey (pulseKey (request N M d w D a b) e n) c inv)
      let B := M*N^(t+6)
      Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u
        (if inv then l.reverse else l) ∧ u.2.length ≤ B*(1+R) := by
  refine ⟨Slot.selectPrinter_printed hV t,?_⟩
  intro N M d w D a b e n lib G R δ h hd hD he hm hg hn
  obtain ⟨⟨l,ht⟩,_⟩ := h.depth_trace hd hD he hm hg hn
  have hk := h.2.2.1 d hd hD
  refine ⟨l,fun c inv => ?_⟩
  rw [Slot.selectPrinter_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hk.sites]
  exact ⟨ht.selectCall c inv,(ht.selectCall c inv).length hk.prices⟩

open EffectiveLibraryBits

/-- Reindex the very same directed pulses on the seven-field external key. -/
theorem on_request_trace (hV : Printed V) (t : ℕ)
    {e n : ℕ → ℕ} {c inv : ℕ → Bool} (he : Fast e) (hn : Fast n)
    (hc : Fast c) (hi : Fast inv) :
    Printed (Slot.onRequest V t e n c inv) ∧
      ∀ N M d w D a b : ℕ, ∀ lib G R δ,
      let q := request N M d w D a b
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e q ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n q ≤ M*N^t →
      let u := Slot.onRequest V t e n c inv q
      let B := M*N^(t+6)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
        u.2.length ≤ B*(1+R) := by
  refine ⟨Slot.onRequest_printed hV t he hn hc hi,?_⟩
  intro N M d w D a b lib G R δ q h hd hD h₁ h₂ h₃ h₄
  obtain ⟨l,ht⟩ := (select_printer_trace hV t).2 N M d w D a b (e q) (n q) lib G R δ
    h hd hD h₁ h₂ h₃ h₄
  exact ⟨⟨if inv q then l.reverse else l,(ht (c q) (inv q)).1⟩,(ht (c q) (inv q)).2⟩

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Archive
section

/-! # Restore the sorted scan to its original order by sorting on the saved positions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input scanAt predecessor)
variable {a b : ℕ} {A : DataBank} {v : ℕ → Bool} {x : Input a b m} {σ : Equiv.Perm (Fin m)}

theorem perm_ident (e : Equiv.Perm (Fin m)) (h : Monotone e) (i : Fin m) : e i = i := by
  induction i using (wellFounded_lt (α:=Fin m)).induction with
  | h i ih =>
    rcases lt_trichotomy (e i) i with hl | he | hg
    · exact e.injective (ih _ hl)
    · exact he
    · have ha : e.symm i < i := by
        by_contra! hh
        have hk := h hh
        rw [e.apply_symm_apply] at hk
        exact hg.not_ge hk
      have ht := ih _ ha
      rw [e.apply_symm_apply] at ht
      exact (ha.ne ht.symm).elim

def archive (x : Input a b m) (σ : Equiv.Perm (Fin m)) :
    RoutingRecord.Data (bits (m+1)) (reportWidth a b) m := fun i =>
  (⟨(σ i).val,((σ i).isLt.trans (Nat.lt_succ_self _)).trans_le
    (Nat.le_pow_clog (by decide : 1 < 2) _)⟩,⟨reportNumber (scanAt x i.val),report_bound _⟩)

theorem archive_ready (h : BookReady n (a+1) b m A) :
    ReadyRows (n+recentCost m a b) (bits (m+1)) (reportWidth a b) m
      (placeBank b A) (recentBank n a b) :=
  ⟨fun i hi => ((fields_ready h i hi).2.1).weaken (Nat.le_add_right _ _),recent_before _ _ _ _⟩

theorem archive_read (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v) :
    RecordInputs v (archive x σ) (placeBank b A) (recentBank n a b) :=
  fun i => ⟨(h i).2.1,recent_action hs h he i⟩

def archiveCost (m a b : ℕ) := stableCost m (bits (m+1)) (reportWidth a b)
def archiveRows (n m a b : ℕ) (A : DataBank) :=
  stableRows (n+recentCost m a b) m (bits (m+1)) (reportWidth a b) (placeBank b A) (recentBank n a b)
def archiveBank (n m a b : ℕ) (A : DataBank) :=
  stableBank (n+recentCost m a b) m (bits (m+1)) (reportWidth a b) (placeBank b A) (recentBank n a b)

theorem archive_output (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v)
    (hu : Runs (n+recentCost m a b) (archiveCost m a b) (archiveRows n m a b A) v) (i : Fin m) :
    Encodes v (reportWidth a b) (archiveBank n m a b A i.val) (reportNumber (predecessor x i)) := by
  obtain ⟨τ,_,ho,hk,_⟩ := stable_output (archive_read hs h he) hu
  have hm : Monotone (τ.trans σ) := fun i j hij => hk i j hij
  have hi : σ (τ i) = i := perm_ident _ hm i
  have hp := RestoreRouting.restore_perm x (scanAt x) σ hs (τ i)
  rw [hi] at hp
  rw [predecessor,hp]
  exact (ho i).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology History
section

/-! # Every stable predecessor answer in original record order -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input predecessor)
variable {a b : ℕ} {X Y : DataBank} {v : ℕ → Bool} {x : Input a b m}

def historyCost (m a b : ℕ) := stableCost m (a+1) b + (recentCost m a b + archiveCost m a b)
def historyRows (n m a b : ℕ) (X Y : DataBank) :=
  let z := n+stableCost m (a+1) b
  let A := stableBank n m (a+1) b X Y
  concatAt (stableCost m (a+1) b) (stableRows n m (a+1) b X Y)
    (concatAt (recentCost m a b) (recentRows z m a b A) (archiveRows z m a b A))
def historyBank (n m a b : ℕ) (X Y : DataBank) :=
  archiveBank (n+stableCost m (a+1) b) m a b (stableBank n m (a+1) b X Y)

theorem history_safe (h : ReadyRows n (a+1) b m X Y) :
    Live n (historyCost m a b) (historyRows n m a b X Y) :=
  concat_safe (stable_safe h) (concat_safe (recent_safe (stable_before h))
    (stable_safe (archive_ready (stable_before h))))

theorem history_before (h : ReadyRows n (a+1) b m X Y) :
    Available (n+historyCost m a b) m (reportWidth a b) (historyBank n m a b X Y) := by
  rw [historyCost,← Nat.add_assoc,← Nat.add_assoc]
  intro i hi
  exact (fields_ready (stable_before (archive_ready (stable_before h))) i hi).1

theorem history_action (hx : RecordInputs v x X Y)
    (h : Runs n (historyCost m a b) (historyRows n m a b X Y) v) (i : Fin m) :
    Encodes v (reportWidth a b) (historyBank n m a b X Y i.val) (reportNumber (predecessor x i)) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨σ,hs,hp,_⟩ := stable_output hx hf
  exact archive_output hs hp (concat_run hg).1 (concat_run hg).2 i

variable {l z e d : ℕ → ℕ} {B C : ℕ → DataBank}

theorem archiveCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => archiveCost (z q) (e q) (d q)) :=
  stableCost_fast hz (index_fast.comp (succ_fast.comp hz)) (reportWidth_fast he hd)
theorem archiveRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => archiveRows (l q) (z q) (e q) (d q) (B q)) :=
  fun {_} hi => stableRows_fast (nplus hl (recentCost_fast hz he hd)) hz
    (index_fast.comp (succ_fast.comp hz)) (reportWidth_fast he hd) (placeBank_fast hd hb)
    (recentBank_fast hl he hd) hi
theorem archiveBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => archiveBank (l q) (z q) (e q) (d q) (B q)) :=
  fun {_} hi => stableBank_fast (nplus hl (recentCost_fast hz he hd)) hz
    (index_fast.comp (succ_fast.comp hz)) (reportWidth_fast he hd) (placeBank_fast hd hb)
    (recentBank_fast hl he hd) hi

theorem historyCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => historyCost (z q) (e q) (d q)) :=
  nplus (stableCost_fast hz (succ_fast.comp he) hd) (nplus (recentCost_fast hz he hd)
    (archiveCost_fast hz he hd))

theorem historyRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    TableRows (fun q => historyRows (l q) (z q) (e q) (d q) (B q) (C q)) := by
  have hu := stableCost_fast hz (succ_fast.comp he) hd
  have hs : BinaryBank (fun q => stableBank (l q) (z q) (e q+1) (d q) (B q) (C q)) := stableBank_fast hl hz (succ_fast.comp he) hd hb hc
  intro i hi
  exact concat_fast hu (stableRows_fast hl hz (succ_fast.comp he) hd hb hc)
    (fun {_} hj => concat_fast (recentCost_fast hz he hd)
      (recentRows_fast (nplus hl hu) hz he hd hs)
      (archiveRows_fast (nplus hl hu) hz he hd hs) hj) hi

theorem historyBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    BinaryBank (fun q => historyBank (l q) (z q) (e q) (d q) (B q) (C q)) :=
  fun {_} hi => archiveBank_fast (nplus hl (stableCost_fast hz (succ_fast.comp he) hd))
    hz he hd (stableBank_fast hl hz (succ_fast.comp he) hd hb hc) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Exact
section

/-! # Check an exact match with a predecessor validity bit by two strict comparisons -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {a c x y : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

def hitBody (n x y c i : ℕ) : Step :=
  if i = 0 then nand x x else
  if i = 1 then nand y y else
  if i = 2 then nand n (n+1) else
  if i = 3 then nand (n+2) (n+2) else
  if i = 4 then nand (n+3) c else
  nand (n+4) (n+4)
theorem hit_safe (hx : x < n) (hy : y < n) (hc : c < n) :
    Live n 6 (hitBody n x y c) := by
  intro i hi
  interval_cases i <;> norm_num [permitted,hitBody,nand] <;> omega
theorem hit_result (h : Runs n 6 (hitBody n x y c) v) :
    v (n+5) = (v c && !v x && !v y) := by
  have h₀ : v n = !(v x && v x) := h 0 (by decide)
  have h₁ : v (n+1) = !(v y && v y) := h 1 (by decide)
  have h₂ : v (n+2) = !(v n && v (n+1)) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+2) && v (n+2)) := h 3 (by decide)
  have h₄ : v (n+4) = !(v (n+3) && v c) := h 4 (by decide)
  have h₅ : v (n+5) = !(v (n+4) && v (n+4)) := h 5 (by decide)
  rw [h₅,h₄,h₃,h₂,h₁,h₀]
  cases v x <;> cases v y <;> cases v c <;> rfl

def exactCost (a : ℕ) := (1+7*a)+((1+7*a)+6)
def exactRows (n a : ℕ) (X Y : ℕ → ℕ) (c : ℕ) :=
  let s := 1+7*a
  concatAt s (compareRows n X Y)
    (concatAt s (compareRows (n+s) Y X) (hitBody (n+s+s) (n+7*a) (n+s+7*a) c))
def exactAddr (n a : ℕ) := n+(1+7*a)+(1+7*a)+5

theorem exact_safe (hx : Accepts n a X) (hy : Accepts n a Y) (hc : c < n) :
    Live n (exactCost a) (exactRows n a X Y c) :=
  concat_safe (compare_safe hx hy)
    (concat_safe (compare_safe (hy.weaken (Nat.le_add_right _ _)) (hx.weaken (Nat.le_add_right _ _)))
      (hit_safe (by omega) (by omega) (by omega)))

theorem exact_before (n a : ℕ) : exactAddr n a < n+exactCost a := by
  unfold exactAddr exactCost
  omega

theorem exact_result (h : Runs n (exactCost a) (exactRows n a X Y c) v)
    (ha : Encodes v a X x) (hb : Encodes v a Y y) (hx : x < 2^a) (hy : y < 2^a) :
    v (exactAddr n a) = (v c && decide (x = y)) := by
  obtain ⟨ht,he⟩ := concat_run h
  obtain ⟨hu,hf⟩ := concat_run he
  rw [exactAddr,hit_result hf,compare_result ht ha hb hx hy,compare_result hu hb ha hy hx]
  apply Bool.eq_iff_iff.mpr
  rcases lt_trichotomy x y with hl|he'|hg
  · simp [hl,hl.ne]
  · simp [he']
  · simp [hg,hg.ne']

variable {l e d i g : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
theorem hit_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => hitBody (l q) (e q) (d q) (g q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand he he)
    (fast_if_eq (z:=1) hi (fast_nand hd hd)
    (fast_if_eq (z:=2) hi (fast_nand hl (nplus hl (fast_const 1)))
    (fast_if_eq (z:=3) hi (fast_nand (nplus hl (fast_const 2)) (nplus hl (fast_const 2)))
    (fast_if_eq (z:=4) hi (fast_nand (nplus hl (fast_const 3)) hg)
      (fast_nand (nplus hl (fast_const 4)) (nplus hl (fast_const 4)))))))

theorem exactCost_fast (he : Fast e) : Fast (fun q => exactCost (e q)) := by
  have hs := nplus (fast_const 1) (nprod (fast_const 7) he)
  exact nplus hs (nplus hs (fast_const 6))

theorem exactAddr_fast (hl : Fast l) (he : Fast e) : Fast (fun q => exactAddr (l q) (e q)) := by
  have hs := nplus (fast_const 1) (nprod (fast_const 7) he)
  exact nplus (nplus (nplus hl hs) hs) (fast_const 5)

theorem exactRows_fast (hl : Fast l) (he : Fast e) (hb : TableBits B) (hc : TableBits C)
    (hg : Fast g) : TableRows (fun q => exactRows (l q) (e q) (B q) (C q) (g q)) := by
  have h := nprod (fast_const 7) he
  have hs := nplus (fast_const 1) h
  intro i hi
  exact concat_fast hs (compare_fast hl hb hc) (fun {_} hj =>
    concat_fast hs (compare_fast (nplus hl hs) hc hb)
      (hit_fast (nplus (nplus hl hs) hs) (nplus hl h) (nplus (nplus hl hs) h) hg) hj) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Join
section

/-! # An addressed stable join computes all predecessor fields and exact-match flags -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SortedJoin (Input answer key same predecessor)
variable {a b : ℕ} {X Y A : DataBank} {v : ℕ → Bool} {x : Input a b m}

def matchKeyRows (n a b : ℕ) (X A : DataBank) (i : ℕ) :=
  exactRows (n+exactCost a*i) a (beyond b (A i)) (beyond 1 (X i)) (A i (b+a))

def matchKeyAddr (n a i : ℕ) := exactAddr (n+exactCost a*i) a

theorem matchKey_safe (hx : Available n m (a+1) X) (ha : Available n m (reportWidth a b) A) :
    Live n (exactCost a*m) (tile (exactCost a) (matchKeyRows n a b X A)) := by
  apply tile_safe
  intro i hi
  have hx' : Accepts n (1+a) (X i) := Nat.add_comm a 1 ▸ hx i hi
  have ha' := ha i hi
  unfold reportWidth at ha'
  apply exact_safe _ (((split_safe hx').2).weaken (Nat.le_add_right _ _))
  · exact (ha' _ (by omega)).trans_le (Nat.le_add_right _ _)
  · intro j hj
    exact (ha' _ (by omega : b+j < _)).trans_le (Nat.le_add_right _ _)

theorem matchKey_action (hx : RecordInputs v x X Y)
    (h : ∀ i : Fin m, Encodes v (reportWidth a b) (A i.val) (reportNumber (predecessor x i)))
    (he : Runs n (exactCost a*m) (tile (exactCost a) (matchKeyRows n a b X A)) v) (i : Fin m) :
    v (matchKeyAddr n a i.val) = (answer x i).1 ∧
      Encodes v b (A i.val) (answer x i).2.2.2.val := by
  have hp := split_value (predecessor x i).2.2.isLt (h i)
  have hq := split_value (predecessor x i).2.1.isLt hp.2
  have hr : v (A i.val (b+a)) = (predecessor x i).1 := by
    have hg : v (A i.val (b+a)) = (predecessor x i).1.toNat.testBit 0 := hq.2 0 (by decide)
    rw [hg]
    cases (predecessor x i).1 <;> rfl
  refine ⟨?_,hp.1⟩
  have hg := exact_result (tile_run he i.val i.isLt) hq.1
    (plainKey (u:=(x i).1) (hx i).1) (predecessor x i).2.1.isLt (key (x i).1).isLt
  rw [matchKeyAddr,hg,hr,answer,same]
  simp only [Fin.ext_iff]

def answerCost (m a b : ℕ) := historyCost m a b + exactCost a*m
def answerRows (n m a b : ℕ) (X Y : DataBank) :=
  concatAt (historyCost m a b) (historyRows n m a b X Y)
    (tile (exactCost a) (matchKeyRows (n+historyCost m a b) a b X (historyBank n m a b X Y)))
def answerAddr (n m a b : ℕ) := matchKeyAddr (n+historyCost m a b) a

theorem answer_safe (h : ReadyRows n (a+1) b m X Y) :
    Live n (answerCost m a b) (answerRows n m a b X Y) :=
  concat_safe (history_safe h)
    (matchKey_safe (fun i hi => (h.1 i hi).weaken (Nat.le_add_right _ _)) (history_before h))

theorem answer_before (h : ReadyRows n (a+1) b m X Y) :
    Accepts (n+answerCost m a b) m (answerAddr n m a b) ∧
    Available (n+answerCost m a b) m b (historyBank n m a b X Y) := by
  rw [answerCost,← Nat.add_assoc]
  constructor
  · intro i hi
    have hu : exactCost a*i + exactCost a ≤ exactCost a*m :=
      (Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ hi)
    unfold answerAddr matchKeyAddr
    apply (exact_before _ _).trans_le
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hu _
  · intro i hi
    exact ((split_safe (history_before h i hi)).1).weaken (Nat.le_add_right _ _)

theorem answer_action (hx : RecordInputs v x X Y)
    (h : Runs n (answerCost m a b) (answerRows n m a b X Y) v) (i : Fin m) :
    v (answerAddr n m a b i.val) = (answer x i).1 ∧
      Encodes v b (historyBank n m a b X Y i.val) (answer x i).2.2.2.val :=
  matchKey_action hx (history_action hx (concat_run h).1) (concat_run h).2 i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fetch
section

/-! # Uniformly address all sparse lookups including absent and repeated keys -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SortedJoin (pack)
open SparseLookup (merged Arr Table)
open SmallValid (fetch)
variable {w : ℕ} {X Y A : DataBank} {v : ℕ → Bool}
variable {l z e d i : ℕ → ℕ} {B C D : ℕ → DataBank}

theorem matchKeyRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hi : Fast i) :
    TableRows (fun q => matchKeyRows (l q) (e q) (d q) (B q) (C q) (i q)) :=
  fun {_} hj => exactRows_fast (nplus hl (nprod (exactCost_fast he) hi)) he
    (beyond_fast hd (hc hi)) (beyond_fast (fast_const 1) (hb hi)) (hc hi (nplus hd he)) hj

theorem answerCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => answerCost (z q) (e q) (d q)) :=
  nplus (historyCost_fast hz he hd) (nprod (exactCost_fast he) hz)

theorem answerAddr_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => answerAddr (l q) (z q) (e q) (d q)) :=
  fun {_} hi => exactAddr_fast
    (nplus (nplus hl (historyCost_fast hz he hd)) (nprod (exactCost_fast he) hi)) he

theorem answerRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    TableRows (fun q => answerRows (l q) (z q) (e q) (d q) (B q) (C q)) := by
  intro i hi
  apply concat_fast (historyCost_fast hz he hd) (historyRows_fast hl hz he hd hb hc) _ hi
  intro j hj
  apply tile_fast (exactCost_fast he) hj
  exact fun {_ _} hk hr => matchKeyRows_fast (nplus hl (historyCost_fast hz he hd)) he hd hb
    (historyBank_fast hl hz he hd hb hc) hk hr

def mixBanks (m : ℕ) (X A : DataBank) (i : ℕ) := if i < m then X i else A (i-m)
def mixKeys (n m : ℕ) (X A : DataBank) (i : ℕ) :=
  joinAt 1 (fixedWord n (if i < m then 0 else 1)) (mixBanks m X A i)

def LookupReady (n w m k : ℕ) (X Y A : DataBank) :=
  ReadyRows n w w m X Y ∧ Available n k w A
def LookupRead (v : ℕ → Bool) (x : Table w m) (q : Arr w k) (X Y A : DataBank) :=
  RecordInputs v x X Y ∧ ∀ i : Fin k, Encodes v w (A i.val) (q i).val

theorem mixBanks_ready (hx : Available n m w X) (ha : Available n k w A) :
    Available n (m+k) w (mixBanks m X A) := by
  intro i hi
  unfold mixBanks
  split
  · exact hx i (by omega)
  · exact ha _ (by omega)

theorem mix_ready (h : LookupReady n w m k X Y A) :
    ReadyRows (n+2) (w+1) w (m+k) (mixKeys n m X A) (mixBanks m Y A) := by
  constructor
  · intro i hi
    rw [Nat.add_comm w 1]
    exact join_safe (fixedWord_safe _ _ _)
      ((mixBanks_ready h.1.1 h.2 i hi).weaken (Nat.le_add_right _ _))
  · exact fun i hi => (mixBanks_ready h.1.2 h.2 i hi).weaken (Nat.le_add_right _ _)

theorem pack_value {r : RoutingRecord.Word w} {R : ℕ → ℕ} (c : Bool)
    (hz : FixedPair v n) (hr : Encodes v w R r.val) :
    Encodes v (w+1) (joinAt 1 (fixedWord n c.toNat) R) (pack r c).val := by
  have he : (pack r c).val = field 1 r.val c.toNat := by simp [SortedJoin.pack,field,Nat.add_comm]
  rw [he,Nat.add_comm w 1]
  exact join_value (by cases c <;> decide) (fixedWord_run hz _ _) hr

variable {x : Table w m} {q : Arr w k}
theorem mix_read (h : LookupRead v x q X Y A) (hz : FixedPair v n) :
    RecordInputs v (merged x q) (mixKeys n m X A) (mixBanks m Y A) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [SparseLookup.left,mixKeys,mixBanks,Fin.val_castAdd,if_pos i.isLt]
    exact ⟨pack_value false hz (h.1 i).1,(h.1 i).2⟩
  | right i =>
    simp only [SparseLookup.right,mixKeys,mixBanks,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right m i.val)),Nat.add_sub_cancel_left]
    exact ⟨pack_value true hz (h.2 i),h.2 i⟩

def fetchCost (m k w : ℕ) := 2 + answerCost (m+k) w w
def fetchRows (n m k w : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair (answerRows (n+2) (m+k) w w (mixKeys n m X A) (mixBanks m Y A))
def fetchFlag (n m k w i : ℕ) := answerAddr (n+2) (m+k) w w (m+i)
def fetchBank (n m k w : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (m+k) w w (mixKeys n m X A) (mixBanks m Y A) (m+i)

theorem fetch_safe (h : LookupReady n w m k X Y A) :
    Live n (fetchCost m k w) (fetchRows n m k w X Y A) :=
  concat_safe (firstPair_safe _) (answer_safe (mix_ready h))

theorem fetch_before (h : LookupReady n w m k X Y A) :
    Accepts (n+fetchCost m k w) k (fetchFlag n m k w) ∧
    Available (n+fetchCost m k w) k w (fetchBank n m k w X Y A) := by
  rw [fetchCost,← Nat.add_assoc]
  have he := answer_before (mix_ready h)
  exact ⟨fun i hi => he.1 (m+i) (by omega),fun i hi => he.2 (m+i) (by omega)⟩

theorem fetch_action (hx : LookupRead v x q X Y A)
    (h : Runs n (fetchCost m k w) (fetchRows n m k w X Y A) v) (i : Fin k) :
    v (fetchFlag n m k w i.val) = (fetch x q i).1 ∧
      Encodes v w (fetchBank n m k w X Y A i.val) (fetch x q i).2.val :=
  answer_action (mix_read hx (firstPair_run (concat_run h).1)) (concat_run h).2 (Fin.natAdd m i)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fetch TM
section

/-! # Binary random access to the two addressed sorts, exact flag and payload of the lookup -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {l z e d : ℕ → ℕ} {B C D : ℕ → DataBank}

theorem mixBanks_fast (hz : Fast z) (hb : BinaryBank B) (hd : BinaryBank D) :
    BinaryBank (fun q => mixBanks (z q) (B q) (D q)) := by
  intro i hi j hj
  have ht := A2TM.choose (p:=fun q => i q < z q) (nat_lt.comp (hi.pair hz))
    (hb hi hj) (hd (nat_sub.comp (hi.pair hz)) hj)
  simpa only [mixBanks,ite_apply] using ht

theorem mixKeys_fast (hl : Fast l) (hz : Fast z) (hb : BinaryBank B) (hd : BinaryBank D) :
    BinaryBank (fun q => mixKeys (l q) (z q) (B q) (D q)) := by
  intro i hi
  exact joinAt_fast (fast_const 1) (fixedWord_fast hl
    (A2TM.choose (p:=fun q => i q < z q) (nat_lt.comp (hi.pair hz)) (fast_const 0) (fast_const 1)))
    (mixBanks_fast hz hb hd hi)

theorem fetchCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => fetchCost (z q) (e q) (d q)) :=
  nplus (fast_const 2) (answerCost_fast (nplus hz he) hd hd)

theorem fetchRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hr : BinaryBank D) :
    TableRows (fun q => fetchRows (l q) (z q) (e q) (d q) (B q) (C q) (D q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (answerRows_fast (nplus hl (fast_const 2)) (nplus hz he) hd hd
      (mixKeys_fast hl hz hb hr) (mixBanks_fast hz hc hr)) hi

theorem fetchFlag_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => fetchFlag (l q) (z q) (e q) (d q)) :=
  fun {_} hi => answerAddr_fast (nplus hl (fast_const 2)) (nplus hz he) hd hd (nplus hz hi)

theorem fetchBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hr : BinaryBank D) :
    BinaryBank (fun q => fetchBank (l q) (z q) (e q) (d q) (B q) (C q) (D q)) :=
  fun {_} hi => historyBank_fast (nplus hl (fast_const 2)) (nplus hz he) hd hd
    (mixKeys_fast hl hz hb hr) (mixBanks_fast hz hc hr) (nplus hz hi)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Increment
section

/-! # A five-NAND ripple cell for orientation-dependent successor coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {x y w : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}

def overflowAt (x i : ℕ) := decide (2^i ∣ x+1)

theorem overflow_iff (x i : ℕ) : overflowAt x i = true ↔ x%2^i + 1 = 2^i := by
  rw [overflowAt,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod]
  have h := Nat.mod_lt x (Nat.two_pow_pos i)
  rcases lt_or_eq_of_le (show x%2^i + 1 ≤ 2^i from h) with hl|he
  · rw [Nat.mod_eq_of_lt hl]
    omega
  · simp only [he,Nat.mod_self]

theorem overflow_next (x i : ℕ) :
    overflowAt x (i+1) = (x.testBit i && overflowAt x i) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,overflow_iff,overflow_iff,residue_bit,pow_succ]
  have h := Nat.mod_lt x (Nat.two_pow_pos i)
  cases x.testBit i <;> simp <;> omega

theorem overflow_xor (x i : ℕ) :
    (x+1).testBit i = (x.testBit i != overflowAt x i) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.succ_div,Nat.testBit_eq_decide_div_mod_eq,overflowAt]
  by_cases h : 2^i ∣ x+1 <;> simp [h]
  omega

def incBody (n x y i : ℕ) :=
  if i = 0 then nand x y else
  if i = 1 then nand x n else
  if i = 2 then nand y n else
  if i = 3 then nand (n+1) (n+2) else
  nand n n

theorem inc_safe (hx : x < n) (hy : y < n) :
    Live n 5 (incBody n x y) := by
  intro i hi
  interval_cases i <;> norm_num [permitted,incBody,nand] <;> omega

theorem inc_result (h : Runs n 5 (incBody n x y) v) :
    v (n+3) = (v x != v y) ∧ v (n+4) = (v x && v y) := by
  have h₀ : v n = !(v x && v y) := h 0 (by decide)
  have h₁ : v (n+1) = !(v x && v n) := h 1 (by decide)
  have h₂ : v (n+2) = !(v y && v n) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+1) && v (n+2)) := h 3 (by decide)
  have h₄ : v (n+4) = !(v n && v n) := h 4 (by decide)
  rw [h₄,h₃,h₂,h₁,h₀]
  cases v x <;> cases v y <;> constructor <;> rfl

def incrementCost (w : ℕ) := 1+5*w
def incrementRows (n : ℕ) (X : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep true)
    (tile 5 (fun i => incBody (n+1+5*i) (X i) (n+5*i)))
def incrementAddr (n i : ℕ) := n+1+5*i+3

theorem increment_safe (hx : Accepts n w X) :
    Live n (incrementCost w) (incrementRows n X) := by
  apply concat_safe
  · intro i hi
    simp [fixedStep,permitted]
  apply tile_safe
  intro i hi
  have := hx i hi
  exact inc_safe (by omega) (by omega)

theorem increment_before (n w : ℕ) :
    Accepts (n+incrementCost w) w (incrementAddr n) := by
  intro i hi
  unfold incrementCost incrementAddr
  omega

theorem increment_action {r : RoutingRecord.Word w} (hx : Encodes v w X r.val)
    (h : Runs n (incrementCost w) (incrementRows n X) v) :
    Encodes v w (incrementAddr n) (SmallValid.incr r).val := by
  obtain ⟨hs,he⟩ := concat_run h
  have carry (j : ℕ) (hj : j ≤ w) : v (n+5*j) = overflowAt r.val j := by
    induction j with
    | zero =>
      have h₀ : v n = true := hs 0 (by decide)
      simp [overflowAt,h₀]
    | succ j ih =>
      rw [show n+5*(j+1)=n+1+5*j+4 by omega,(inc_result (tile_run he j hj)).2,
        hx j hj,ih (by omega),overflow_next]
  intro i hi
  change v (n+1+5*i+3) = ((r.val+1)%2^w).testBit i
  rw [(inc_result (tile_run he i hi)).1,hx i hi,carry i (by omega),Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,overflow_xor]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Position
section

/-! # Point record bit layout agrees with the key in the original encoding -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos key edge depth depth_eq bits)
open BitCircuit (width code)
variable {w : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool} {p : Pos w}

def PosRead (v : ℕ → Bool) (w : ℕ) (X : ℕ → ℕ) (p : Pos w) :=
  Encodes v w X p.1.val ∧ Encodes v w (beyond w X) p.2.val

theorem key_bit (p : Pos w) (i : Fin (depth w)) :
    (key p).val.testBit i.val = code p i := by
  change (RefineSort.payload p).toNat.testBit i.val = _
  rw [BitVec.testBit_toNat]
  exact congrFun ((RefineSort.packed _).apply_symm_apply (code p)) i

theorem key_read (h : PosRead v w X p) : Encodes v (depth w) X (key p).val := by
  have ht (i : Fin (depth w)) : v (X i.val) = (key p).val.testBit i.val := by
    rw [key_bit]
    rcases p with ⟨x,y⟩
    rw [LabelConversion.code_pair]
    cases i using Fin.addCases with
    | left j =>
      rw [SchurCode.join_left,SortedJoin.code_word]
      exact h.1 j.val (j.isLt.trans_eq (SortedJoin.width_word w))
    | right j =>
      rw [SchurCode.join_right,SortedJoin.code_word,Fin.val_natAdd]
      rw [congrArg (fun r => r + j.val) (SortedJoin.width_word w)]
      exact h.2 j.val (j.isLt.trans_eq (SortedJoin.width_word w))
  exact fun i hi => ht ⟨i,hi⟩

theorem join_read (h : Encodes v w X p.1.val) (g : Encodes v w Y p.2.val) :
    PosRead v w (joinAt w X Y) p := by
  constructor
  · intro i hi
    rw [joinAt,if_pos hi,h _ hi]
  · intro i hi
    rw [beyond,joinAt,if_neg (by omega),Nat.add_sub_cancel_left,g _ hi]

def port (b : Bool) (w : ℕ) (X : ℕ → ℕ) := if b then beyond w X else X
theorem port_read (b : Bool) (hx : PosRead v w X p) : Encodes v w (port b w X) (edge b p) := by
  cases b
  · exact hx.1
  · exact hx.2

theorem port_safe (b : Bool) (hx : Accepts n (w+w) X) : Accepts n w (port b w X) := by
  cases b
  · exact (split_safe hx).1
  · exact (split_safe hx).2

theorem edge_bound (b : Bool) (p : Pos w) : edge b p < 2^w := by
  cases b
  · exact p.1.isLt
  · exact p.2.isLt

variable {l d f i j : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem port_fast (b : Bool) (hd : Fast d) (hb : TableBits B) :
    TableBits (fun q => port b (d q) (B q)) := by
  cases b
  · exact hb
  · exact beyond_fast hd hb

theorem incBody_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) (hi : Fast i) :
    Fast (fun q => incBody (l q) (d q) (f q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand hd hf)
    (fast_if_eq (z:=1) hi (fast_nand hd hl)
    (fast_if_eq (z:=2) hi (fast_nand hf hl)
    (fast_if_eq (z:=3) hi (fast_nand (nplus hl (fast_const 1)) (nplus hl (fast_const 2)))
      (fast_nand hl hl))))

theorem incrementCost_fast (hd : Fast d) :
    Fast (fun q => incrementCost (d q)) := nplus (fast_const 1) (nprod (fast_const 5) hd)

theorem incrementRows_fast (hl : Fast l) (hb : TableBits B) :
    TableRows (fun q => incrementRows (l q) (B q)) := by
  intro j hj
  apply concat_fast (fast_const 1) (fun {_} _ => fast_fixed (fast_const true)) _ hj
  intro i hi
  apply tile_fast (fast_const 5) hi
  intro f g hf hg
  have hm := nprod (fast_const 5) hf
  exact incBody_fast (nplus (nplus hl (fast_const 1)) hm) (hb hf) (nplus hl hm) hg

theorem incrementAddr_fast (hl : Fast l) :
    TableBits (fun q => incrementAddr (l q)) :=
  fun {_} hi => nplus (nplus (nplus hl (fast_const 1)) (nprod (fast_const 5) hi)) (fast_const 3)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Update
section

/-! # Build each of the four kinds of update keys from an oriented pair of raw coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos key updateKey shifted depth depth_eq)
variable {w : ℕ} {Y : DataBank} {v : ℕ → Bool} {y : Fin m → Pos w}

def orientation : Rule → Bool
  | .prev b => b
  | _ => false

def shiftCost (w m : ℕ) := incrementCost w*m
def shiftRows (n w : ℕ) (r : Rule) (Y : DataBank) :=
  tile (incrementCost w) (fun i =>
    incrementRows (n+incrementCost w*i) (port (orientation r) w (Y i)))
def shiftBank (n w : ℕ) (r : Rule) (Y : DataBank) (i : ℕ) :=
  let u := incrementAddr (n+incrementCost w*i)
  match r with
  | .prev false => joinAt w u (beyond w (Y i))
  | .prev true => joinAt w (Y i) u
  | _ => Y i

theorem shift_safe (r : Rule) (h : Available n m (w+w) Y) :
    Live n (shiftCost w m) (shiftRows n w r Y) :=
  tile_safe fun i hi => increment_safe
    ((port_safe _ (h i hi)).weaken (Nat.le_add_right _ _))

theorem shift_before (r : Rule) (h : Available n m (w+w) Y) :
    Available (n+shiftCost w m) m (depth w) (shiftBank n w r Y) := by
  rw [depth_eq]
  intro i hi
  have hv := (h i hi).weaken (Nat.le_add_right n (shiftCost w m))
  have ht : incrementCost w*i+incrementCost w ≤ shiftCost w m :=
    (Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ hi)
  have hu := (increment_before (n+incrementCost w*i) w).weaken
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left ht n))
  cases r with
  | prev b =>
    cases b
    · exact join_safe hu (split_safe hv).2
    · exact join_safe (split_safe hv).1 hu
  | _ => exact hv

theorem shift_action (r : Rule) (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (h : Runs n (shiftCost w m) (shiftRows n w r Y) v) (i : Fin m) :
    Encodes v (depth w) (shiftBank n w r Y i.val) (updateKey r (y i)).val := by
  cases r with
  | prev b =>
    cases b
    · exact key_read (p:=shifted false (y i))
        (join_read (increment_action (r:=(y i).1) (hy i).1 (tile_run h i.val i.isLt)) (hy i).2)
    · exact key_read (p:=shifted true (y i))
        (join_read (hy i).1 (increment_action (r:=(y i).2) (hy i).2 (tile_run h i.val i.isLt)))
  | _ => exact key_read (hy i)

variable {l d z : ℕ → ℕ} {B : ℕ → DataBank}

theorem shiftCost_fast (hd : Fast d) (hz : Fast z) :
    Fast (fun q => shiftCost (d q) (z q)) := nprod (incrementCost_fast hd) hz

theorem shiftRows_fast (hl : Fast l) (hd : Fast d) (r : Rule) (hb : BinaryBank B) :
    TableRows (fun q => shiftRows (l q) (d q) r (B q)) := by
  intro i hi
  apply tile_fast (incrementCost_fast hd) hi
  intro j k hj hk
  exact incrementRows_fast (nplus hl (nprod (incrementCost_fast hd) hj))
    (port_fast (orientation r) hd (hb hj)) hk

theorem shiftBank_fast (hl : Fast l) (hd : Fast d) (r : Rule) (hb : BinaryBank B) :
    BinaryBank (fun q => shiftBank (l q) (d q) r (B q)) := by
  intro i hi j hj
  have hu := nplus hl (nprod (incrementCost_fast hd) hi)
  cases r with
  | prev b =>
    cases b
    · exact joinAt_fast hd (incrementAddr_fast hu) (beyond_fast hd (hb hi)) hj
    · exact joinAt_fast hd (hb hi) (incrementAddr_fast hu) hj
  | _ => exact hb hi hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Decision
section

/-! # A NAND test for uniqueness, coverage and both orientations of a predecessor -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos Tag accept edge depth)
variable {w d a b c z i : ℕ} {X A : ℕ → ℕ} {v : ℕ → Bool} {p : Pos w}

def chooseBody (n a b c j : ℕ) := if j = 0 then nand b c else nand a n
theorem chooseBody_safe (ha : a < n) (hb : b < n) (hc : c < n) :
    Live n 2 (chooseBody n a b c) := by
  intro j hj
  interval_cases j <;> norm_num [chooseBody,nand,permitted] <;> omega
theorem chooseBody_result (h : Runs n 2 (chooseBody n a b c) v) :
    v (n+1) = (!v a || (v b && v c)) := by
  have h₀ : v n = !(v b && v c) := h 0 (by decide)
  have h₁ : v (n+1) = !(v a && v n) := h 1 (by decide)
  rw [h₁,h₀]
  cases v a <;> cases v b <;> cases v c <;> rfl

def decideBody (n z w d : ℕ) (r : Rule) (c : ℕ) :=
  let e := n+exactCost d
  let u := e+(1+7*w)
  match r with
  | .unique => chooseBody u c (z+1) (exactAddr n d)
  | .cover => chooseBody u (z+1) c (z+1)
  | .prev _ => chooseBody u (e+7*w) c (n+7*d)

def verdictCost (w d : ℕ) := exactCost d + ((1+7*w) + 2)
def verdictRows (n z w d : ℕ) (r : Rule) (X A : ℕ → ℕ) (c i : ℕ) :=
  concatAt (exactCost d) (exactRows n d A (fixedWord z i) (z+1))
    (concatAt (1+7*w) (compareRows (n+exactCost d) (fixedWord z 0) (port (orientation r) w X))
      (decideBody n z w d r c))
def verdictAddr (n w d : ℕ) := n+exactCost d+(1+7*w)+1

theorem decideBody_safe (r : Rule) (hz : z+2 ≤ n) (hc : c < n) :
    Live (n+exactCost d+(1+7*w)) 2 (decideBody n z w d r c) := by
  cases r <;> apply chooseBody_safe <;> unfold exactCost <;> try unfold exactAddr
  all_goals omega

theorem verdict_safe (r : Rule) (hz : z+2 ≤ n) (hx : Accepts n (w+w) X)
    (ha : Accepts n d A) (hc : c < n) :
    Live n (verdictCost w d) (verdictRows n z w d r X A c i) :=
  concat_safe (exact_safe ha ((fixedWord_safe _ _ _).weaken hz) (by omega))
    (concat_safe (compare_safe ((fixedWord_safe _ _ _).weaken (hz.trans (Nat.le_add_right _ _)))
      ((port_safe _ hx).weaken (Nat.le_add_right _ _))) (decideBody_safe r hz hc))

theorem verdict_before (n w d : ℕ) : verdictAddr n w d < n+verdictCost w d := by
  unfold verdictAddr verdictCost
  omega

theorem verdict_action (r : Rule) {s : Tag w} {y : Bool × Tag w}
    (hz : FixedPair v z) (hx : PosRead v w X p) (ha : Encodes v (depth w) A y.2.val)
    (hc : v c = y.1)
    (h : Runs n (verdictCost w (depth w)) (verdictRows n z w (depth w) r X A c s.val) v) :
    v (verdictAddr n w (depth w)) = accept r s p y := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hh,he⟩ := concat_run hg
  have h₀ := exact_result hf ha (fixedWord_run hz _ _) y.2.isLt s.isLt
  have h₁ := compare_result (concat_run hf).1 ha (fixedWord_run hz _ _) y.2.isLt s.isLt
  have h₂ := compare_result hh (fixedWord_run hz _ _) (port_read _ hx)
    (Nat.two_pow_pos _) (edge_bound _ _)
  unfold verdictAddr
  cases r with
  | cover =>
    rw [chooseBody_result he,hz.2,hc]
    simp [accept]
  | unique =>
    rw [chooseBody_result he,h₀,hz.2,hc]
    simp [accept,Fin.ext_iff]
  | prev b =>
    rw [chooseBody_result he,h₂,h₁,hc]
    change ((!decide (0 < edge b p)) || (y.1 && decide (y.2.val < s.val))) =
      (decide (edge b p = 0) || (y.1 && decide (y.2 < s)))
    have hp : (!decide (0 < edge b p)) = decide (edge b p = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [hp]
    rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Verdict
section

/-! # Print the full block of tests at binary indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule depth Pos Tag accept)
variable {z w d : ℕ} {X A : DataBank} {c i : ℕ → ℕ} {v : ℕ → Bool} {x : Fin m → Pos w}

def verdicts (n z w d : ℕ) (r : Rule) (X A : DataBank) (c i : ℕ → ℕ) :=
  tile (verdictCost w d) (fun j =>
    verdictRows (n+verdictCost w d*j) z w d r (X j) (A j) (c j) (i j))
def verdictsOut (n w d j : ℕ) := verdictAddr (n+verdictCost w d*j) w d

theorem verdicts_safe (r : Rule) (hz : z+2 ≤ n) (hx : Available n m (w+w) X)
    (ha : Available n m d A) (hc : Accepts n m c) :
    Live n (verdictCost w d*m) (verdicts n z w d r X A c i) := by
  apply tile_safe
  intro j hj
  have h := Nat.le_add_right n (verdictCost w d*j)
  exact verdict_safe r (hz.trans h) ((hx j hj).weaken h) ((ha j hj).weaken h) ((hc _ hj).trans_le h)

theorem verdicts_before (n m w d : ℕ) :
    Accepts (n+verdictCost w d*m) m (verdictsOut n w d) := by
  intro j hj
  have h := Nat.mul_le_mul_left (verdictCost w d) hj
  rw [Nat.mul_succ] at h
  exact (verdict_before _ _ _).trans_le
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left h n))

theorem verdicts_action (r : Rule) {s : Fin m → Tag w} {y : Fin m → Bool × Tag w}
    (hz : FixedPair v z) (hx : ∀ j : Fin m, PosRead v w (X j.val) (x j))
    (ha : ∀ j : Fin m, v (c j.val) = (y j).1 ∧ Encodes v (depth w) (A j.val) (y j).2.val)
    (hi : ∀ j : Fin m, i j.val = (s j).val)
    (h : Runs n (verdictCost w (depth w)*m) (verdicts n z w (depth w) r X A c i) v) (j : Fin m) :
    v (verdictsOut n w (depth w) j.val) = accept r (s j) (x j) (y j) := by
  have he := tile_run h _ j.isLt
  rw [hi] at he
  exact verdict_action r hz (hx j) (ha j).2 (ha j).1 he

variable {l f e u p t : ℕ → ℕ} {B C : ℕ → ℕ → ℕ} {D E : ℕ → DataBank}
theorem chooseBody_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) (ht : Fast t) :
    Fast (fun q => chooseBody (l q) (f q) (e q) (u q) (t q)) :=
  fast_if_eq (z:=0) ht (fast_nand he hu) (fast_nand hf hl)

theorem decideBody_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hp : Fast p) : TableRows (fun q => decideBody (l q) (f q) (e q) (u q) r (p q)) := by
  intro t ht
  have hs := nplus hl (exactCost_fast hu)
  have hv := nplus hs (nplus (fast_const 1) (nprod (fast_const 7) he))
  have hz := nplus hf (fast_const 1)
  cases r with
  | unique => exact chooseBody_fast hv hp hz (exactAddr_fast hl hu) ht
  | cover => exact chooseBody_fast hv hz hp hz ht
  | prev _ =>
    exact chooseBody_fast hv (nplus hs (nprod (fast_const 7) he)) hp
      (nplus hl (nprod (fast_const 7) hu)) ht

theorem verdictCost_fast (he : Fast e) (hu : Fast u) :
    Fast (fun q => verdictCost (e q) (u q)) :=
  nplus (exactCost_fast hu) (nplus (nplus (fast_const 1) (nprod (fast_const 7) he)) (fast_const 2))

theorem verdictRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hb : TableBits B) (hc : TableBits C) (hp : Fast p) (ht : Fast t) :
    TableRows (fun q => verdictRows (l q) (f q) (e q) (u q) r (B q) (C q) (p q) (t q)) :=
  fun {_} hj => concat_fast (exactCost_fast hu)
    (exactRows_fast hl hu hc (fixedWord_fast hf ht) (nplus hf (fast_const 1)))
    (fun {_} hk => concat_fast (nplus (fast_const 1) (nprod (fast_const 7) he))
      (compare_fast (nplus hl (exactCost_fast hu)) (fixedWord_fast hf (fast_const 0))
        (port_fast (orientation r) he hb))
      (decideBody_fast hl hf he hu r hp) hk) hj

theorem verdicts_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hd : BinaryBank D) (hg : BinaryBank E) (hb : TableBits B) (hc : TableBits C) :
    TableRows (fun q => verdicts (l q) (f q) (e q) (u q) r (D q) (E q) (B q) (C q)) := by
  intro j hj
  apply tile_fast (verdictCost_fast he hu) hj
  intro i k hi hk
  exact verdictRows_fast (nplus hl (nprod (verdictCost_fast he hu) hi)) hf he hu r
    (hd hi) (hg hi) (hb hi) (hc hi) hk

theorem verdictsOut_fast (hl : Fast l) (he : Fast e) (hu : Fast u) :
    TableBits (fun q => verdictsOut (l q) (e q) (u q)) :=
  fun {_} hi => nplus (nplus (nplus (nplus hl (nprod (verdictCost_fast he hu) hi)) (exactCost_fast hu))
    (nplus (fast_const 1) (nprod (fast_const 7) he))) (fast_const 1)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Batch
section

/-! # The complete addressed block program for all four local validation rules -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule depth depth_eq Pos Tag updateKey key fetch accept)
variable {w : ℕ} {X Y : DataBank} {s t₀ : ℕ → ℕ} {v : ℕ → Bool}
variable {x y : Fin m → Pos w} {j k₀ : Fin m → Tag w}

def stamps (n : ℕ) (s : ℕ → ℕ) (i : ℕ) := fixedWord n (s i)
def batchMid (n m w : ℕ) := n+2+shiftCost w m
def batchLate (n m w : ℕ) := batchMid n m w + fetchCost m m (depth w)
def batchCost (m w : ℕ) :=
  2 + (shiftCost w m + (fetchCost m m (depth w) + verdictCost w (depth w)*m))

def batchRows (n m w : ℕ) (r : Rule) (X Y : DataBank) (s t : ℕ → ℕ) :=
  let a := batchMid n m w
  let b := batchLate n m w
  let d := depth w
  let U := shiftBank (n+2) w r Y
  let Z := stamps n t
  concatAt 2 firstPair
    (concatAt (shiftCost w m) (shiftRows (n+2) w r Y)
      (concatAt (fetchCost m m d) (fetchRows a m m d U Z X)
        (verdicts b n w d r X (fetchBank a m m d U Z X) (fetchFlag a m m d) s)))
def batchOut (n m w : ℕ) := verdictsOut (batchLate n m w) w (depth w)

theorem data_ready (r : Rule) (hx : Available n m (w+w) X) (hy : Available n m (w+w) Y) :
    LookupReady (batchMid n m w) (depth w) m m (shiftBank (n+2) w r Y) (stamps n t₀) X := by
  refine ⟨⟨shift_before r (fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)),?_⟩,?_⟩
  · intro i hi
    exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)
  · rw [depth_eq]
    intro i hi
    exact (hx i hi).weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem batch_safe (r : Rule) (hx : Available n m (w+w) X) (hy : Available n m (w+w) Y) :
    Live n (batchCost m w) (batchRows n m w r X Y s t₀) := by
  have hf := data_ready (t₀:=t₀) r hx hy
  have hp : n+2 ≤ batchLate n m w := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact concat_safe (firstPair_safe _)
    (concat_safe (shift_safe r (fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)))
      (concat_safe (fetch_safe hf)
        (verdicts_safe r hp (fun i hi => (hx i hi).weaken ((Nat.le_add_right _ _).trans hp))
          (fetch_before hf).2 (fetch_before hf).1)))

theorem batch_before (n m w : ℕ) : Accepts (n+batchCost m w) m (batchOut n m w) := by
  rw [batchCost,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact verdicts_before _ _ _ _

def keyed (r : Rule) (y : Fin m → Pos w) (t : Fin m → Tag w) : SparseLookup.Table (depth w) m :=
  fun i => (updateKey r (y i),t i)

theorem data_read (r : Rule) (hx : ∀ i : Fin m, PosRead v w (X i.val) (x i))
    (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (ht : ∀ i : Fin m, t₀ i.val = (k₀ i).val) (hz : FixedPair v n)
    (he : Runs (n+2) (shiftCost w m) (shiftRows (n+2) w r Y) v) :
    LookupRead v (keyed r y k₀) (fun i => key (x i)) (shiftBank (n+2) w r Y) (stamps n t₀) X := by
  refine ⟨?_,fun i => key_read (hx i)⟩
  intro i
  refine ⟨shift_action r hy he i,?_⟩
  rw [stamps,ht]
  exact fixedWord_run hz _ _

theorem batch_action (r : Rule) (hx : ∀ i : Fin m, PosRead v w (X i.val) (x i))
    (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (hs : ∀ i : Fin m, s i.val = (j i).val) (ht : ∀ i : Fin m, t₀ i.val = (k₀ i).val)
    (h : Runs n (batchCost m w) (batchRows n m w r X Y s t₀) v) (i : Fin m) :
    v (batchOut n m w i.val) = accept r (j i) (x i)
      (fetch (keyed r y k₀) (fun u => key (x u)) i) := by
  obtain ⟨hz,he⟩ := concat_run h
  obtain ⟨hu,hf⟩ := concat_run he
  obtain ⟨hg,hv⟩ := concat_run hf
  have hr := data_read r hx hy ht (firstPair_run hz) hu
  exact verdicts_action r (firstPair_run hz) hx (fetch_action hr hg) hs hv i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Batch TM
section

/-! # Time bounds on random access to the whole batch and the seven test choices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule mode depth depth_eq)
variable {l e d u : ℕ → ℕ} {B C : ℕ → DataBank} {S T : ℕ → ℕ → ℕ}

theorem depth_fast (hd : Fast d) : Fast (fun q => depth (d q)) := by
  simp only [depth_eq]
  exact nplus hd hd

theorem stamps_fast (hl : Fast l) (hs : TableBits S) :
    BinaryBank (fun q => stamps (l q) (S q)) :=
  fun {_} hi {_} hj => fixedWord_fast hl (hs hi) hj

theorem batchMid_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchMid (l q) (e q) (d q)) :=
  nplus (nplus hl (fast_const 2)) (shiftCost_fast hd he)

theorem batchLate_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchLate (l q) (e q) (d q)) :=
  nplus (batchMid_fast hl he hd) (fetchCost_fast he he (depth_fast hd))

theorem batchCost_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchCost (e q) (d q)) :=
  nplus (fast_const 2) (nplus (shiftCost_fast hd he)
    (nplus (fetchCost_fast he he (depth_fast hd)) (nprod (verdictCost_fast hd (depth_fast hd)) he)))

theorem batchOut_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => batchOut (l q) (e q) (d q)) :=
  fun {_} hi => verdictsOut_fast (batchLate_fast hl he hd) hd (depth_fast hd) hi

theorem batchRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (r : Rule)
    (hb : BinaryBank B) (hc : BinaryBank C) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => batchRows (l q) (e q) (d q) r (B q) (C q) (S q) (T q)) := by
  intro i hi
  have hu := depth_fast hd
  have hm := batchMid_fast hl he hd
  have hp : BinaryBank (fun q => shiftBank (l q+2) (d q) r (C q)) :=
    shiftBank_fast (nplus hl (fast_const 2)) hd r hc
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply concat_fast (shiftCost_fast hd he) (shiftRows_fast (nplus hl (fast_const 2)) hd r hc) _ hj
  intro k hk
  exact concat_fast (fetchCost_fast he he hu)
    (fetchRows_fast hm he he hu hp (stamps_fast hl ht) hb)
    (verdicts_fast (batchLate_fast hl he hd) hl hd hu r hb
      (fetchBank_fast hm he he hu hp (stamps_fast hl ht) hb) (fetchFlag_fast hm he he hu) hs) hk

theorem modeCases_fast {β : Type} [Data β] {F : ℕ → Rule → β} (hu : Fast u)
    (h : ∀ r, Fast (fun q => F q r)) :
    Fast (fun q => F q (mode (ruleAt (u q)))) := by
  have hr := TMDiv.nat_mod.comp (hu.pair (fast_const 7))
  have ha (q : ℕ) : F q (mode (ruleAt (u q))) =
      if u q%7 = 0 then F q .cover else
      if u q%7 = 1 then F q .unique else
      if u q%7 = 2 then F q .unique else
      if u q%7 = 3 then F q (.prev false) else
      if u q%7 = 4 then F q (.prev true) else
      if u q%7 = 5 then F q (.prev false) else F q (.prev true) := by
    have hi : u q % 7 < 7 := Nat.mod_lt _ (by decide)
    unfold ruleAt
    generalize u q % 7 = j at hi ⊢
    interval_cases j <;> rfl
  rw [funext ha]
  exact fast_if_eq (z:=0) hr (h .cover)
    (fast_if_eq (z:=1) hr (h .unique)
    (fast_if_eq (z:=2) hr (h .unique)
    (fast_if_eq (z:=3) hr (h (.prev false))
    (fast_if_eq (z:=4) hr (h (.prev true))
    (fast_if_eq (z:=5) hr (h (.prev false)) (h (.prev true)))))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Allowance
section

/-! # The two explicit networks fit inside the original pair-program budget -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits depth depth_eq lookupPrice flagPrice)

theorem width_bound_batch {w : ℕ} (hm : m ≤ 2^w) :
    bits (m+m+1) ≤ w+2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  have h := Nat.two_pow_pos w
  norm_num
  omega

theorem step_bound_batch {w d : ℕ} (hm : 0 < m) (hj : bits (m+m+1) ≤ w+2)
    (hd : d ≤ 10*(w+1)) :
    sortSteps (m+m) d ≤ (m+m) * (1000*(w+1)^3) := by
  have ha : bits (m+m) ≤ 2*(w+1) :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (hj.trans (by omega))
  refine (sort_limit (by omega) d).trans (Nat.mul_le_mul_left _ ?_)
  have hb : 2*(1+11*d) ≤ 250*(w+1) := by omega
  exact (Nat.mul_le_mul hb (Nat.pow_le_pow_left ha 2)).trans_eq (by ring)

theorem allowance (hm : 0 < m) (hk : m ≤ k) :
    batchCost m (bits k) ≤ 16*flagPrice k m := by
  let w := bits k
  let d := w+w
  have hs : m ≤ 2^d := hk.trans ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  have hj := width_bound_batch hs
  have h₁ := step_bound_batch (d:=packedSize (d+1) d (m+m)+1) hm hj (by unfold packedSize; omega)
  have h₂ := step_bound_batch (d:=packedSize (bits (m+m+1)) (reportWidth d d) (m+m)+1)
    hm hj (by unfold packedSize reportWidth; omega)
  unfold batchCost shiftCost incrementCost fetchCost answerCost historyCost recentCost
    scanCost archiveCost stableCost verdictCost exactCost flagPrice lookupPrice SparseLookup.rate
  rw [depth_eq]
  unfold d w at h₁ h₂
  unfold reportWidth at h₂ ⊢
  ring_nf at h₁ h₂ ⊢
  omega

theorem pair_allowance (hk : 0 < k) :
    batchCost (subRows k+1) (bits k) ≤ pairNodes k (subRows k) := by
  unfold pairNodes
  rw [subRows_eq]
  exact allowance (SmallValid.span_pos k) (SmallValid.span_le hk)

theorem pair_nonempty (k m : ℕ) : 0 < pairNodes k m := by
  unfold pairNodes flagPrice lookupPrice
  positivity

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Board
section

/-! # The binary programs use exactly the clipped cells and both input paths in the validation tests -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Raw RawPath Pos bits mode read stamp)
open BitCircuit (code)
variable {v : ℕ → Bool} {z : Raw k}

def RawBits (z : Raw k) (v : ℕ → Bool) := ∀ a : Fin (labelBits k), code (A:=Raw k) z a = v a.val

theorem item_val {a : ℕ} (j : Fin (a+1)) : item a j.val = j :=
  Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))

theorem raw_path_read (u : RawPath k) (j : Fin k) (R : ℕ → ℕ)
    (h : ∀ b : Fin (rawStride k), v (R b.val) = code (u.data j) b) :
    PosRead v (bits k) R (SmallValid.decode u j) := by
  have hp : code (u.data j) = SchurCode.join (code (u.data j).1) (code (u.data j).2) :=
    LabelConversion.code_pair _ _
  constructor
  · intro i hi
    have ht := h (Fin.castAdd (bits k) ⟨i,hi⟩)
    rw [hp] at ht
    change v (R i) = (u.data j).1.toNat.testBit i
    rw [BitVec.testBit_toNat]
    exact ht.trans (SchurCode.join_left (code (u.data j).1) (code (u.data j).2) ⟨i,hi⟩)
  · intro i hi
    have ht := h (Fin.natAdd (bits k) ⟨i,hi⟩)
    rw [hp] at ht
    change v (R (bits k+i)) = (u.data j).2.toNat.testBit i
    rw [BitVec.testBit_toNat]
    exact ht.trans (SchurCode.join_right (code (u.data j).1) (code (u.data j).2) ⟨i,hi⟩)

theorem block_ready (hk : 0 < k) (a : Bool) (i j : ℕ) :
    Available (labelBits k) (subRows k+1) (bits k+bits k) (blockPos a k i j) := by
  intro l hl b hb
  let f := blocksOf hk (item (subCols k) j) (item (subRows k) l)
  have h := (rawCellBit (board a i) f ⟨b,hb⟩).isLt
  rw [rawCellBit_val] at h
  exact h

def blockData (hk : 0 < k) (z : Raw k) (a : Bool) (i : ℕ) (j : Fin (subCols k+1))
    (l : Fin (subRows k+1)) : Pos (bits k) :=
  SmallValid.decode (read (SmallValid.side a (ruleAt i)) z) (blocksOf hk j l)
def blockStamp (hk : 0 < k) (j : Fin (subCols k+1)) (l : Fin (subRows k+1)) :=
  stamp (blocksOf hk j l)

theorem block_read (hk : 0 < k) (h : RawBits z v) (a : Bool) (i : ℕ) (j : Fin (subCols k+1))
    (l : Fin (subRows k+1)) :
    PosRead v (bits k) (blockPos a k i j.val l.val) (blockData hk z a i j l) := by
  apply raw_path_read
  intro b
  obtain ⟨w,hw,he⟩ := blockPos_read hk a i j.val l.val b z
  rw [item_val,item_val] at he
  rw [← hw,← h w,he]

theorem block_stamp (hk : 0 < k) (j : Fin (subCols k+1)) (l : Fin (subRows k+1)) :
    cellNumber k j.val l.val = (blockStamp hk j l).val := by
  have h := number_eq hk j.val l.val
  rw [item_val,item_val] at h
  exact h.symm

def testRows (k i j : ℕ) :=
  let u := (chunkAt (subCols k) i).val
  batchRows (labelBits k) (subRows k+1) (bits k) (mode (ruleAt i))
    (blockPos false k i u) (blockPos true k i j) (cellNumber k u) (cellNumber k j)
def testOut (k : ℕ) := batchOut (labelBits k) (subRows k+1) (bits k)
def testCost (k : ℕ) := batchCost (subRows k+1) (bits k)

theorem test_ready (hk : 0 < k) (i j : ℕ) :
    Live (labelBits k) (testCost k) (testRows k i j) :=
  batch_safe _ (block_ready hk _ _ _) (block_ready hk _ _ _)

theorem test_before (k : ℕ) :
    Accepts (labelBits k+testCost k) (subRows k+1) (testOut k) := batch_before _ _ _

theorem test_action (hk : 0 < k) (h : RawBits z v) (i : ℕ) (j : Fin (subCols k+1))
    (he : Runs (labelBits k) (testCost k) (testRows k i j.val) v) (l : Fin (subRows k+1)) :
    v (testOut k l.val) = responsesAt (blocksOf hk) i z j l :=
  batch_action (mode (ruleAt i)) (block_read hk h false i (chunkAt _ i)) (block_read hk h true i j)
    (block_stamp hk _) (block_stamp hk j) he l

end FourierSchur.SmallUniform

end
end
