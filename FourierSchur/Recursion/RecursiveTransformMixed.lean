import FourierSchur.Recursion.RecursiveTransformIntervals
import FourierSchur.Recursion.RecursiveTransformRectangle
import FourierSchur.Permutations.SignedTransposition
import FourierSchur.Recursion.RelayTick

-- Recursive Transform Mixed
section

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address terminal den clock cost natural valid)
open TransformReduction (Machine data widths)
open EffectiveLibraryTime
open SmallUniform (rawCapacity rawWidth rootKey rootQFT)
open Model Model.Generation
open SKInput (Slot description)
open Polynomial (X eval_X)

open RowCircuitGenerator (block register padding padding_size block_length fits gates
  output_padding block_stream header header_fast)
open SmallEraseTM (Stream)
variable {T : Machine} {x : Instance}

def interleaved (T : Machine) (K : ℕ) (b : Bool) :=
  Serial.calls (fork T) (fun x => mixed K x b)

theorem interleaved_uniform (K : ℕ) (b : Bool) (ht : InteractionLayerNext.Printed T) :
    Uniform params (Serial.width (fork T) (fun x => mixed K x b)) (interleaved T K b) ∧
    Uniform params (Serial.width (fork T) (fun x => mixed K x b))
      (fun x => dagger (interleaved T K b x)) := by
  have h := Serial.uniform_calls (fun x => mixed K x b) (mixed_binary K b) (fork_printed ht)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

theorem interleaved_length (T : Machine) (K : ℕ) (b : Bool) (hx : valid x) :
    (interleaved T K b x).length =
      (calls T K b x).length + RowCircuitGenerator.directVolume K x := by
  have he := (catalog_public K hx b).map (directInput (clock K x))
  rw [direct_projection] at he
  have h := (he.map (fun z => (rootQFT z).length)).sum_eq
  simp only [List.map_map,Function.comp_def] at h
  rw [interleaved,Serial.calls_length,calls_length,Serial.volume,mixed,split_volume,
    projects,← Nat.add_assoc,RecursiveTransform.volume,schedule,RowCircuitGenerator.directVolume,h]

theorem interleaved_empty (T : Machine) (K : ℕ) (b : Bool) (hx : valid x = false) :
    interleaved T K b x = [] := by
  have hu : usable (clock K x) (natural x) (RowCircuitGenerator.width x) = false := by
    simp [usable,RowCircuitGenerator.width,hx]
  rw [← List.length_eq_zero_iff,interleaved,Serial.calls_length]
  simp only [Serial.volume,mixed,program,chronology,seed,hu,Bool.false_eq_true,if_false,empty]
  cases b <;> simp [oriented,turn,natural,hx]

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Budget
section

/-! Every rectangular occurrence in the public traversal has the
same small-capacity generator and a compatible depth-dependent error
target. The gate bound is taken over the entire table, without merging
coincident sites. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (Address clock cost traversal valid den)
open RecursionNodePrint (Record table usable usable_iff all_records)
open RecursionNode (Site factor program load)
open SmallUniform (PacketBoth rootFit rootQFT)

variable {L m w p A d v K : ℕ} {x : Instance} {r : Record}

theorem record_range (hu : usable L m w) (hr : r ∈ table L p m w A) :
    r.1 ≤ m ∧ A ≤ r.2.2.1 ∧ r.2.2.1 ≤ A+7*p := by
  induction p generalizing m w A with
  | zero =>
    rw [table,RecursionNodePrint.line_valid hu] at hr
    change r ∈ [RecursionNodePrint.record L m w A] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨le_rfl,le_rfl,by change A ≤ A+7*0; omega⟩
  | succ p ih =>
    rw [RecursionNodePrint.table_next hu] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hu',hi',_⟩ := RecursionNodePrint.child_usable hu hi
    obtain ⟨hm,ha,hb⟩ := ih hu' hr
    exact ⟨hm.trans hi'.le,by omega,by omega⟩

theorem local_bounds (hx : valid x) (hr : r ∈ (traversal K x).vals) :
    usable (clock K x) r.1 r.2.1 ∧ (r.1:ℝ) ≤ Real.exp (clock K x) ∧
    1 ≤ r.2.2.1 ∧ r.2.2.1+8 ≤ clock K x := by
  obtain ⟨hu,he,ht,_⟩ := RowCircuitGenerator.capacity K hx
  simp only [traversal,(RowCircuitGenerator.cap hx).2.2.1] at hr
  obtain ⟨hm,ha,hb⟩ := record_range hu hr
  have hl : 1+7*RowCircuitGenerator.depth K x+8 ≤ clock K x := by
    have hh : 1+7*(RowCircuitGenerator.depth K x:ℝ)+8 ≤ (clock K x:ℝ) := by
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) (RowCircuitGenerator.depth K x)]
    exact_mod_cast hh
  exact ⟨(all_records hu _ _ r hr).1,(Nat.cast_le.mpr hm).trans he,ha,by omega⟩

theorem job_price {B : ℝ} (hb : 0 ≤ B)
    (hr : r ∈ (traversal K x).vals) (hx : valid x)
    (h : ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
      ((rootQFT (d*v,v,den (clock K x))).length:ℝ) ≤ (d*v:ℕ) * B) :
    (amount (jobs (clock K x) r) : ℝ) ≤ r.1 * (factor (clock K x) * (3*B)) := by
  obtain ⟨hu,_⟩ := local_bounds hx hr
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  obtain ⟨hv,hs⟩ := RecursionNode.schedule (by omega : 4 ≤ clock K x) hw hw' hm
  have he : jobs (clock K x) r = (program (clock K x) r.1 r.2.1).flatMap
      (leaf (clock K x)) := by
    simp only [traversal,(RowCircuitGenerator.cap hx).2.2.1] at hr
    exact jobs_eq (RowCircuitGenerator.capacity K hx).1 hr
  rw [he]
  have hh : ((load r.1 (program (clock K x) r.1 r.2.1)):ℝ) * (3*B) ≤
      r.1 * (factor (clock K x) * (3*B)) := by
    rw [← mul_assoc (r.1:ℝ) (factor (clock K x):ℝ),mul_comm (r.1:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  refine (sum_bound (program (clock K x) r.1 r.2.1) (leaf (clock K x)) (Site.cap r.1) (3*B) ?_).trans hh
  · intro q hq
    cases q with
    | leaf d v =>
      have ha := (hv _ hq).2.2.2.2
      rw [leaf,amount_plan,Site.cap,min_eq_right ha,Nat.cast_mul,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left (h d v hq) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
        (by ring)
    | _ =>
      simp only [leaf,show amount [] = 0 by rfl,Nat.cast_zero]
      positivity

theorem public_price :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
    let L := clock K x
    let B := J * (L:ℝ)^e
    ((Terminal.Serial.calls bank (agenda K) x).length:ℝ) ≤
      2*(x.1:ℝ) + 2*(x.1:ℝ) * (factor L * (3*B)) ∧
    ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program L r.1 r.2.1 →
      let z := (d*v,v,den L)
      PacketBoth (rootFit z) (rootQFT z) ((d*v:ℕ)*J*(L:ℝ)^e)
        (Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*L))/80) := by
  obtain ⟨_,J,_,e,hJ,h⟩ := ledger
  refine ⟨J,e,hJ,?_⟩
  intro K x hx L B
  have hp (r : Record) (hr : r ∈ (traversal K x).vals) (d v : ℕ)
      (hq : Site.leaf d v ∈ program L r.1 r.2.1) :=
    let g := local_bounds hx hr
    h g.1 g.2.1 (A:=r.2.2.1+7) (by omega) (by have := g.2.2.2; omega) hq
  refine ⟨?_,fun r hr d v hq => (hp r hr d v hq).1⟩
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : RowCircuitGenerator.total (traversal K x).vals ≤ 2*x.1 := by
    simp only [traversal,(RowCircuitGenerator.cap hx).2.2.1]
    exact RowCircuitGenerator.forest_capacity (RowCircuitGenerator.capacity K hx).1 _ _
  rw [Terminal.Serial.calls_length,(RowCircuitGenerator.cap hx).2.2.1,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]
  refine add_le_add le_rfl ?_
  refine (sum_bound (traversal K x).vals (jobs L) Prod.fst ((factor L:ℝ) * (3*B)) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  intro r hr
  refine job_price hb hr hx ?_
  intro d v hq
  unfold B
  rw [← mul_assoc ((d*v:ℕ):ℝ) J]
  exact (hp r hr d v hq).1.1

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition
section

/-! The signed turn with exact gate count, reusable width and both chronological traces. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits
open MainShort (Mode B D F pulse cap backEnd backWidth)
open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Machine Box)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width Trace chain_trace)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open PermutationNetwork (job)
open RecursionNodeTrans (fourier twist)
open SmallEraseTM (parameters)

open InteractionLayerNext.Rows (directed)
open QueryPhysical (Library)
variable {L r w A i : ℕ} {W V E : Machine} {lib : Library}
variable {N m s K X Y Z : ℕ} {H : ℝ} {l j k : List ℕ}

theorem steps_length (z : ℕ) (e a b : Box) :
    (steps z e a b).2.length = (tableaux z).2.length + e.2.length + a.2.length +
      (images z).2.length + b.2.length := by
  rw [steps,chain_length,chain_length,chain_length,chain_length]
  change (tableaux z).2.length + e.2.length + (dagger a.2).length +
    (images z).2.length + b.2.length = _
  rw [dagger_cost]

theorem steps_width (z : ℕ) (e a b : Box) :
    (steps z e a b).1 = max (max (max (max (tableaux z).1 e.1) a.1) (images z).1) b.1 := rfl

def tally (b : Box) := b.2.length + 6*b.1

theorem steps_bill (L M r w A i : ℕ) (e a b : Box) :
    tally (steps (job L M r w A i) e a b) ≤
      tally e + tally a + tally b + (SignPost.cost M + SignSort.preCost M) := by
  have h := budget_job L M r w A i
  unfold footprint at h
  unfold tally
  rw [steps_length,steps_width]
  omega

theorem turn_bill (E V : Machine) (L M r w A i : ℕ) :
    tally (turn E V (job L M r w A i)) ≤
      tally (E (job L M w r A i)) + tally (V (job L M w r A i)) +
        tally (V (job L M r w A i)) + (SignPost.cost M + SignSort.preCost M) := by
  rw [turn_job]
  exact steps_bill _ _ _ _ _ _ _ _ _

theorem plain (b : Box) :
    Trace W lib N m s K (footprint b) H b [] :=
  Trace.gates b.2 (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem tableaux_trace (L M r w A i : ℕ) :
    Trace W lib N m s K (SignPost.cost M) H (tableaux (job L M r w A i)) [] := by
  have h := tableaux_budget L M r w A i
  exact (plain _).mono (by omega) le_rfl

theorem images_trace (L M r w A i : ℕ) :
    Trace W lib N m s K (SignSort.preCost M) H (images (job L M r w A i)) [] := by
  have h := images_budget L M r w A i
  exact (plain _).mono (by omega) le_rfl

/-- The two exact sign circuits contribute no oracle calls. The inverse
permutation contributes its original call list in reversed order. -/
theorem steps_trace (L M r w A i : ℕ) {e a b : Box}
    (he : Trace W lib N m s K X H e l)
    (ha : Trace W lib N m s K Y H a j)
    (hb : Trace W lib N m s K Z H b k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (steps (job L M r w A i) e a b) (l++j.reverse++k) := by
  have ha' : Trace W lib N m s K Y H (directed a true) j.reverse := ha.dagger
  have h := chain_trace (chain_trace (chain_trace (chain_trace
    (plain (tableaux (job L M r w A i))) he) ha') (plain (images (job L M r w A i)))) hb
  simp only [List.nil_append,List.append_nil] at h
  have hcost := budget_job L M r w A i
  exact h.mono (by omega) le_rfl

theorem turn_trace (he : Trace W lib N m s K X H (E (job L M w r A i)) l)
    (ha : Trace W lib N m s K Y H (V (job L M w r A i)) j)
    (hb : Trace W lib N m s K Z H (V (job L M r w A i)) k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (turn E V (job L M r w A i)) (l++j.reverse++k) := by
  rw [turn_job]
  exact steps_trace L M r w A i he ha hb

theorem turn_trace_reverse (he : Trace W lib N m s K X H (E (job L M w r A i)) l)
    (ha : Trace W lib N m s K Y H (V (job L M w r A i)) j)
    (hb : Trace W lib N m s K Z H (V (job L M r w A i)) k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (directed (turn E V (job L M r w A i)) true) (l++j.reverse++k).reverse :=
  (turn_trace he ha hb).dagger

open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (output)
open RectEncoder (Label input)
open NandCompiler (ket)
open RecursiveCompiler (permuted)
variable {δ ε η : ℝ}

theorem labels (hd : 2 ≤ d) {c : Box} :
    PortAction c.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) ε ↔
      ∀ x : Domain M d v, Maps c (fourier x) (permuted hd x) ε :=
  port_iff hd

theorem steps_port (L r w A i : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ v) {e a b : Box}
    (he : PortAction e.2 (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : ∀ y : Domain M v d, Maps a (InitWires.src y.val) (permuted hv y) ε)
    (hb : ∀ x : Domain M d v, Maps b (InitWires.src x.val) (permuted hd x) η) :
    PortAction (steps (job L M r w A i) e a b).2
      (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) (δ+ε+η) := by
  apply (labels (c:=steps (job L M r w A i) e a b) hd).mpr
  intro x
  exact steps_action L r w A i hd hv x
    ((labels (c:=e) hv).mp he (twist x)) (ha (twist x)) (hb x)

theorem turn_port (hd : 2 ≤ d) (hv : 2 ≤ v)
    (he : PortAction (E (job L M v d A i)).2
      (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) :
    PortAction (turn E V (job L M d v A i)).2
      (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) (δ+ε+η) := by
  rw [turn_job]
  exact steps_port L d v A i hd hv he ha hb

theorem reverse_port (u : Box) (hd : 2 ≤ d)
    (h : PortAction u.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) δ) :
    PortAction (directed u true).2 (output (by omega : 1 ≤ d))
      (fun q : Label M d v => ket (input q)) δ := h.symm

theorem turn_port_reverse (hd : 2 ≤ d) (hv : 2 ≤ v)
    (he : PortAction (E (job L M v d A i)).2
      (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) :
    PortAction (directed (turn E V (job L M d v A i)) true).2
      (output (by omega : 1 ≤ d)) (fun q : Label M d v => ket (input q)) (δ+ε+η) :=
  reverse_port (M:=M) (v:=v) (turn E V (job L M d v A i)) hd
    (turn_port (L:=L) (M:=M) (A:=A) (i:=i) (E:=E) (V:=V) hd hv he ha hb)

end FourierSchur.SignedTransposition

end
end

-- Recursive Compiler Splice Base
section

/-! The signed orientation node places both permutation encoders around the sign gate. Its adjoint uses the same resource bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}

theorem steps_paid {E P Q : Cell} (L r w A i M : ℕ) (he : Paid lib E.2 J X H)
    (hp : Paid lib P.2 j Y H) (hq : Paid lib Q.2 k Z H) :
    Paid lib (steps (job L M r w A i) E P Q).2
      (J+j+k+(SignPost.cost M+SignSort.preCost M)) (X+Y+Z) H := by
  let z := job L M r w A i
  have ht := Paid.gates lib (tableaux z).2 H
  have hs := Paid.gates lib (images z).2 H
  have pa := serial (x:=tableaux z) (y:=E) ht he
  have pb := serial (y:=directed P true) pa hp.dagger
  have pc := serial (y:=images z) pb hs
  have pf := serial (y:=Q) pc hq
  rw [zero_add,add_zero] at pf
  have h := SignedTransposition.price L M r w A i
  apply pf.relax
  unfold z
  omega

theorem valid_perm {b : Bool} (hL : 2≤L)
    (h : RecursionNode.Site.Valid L m d (.perm r w b)) :
    Input L (min m (r*w)) r w := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  exact ⟨hL,h₁,h₂,h₃,min_le_right ..⟩

theorem pair_inputs (hL : 2≤L) (h : r<w)
    (he : ∀ q ∈ RecursionNode.convertPair r w, RecursionNode.Site.Valid L m d q) :
    Input L (min m (r*w)) r w ∧ Input L (min m (r*w)) w r := by
  rw [RecursionNode.convertPair,if_pos h] at he
  have ha := valid_perm hL (he (.perm w r true) (by simp))
  rw [Nat.mul_comm w r] at ha
  exact ⟨valid_perm hL (he (.perm r w false) (by simp)),ha⟩

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Transform Placed
section

/-! At the exact occurrences printed by the recursion, the ordinary
terminal subcircuits have the public packet guarantee, and each deformed
basis call has the prescribed layer gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance)
open Model
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address clock valid lineGate directKey)
open SmallUniform (widen rootWidth rootQFT rootFit PacketBoth rawCapacity)

def orient {n : ℕ} (b : Bool) (u : Circuit n) := if b then dagger u else u

def put (N : ℕ) (b : Bool) (u : Box) : Circuit N :=
  if h : u.1 ≤ N then widen h (orient b u.2) else []

theorem line_put (T : Machine) (N : ℕ) (a : Address) :
    lineGate (data T) N a = put N a.2.1 (T a.1) := rfl

theorem reverse_widen {n N : ℕ} (h : n ≤ N) (u : Circuit n) :
    widen h (dagger u) = dagger (widen h u) := by
  simp only [widen,Control.place,dagger,List.map_reverse,List.map_map]
  rfl

theorem recover_put {n N : ℕ} (h : n ≤ N) (b : Bool) (u : Circuit n) :
    orient b (put N b ⟨n,u⟩) = widen h u := by
  rw [put,dif_pos h]
  cases b <;> simp [orient,reverse_widen,TMAdjoint.involutive]

def span (T : Machine) (K : ℕ) (b : Bool) := Serial.width (fork T) (fun x => mixed K x b)
def piece (T : Machine) (K : ℕ) (b : Bool) (x : Instance) (z : Cell) : Circuit (span T K b x) :=
  lineGate (data (fork T)) (span T K b x) (switch (clock K x) z)

def input (L : ℕ) (z : Cell) : Instance :=
  (z.2.2.1.val,z.2.2.2.1.val,RowCircuitGenerator.den L)

theorem piece_fits (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) :
    (fork T (switch (clock K x) z).1).1 ≤ span T K b x :=
  RowCircuitGenerator.fits (widths (fork T)) (as:=mixed K x b)
    (a:=switch (clock K x) z) (List.mem_map.mpr ⟨z,h,rfl⟩)

theorem direct_piece (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) (hd : z.2.1 = true) :
    ∃ e : rootWidth (input (clock K x) z) ≤ span T K b x,
      orient z.1 (piece T K b x z) = widen e (rootQFT (input (clock K x) z)) := by
  have hfit := piece_fits T h
  rw [switch,if_pos hd] at hfit
  rw [piece,line_put,switch,if_pos hd]
  simp only [direct,fork_terminal] at hfit ⊢
  exact ⟨hfit,recover_put hfit z.1 _⟩

theorem shift_piece (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) (hd : z.2.1 = false) :
    let j := PermutationNetwork.key ((clock K x)^2) z.2.2.2.2.2.1
    ∃ e : (T j).1 ≤ span T K b x,
      orient z.1 (piece T K b x z) = widen e (T j).2 := by
  have hfit := piece_fits T h
  simp only [piece,line_put,switch,hd,Bool.false_eq_true,if_false,dispatched,fork_shift] at hfit ⊢
  exact ⟨hfit,recover_put hfit z.1 _⟩

theorem direct_record {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (hx : valid x) (h : z ∈ (program K x b).vals) (hd : z.2.1 = true) :
    ∃ r ∈ (RowCircuitGenerator.traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 ∧
      r.1 = z.2.2.1.val ∧ r.2.1 = z.2.2.2.1.val ∧ r.2.2.1 = z.2.2.2.2.1.val := by
  have he : tag z.2.2.1.val z.2.2.2.1.val z.2.2.2.2.1.val ∈
      showAll tickets (program K x b).vals := by
    apply List.mem_flatMap.mpr
    refine ⟨z,h,?_⟩
    simp [showOne,tickets,hd]
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp ((catalog_public K hx b).mem_iff.mp he)
  unfold catalog at hm
  split at hm
  next hp =>
    refine ⟨r,hr,hp,?_⟩
    have hy := (List.mem_singleton.mp hm).symm
    have h' := congrArg Nat.unpair hy
    simp only [tag,Nat.unpair_pair,Prod.mk.injEq] at h'
    have h'' := congrArg Nat.unpair h'.2
    rw [Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at h''
    exact ⟨h'.1,h''⟩
  next => contradiction

def terminalAction (z : Instance) (G δ : ℝ) :=
  PacketBoth (rootFit z) (rootQFT z) G δ

theorem direct_actions (T : Machine) :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x → ∀ b,
    ∀ z ∈ (program K x b).vals, z.2.1 = true →
    ∃ h : rootWidth (input (clock K x) z) ≤ span T K b x,
      PacketBoth ((rootFit (input (clock K x) z)).trans h)
        (orient z.1 (piece T K b x z))
        ((z.2.2.1.val:ℝ)*J*(clock K x:ℝ)^e)
        (Real.exp (-(z.2.2.2.2.1.val:ℝ)*clock K x)) := by
  obtain ⟨J,e,hJ,ht⟩ := RowCircuitGenerator.terminal_public
  refine ⟨J,e,hJ,?_⟩
  intro K x hx b z h hd
  obtain ⟨r,hr,hm,h₁,h₂,h₃⟩ := direct_record hx h hd
  obtain ⟨he,he'⟩ := direct_piece T h hd
  refine ⟨he,?_⟩
  rw [he']
  have ha : terminalAction (RowCircuitGenerator.terminal (clock K x) r)
      ((r.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(r.2.2.1:ℝ)*clock K x)) :=
    ht K x hx r hr hm
  have heq : RowCircuitGenerator.terminal (clock K x) r = input (clock K x) z := by
    rw [RowCircuitGenerator.terminal,h₁,h₂]
    rfl
  rw [heq,h₁,h₃] at ha
  exact RowCircuitGenerator.widen_packet ha he

end FourierSchur.RecursiveTransform.Terminal

end
end
