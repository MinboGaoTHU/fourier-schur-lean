import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Interactions.WindowMarks
import FourierSchur.Workspace.PrintDraw
import FourierSchur.RowOperations.RowCircuitGeneratorInput

-- Signed Transposition Port
section

/-! An encoder on arbitrary rectangular labels in physical word order, with no extra circuit transport. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Box)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open RecursionNodeTrans (fourier fourier_norm fourier_eq realize realize_eq permutation_eq coeff)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (order output output_eq)
open RectEncoder (Label input)
open NandCompiler (ket)
open PulseRoutePlace (transport)
variable {c : Box} {ε : ℝ}

/-- Size zero is allowed. Its unique pair of empty tableaux determines
a unit vector without imposing any positivity condition on the capacity. -/
theorem domain_nonempty (M d v : ℕ) : Nonempty (Domain M d v) := by
  let s : Tableaux.Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩
  let t := Classical.choice (YoungIrrep.nonempty_syt s)
  let q : Label M d v := ⟨⟨0,s,t,t⟩,by simp [Tableaux.height,Tableaux.width,s]⟩
  refine ⟨realize ⟨fun i => if i=q then 1 else 0,?_⟩⟩
  rw [Finset.sum_eq_single q]
  · simp
  · intro x _ h
    simp [h]
  · simp

theorem ordered_norm (hd : 2 ≤ d) (a : Label M d v → ℂ) :
    ‖∑ q, a q • output (by omega : 1 ≤ d) q‖^2 = ∑ q, ‖a q‖^2 := by
  have h := RecursionNodeTrans.output_norm hd a
  rw [← (transport (order M d).symm).norm_map] at h
  simpa only [map_sum,map_smul,output_eq] using h

theorem ordered_eq (hd : 2 ≤ d) (x : Domain M d v) :
    transport (order M d).symm (RowHalving.permutation hd x) =
      ∑ q, coeff x q • output (by omega : 1 ≤ d) q := by
  rw [permutation_eq hd]
  simp only [map_sum,map_smul,output_eq]

/-- One and the same gate list acts on the normalized Fourier sphere and
all repeated or entangled label superpositions. -/
theorem port_iff (hd : 2 ≤ d) :
    PortAction c.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) ε ↔
      ∀ x : Domain M d v, Maps c (fourier x)
        (transport (order M d).symm (RowHalving.permutation hd x)) ε := by
  constructor
  · rintro ⟨a,b,h⟩ x
    refine ⟨a,b,?_⟩
    have e := (h _ id (coeff x)).2
    simp only [id_eq,← fourier_eq,← ordered_eq hd,fourier_norm,mul_one] at e
    exact e
  · intro h
    obtain ⟨x⟩ := domain_nonempty M d v
    obtain ⟨a,b,_⟩ := h x
    refine PortAction.normalized a b RecursionNodeTrans.input_norm (ordered_norm hd) ?_
    intro u
    obtain ⟨_,_,e⟩ := h (realize u)
    rw [fourier_eq,ordered_eq hd,realize_eq] at e
    exact e

end FourierSchur.SignedTransposition

end
end

-- Signed Transposition Price
section

/-! The two signed transposition circuits fit in the original allowance, including all work wires and both small capacities. -/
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

def unitCost (n : ℕ) := (n+1)*(B n+1)^3

theorem positive (n : ℕ) : 1 ≤ unitCost n := by
  unfold unitCost
  exact Nat.succ_le_of_lt (by positivity)

theorem data_size (n : ℕ) : D n ≤ 4*unitCost n := by
  have ha : n*4+1 ≤ 4*(n+1) := by omega
  have hb : B n ≤ (B n+1)^3 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  unfold unitCost
  rw [← mul_assoc]
  exact Nat.mul_le_mul ha hb

theorem phase_size (n : ℕ) (s : Mode) : MainShort.size n s ≤ 1000*unitCost n := by
  by_cases hn : 2≤n
  · unfold unitCost
    rw [← mul_assoc]
    exact (MainShort.phase_size hn s).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n)))
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> cases s with
    | none => decide
    | some b => cases b <;> decide

theorem pulse_budget (n : ℕ) (s : Mode) :
    cap n s + (pulse n s).length ≤ 26000*unitCost n := by
  have h : (pulse n s).length ≤ 24*MainShort.size n s+5 := kick_cost (MainShort.phaseMap n s)
  have hi := phase_size n s
  have hh := positive n
  have hd := data_size n
  change D n+(2+(MainShort.size n s+3)) + _ ≤ _
  omega

theorem flip_budget (n : ℕ) :
    MainShort.flipRoom n + (MainShort.transposeCircuit n).length ≤ 40*unitCost n := by
  have h := MainShort.flip_size n
  rw [mul_assoc 20] at h
  change _ ≤ 20*unitCost n at h
  have hh := positive n
  have hd := data_size n
  change (D n+1) + (D n+1) + 0 + 0 + 3 + _ ≤ _
  omega

theorem front_budget (n : ℕ) :
    6*(cap n none + (dagger (pulse n none)).length) ≤ SignSort.preCost n := by
  have h := pulse_budget n none
  have hs : SignSort.preCost n = 100000000*unitCost n :=
    Nat.mul_assoc 100000000 (n+1) ((B n+1)^3)
  rw [dagger_cost,hs]
  omega

theorem back_budget (n : ℕ) :
    6*(backWidth n + (backEnd n).length) ≤ SignPost.cost n := by
  erw [MainShort.backEnd,pvTie_length,pvTie_length]
  unfold MainShort.backWidth
  have hf := flip_budget n
  by_cases hn : n = 0
  · subst n
    have h₀ (b : Bool) : cap 0 (some b) + (pulse 0 (some b)).length ≤ 87 := by
      have h : (pulse 0 (some b)).length ≤ 24*MainShort.size 0 (some b)+5 :=
        kick_cost (MainShort.phaseMap 0 (some b))
      have hw : cap 0 (some b) ≤ 10 := by cases b <;> decide
      have hc : MainShort.size 0 (some b) = 3 := by cases b <;> decide
      omega
    have h₁ := h₀ true
    have h₂ := h₀ false
    have hu : unitCost 0 = 1 := by decide
    have hs : 1542 ≤ SignPost.cost 0 := by
      unfold SignPost.cost SignPost.oneCost SignSort.cost
      omega
    omega
  have h₁ := pulse_budget n (some true)
  have h₂ := pulse_budget n (some false)
  have hb : B n+1 ≤ SignPostKeys.keySize n + Nat.clog 2 n + 1 := by
    change B n+1 ≤ B n + B n + Nat.clog 2 n + 1
    omega
  have ht : unitCost n ≤ 2*(n*(SignPostKeys.keySize n + Nat.clog 2 n + 1)^3) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb 3)
  unfold SignPost.cost SignPost.oneCost SignSort.cost
  rw [Nat.mul_assoc 1000]
  omega

theorem budget (n : ℕ) :
    6*(backWidth n + (backEnd n).length + cap n none + (dagger (pulse n none)).length) ≤
      SignPost.cost n + SignSort.preCost n := by
  have h₁ := back_budget n
  have h₂ := front_budget n
  omega

end FourierSchur.SignedTransposition

end
end

-- Signed Transposition Key
section

/-! Clock-preserving binary addresses for the two orientations of a rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.SignedTransposition
open EffectiveLibraryBits
open PermutationNetwork (job)
open OriginalAlphabet.Hot.Actual (pair_nat)

def capacity (z : ℕ) := z.unpair.2.unpair.1

theorem capacity_fast : Fast capacity := (TMPair.unpair.comp TMPair.unpair.snd).fst

theorem capacity_job (L M r w A i : ℕ) : capacity (job L M r w A i) = M := by
  simp only [capacity,job,Nat.unpair_pair]

/-- The two clock fields, the size and the occurrence number are unchanged. -/
def exchanged (z : ℕ) : ℕ :=
  let a := z.unpair.2.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  Nat.pair z.unpair.1 (Nat.pair a.1 (Nat.pair c.1 (Nat.pair b.1 c.2)))

theorem exchanged_fast : Fast exchanged := by
  have h := TMPair.unpair
  have ha := h.comp h.snd
  have hb := h.comp ha.snd
  have hc := h.comp hb.snd
  exact pair_nat h.fst (pair_nat ha.fst (pair_nat hc.fst (pair_nat hb.fst hc.snd)))

theorem exchanged_job (L M r w A i : ℕ) :
    exchanged (job L M r w A i) = job L M w r A i := by
  simp only [exchanged, job, Nat.unpair_pair]

theorem exchanged_twice (z : ℕ) : exchanged (exchanged z) = z := by
  simp only [exchanged,Nat.unpair_pair,Nat.pair_unpair]

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Terminal
section

/-! Keep the direct Fourier subcircuits in place, in the same oriented
sequence as the layer calls. A terminal request is preserved when the
small-capacity test succeeds. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep line_valid spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

def stop (L : ℕ) (p : Payload) := p.1 && decide (p.2.1.val ≤ (L^5)^4)
def step (L : ℕ) (x : Cell) := if stop L x.2 then [x] else RecursiveTransform.step L x

theorem step_flip (L : ℕ) (x : Cell) : step L (flip x) = turn (step L x) := by
  unfold step
  rw [show (flip x).2 = x.2 from rfl]
  split
  · rfl
  · exact RecursiveTransform.step_flip L x

def runCell (L d : ℕ) (p : Payload) := sweep (step L) d [(false,p)]

theorem advance_turn (L : ℕ) (xs : List Cell) :
    (turn xs).flatMap (step L) = turn (xs.flatMap (step L)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,turn_append,List.flatMap_append,List.flatMap_append,
      turn_append,ih]
    simp only [turn,List.reverse_singleton,List.map_singleton,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,step_flip]

theorem sweep_turn (L d : ℕ) (xs : List Cell) :
    sweep (step L) d (turn xs) = turn (sweep (step L) d xs) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (sweep (step L) d.succ (turn xs)) = _
    simp only [sweep,Function.iterate_succ_apply']
    change (sweep (step L) d (turn xs)).flatMap (step L) = _
    rw [ih,advance_turn]
    rfl

theorem run_leaf (L d : ℕ) (t : Ticket) : runCell L d (leaf t) = [(false,leaf t)] :=
  freeze (by rfl) _

theorem run_request (d A : ℕ) (h : (L^5)^4 < m) :
    runCell L (d+1) (request m W A) = sweep (step L) d (body L m W A) := by
  have hstep : step L (false,request m W A) = body L m W A := by
    simp [step,stop,request,not_le.mpr h,RecursiveTransform.step,act]
  rw [runCell,RecursionNodePrint.first,hstep]

theorem show_sweep (L d : ℕ) (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (sweep (step L) d xs) =
      showAll (fun p => showAll f (runCell L d p)) xs := by
  induction xs with
  | nil => rw [empty]; rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,spread,show_append,show_append,ih]
    congr 1
    rw [show_single]
    obtain ⟨b,x⟩ := x
    cases b
    · rfl
    · change showAll f (sweep (step L) d (turn [(false,x)])) =
        (showAll f (runCell L d x)).reverse
      rw [sweep_turn,show_turn]
      rfl

theorem run_terminal (d A : ℕ) (h : m ≤ (L^5)^4) :
    runCell L d (request m W A) = [(false,request m W A)] := by
  apply freeze
  simp [step,stop,request,h]

theorem erase (L d : ℕ) (x : Cell) (hh : stop L x.2) :
    sweep (step L) d [x] = [x] ∧ finish x = [] ∧ RecursiveTransform.step L x = [] := by
  have ht : x.2.1 = true ∧ x.2.2.1.val ≤ (L^5)^4 := by simpa [stop] using hh
  refine ⟨freeze (by simp only [step,if_pos hh]) _,?_,?_⟩
  · simp [finish,ht.1]
  · have he : body L x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val = [] := by
      unfold body RowEncoding.Driver.codebook RowEncoding.Driver.stream
      split <;> simp [ht.2,RowEncoding.Driver.direction,expandItem,RowEncoding.Driver.item,
        RecursionNodePrint.done,unfoldSite,turn]
    simp [RecursiveTransform.step,act,ht.1,he,turn]

theorem projection (L d : ℕ) (xs : List Cell) :
    (sweep (step L) d xs).flatMap finish = (sweep (RecursiveTransform.step L) d xs).flatMap finish := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    induction xs with
    | nil => rw [empty,empty]
    | cons x xs hx =>
      rw [show x::xs = [x] ++ xs from rfl,spread,spread,List.flatMap_append,List.flatMap_append,hx]
      congr 1
      by_cases hs : stop L x.2
      · obtain ⟨he,hf,hg⟩ := erase L (d+1) x hs
        rw [he,RecursionNodePrint.first,hg,empty,List.flatMap_cons,hf,List.flatMap_nil,List.nil_append]
      · rw [RecursionNodePrint.first,RecursionNodePrint.first,step,if_neg hs,ih]

open RowEncoding (total_sum tape)

def amount (L d : ℕ) (p : Payload) := showAll price (runCell L d p)

theorem split_sum (hu : usable L m W) (hlg : (L^5)^4 < m) (d A : ℕ) :
    mass (runCell L (d+1) (request m W A)) = keyMass L m W A +
      ((fourierChildren L m W).map
        (fun i => mass (runCell L d (request i.1 i.2 (A+7))))).sum := by
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  rw [← price_sum,run_request _ _ hlg,show_sweep,show_body _ hu]
  have eh : localCall (amount L d) L A = localCall price L A := by
    funext a
    simp [localCall,amount,run_leaf,show_single,showOne]
  change (RowEncoding.forward L m W A (localCall (amount L d) L A)
    (subCall (amount L d) m W A)).sum = _
  rw [eh]
  have h := total_sum (by omega : 4 ≤ L) hw hw' hm (localCall price L A)
    (subCall (amount L d) m W A) A (fun z => (z:ℝ))
  have hm : ((fourierChildren L m W).map (fun i =>
      ((subCall (amount L d) m W A i.1 i.2).map (fun z : ℕ => (z:ℝ))).sum)) =
      ((fourierChildren L m W).map
        (fun i => (mass (runCell L d (request i.1 i.2 (A+7))) : ℝ))) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨_,h₂,h₃⟩ := child_usable hu hi
    rw [subCall,min_eq_right h₂.le,min_eq_right h₃,amount,← price_sum,cast_total]
  rw [hm] at h
  apply Nat.cast_injective (R:=ℝ)
  simpa only [keyMass,Nat.cast_add,cast_total,List.map_map,Function.comp_def] using h

theorem run_bound (hu : usable L m W) (d A k : ℕ) (hk : k ≤ d) :
    mass (runCell L k (request m W A)) ≤ mass (budget L d m W A) := by
  induction d generalizing m W A k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [budget,line_valid hu]
    change mass [(false,request m W A)] ≤ mass
      (([(false,request m W A)] ++ body L m W A) ++ [])
    rw [List.append_nil,mass_append]
    exact Nat.le_add_right ..
  | succ d ih =>
    rw [budget_next hu,mass_append,mass_append]
    cases k with
    | zero => exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    | succ k =>
      by_cases hs : m ≤ (L^5)^4
      · rw [run_terminal _ _ hs]
        exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
      rw [split_sum hu (not_le.mp hs)]
      exact Nat.add_le_add ((keyMass_bound hu A).trans (Nat.le_add_left ..))
        (sum_bound _ _ _ fun i hi => ih (child_usable hu hi).1 _ _ (by omega))

def chronology (L d m W A : ℕ) := sweep (step L) d (seed L m W A)

section
open RecursionNodePrint (append_fast single_fast usable_fast sweep_fast)
variable {α : Type} [Data α] {L d m W A : α → ℕ}

theorem step_fast (hl : Small L) {x : α → Cell} (hx : Fast x) :
    Fast (fun a => Rows.mk (step (L a) (x a))) := by
  have h := RecursiveTransform.step_fast hl hx
  have hi := (Small.of_fast hx.snd.snd.fst).le ((hl.pow 5).pow 4)
  simp only [step,apply_ite Rows.mk]
  have hs : Fast (fun a => stop (L a) (x a).2) := by
    have e : (fun a => stop (L a) (x a).2) = (fun a => if (x a).2.1 then
        decide ((x a).2.2.1.val ≤ (L a^5)^4) else false) := by
      funext a
      unfold stop
      cases (x a).2.1 <;> rfl
    rw [e]
    exact hx.snd.fst.branch hi (fast_const false)
  exact hs.branch (single_fast hx) h

theorem chronology_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (chronology (L a) (d a) (m a) (W a) (A a))) := by
  have hs : Fast (fun a => Rows.mk (seed (L a) (m a) (W a) (A a))) := by
    simp only [seed,apply_ite Rows.mk]
    exact (usable_fast hl hm.binary hw.binary).branch
      (single_fast ((fast_const false).pair (req_fast hm hw ha))) (fast_const (Rows.mk []))
  obtain ⟨P,hP⟩ := EffectiveLibraryTime.Writes.output_bound (budget_fast hl hd hm hw ha)
  have j := fast_id (α:=α × Cell)
  refine sweep_fast (d:=d) (start:=fun a => seed (L a) (m a) (W a) (A a))
    (g:=fun a => step (L a)) hd hs (step_fast (hl.comp j.fst) j.snd) P ?_
  intro a k hk
  unfold seed
  split
  next hu => exact (run_bound hu (d a) (A a) k hk).trans (hP a)
  next => rw [RecursionNodePrint.empty,mass_nil]; exact Nat.zero_le _

end

open RecursionNodePrint (Record table_next record)

def tag (m W A : ℕ) := Nat.pair m (Nat.pair W A)
def tickets (p : Payload) :=
  if p.1 then [tag p.2.1.val p.2.2.1.val p.2.2.2.1.val] else []
def catalog (L : ℕ) (r : Record) :=
  if r.1 ≤ (L^5)^4 then [tag r.1 r.2.1 r.2.2.1] else []

theorem lookup_small (hs : m ≤ (L^5)^4) :
    fourierChildren L m W = [] := by
  simp [fourierChildren,RecursionNode.capacities,RecursionNode.requestList,RecursionNode.program,hs,
    RecursionNode.Site.requests]

theorem sum_flat {α : Type} (xs : List α) (f : α → List ℕ) (g : ℕ → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem account (hu : usable L m W) (hd : m < 2^d) (A : ℕ) (w : ℕ → ℝ) :
    ((showAll tickets (runCell L d (request m W A))).map w).sum =
      (((RecursionNodePrint.table L d m W A).flatMap (catalog L)).map w).sum := by
  induction d generalizing m W A with
  | zero =>
    obtain ⟨_,hw,hw',_⟩ := (usable_iff ..).mp hu
    rw [pow_zero] at hd
    omega
  | succ d ih =>
    rw [table_next hu,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases hs : m ≤ (L^5)^4
    · rw [lookup_small hs,run_terminal _ _ hs]
      simp [catalog,record,show_single,showOne,tickets,request,hs]
    have he : catalog L (record L m W A) = [] := by simp [catalog,record,hs]
    rw [he,List.nil_append,List.flatMap_assoc,sum_flat,run_request _ _ (not_le.mp hs),
      show_sweep,show_body _ hu]
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
    rw [total_sum (by omega : 4 ≤ L) hw hw' hm]
    let f := fun p => showAll tickets (runCell L d p)
    have hy : localCall f L A = fun _ => [] := by
      funext i
      simp only [f,localCall,run_leaf,show_single]
      rfl
    rw [hy]
    have hnil : (tape L m W A).flatMap (fun _ => ([] : List ℕ)) = [] := by
      induction tape L m W A with
      | nil => rfl
      | cons _ _ ht => simp only [List.flatMap_cons,ht,List.nil_append]
    rw [hnil,List.map_nil,List.sum_nil,zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := child_usable hu hi
    rw [subCall,min_eq_right h₂.le,min_eq_right h₃]
    exact ih h₁ (RecursionNode.small_children hl hw hw' hm hd i hi) (A+7)

theorem catalog_perm (hu : usable L m W) (hd : m < 2^d) (A : ℕ) (b : Bool) :
    (showAll tickets (oriented b (runCell L d (request m W A)))).Perm
      ((RecursionNodePrint.table L d m W A).flatMap (catalog L)) := by
  have h : (showAll tickets (runCell L d (request m W A))).Perm
      ((RecursionNodePrint.table L d m W A).flatMap (catalog L)) := by
    apply List.perm_iff_count.mpr
    intro x
    have hx := account hu hd A (fun y => if y = x then (1:ℝ) else 0)
    rw [RowEncoding.indicator,RowEncoding.indicator] at hx
    exact_mod_cast hx
  cases b
  · rw [oriented,if_neg (by decide),show_turn]
    exact List.reverse_perm _ |>.trans h
  · exact h

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural valid cost bounded natural_fast width_fast
  public_input clock_small depth_small)
open EffectiveLibraryTime
open SmallUniform (callKey parse_call)
open Polynomial (X eval_X)

def program (K : ℕ) (x : Instance) (b : Bool) : Rows Cell :=
  ⟨oriented b (chronology (clock K x) (depth K x) (natural x) (RowCircuitGenerator.width x) 1)⟩

theorem projects (K : ℕ) (x : Instance) (b : Bool) :
    (program K x b).vals.flatMap finish = (streamOut K x b).vals := by
  cases b
  · simp only [program,streamOut,oriented,Bool.false_eq_true,if_false,chronology,
      RecursiveTransform.chronology,← sweep_turn,← RecursiveTransform.sweep_turn,projection]
  · exact projection ..

theorem catalog_public (K : ℕ) {x : Instance} (hx : valid x) (b : Bool) :
    (showAll tickets (program K x b).vals).Perm
      ((RowCircuitGenerator.traversal K x).vals.flatMap (catalog (clock K x))) := by
  obtain ⟨ht,hl,_⟩ := RowCircuitGenerator.ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := RowCircuitGenerator.cap hx
  obtain ⟨he,he'⟩ := RowCircuitGenerator.precision hx
  obtain ⟨_,_,hd,_⟩ := RecursionNode.internal_precision ht (hw.trans hw') he he' hl
  have hu := (RowCircuitGenerator.capacity K hx).1
  simp only [program,chronology,seed,heq,if_pos hu,RowCircuitGenerator.traversal]
  exact catalog_perm (d:=depth K x) hu hd 1 b

theorem binary (K : ℕ) (b : Bool) :
    Writes cost (query params) (fun q => code (program K q.1 b)) := by
  have hn := bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := bounded (f:=RowCircuitGenerator.width) width_fast (fun x => by
    unfold natural RowCircuitGenerator.width
    split
    · exact min_le_right ..
    · exact le_rfl)
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (RowCircuitGenerator.width q.1))) public_input
    (EffectiveLibraryInteger.tuple hn hw)
  have hi := fast_id (α:=ℕ × Ix × Ix)
  have hm := chronology_fast ((clock_small K).comp hi.fst)
    ((depth_small K).comp hi.fst) (Small.of_fast hi.snd.fst) (Small.of_fast hi.snd.snd)
    (Small.const 1)
  have ha : Fast (fun z : ℕ × Ix × Ix => Rows.mk
      (oriented b (chronology (clock K (SmallUniform.callParse z.1))
        (depth K (SmallUniform.callParse z.1)) z.2.1.val z.2.2.val 1))) := by
    cases b
    · exact turn_fast hm
    · exact hm
  simpa only [parse_call,program] using ha.apply
    (u:=fun q : Instance × ℕ => (callKey q.1,Ix.mk (natural q.1),Ix.mk (RowCircuitGenerator.width q.1))) hx

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Perm
section

/-! The multiplicities of the time-ordered program are independent of
the library, its accuracy, and the host rate assumptions. Even a
nonphysical ticket valuation sees the exact recursive multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RecursionNodePrint (usable usable_iff child_usable)
open RecursionNode (Site batch fourierChildren small_children)
open RowHalvingPrint (Token decode)
open RowEncoding (ticket tape loops Gives total_sum prices allLogs script)
open RowEncoding.Driver (Block block Sound readTree inventory inventory_next descend)
open TransformReduction.Local (tokens)
open RowCircuitGenerator (Ticket)
open FourierSchur.Uniform (Instance)
variable {L m W A d : ℕ}

theorem decode_plan (L m A : ℕ) (q : Site) :
    (RecursionNodePrint.tickets L m A q).map decode = batch L m (loops L m A q) q := by
  cases q with
  | small => rfl
  | leaf => rfl
  | extend u s v =>
    simp only [RecursionNodePrint.tickets,List.map_map,Function.comp_def,RowHalvingPrint.decode_row,
      batch,RowRecursionChild.cap]
    rfl
  | perm r v dir => exact RowHalvingPrint.callCode_eq ..

theorem token_plan (hu : usable L m W) (A : ℕ) (ts : Token → List ℕ) :
    (tape L m W A).flatMap (ticket L ts) = (tokens L m W A).flatMap ts := by
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have h₂ : 2 ≤ L := by omega
  unfold tape tokens
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply List.flatMap_congr
  intro q hq
  have h := (RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  rw [← decode_plan,List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  exact congrArg ts (TransformReduction.token_decode h₂ (TransformReduction.ticket_form h₂ h hx)
    (RowCircuitGenerator.fraction h₂ h hx).1)

theorem multiplicities {xs : List Block} (hu : usable L m W) (hd : m < 2^d)
    (sound : Sound L xs) (subset : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) :
    Gives L d m W A ts (readTree L ts xs d m W A true) ∧
    (readTree L ts xs d m W A true).reverse = readTree L ts xs d m W A false := by
  induction d generalizing m W A with
  | zero =>
    obtain ⟨_,hw,hw',_⟩ := (usable_iff ..).mp hu
    rw [pow_zero] at hd
    omega
  | succ d ih =>
    obtain ⟨h₁,hw,hw',hm⟩ := (usable_iff ..).mp hu
    rw [inventory_next hu] at subset
    have head : block L m W A ∈ xs := subset (List.mem_append.mpr (.inl List.mem_cons_self))
    let F := fun u v => readTree L ts xs d u v (A+7) true
    let tt := fun z : Token => ts (z,A+4)
    have sub (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        Gives L d i.1 i.2 (A+7) ts (F i.1 i.2) :=
      (ih (child_usable hu hi).1 (small_children h₁ hw hw' hm hd _ hi)
        (A:=A+7) (fun _ hz => subset (List.mem_append.mpr
          (.inr (List.mem_flatMap.mpr ⟨i,hi,hz⟩))))).1
    rw [descend sound head hu,descend sound head hu]
    refine ⟨?_,rfl⟩
    change Gives _ _ _ _ _ _ (RowEncoding.forward L m W A (ticket L tt) F)
    intro w
    rw [total_sum (by omega) hw hw' hm,token_plan hu,
      prices (F:=F) (A:=A+7) (d:=d) (L:=L) (ts:=ts) _ w sub,
      allLogs,RowEncoding.next hu d A,List.flatMap_append,List.flatMap_map,
      List.map_append,List.sum_append]

open RowCircuitGenerator (entries clock depth valid)

theorem protocol (K : ℕ) (x : Instance) (ts : Ticket → List ℕ) :
    (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
    (script K x ts true).reverse = script K x ts false := by
  by_cases hx : valid x
  · obtain ⟨ht,hl,_⟩ := RowCircuitGenerator.ticks_bounds K hx
    obtain ⟨hw,hw',heq,_⟩ := RowCircuitGenerator.cap hx
    obtain ⟨he,he'⟩ := RowCircuitGenerator.precision hx
    obtain ⟨_,_,hd,_⟩ := RecursionNode.internal_precision ht (hw.trans hw') he he' hl
    have hu := (RowCircuitGenerator.capacity K hx).1
    obtain ⟨hg,hr⟩ := multiplicities (d:=depth K x) (A:=1) hu hd
      (RowEncoding.Driver.inventory_sound _ _ _ _ _) (fun _ h => h) ts
    simp only [script,RowEncoding.Driver.output,entries,heq]
    exact ⟨hg.perm,hr⟩
  · have hf := Bool.eq_false_iff.mpr hx
    rw [← expand_script,← expand_script,invalid K hf,invalid K hf,(RowCircuitGenerator.invalid K hf).2]
    exact ⟨List.Perm.refl _,rfl⟩

theorem marks (K : ℕ) (x : Instance) (b : Bool) :
    (RowEncoding.names K x b).Perm (RowEncoding.markers K x) := by
  obtain ⟨hp,hr⟩ := protocol K x (RowEncoding.stamp (clock K x))
  rw [RowEncoding.all_stamps] at hp
  cases b
  · rw [RowEncoding.names,← hr]
    exact (List.reverse_perm _).trans hp
  · exact hp

theorem exact_entries (K : ℕ) (x : Instance) (b : Bool) :
    ((streamOut K x b).vals.map Prod.snd).Perm (entries K x).vals :=
  tickets (marks K x b)

theorem length_by_machine (T : TransformReduction.Machine) (K : ℕ) {x : Instance} (hx : valid x)
    (b : Bool) :
    (calls T K b x).length = (RowCircuitGenerator.machine K (TransformReduction.data T) x).length := by
  rw [RowEncoding.locked_length (billed T K b x),RowEncoding.marker_length K T hx,
    (RowCircuitGenerator.cap hx).2.2.1]
  exact congrArg (Nat.add _) ((marks K x b).map _).sum_eq

end FourierSchur.RecursiveTransform

end
end
